-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065360
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:03.762928+00:00
-- url     : https://prove2.me/submissions/fbaa91f4-eb51-4325-954f-85fac2a19b49

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065360. Every even n in
[50000270000000, 50000280000000) is p + q with p an odd prime <= 5569 and q a prime certified by Pocklington's
criterion (frame `RSFrame`, kernel-checked by `decide +kernel`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RSFrame

/-! ## Modular powering

`pw6 p a e` is left-to-right base-256 powering with six 8-bit windows, written out (no recursion)
so the kernel evaluates it as a fixed tree of GMP `pow`/`mul`/`mod` steps. `pw` is the recursive
form used only in the proofs; `pw6 p a e = pw p a e 6 1` holds by `rfl`. -/

def pw (p a e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => pw p a e i (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255))) p)

def pw6 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul
    (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 40) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 32) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 24) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw6_eq (p a e : ℕ) : pw6 p a e = pw p a e 6 1 := rfl

/-- three windows, for exponents below `2 ^ 24` -/
def pw3 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw3_eq (p a e : ℕ) : pw3 p a e = pw p a e 3 1 := rfl

theorem digit_eq (e i : ℕ) :
    Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255 = e / 256 ^ i % 256 := by
  have h1 : Nat.shiftRight e (Nat.mul 8 i) = e / 256 ^ i := by
    have := Nat.shiftRight_eq_div_pow e (8 * i)
    rw [pow_mul] at this
    exact this
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (e / 256 ^ i) 8

theorem pw_spec (p a e : ℕ) :
    ∀ n acc, pw p a e n acc ≡ acc ^ (256 ^ n) * a ^ (e % 256 ^ n) [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro acc
    show acc ≡ acc ^ (256 ^ 0) * a ^ (e % 256 ^ 0) [MOD p]
    rw [pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ n ih =>
    intro acc
    have hd := digit_eq e n
    have h := ih ((acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p)
    show pw p a e n (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 n)) 255))) p) ≡ _ [MOD p]
    rw [hd]
    refine h.trans ?_
    have h2 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p ≡ acc ^ 256 * a ^ (e / 256 ^ n % 256) [MOD p] :=
      Nat.mod_modEq _ _
    refine (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)).trans ?_
    rw [Nat.mod_pow_succ]
    have e1 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) ^ 256 ^ n * a ^ (e % 256 ^ n) =
        acc ^ 256 ^ (n + 1) * a ^ (e % 256 ^ n + 256 ^ n * (e / 256 ^ n % 256)) := by
      ring
    exact congrArg (· % p) e1

theorem pw_pow (p a e n : ℕ) (he : e < 256 ^ n) : pw p a e n 1 ≡ a ^ e [MOD p] := by
  have h := pw_spec p a e n 1
  rw [one_pow, one_mul, Nat.mod_eq_of_lt he] at h
  exact h

theorem e48 : (256 : ℕ) ^ 6 = 281474976710656 := by norm_num

theorem pw6_pow (p a e : ℕ) (he : e < 281474976710656) : pw6 p a e ≡ a ^ e [MOD p] := by
  rw [pw6_eq]
  exact pw_pow p a e 6 (by rw [e48]; exact he)

theorem e24 : (256 : ℕ) ^ 3 = 16777216 := by norm_num

theorem pw3_pow (p a e : ℕ) (he : e < 16777216) : pw3 p a e ≡ a ^ e [MOD p] := by
  rw [pw3_eq]
  exact pw_pow p a e 3 (by rw [e24]; exact he)

/-! ## Pocklington's criterion (the frame's primality theorem)

If `N = R * F + 1` with `R ≥ 1`, `N < (F + 1) ^ 2`, `(a ^ R) ^ F ≡ 1 (mod N)` and, for every prime
`f ∣ F`, `(a ^ R) ^ (F / f) - 1` is a unit mod `N`, then `N` is prime: `b = a ^ R` has order exactly
`F` modulo every prime factor `p` of `N`, so `F ∣ p - 1`, `p > F` and `p ^ 2 > N`. -/

theorem pock (N F R a : ℕ) (hR0 : 0 < R) (hR : R * F + 1 = N) (hlt : N < (F + 1) * (F + 1))
    (h1 : (a ^ R) ^ F ≡ 1 [MOD N])
    (h2 : ∀ f : ℕ, f.Prime → f ∣ F → ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD N] ∧ Nat.Coprime (z + N - 1) N) :
    N.Prime := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at hR; omega
    · exact h
  have hN1 : N ≠ 1 := by
    have : 0 < R * F := Nat.mul_pos hR0 hF
    omega
  have hpp : N.minFac.Prime := Nat.minFac_prime hN1
  set p := N.minFac with hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hcast : ∀ x y : ℕ, x ≡ y [MOD N] → ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
    intro x y h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hpN)
  have hbF : (((a ^ R : ℕ) : ZMod p)) ^ F = 1 := by
    have := hcast _ _ h1
    push_cast at this ⊢
    exact this
  have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hdiv : ∀ f : ℕ, f.Prime → f ∣ F → (((a ^ R : ℕ) : ZMod p)) ^ (F / f) ≠ 1 := by
    intro f hf hfF hb1
    obtain ⟨z, hz, hc⟩ := h2 f hf hfF
    have hz' : ((z : ℕ) : ZMod p) = (((a ^ R : ℕ) : ZMod p)) ^ (F / f) := by
      rw [hcast _ _ hz]
      push_cast
      rfl
    have hle : 1 ≤ z + N := by omega
    have hzero : ((z + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hz', hb1, hN0]
      ring
    have hpz : p ∣ z + N - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hzero
    have hg := Nat.dvd_gcd hpz hpN
    rw [Nat.Coprime] at hc
    rw [hc] at hg
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hord : orderOf (((a ^ R : ℕ) : ZMod p)) = F := orderOf_eq_of_pow_and_pow_div_prime hF hbF hdiv
  have hb0 : (((a ^ R : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hbF
    exact zero_ne_one hbF
  have hdvd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [hord] at hdvd
  have hp2 := hpp.two_le
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [← hp, pow_two] at hsq
  have : (F + 1) * (F + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Primality of the factors: one gcd against a factorial -/

/-- a number in `[2, B]` coprime to `k!` is prime when `B < (k + 1) ^ 2` -/
theorem prime_of_coprime_fact (k B q : ℕ) (hB : B < (k + 1) * (k + 1)) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q (Nat.factorial k) = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ k := by
    by_contra hc'
    have h1 : k + 1 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hdF : q.minFac ∣ Nat.factorial k := Nat.dvd_factorial hmp.pos hk
  have hd : q.minFac ∣ Nat.gcd q (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  have := hmp.two_le
  omega

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa using hb) h

/-- the top pool: the product of the primes up to `31622`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 31622]` shares a factor with it. -/
def PR : ℕ := 0x6ce42a43cfcb5915ed5583ea973f79a6af8a6528fc818d18ce8d97a69d0a0e84219237c85ef5d8d76579a89867a4e60cf55a2b2516f8462409a633cb30cabbb812eb9925498a32ece37b5f0d7c8d0235e1c5ce3cb03bd56256e5670e74e39a709ca8552931e2b38aa979414c2508fc6bf6797ca039610d4a49e14f49de52d67fdc1cca2a62ab285a3df0a7605c82a6df785ebbbc1bba8b062b469c4c4fb0734f9a414cb09e5f721b4859550d54f4f62439c4321cd03152ca6c49d284ffe0934639126f90de99e61091502c7120f4e5aac6cf34304ffd6406ec387fd3b00f432b64d9aeebc733147f1aa8932b9f885eb990ac7f6c0554ad4d6b26b220194fe9db16e832a9ca35a68403968df0225c60e41b0c6c1635acf176a8a24fe86f9c1286692a0ee45e61a5d802ef4d4918c5fc945a797a1dfa232a7e27d35de1b0b537592c1b99a0e0cfbb4c51f5916b1c63f1c074e6c7fcb58f998c16d5b0a5497d655099463b456622365bb7aa90799fc15a9f40bd526682e7f15c83262b5a696ce2995277e7d08f8070c02ac5f8a9961343be897e774c33da8d2e92ace0704c15afe251898b5bd2e01d23e5998d88cebcbd355b36ed4bd846eb95ce6f2c329326857215d43b98d076b0750bc0bf9ae88786d02c4635be59d85a48f72adb37fbec94a56a9d80d908a3dedc91e101a488e2caf0754a15e37a8fc26d0e6a571e99e61885ed61854f00e485b6629a5b67b4195d3e2c0448f20a50f2ac6d2044cb53ca645289c4ef21dca8cbccd44d85c08ba0efd83200b547bfcb9f5fed2f8d96d965fca0c882ec9087219becf5484fbc32a4a7d282f020530e5579f8a1ea6d27b599bdae9dca19f4e0d76df7a47fda87e9f3b9462ac109050b05dc30c62970345ea959021d7a76a177f54305e37a5630a7d596ae63901b2230d88ef890307b4f690a98965a0bc1d34c5c92c300802b5eb096598c3c8cd36d16ef11e81dc23e1d2fed2c18234190bc31203a2b932af9cba237c2dca1b304c89971a65547038a44da5852914f4c3478083b78a73f85071961701c019a700cdb022bda90a22b93d1316d3e7a733ee285a2c972557d5d6ca3d9b86c7138056e33f2ec6efee41a5e6b1427899e3dca6b1d9415781fdb2092dedd7695102a38cc52a202230b2c792d27bf65c646f67e9a4c82cf46db4625ff8f1469ac2518db8f5e4a37f20c3cc993e04b8357ad0349b177e8306cad7e396c3b9b5fd9bf495cedf18e90679b36bde60a2cd1b17e8ccf1037236eec86a8c18cb46a835792ed8dbc794c19e0cec08de7dd5a4bbc357ee474b1a08462478128c06400e3eb6c0981b12652c28dcd1b6778dc509d75da49654e3a36493c5c5a47793b0a1156f28d887f2e004fa4fb1a9ac4d8b818ab6102d57b6d6f8724ed123a97a862df0f4ddaec862f3a1c47bbce430729e4e0d848ab212daee2d8f22eaa3efbeb171d601d08d67e822d9db128429e6302684036244b841016ab6a1b912452d84edea230c201d9ffdde3b3e1078774e835a93fa5e039e5981380fe37e1b54c6f8a3ad47efbcb6963be5936a1513b15dd24d0d047c2d5c53f88799a9aae02e167aa3117f2cbcaa76031ec75ee4b415965282caeb7dfb83970dd30006b7ee4a1619fc18526ab3347fcedfaae32b3d56dbb2c62f15efc275e1f9fba32fe85e8a30f3d35b65732fd58531f98a9810f357b8392e8935af8c41adf6d711241defddd595934237f14524895fcc96131820ff03794880b5d02d7743099df39736bbc0b09a368bb6dc6f3a9d56259a354eded3c69e1b0ea12a494e3675e0767e985b77d3cc3cfb6473d479a9f7655503774e376cb0487c25fd733fed6cefcf9635d4d36e60307ebc2c1421ce2bb6e66c09128b0215ce5f9c3b682d37bb487079a268c93227d95bf8ccacc025e3dd14e3e6189eafa963053505da95f77e4404f234938114e90e87fee6ab52202101edc78bf33d58a68e3e1ae21140251c9968c1582bcd145e5a0a0dc06a0b51588d4b19dc0f26e9c34d3acc80152e2362a3c72a72a62a07ad3f7c3a5fa28a6a6db6fcbd45002a0c72bcf0be38b50016e4cda04907a9ed0b4fd7832c463b165483c49ce5f092e89122c6111aa04bdd068324b5565501b34ecabf8a8c11aca9ad01740d3071ac4726d4d51bee7ce217984ac44957fc2d68fe83e80696b5cd98ad187f2aabf2be6de83572d2fd7d1f9145cec8b05fe027c008156111ded4bc850e797a5880abed4176f5d6f607ffc8bccf32287cdbcd55ec7f9f3be5da8723aa148b139d8bd417fee1d83da2fa443f9c058e3cab15f044a08ede9bbac8690bd5e98a884c2fdf28a1f7c036416fd74fd64552900f0f622bf31938e2b0208fc317c6d96df7243557671a986c623eed86537396625e8130e5a7f40cfe2b9bb5562e76f0620f584f6b38d435243998b5e28b3fd30bdc5541d88b5efb7b8e43a855dc318cbf6f000a8c92b37a803a1bd29c402b08b3242d4fc3784f4ad1c18b0f1c37bd3e3c8b9fc549409c074313237ef6435797910de927f432e101ace8308a54ce2ca1296836d8e3f45f159fbff6753e9911a96c7d220496776c99418b82b3e4597659013a8ef16adfa8dda265d55da9977c10cbab15d40e3e31771826b71991d1cc02e6f6480497102abf298c0421de6cce8c541be3bd9e1e52ad7e1b6928537bb261074558bc893024439bad0de3b1795e609e3e42e5f4ef269f69a67824dedf4b43d3696c31837552cecc52b989c47c4a0b1cb1854a83a3ea74f19de449afd36df6b81f3146142b33e84c91139c1b46a2e135d89da7ee5c0e902b273afea5d3deed91233e932531d809cd60bdc5f8edc9c2d15ae6573e7177dd9ec9fd41e1577db6d9a653a43bda59aa9c827cf4e80d0cb04bc22df1d3d172fc71e46b70677f85b114238293a3f01e3422715af69c7374a3e7af5e1a3fcd4f76c41ba361badf0598dd315461bcd2cdeb532738ef835cdcfd2ed2261f093e95f0d1b9b0a2b8fa19e710549ee77d2dbe16a8728e2bd9d875063728ad39ccbe8551ca004fd8ff44d1a855bb07ca758cae807a8cfb50f5eb59fe5db0eb7374e713adb765cbbb12f2b26745c05090fe70e06c092219a1de27ebd7561a6796b27afad76597982df2d775e8ef355f05f744767ed52ce1f2ff94d17a885d87e7e6135857b62b1e3ccf009d52d0e4ba26fa2749ed3cad2b792b63d5b0f9f1cca8859c6daa12bc05896db47d8e33c2a22136a408e26707c126fb6f8a8a8caa97f916743e37bcc76be0168f4490d54951cecc2bb7f91cc3c8f0d0103c32617301752c41a95eab255b1bf4feb77e3e45c8e8b76ac3a87ca91b023b2d1b43d79787e9d83eb797811e81a6c4039d4a119bc58057a177676f35461d39e2f2afb27f399179e80b70d8422b80f8e145ba81d20d5a76b711d55d0380d77568f1bbd45c3a4b885ad96f109b1e2ac3d813b97985f60f38f2fca8edac44df73099417d9cfb1210933cfabbb2fa8932b1bc766292814bf2f80656e367739aa9872ecdbdc0308b181897c470ee926b6ead918db968eb2e3aaa24ee4e54ecd9abee71d94b8d0ce03739e197bd45bea25a92c3eda792afbe8716898843db662a59edefc2ffef39d6baa3feeb6319991bf33dc32f0b8c6e1fa6de240fb2671c001fcd5408b82cf543771cbdba6703a7472b6c7a7a5d18e983a91a0517c781758bad8536957da3129be70a29d6760635da83796f2064d3b078c7827ade2e0d6ea92118dd3cb01693d632cc530a3dcf54ae392c24df2abe4c013c6c08f2dc7b4f1a50c4784133ca2093520a5a16e559a125b0660f8b47b456a68d1ee040d869d938c312b60139dd28d435bc03ad4822030a58219a6b89dd5b138acfa3f3920e59fd2a374fe38b7bb749c0563cce5bb65851f418eaad7a0688c7770648693108951f2235c5dcfcecb2f9ecb0a206768640aabd866589f9ea63fbd47d9b0da24a161db9a8bdbbf5823ec46a951a5896764ee6e42beafebb8fa3b4a569ab87ec145af5b3108274eb27092516e5154d6e355482d0e5c9ed862835ea17947d9e00daf01c33b03614ece95c844d559a30dfa24e126248c70bff241e28a3508c3cfb8855bfc7a20cdfe499541ddc86bfa27a72f08d4d31783969463588e6b179dbf81100793016f6e947901631ff56be5c115df3071073b5d9d74d75c06482c3af2ec0a198ef8779fb75155d68041bccd3011c8fb624a29e002582502a9ea1ac55962395dae660594eef7894ad4c7c5591f27c8d1b15cca8c0907ee13265575169a2371733eeef84e003418d30e545e4877a4ecd9bcb9190e5d85daa592d627b6b04bb0d317a68d11f0e6088a65f2d612b39d26439db8c25a7bc844901fd687c29f513baa20643f3423ba0b0ebaded772f1ab8dec94c92802fb2e480bc3a9200b735126cb60184157e9646bd88610a39d8a8ffb4ada694e387987670c3018c4517f6f2d44cabe0a33d0431b5996e385318d4aaa14fa2b53eb21cf40a598464a5a2d1504aebf68fcd11d9e0123f92edfe80720c16c0f7333924d036cba49abc8f80626670d2e26b0e3e094aa1dcf98dd1c443e697ef1a2debe6c03eb358d5d937de74ce8f052f297594db5516a24ae8e41f6d01dc1338e3fb3e090255a86cf3ee5c2c1879ad3e5ca9ab035a1127b41ddc166cb984c18672aab755a26cd4d9487ea0025e2effecfb310e68d8051ea6a88bbf1ee78fb489216a94dafb2b9436abd9dfc2b961819bbf55b66a55500b34413b06ce843c9fde04e0ccffa580150c3c7309f240dc50bdc7d323f0c6d21f942070812eb319705aa9d2be0d8aa7c009a0823c8b4be5ec105e951ca0fdfcb4bd15a4a98829ba3aed86c379f108f7e7db16f43e3aa5679dbb08ffa3850e31e26a35798f735963a5e180228e57c7890d347f3e7f332c2e6c358de62ad06b2e7f99fc5370749f3b87e230db43ee8deaafa5ea7fff503a2e6a58356fa765b34aa65562e48f86da87a1fff194f4e57a633ac0884dd6c92a292323888e522a49126bc1795f653db625ec2e3b4284526079508e9b67be8a950b5312b9237c274be40af49aa2fa033dc86cc92e8fc3b11807de26044595152ec592343106cf1d02d7ae2190b3769aab8755929111a1217e70626a3c9efc5535c837a619ba0e428bcae3c5780eb7df70a869eed9c2d5fe07833651a8b7aff57431be20d3c46943a90fde0bf6210a01196736cf3bc0ac99fa868b934bc4ef5163ca58d5a4258bb9d5eb95cc1636fa8feb6f0255a980227871fd86abec56e800273bbd2f52e0337a912aa91b875b2c94a95c75699c11c44fdac1661ba25b89373847820815a7664f7a21b76d5d64460f5f5c8d6ac9a7251f30107a4b68be085163fe26b547e929447e494616489d32561312bcccf588680a8c765a5bd94929364576ad34e76a165119de9b04a13232c81e18928696a0999998e16440cbc32b4df811cb954f1d33ceeee83a4b868e498855d2f56e8ff90caa48a1a292dec941ecc74513861bfb83384c69127e377c948315dded0b60840e3c4a76b2c60389d10ec014e1ccc7f3b03e9f30be5698ebe1f6110a6c70af8b0ed6fddfcc93ae68b784919eb64628051903039c6f1a95f6e1610b49151cb9278e9023ae492b9d9f881bc17a4d0c5419bff35b6af57151c61db52917437d6550cb286eecf58b9ed8a16b834731f6c343ddc6422301275759e3f836fb471c2d66e84afe9f951a6357f876a692b3af71270506c062baf5f962891c25bff1d2b7b05f44b535a7c3fc7d1ea8aa1ecb47e8d920b16bfcf5158a77d243a667845ae174788970ba4d16ad3b9755a8caa98d78cd47810cbd5199476308f20f05b37bf2b0f576d247cc547e4aa883296715d55a175a6fbeae05333b838fd3be26fca3dffca3e103afbba8661ff9c4167d553e9461dee62d5612e7c3d3e74063b09b186d63b87c9eb72c9940a37b705cf31acbe1b837ba26377ccceda022c855e4b9694e3be8286c5a0da559e8993af1c9cc815c5e0a15cada0333a064b6829bc9bfd97825c9516e8454aadc1cff002848022a255cf835773512943168bbb1811889dc80e8e7a01d55ea25da2aebea5bb2d919f190e6ad7fb60afd51a8409aa17e5a2444c349bab06d0c57f2f19fb16f4198f97f08bdce69f5b038952fe00e3a8226a6d5e7df22814b173b80d8f90e9babd770bde879902851a8bf15d732d85671779eb298531df8be3ca2e114e6a424556283e67fc983c703fce1fc064a7577c48fe06b26d3f693a5cb3d338791e0b41d3d2d1d8dace9f31bc8144460782b7f57ca53b89236d8b46f2b6953a34098f5e3365b02316d0a101687d9bdc000f93a1ec4d4af40ad5537d8cb3bf73ec18c8159926a068a825c07f8b1f10e10b0514fb92fb7773dbe4f2c7969dc81afff9dd2126a9e74c2059c0ed6e5a3942c8a585463047bd78a03908174642b0effeb3f9936ae869e9645cc3b2da0165a72ab2288a8b6dbb5f72782bff941a3bbb294291c8c2443b8a8576b141013dd48015a673894c4e48532a5f8a07f2375ced245fe077a1c353b071427c84d1dc4ad0464622b94e1af3b12d1ef5b8f3531a684038aa15ac1efc98d5441ff47c5c7abe52192bccab58fa62508437a9dbf550a587f8aaa6d854a9908593237c105d495664f96c161224a910a2ec24169df83e26fcae91bd0b50b52edb4a84b1ab3b67986bdfbce11edee540a5ff295f7bff09ef5e99546ccc972368d36223b8f936f2c21e582baf09df318848137c34a0a590008373f3fb87d6002a77dbc28c1f589752106f18b668aa6abce3b26f17902931030d25f468b7f03e9bee0fb2d80c8df12abc808a035db4bfe02a4963469c90ebfddaa12694cfff73cc776613e2beecaf9f53531498fba9d49d6c6c4c0460704fe177f3f7f4bfd680b210ac44187cda2e8629d353b1d733acf0831f8ce5775ed105324d4c147b1a662ab800faf8f069662973c1de38102bd4abdcbdac72816140668e11d2bb0034e0eb667608a9f150c9289c58098f62ccca7d282a7c45b01b3c27532240ea85ccb169db684eead97a655c4fe9ba160fd4a04413b293dfda94460a5c1b44901e34d51afbd7ba092bc7c1d522f78593c7bce83ad7f9b2a415e0e5b5a563b8abb5f5fe51418eaa4456fb2cdefca0e2fe7753e39776c50e80b03f9cc2b69f3bb9014b00d67fc6b9e3443a8b2f9464550c58aea7e9cc358ef1ef5456c38bdacc4309b47c23558335283105d8c4c728ada3443858a58567d2acd302f80994ca4a79142f82cb0c4d792a611858d2db6da9529870ccbf8a7a6ed627f8c64fff70c0da5a4d7cd1b455bca555f7dfe91c37f038f7a8c8955c5865e5a4c602aeadbf816156fb7fbb7486a0abeee092cdf7e7d1b2c42416e83e27d29dd396531104dc9902b7ab22cffc29743a6846e19c53336eff93c0a4761e1bf7ae6b36f731de8b67883a8e719f38757f5b66db5f268eaeaddd5b94eb83037774431cda571153c202fc61f222ace984e52083f0a7b2fd40528401e3f37e9a5a63f9d2ea0c774f6d96dd68979bdb3c03e7f195589160892b97cb899e48f1acfb002fee57e19cb3a68971d5d94c5ea0a86ee8ee8560efe9bc9b0ac0b7fd02dd115139a34e621f39947f1d68d7d04353700e04fec8883ee377588079b6a1b9cc50b2902ad548954c80e60fd700a8aa53cf1e0034cf2752f6de95ba26ffcb721629c2e454e3930ae6d9a46b83df9e403a1566363b4e6aa33f6ecb97e1b21f92367ac539f9a428f3ee8a178d8419d409e73c1aa4754649d7a57869c3254464e47345959a8dcba02d12120b937b8671188853756049ab5a0b5f29662aef9cf2cbe0ee8143f902ac46b236d6a52bb05c690a7127d9c685880c209c53985efa942b4a7dc2909b04f4dc0681d48848efb6f82c24aa97a4cad5ff68aeaea6abb1203889b5c2d90369e028f13d7fdd27bb53347ee458ac5e1d5979538c1d1e970b8c033a5b1935fef72

/-- `allg P a n d`: every `i ∈ (a, a + n]` has `gcd i P ≠ 1` (binary split; `d` is fuel) -/
def allg (P a n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => cond (Nat.ble n 1) (cond (Nat.beq n 0) true (!(Nat.beq (Nat.gcd (a + 1) P) 1)))
      (allg P a (n / 2) d && allg P (a + n / 2) (n - n / 2) d)

theorem allg_sound : ∀ (d P a n : ℕ), allg P a n d = true →
    ∀ i, a < i → i ≤ a + n → Nat.gcd i P ≠ 1 := by
  intro d
  induction d with
  | zero => intro P a n h; simp [allg] at h
  | succ d ih =>
    intro P a n h i h1 h2
    simp only [allg] at h
    cases hb : Nat.ble n 1
    · rw [hb, cond_false, Bool.and_eq_true] at h
      by_cases hi : i ≤ a + n / 2
      · exact ih P a (n / 2) h.1 i h1 hi
      · exact ih P (a + n / 2) (n - n / 2) h.2 i (by omega) (by omega)
    · have hn := Nat.le_of_ble_eq_true hb
      rw [hb, cond_true] at h
      cases hz : Nat.beq n 0
      · rw [hz, cond_false] at h
        have hn0 : n ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        have hi : i = a + 1 := by omega
        rw [hi]
        intro hg
        rw [hg] at h
        exact absurd h (by decide)
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- every `i ∈ [2, 31622]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 31621 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 31623 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 31623 * 31623) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 31622 := by
    by_contra hc'
    have h1 : 31623 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 31621 PR_ok q.minFac (by omega) (by omega)
  have hdF : q.minFac ∣ PR := by
    rcases Nat.coprime_or_dvd_of_prime hmp PR with h | h
    · exact absurd h hg
    · exact h
  have hd : q.minFac ∣ Nat.gcd q PR := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- the factor pools: `k!` with `k` below the tier and `(k + 1) ^ 2` above it, then `PR` -/
def fpool (f : ℕ) : ℕ :=
  cond (Nat.blt f 9) (Nat.factorial 2) (cond (Nat.blt f 81) (Nat.factorial 8)
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177) PR)))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 31623 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 1000014128 && Nat.beq (Nat.gcd f (fpool f)) 1)

theorem fOK_prime (f : ℕ) (h : fOK f = true) : f.Prime := by
  unfold fOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    unfold fpool at h3'
    by_cases c1 : f < 9
    · rw [blt_t c1, cond_true] at h3'
      exact prime_of_coprime_fact 2 8 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c1, cond_false] at h3'
    by_cases c2 : f < 81
    · rw [blt_t c2, cond_true] at h3'
      exact prime_of_coprime_fact 8 80 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c2, cond_false] at h3'
    by_cases c3 : f < 6561
    · rw [blt_t c3, cond_true] at h3'
      exact prime_of_coprime_fact 80 6560 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c3, cond_false] at h3'
    by_cases c4 : f < 31684
    · rw [blt_t c4, cond_true] at h3'
      exact prime_of_coprime_fact 177 31683 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c4, cond_false] at h3'
    exact prime_of_coprime_PR 1000014128 f (by norm_num) h1' h2' h3'

/-! ## The certificate of one prime `q`

A record gives `a`, `R` and the explicit prime powers `f_i ^ e_i`; then `F = (q - 1) / R` and the last
prime `fr = F / ∏ f_i ^ e_i`. -/

def prodP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: l => Nat.mul (Nat.pow pr.1 pr.2) (prodP l)

theorem prime_dvd_prodP (f : ℕ) (hf : f.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.1.Prime) → f ∣ prodP l → ∃ pr ∈ l, f = pr.1 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [prodP] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hf.two_le; omega)
  | cons pr l ih =>
    intro hl h
    simp only [prodP] at h
    show _
    rcases (Nat.Prime.dvd_mul hf).1 h with h' | h'
    · have hp1 := hl pr (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hf hp1).1 (hf.dvd_of_dvd_pow h')
      exact ⟨pr, List.mem_cons_self .., this⟩
    · obtain ⟨pr', hm, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h'
      exact ⟨pr', List.mem_cons_of_mem _ hm, he⟩

def zOK (q y F f : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.sub (Nat.add (pw6 q y (Nat.div F f)) q) 1) q) 1

def certOK (q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 R && Nat.blt R 16777216 && Nat.blt q 281474976710656 &&
    Nat.beq (Nat.add (Nat.mul R (Nat.div (Nat.sub q 1) R)) 1) q &&
    Nat.beq (Nat.mul (prodP ps) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps))) (Nat.div (Nat.sub q 1) R) &&
    Nat.blt q (Nat.mul (Nat.add (Nat.div (Nat.sub q 1) R) 1) (Nat.add (Nat.div (Nat.sub q 1) R) 1)) &&
    fOK (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) && ps.all (fun pr => fOK pr.1) &&
    Nat.beq (pw6 q (pw3 q a R) (Nat.div (Nat.sub q 1) R)) 1 &&
    zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) &&
    ps.all (fun pr => zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) pr.1)

theorem certOK_prime (q a R : ℕ) (ps : List (ℕ × ℕ)) (h : certOK q a R ps = true) : q.Prime := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hR24⟩, hq48⟩, hRF⟩, hPF⟩, hlt⟩, hfr⟩, hfs⟩, h1⟩, hzr⟩, hzs⟩ := h
  set F := Nat.div (Nat.sub q 1) R with hFdef
  set P := prodP ps with hPdef
  set fr := Nat.div F P with hfrdef
  set y := pw3 q a R with hydef
  have hR' : 0 < R := Nat.le_of_ble_eq_true hR
  have hq' : q < 281474976710656 := Nat.le_of_ble_eq_true hq48
  have hRF' : R * F + 1 = q := Nat.eq_of_beq_eq_true hRF
  have hPF' : P * fr = F := Nat.eq_of_beq_eq_true hPF
  have hlt' : q < (F + 1) * (F + 1) := Nat.le_of_ble_eq_true hlt
  have hfrp : fr.Prime := fOK_prime fr hfr
  have hpsp : ∀ pr ∈ ps, pr.1.Prime := fun pr hm => fOK_prime pr.1 (hfs pr hm)
  have hF1 : 1 ≤ F := by
    by_contra hc
    have hF0 : F = 0 := by omega
    rw [hF0] at hRF' hlt'
    omega
  have hRq : R < 281474976710656 := by
    have : R ≤ R * F := Nat.le_mul_of_pos_right R hF1
    omega
  have hFq : F < 281474976710656 := by
    have : F ≤ R * F := Nat.le_mul_of_pos_left F hR'
    omega
  have hy : y ≡ a ^ R [MOD q] := pw3_pow q a R (Nat.le_of_ble_eq_true hR24)
  have hpow : ∀ e : ℕ, e < 281474976710656 → pw6 q y e ≡ (a ^ R) ^ e [MOD q] := by
    intro e he
    exact (pw6_pow q y e he).trans (Nat.ModEq.pow _ hy)
  apply pock q F R a hR' hRF' hlt'
  · have := hpow F hFq
    rw [Nat.eq_of_beq_eq_true h1] at this
    exact this.symm
  · intro f hf hfF
    have hFf : F / f < 281474976710656 := lt_of_le_of_lt (Nat.div_le_self _ _) hFq
    have key : ∀ g, zOK q y F g = true → g = f →
        ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD q] ∧ Nat.Coprime (z + q - 1) q := by
      intro g hg hgf
      subst hgf
      exact ⟨pw6 q y (F / g), hpow _ hFf, Nat.eq_of_beq_eq_true hg⟩
    rw [← hPF'] at hfF
    rcases (Nat.Prime.dvd_mul hf).1 hfF with h' | h'
    · obtain ⟨pr, hm, he⟩ := prime_dvd_prodP f hf ps hpsp h'
      exact key pr.1 (hzs pr hm) he.symm
    · exact key fr hzr ((Nat.prime_dvd_prime_iff_eq hf hfrp).1 h').symm

/-! ## Small primes `3 ≤ p ≤ 5569`: the bit mask `SPM` -/

def spOK (i : ℕ) : Bool := Nat.ble 3 i && Nat.ble i 5569 && fOK i

theorem spOK_prime (i : ℕ) (h : spOK i = true) : i.Prime ∧ i ≤ 5569 := by
  simp only [spOK, Bool.and_eq_true] at h
  exact ⟨fOK_prime i h.2, Nat.le_of_ble_eq_true h.1.2⟩

def mkSPM : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => mkSPM i (cond (spOK i) (acc ||| 2 ^ i) acc)

theorem mkSPM_bit : ∀ (n acc j : ℕ), (mkSPM n acc).testBit j = true →
    acc.testBit j = true ∨ spOK j = true := by
  intro n
  induction n with
  | zero => intro acc j h; exact Or.inl h
  | succ n ih =>
    intro acc j h
    simp only [mkSPM] at h
    rcases ih _ j h with h' | h'
    · cases hs : spOK n
      · rw [hs, cond_false] at h'
        exact Or.inl h'
      · rw [hs, cond_true] at h'
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · have : n = j := of_decide_eq_true h''
          subst this
          exact Or.inr hs
    · exact Or.inr h'

/-- the odd primes up to `5569`, shifted down by `3`: bit `i` stands for `p = i + 3` (a literal;
`SPM3_eq` computes it once in the kernel) -/
def SPM3 : ℕ := 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404000400004100014000500500110014110410500000010014500000404404100110400510000004000500400004110010400404400110100500000014104400100100404104010100004410104400100014414004010004404014010510104510410114010004004404000500100000414110100400010000004410100104400104100104414410004110504000014004410404500010114000404110000010000404014414000500100514004100400100500410114410104000014000500004104004014510400100010100100400510400010410404014004014400000510400004010504504400110110104410010100100104514010010510104510004010000404104000000010500114414114000100400414104400404104010100500000410404104510000414014010500504400410104110004104404010110000114400114400100514014004010004404410110410100404010104400504114010014410504100414104010400014004110110100114404110500500404404110410104500410004510004014414104100504510010014500504110414014110004514404110510504114414114515

theorem SPM3_eq : mkSPM 5570 0 >>> 3 = SPM3 := by decide +kernel

theorem SPM3_bit (i : ℕ) (h : SPM3.testBit i = true) : (i + 3).Prime ∧ i + 3 ≤ 5569 := by
  rw [← SPM3_eq] at h
  rw [Nat.testBit_shiftRight] at h
  rcases mkSPM_bit 5570 0 (3 + i) h with h' | h'
  · simp at h'
  · rw [Nat.add_comm]
    exact spOK_prime _ h'

/-! ## Even-position masks -/

def ev : ℕ → ℕ
  | 0 => 1
  | j + 1 => let e := ev j; e ||| (e <<< 2 ^ (j + 1))

theorem ev_bit : ∀ j i : ℕ, i < 2 ^ (j + 1) → i % 2 = 0 → (ev j).testBit i = true := by
  intro j
  induction j with
  | zero =>
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rfl
  | succ j ih =>
    intro i h1 h2
    simp only [ev]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases hi : i < 2 ^ (j + 1)
    · exact Or.inl (ih i hi h2)
    · right
      have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hev : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]; simp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih _ (by omega) (by omega)⟩

/-- the even positions `0, 2, ..., 32766` -/
def EV : ℕ := ev 14

/-- the even positions in `[lo, d)` (for `d ≤ 32768`) -/
def emask (d lo : ℕ) : ℕ := ((EV % 2 ^ d) >>> lo) <<< lo

theorem emask_bit (d lo i : ℕ) (hd : d ≤ 32768) (h1 : lo ≤ i) (h2 : i < d) (h3 : i % 2 = 0) :
    (emask d lo).testBit i = true := by
  unfold emask
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have hEV : EV.testBit i = true := by
    unfold EV
    exact ev_bit 14 i (by norm_num; omega) h3
  have : lo + (i - lo) = i := by omega
  rw [this, hEV]
  simp [h1, h2]

theorem land_bit (M E i : ℕ) (h : Nat.beq (Nat.land M E) E = true) (hE : E.testBit i = true) :
    M.testBit i = true := by
  have h' : M &&& E = E := Nat.eq_of_beq_eq_true h
  have := congrArg (fun x => x.testBit i) h'
  simp only [Nat.testBit_and, hE, Bool.and_true] at this
  exact this

/-! ## The coverage walk

`Cov n`: the even number `n` is `p + q` with `p` an odd prime `≤ 5569` and `q` prime.
State `(pos, M)`: every even `n ∈ [start, pos)` is covered, and bit `i` of `M` means `pos + i` is
covered. A record proves the prime `q = pos + d - 3`, checks that the even positions of `[pos, pos + d)`
at or above `start` are covered by `M`, and moves to `pos + d = q + 3`, adding `q + p` for all `p`. -/

def Cov (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 5569 ∧ p ≤ n ∧ (n - p).Prime

def Inv (start pos M : ℕ) : Prop :=
  (∀ n, start ≤ n → n < pos → n % 2 = 0 → Cov n) ∧ (∀ i, M.testBit i = true → Cov (pos + i)) ∧
    pos % 2 = 0

def stepOK (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 (Nat.add pos d) && Nat.ble d 32768 &&
    Nat.beq (Nat.land M (emask d (Nat.sub start pos))) (emask d (Nat.sub start pos)) &&
    Nat.beq (Nat.mod q 2) 1 && certOK q a R ps

theorem step_sound (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ))
    (hq : q = Nat.sub (Nat.add pos d) 3)
    (h : stepOK start pos M d q a R ps = true) (hI : Inv start pos M) :
    Inv start (Nat.add pos d) (Nat.lor (Nat.shiftRight M d) SPM3) := by
  simp only [stepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h3, hd⟩, hm⟩, hodd⟩, hc⟩ := h
  have h3' := Nat.le_of_ble_eq_true h3
  have hd' := Nat.le_of_ble_eq_true hd
  have hodd' : q % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hqp : q.Prime := certOK_prime q a R ps hc
  have hq' : q = pos + d - 3 := hq
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn2 hn3
    by_cases hn : n < pos
    · exact hI1 n hn1 hn hn3
    · have hb := emask_bit d (Nat.sub start pos) (n - pos) hd'
        (by show start - pos ≤ n - pos; omega) (by show n - pos < d; change n < pos + d at hn2; omega)
        (by omega)
      have := hI2 (n - pos) (land_bit M _ _ hm hb)
      have e : pos + (n - pos) = n := by omega
      rw [e] at this
      exact this
  · intro i hi
    have e1 : Nat.lor (Nat.shiftRight M d) SPM3 = (M >>> d) ||| SPM3 := rfl
    rw [e1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
    rcases hi with hi | hi
    · have := hI2 (d + i) hi
      have e : pos + (d + i) = Nat.add pos d + i := by show _ = pos + d + i; omega
      rw [e] at this
      exact this
    · obtain ⟨hp, hp5⟩ := SPM3_bit i hi
      refine ⟨i + 3, hp, hp5, ?_, ?_⟩
      · show i + 3 ≤ pos + d + i; omega
      · have e : Nat.add pos d + i - (i + 3) = q := by show pos + d + i - (i + 3) = q; omega
        rw [e]
        exact hqp
  · show (pos + d) % 2 = 0
    omega

def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, G => (Nat.land G 8388607, Nat.land (Nat.shiftRight G 23) 31) ::
      pairs k (Nat.shiftRight G 28)

/-- the walk over packed record groups (`G ≤ 1` ends a group; a record is `d` (14 bits), `a - 2`
(1 bit), `k` (2 bits), `R` (23 bits), then `k` pairs `(f, e)` of 23 + 5 bits); `f` is fuel -/
def seg (start pe Me : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | pos, M, [], _ => Nat.beq pos pe && Nat.beq M Me
  | _, _, _ :: _, 0 => false
  | pos, M, G :: l, f + 1 =>
    cond (Nat.ble G 1) (seg start pe Me pos M l f)
      (stepOK start pos M (Nat.land G 16383) (Nat.sub (Nat.add pos (Nat.land G 16383)) 3)
          (Nat.add 2 (Nat.land (Nat.shiftRight G 14) 1)) (Nat.land (Nat.shiftRight G 17) 8388607)
          (pairs (Nat.land (Nat.shiftRight G 15) 3) (Nat.shiftRight G 40)) &&
        seg start pe Me (Nat.add pos (Nat.land G 16383))
          (Nat.lor (Nat.shiftRight M (Nat.land G 16383)) SPM3)
          (Nat.shiftRight (Nat.shiftRight G 40) (Nat.mul 28 (Nat.land (Nat.shiftRight G 15) 3)) :: l) f)

theorem seg_sound (start pe Me : ℕ) :
    ∀ (f pos M : ℕ) (l : List ℕ), seg start pe Me pos M l f = true → Inv start pos M →
      Inv start pe Me := by
  intro f
  induction f with
  | zero =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l => simp [seg] at h
  | succ f ih =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l =>
      simp only [seg] at h
      cases hG : Nat.ble G 1
      · rw [hG, cond_false, Bool.and_eq_true] at h
        exact ih _ _ _ h.2 (step_sound start pos M _ _ _ _ _ rfl h.1 hI)
      · rw [hG, cond_true] at h
        exact ih _ _ _ h hI

/-- the end check: the even positions of `[pos, end)` at or above `start` are covered by `M` -/
def finOK (start fin pos M : ℕ) : Bool :=
  Nat.ble pos fin && Nat.ble (Nat.sub fin pos) 32768 &&
    Nat.beq (Nat.land M (emask (Nat.sub fin pos) (Nat.sub start pos))) (emask (Nat.sub fin pos) (Nat.sub start pos))

theorem fin_sound (start fin pos M : ℕ) (h : finOK start fin pos M = true) (hI : Inv start pos M) :
    ∀ n, start ≤ n → n < fin → n % 2 = 0 → Cov n := by
  simp only [finOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hm⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  obtain ⟨hI1, hI2, hI3⟩ := hI
  intro n hn1 hn2 hn3
  by_cases hn : n < pos
  · exact hI1 n hn1 hn hn3
  · have hb := emask_bit (Nat.sub fin pos) (Nat.sub start pos) (n - pos) h2'
      (by show start - pos ≤ n - pos; omega) (by show n - pos < fin - pos; omega) (by omega)
    have := hI2 (n - pos) (land_bit M _ _ hm hb)
    have e : pos + (n - pos) = n := by omega
    rw [e] at this
    exact this

theorem inv_init (start pos : ℕ) (h : pos ≤ start) (h2 : pos % 2 = 0) : Inv start pos 0 :=
  ⟨fun n h1 h3 _ => by omega, fun i hi => by simp at hi, h2⟩

/-! ## From coverage to the block statement -/

theorem block_of_cov (X Y : ℕ)
    (hcov : ∀ n, X * 1000000 ≤ n → n < Y * 1000000 → n % 2 = 0 → Cov n)
    (b : Nat) (hb : b < 400000001) (hlo : X <= b) (hhi : b < Y) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  intro n hn
  have hn' : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n) := hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, he⟩ := hn'
  have hb1 : b * 1000000 ≤ n := le_trans (le_max_right _ _) h1
  have hb2 : n ≤ (b + 1) * 1000000 - 1 := le_trans h2 (min_le_right _ _)
  have hn2 : n % 2 = 0 := Nat.even_iff.mp he
  have hX : X * 1000000 ≤ n := le_trans (Nat.mul_le_mul_right _ hlo) hb1
  have hY : n < Y * 1000000 := by
    have : (b + 1) * 1000000 ≤ Y * 1000000 := Nat.mul_le_mul_right _ hhi
    clear h1 h2 he hn hcov
    omega
  obtain ⟨p, hp, hp5, hpn, hq⟩ := hcov n hX hY hn2
  have hsum : n = p + (n - p) := by clear h1 h2 he hn hcov; omega
  have hlow : b * 1000000 - 5569 ≤ n - p := by clear h1 h2 he hn hcov; omega
  refine ⟨p, ?_, n - p, ?_, hsum⟩
  · show p ∈ (Finset.Icc 2 5569).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp5⟩, hp⟩
  · show n - p ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000
    unfold GoldbachSieve.survivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨max_le hq.two_le hlow, le_trans (Nat.sub_le n p) h2⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hrd
    rw [Finset.mem_filter] at hr
    exact hrd.2 ((Nat.prime_dvd_prime_iff_eq hr.2 hq).1 hrd.1)

end RSFrame
namespace RSData

def D0 : List Nat := [
  0x80075100aa0480360837c630005e880380800407012a288084c8cd5000d2082261b0012ac801808c2fc006a08001df00b92881b25fc4c40006080038f4ca978800c7bf22000300800139262280801c0800199040398810409ba400060190480001008001f34ca5e0800208036cd04d62c800a080026900b0e8804e76a46c00440fa3f4001008005cf33c5c48026082529b00056880640800bb947007080062587ec00ba0808b0d00459080e00801ce1006c1082a0029b3005e00803c71026550806225d0fc004c0a6a19d00000c800e0437a80016be82f4000e08001f7014090801608000b302466c80180539f400240805a7700c51c803e08023dd065c30804c08003a10041b8801e0559d4000608003b94a10908014083fb570000b8809608344e300010c80360804fbb003cb080160803e41004b3c8014266ac40016080195b0531f0801408000e9316b0880060800aed0028e48016080684b0002d0962c,
  0x8003a10ab630800c0802719001f088006092154f000024800c15381c001208e65000424dbc7400440954931000034814a080059900ed70827c0800115057178801602646c004e08009c7660ab080020803c8900213480160804e5f00336080300a1400001e49de8c03963c5b9801800484980026082ca1300008c8004081895b000114801e0801357009618801208007bb004adc80c808001af30e48c800c080065b037b948036080290300ac108010081bfb900051082aebcf7dc001208088510002b080880814167003ae0800e105bfc000c0c34c400220812211000318802611e7a40060080f8d100025c80e2080c031002dd880360a848c000602112000380801087068650800408012b917122880362f1894000e080155f01c220804c080115f0dc098804a0801ec7018a848042080120d008f308142080f8a10019148296048a0001d2080ebb100041480062d5d900012121cbc009c,
  0x1481ac00260658a0002e080694701d43c80020800295100cc08016080401b0016148008c32b84008a060850017e080259d00df5c800c080099b1c149c817a24ad8805720800e3b04daec8036817df80018080051500d88880300800737001f188004146a0000380825cf90007d080401bca500008072700001e0800fd300a09c80060800e5725bb78806608001e705a604800a08000353ac84880205ec7c80052080037141ccf4823608032d1000ed8800408170e700048080560804a23033c5c804e0814699001c28800602d43400060ff820005208056ad00066c8096083cd37000450805c080064d17e268805e0638dc002c35641c006c04f204003a5f8998021809ccb802760802f5100a14481e0844f1c00120801517001378801c6cb100006e02ab5c001c5b8f6c003e3eb9d000fa2ee834007813f77c000271da88001c,
  0x2869e0001206935401220fad380046080205f0007ec80020805d47006a8880120800815cb37bc800a54db30007e08a5dc01800d334401c801debc005a0800e3b65d57080500801b050045d080900801885008f50817e0808ca700225c8032080047f1318d0803a08009a96e4354801a08007573ab818802a08004810722a48078080a6b50028dc801208016eb0f9bc0804808000df01a3b080702104b0023a0800eb903036c802608058ab0025d08004080877f00d2a8804208004c119880480263022280046151ac400320a31780066a5913c00de0dd6c000281f7eb000060271ec005c08018d723f7bc8012080022d0104d8800c38581001e408173802ee08008a503b72480300800805a1cfc4810a1fed7800241ca0300018080020b08003a1026721000c0a980800584734d800b0945808001203a2ac009c0eb78c0042089a77b0000688136,
  0x8018b30a5d20802a02703c0006b5e0c000140838cb90001288060080277705c45880060802987000c4480d608004fd01f920802c0803e0900baf880100802309029cb880260b73ce500000480162a921000920ec414004608008ad001e00800805e130008415b0080004081fca30002a0816e08007c305238c801e08038d7001ba8805008002774ae6888118080042d0172c8857c07c80001aa080eb07000ce48050080010116f79c801810b9bc002e0800bcb00bb8080443c9068001803a808001e1e430c0078080669500496c80060804e19000470800c177c58003a0801bbf002e14801a0cb3f000040803fbf024678801aa4e59400040802d49011f348092056f980004316620000e08017a5032eac800c02ac940012043c28010c080008308002a501bb7100c20802f4d0016fc800a080004f0800851043639006808524b9000058800608019db001364801e08000710595c081300808ba90007208240,
  0x822df50005b8802408002ef01ac4080421ff5cc002a080010d0198d8800208054a90102dc8028080026909a5cc801808016e100348c80326c3500004c081e5b70002b8807408003f53d748081840d4c280018080999b00019880140800313018260800605257c01306c9da4000c4da36c00680234dc013c025dac009e0a4724f00000880ac7e20400018080003b049470822a051c7c028603909000d808003a1a85b80800e0800083028214807802ec9c0024080035b00ae7c801888c0b4001e0806dc3000ac0800a29e95c006e2c7fd0004c0803dc100c67880240800d2116cdd080860800a61013a5c813019109400028b8080000a38fe14000209e3f800822e83b40206a4f218000c25e4c00034028e48004401dc500028080095900b700844a1811f4025a0800161136f188082080139f0019bc80440801e130028648046,
  0x80058100d8208030498b8000520802a6509df14801494e464001e3ae9e8003a0800515009f24802a082ca250003f0800c080020904d62880123bcd0c004ec40338005a0716c400662e0218025a07c4e40022a0902006fe035ac4000603dda800180a7688700000880041000011d948e08024045e28002c9a4c800012027a24001822ccf400900dc00c00160418200084056d78002008005e7029f0880040804ad50027308072080028d08c70c8006a7b86000600802ba90562e0801e23b6a4002608001510800281029fc9007e02ab4400660816ec10009b080b208019150da58c80540802c2f01c284807e053a180006081293b0001448026144130010e3e758c004e0800e4b16cf88803608006a3008c8481a25d7ae800d808051250064088188080201105039883c0080815300101881926379c400245ffe7c000a,
  0x81e72d0002c880423aa084003c080675b00a474801c080085912990c80200800bcf1ba97c800a30057000cc080387d04ad1880087c6ce8001c080036d00e01080620800b2908353c800c58d57c001e08001a3080028d07dbb90072084be2d0000c4808a7d8d2000e2080e2c100063c82660817b4f00011082747e9348001808070ed0168d880300804859000768803808a8c800160801d2101b33c800808000ad1a6ac4801e28655000420815d31001db4801c0800905aff2fc80bc08060530007e481481413fc02180800a8ba76344802802dc840012084556300004880a8a860d800180e97a8000e01d3b4003c0800abd00169c80520800e95018330801408006df04418881680806557005ca883dc08000df080017502682100060802a5f001d9480420728d000da08017e100991c800a70c188005c0800757019a50803008007b5957e9080100802e370452d0803208002ef01b0048012080722f0053f88016ae1a7c009e,
  0x803379000a2c803809ec3c005a0802597011a80802810ea50000e080068500b564801e92d84800302a87e8002a0590bc00307cf994008a08006ad1360f0801c0801ac90229c8801a055d6c00308107dc0058cd76ac0048080552b00408c811a080007119f530829c0802419001958821013800801260a735c00040803ba7038a84803c080036d06144c8014073aec00161c0ea800304b05b8030e1542bc004e08008bd1dd3e0802408001df3615f88028080867d00a2d8806808014a1002438801608001e70c4a7c8054d1d8ac001e080042d1eab7881223bceac00900800eed0074148036080036d02bf18801c080006d0800191328f21000c4a33b8007801b49800388247c801d208000ad03369c83c80801aff0010b4801c2db43c001e09a740006e0325b4003a2006d00072080016f08001af079aad003e342ad0012a3f092402d2,
  0x86dd3800d8100006b6514388002080277301defc80ae075c28005e08017e900140480020800313a8e82880400800a753970f88006080975100ec04802a0807d3f00079880aa080007f1b4ae4811e20f08800fc0458d002dc080139d128e98818e0800b470dfafc803029925400523ab858004e0800bcf16a70c807a08000672d53988054a58300010c080390103562880665e0d4c004e0800ec3450780801a08020e70968ec809008023ad02e00c802a1631f80024083501d00005080220f2eec008608f451300004080480813b790005f081202c44f000d8511cc000f0041920003c02b988004058e9780048080016708001d30116e9015c080380501dca0801e2fadec007a0802d4d007b70802241685c001207f6c80024739a40000271a91c00040803f4103e94c810a08013ff04a560839a0d0f7401d40822b6700012c80180804109009e1c80361a15e80042,
  0x723270005c03b858002a0813729001c9c808283382000f00800a85038940803208d1b4001c0801ec70015cc800e080159b00b9a8805402ffe0001009594000300802db3000c6080140827e6900014880ac0800815007b608038080368b0036b0836a177aa4001876d0940002032bb8004e08004250f190480240874cfb00010c801202b4e0000a079df40038137344057008023b100503c80040811a1f000354800e080357d00f9c880100806b27000318801a75f47c0040080059f3627cc803208025b10007608076081ee930002c480261bf7d8000c080017f0c3a3080164f4fc400a80806fd70083ac803ec0da08004007bd9800024d88d4000c0a985c02f443c9cc0028c5f66400200668140076080006d2d35b880180aa718002a2b431c0012080a3a50048f0800c361818001e802d94006e08165b3000b80801c,
  0x36a2000060800c2f06bab4801a080151708762080300802b33015b008024080134f005f38802a231cd400520b28c000500800eed220de0802e27a6ec0066080c99d000f788012c55eb40018b3f9dc016a0800d010019108268080009d230a00806c0800c0b018e58830608016bd0a9fbc808a187ab8000c488d30001e249ef400240aa5d1f00000c80680812fa30001e4802e23c340004a081cd9b00097c813e0805945000d708078080023b01324080520801cb71996bc810a9ba038001608008e13f2424806c08004936991bc801a08056d50101b0805402f908001e02952400484eaebc0040086147b0000cc8054080629500138c801412b584013208045f501aee8856a08010030c70c480160801b25012ac880200801df5004c58801c080014b2e137080064dde04005404f5e4000c74466c001808004a300584480b608092750054388046080013d3d07ac80a8080079d0960e4801e,
  0x80133710424481f80800d0f01e4a4801a40b9b0008453a7880048080116300a64880181f4eb800420801ae3040ec4804605a4c80062023f54001e082e1b90002d8806cdc1fe00022173664001222f51800c84df9f8003c047110002a2788cc001e14eea0008a180002f1e6cec803a08072f5016b4880de079d6402f0080d8f5001dd4801c07175400080801f9100346c807233a330006a0de33c013a081ddfb000bf8804cafce90002008116510000d0800c08009c7068158800408005950038d08072097ecc0014a1c8e4002408172bb00115480520803d190071e880480801efd0399a880b0132f980088099569d0000188114ce3790003e05782c00ee0208c8003011bd58028208017770124bc819e01c5d800fe07249c0186080c4a500047080cc022418000c080a279008e40807e080013d26794c8052,
  0x285f2c002e08002b3008310805c08e9b802bc08013bb0c3d2081ec0802681001c38812c100005328c1d08084030dc8000e04a2840010080015bda793c8056530980002a084817b00003480160801979001800800808062ff001070803a080093520eaf480988d370c008408013c30014bc806a2382f0000e0417c400180821ce50007c4807e08090e900065880040260a0003e6505cc00ea080008b01dad081d20a93440084523dc40032080017508001bb057c41000620b3c4001008009ef374c6480f0082106d0002ac80740d2e74004008d480700006c802608000ef026800807e355564001806badc002a080df87000680806408003350250688132080368f000e4c81d477b1ac00f008003d70682bc828e0803835009990807401bd88005a2476dc00166764e8003e3e4fdc0010085e63100018c803e08006796cb51080ae12a10c002e120f4800d2,
  0x80017f03053c80400821d91000ad480060d06f800180800a13421c98802042a6e8000a080a4e100026480240f936c00020338a8002e8ef7dc000c04f434006293bc20018c09f6e80168080033704c468822205eb640390081afe30004ac81180825e01000174800c0819991000ad4800608004430e35808018136c50002408017630061f880780804c7f00e9e880082efc18000408000350fdb00805008013eb0789a0801c0800a3d08365880440800b230e4820801608038210785dc80a8080f551003564802408147e3001b0c801e0801dc50007e0800604e3540018544a64008c01eaf4008a08014d5006bd8800a03173401040c483df000004815601f03001540800053c43c98803808001852ed498803427c6f0002a33b6f400320800853482c38809c08013690c170080a002454000120800c89013b848066080017f00ba9080fc080014b3ac5a881a008020ff000c888036,
  0x9dca0500000c841608005db0568a08030382880014a080177705aa94831c0807393000c8481ce08006850205f8801808d604300004880060801d53002cc48032080004982a528800445c0f0001408001850f4ca8801e4b8054005e08006d948a2308018bd192000620ffa3c003405001c000808006a30434cc801c02c7b4003e1dbaf00018080821500670080100800e17008520806e08055850005148082080152b0249008032089a4402be2cb9a000821518fc003e05aca000be08001a502b0a4810a0879b0048067793000060800685a38c4480403f1c14000202e480001e0800377030b14805e01c3980006083f36500018c801e08031ff0054c0803201e134003a08004cd2944f8809e55931c00720871eab000088800a0cd6740072714750002a33fc0c00360812bd10001b080360d6a7c000c080224b017fac80c80800ffd013aec80e4,
  0x11acb400420802fed007740803e271244008e08022b7000a08801201f914003010f26c000e0429e8005208004e178cccc805a779130004a0896f3d0000d480040810c4b0005948080d0e92c004008000bf032f94809e3590c8006c080071f0ab68080723aeb6c007c0800b15096f6c803210001f3024c408010072d200024080044f08004cf007ff900fc08000e903f7e086c00800251240ea080260800bb9010e1c801e0824389000a88802808012af32b1b880501250f800100290e80036080262701d3f480060803923005e50800822d840000603b4140052ac19d0006c030eb8000e0801ca500133c80240804d59000304807e603298000a0a866c003202072000300802a89028180802a08009eb070bc4806a0803701061788818e28b1fc000a08031430175f8803c08113950018308042083d37300011480088cd344004218c6e8003c1845a0000a,
  0x80f8d7000d48803a0552240006c2e39800325438e40022080009708003d701a25100d801db80001401d1380004080394d003870803e080496d0460b48016052ba800060805cbd00123c801a1b614801aa0835f950001cc835e0f4ff8006e17c3a40016080017b060ff080f8080017f0801e08012400b1400700db864001409efa404020802bf9018af0802a08011f501232c80464feed0000808013af00d040807c79b9d8002a0801a7b00da648008080c2b30003dc801c080e8a5001734803e16e7100024080f9e9005e58804008000a719dce8805004604800481df6a8004c08000590b8ce0801e053a84000cc29334002408c3edb000024802a08190970000f0802a04754400120fbbf8000c0802f27096720801e06c41400ba080652f0017d0804208002f508003d1005fc50398054e6c01c6141d5000180b3d00001407e098000a,
  0x8001eb00bec88008aea4c8002e03a17c006208009ef15000880ca0800683c89f34803c0271bc000e083260f00007080c0080835100127081c20801e6d00b7d481a2080079f00514881a616dc6c001e0801a17003d408004080099b0021188006c09b1c003e0a268af00001080b409271ed000038812404ff80003208032c9000cdc800a1522380060080092f82b2e88054190ce0006208200ef0000c4802e08328000de0802969057d8c80085ca51400be3a3c3800c0080020901fc9880c208184c300178c817208002f90092d0810a08022210573dc80d009fa43d00000c81d0080135700515c803a083a64b0000788066a870d4002008389a10000c48090080037100dc7c82d60800d0f01ebf0807e08002e3076444800c94b67c000a5b77d8002a08186a3000114806c08016af000edc8060132024008c01fb8c0034080010f04329c80180805d550004148080088d91d0000bc814808011fb03d5cc8302,
  0x804ec1001644804e6223c8005c087e0df000140808e080312d01a844801e08026690274c8803c3e0b50005c0319d80010181ed8002008001b7080021d04bf8900e4040790004e03deec000a406ce0003608013c3000f2480d801e95404b6082a1910004f881b608017bf003144802007636c003038c344000c08168d90000d480426411d0005a523c1c000a080017b11d07880cc01b93000249f98b8000873f2e8007008010c90012488008080269b053de8803c1109b0007008023bf0edd5080180802605004680801a08030bf0360c480dc08007f7ad703c80440a624400a60802e6f002640818208005510566e4801e197a8000de551bf40492080266f0281208064115b7800f2194f14016c020b74002408002d7024684805a4c93e0001a0ccd1c003402e3d4002408004a9010e248018080025f094b54800c3feb440006,
  0x8abebd0000b88036080138103196c802ac08a580082080132700c534819408f8bbb00002c80460590d0009225c79c006a08029870217c880aa9d3dd4003608009a9002f48801c7ee220000208003a108d82c801c080345501d82c8038080085913d8cc800a7c7fa0004208002c5011c34809e091060003c05904801720ab737100000c81560e755802a212d0fc01920800b89346070809608000fb014d5c80fa0801c45131eb0808607b40c00a00815b41000264809608004431558988054080007108000ad23da51001a085493500002c8036080010d080047f023cf100ba0800823004a0c806c02cc9c0024044dac001e1b2e400034080006708000a30242e9000c08011591559408006080dd53000ef4808c1793440016080097700cb70805ac1337403fe0809f890004c08300080062b53fd4080b408023a70012e881267a6e0c0082021ca8007e08018f504383c800863c01c002879af1c000c,
  0x19d7f00008227060000a0902c4005c0800a8b92b2ec80ca01d1c0011401dc88001a075b2c08a00cb6d4001674be480050034e08005a08030a905381c801e086048001812a5580022080146f000bac800c15102c001a0800bcf01c7c88028080025102ef68802603b9240016080026b6c7320803608023e303c9b4802c01c1bc000608011390084708006069514000c0c92cc004c140934000e246428002e7984a4004a050e58006c08080030016d0807054603000962f7da400bcc0b8cc015472bd0c005c0839a3700004c808e0800d810a011080560801e4d000a64814e065bc800120800d2d0018cc82066c932803ac08069bb0088e080020804639000f4c804c0d854c001e080425b000b28800608000e3071b2c80440800dff015b3c801c16ecfc004e40fc20002c080041b444e388060,
  0x8158b1002c64822e0e5cb0001a58c48400100800fb301044c800e0804c2d001ba0800c01bf5800340803653000de08020033920006008003fb00cee0802a082b7090004ac801208009fd004ee88018068168002e16d33400263dfeb000ac08002a503c528803c91398000180800bb90018308026080c29f006c14806a080311903045081620800f07008b4484bc5a72540038080d67b0039948048132b1400603b88c4005408022a300586c800c0800eed0073548024080a223000d0c80121874d8000c080a91b000370807c370f380030865db80012080077300f2948008080008bc1ab94807019f62c003e088c44f0000e880520800a75006bac8068037694001e0801a4d0024e88048080085124b4688052080004308000c5cb00dd005608000c708001cd0181a900186eb1980024020b0000521569cc003c08002b304e8f480140800821007e7c802a0800a9f00924880127024ac000a,
  0x33cf400d6080f2ed000de0800c044c280002081165d001594804c080c7f9003fe4803803913c005808001a5080030101ec8500de0846f250000908060409890005c080486b037058805205a4a400181ce3cc001a0800355100d30801c08022e509f888801e0352a401861a86b0008008004a90070308048482900008a080078b301f4c801c07ba74005c01a84c052071906400fc0854985000144800e5e8208000c443270005e0803367007c14800e2c4f28002abfdde4002a4a6b1000060803aa5004994805e055db800320801e8908fa7c8028084694b0000e4807a584320004c08023630075a8800808007cd2b4a88804c035be0010808022250054f0801845f12000c00801edd0223e082cc08001153372c880540800649080080f002a2100400854ca3000120800e083ba250000f48042024d4000243540c80078083c1eb000098813032fec8025e,
  0x57fdd800be1f91640060080050b0155c48198080010f144b34827c093f21100000c801a080022d08006b9009b610006080335f016b3480120832a53000070801808001fd0ae2c080700815ae7001e60802c08141070001a8802a036efc00700800841206d84808008027170076ac8028311064006e08009079143f881ae0800a7b279c3c832408000971590cc809c080fa130001a4800c133ac40002a1069000603b68700084115a78000c080f01f0010d08036080003d080011b1f8dad001008027ef01605c805604ad08000c121280000c080448f033d488042229174000a08023b101bf30803c6a7d18000205d8b40084070eac00ae0800a671e0dd0801e0802f51063e3c802208004bd00fb7080f8600b8000287c9890003205326401fe080009d0181f080220802519037344802608000e301f9c08060080045d1f8e80809a02bd4c0012119dd801945e3a00013004476002ea,
  0xc7e73400e278093000d41aadd8001603a77c0026080015d0c323080ac01c03800201999780036080555b009c34801015c324000e0800251026ab0800c084eec90001b8807c081d50300126080920616fc00125f46b8004608001b708002e3043615008c0806f4d002d1c80a201eb90049e026f9c002e08029ed067a58800c0803c89000b40802a3d8e1c001a0809b770026f8805e2a3e7c00ce080067f00d360811a35d11c00a2082c4fd000538806014a0e8000a082bd890001d4800608002f909d6c8800e0800b150411bc80100e85fc004201bfa8003008eebc5000018800c080077906d8308026131e5400040ea03c0006a0137000a2080015d0132cc808a509748002a5073b4000208016db02434080b40800d79003e78803a08004c722167c802c1b5ce4012a413478003c08018c700aec0815608007eb00534c81200800281080052f00a16500ce,
  0x805293000f3c8002080121f0061c0806c3e9428005e19587c01bc08006fb02eddc805408b9f1700002480260800199374ec0801208387370001fc80660801e010009108154038ce80014080ffa900190080160627fc003e08120830001788012080184d00725c80ac026f1c001209e38800320804417019cb4802402978c0226080033702244080ba0876aad000054801406be94000608065930123b880120801e0b0008b4800c02006c005408479090003648018051d04005a04e5f000346aed98004e080020b10fd6480600801bd10f7cd4815c05b8cc042c082be250000b4806e0804e8b03c0a0805e08003d10bb41c80ba0800301044430800e8cfe340018cd95d4005a080947b003230800a078b4c00cc02f91c0014080095f037f8480160800043069c90800808000fb00f8e0804208000f108001150359d5001e0eff20001e4e723400240d330400640800029118bb48080,
  0x3bf04003208032a700114880a8420778030012fea8012a081651300014481fa0800bc300617080301831f0001608064f10020c4802408005bf080062f0026ad001e0800a6300aaa08066489abc0006020f8800541f3320006608006b9002e44801a263860002209eee1900000c808a08003010299b8801e081774f0004bc803208004fd00645880e4080018d0613a080940824f2b0007c8800e0801763002e1c8006080f5c90004f080520800119012c3c807202ffe80012093c65100000c8024080135d07b84c802a08010bb00dbd880664d0d2401c209b126100001880ec081ae9d000fe0804c3bdc48002c082457d0001308046081d86900053480860817d4900041880f605f1140142231b5800b4080002b080013d16da01015e08007b50129448072080006734da20800404627800500800955245ea88034082051f0004b0806c080217d00df3880144cc73000f6217ebc0108080402b00727c80fa08018fd05dd2081ce,
  0x2dd44004860974400b608007b50643408046082b0010001748002131e3000d6a2ce7c006608005290072d8808a0b0ab4002c02830405ac0800107080018d1f3f85003013e1ac0028080cf070002f4808c080038f0051ec8070080078b288a448006b46cc000c869efb0001c0801f750078a88018122a4800080755f800c6294fec006607b02000be02a24c012c08006c50ac1ac80500800773141acc80540801b31002cd4804208008dd068ec08016150654003ec8f58800b402c77002440800dd30261188080080474d047b18801008058f100ed488014080ed2f004660805a08f404b00005c81140846bb5000284800a0f201000180801127001bc0806e0800db701ad44800a045f90009808583c30000a080e8080005908001fd05d15101507cb5700020083e77d00005080480893eed00002080300837f4500028080f4200000b233f28802c0800185021dc0800401fc380066,
  0x3c8658003039e058005672f7940024076924000a080202706afb08090063bd000ba102b6401ca08074b7002888804c080211303b070802a080044303a32c800e08020ff001a80804605b41c00909fd6a400200800c6d00f71c801615ade8001e080159b00f78c81b618bdc001bc080268f001278806e08005d5009a5480220800107026f28800602610c000e082f6dd0001008048080036d20d230801e0803121000ba4800a08037c901d2e08012041bbc001e08028db071940803e0806b2d0120d48018080329903aa4480f4080024125c14c806ec81b90041a080c82900016480460807fcf00021081b2ccd75c00a29cfc080024090e20002a135f7c004808046cf0009f480580803cf7026ba480063800003537100805c3d61980112074b7400923d4500001c080005308001a30923b9001408003130050608016080bfa10033cc801e080a8fd000f78812c08004bd0045608012,
  0x800d135e82b08280080006708000df0b3f11016208012df1ef00c80f601cd40004e08b1df1000084807408160a90000ec807e080030100e9c080ac0800119080017b020e99001a08a9c9100002c80cca499d4018c0872afd0001ac814474e8c4009408561c700003c80bc03286c0052080009d02e158805498169000b40800af30015a88006083e63f00012c80bc08649a30000ec800c0801bc50045ec801c0802bc005c0744640072080eb010005d8817a12700c022c2bf554006605dde0006c08000e308004cf028069007808a3c8500001880680f73d8003a6f9c6c000e07896800c49ac59001801a463000bc033368006008010c9001ca881380806b0f0011f880dc08000970575d080180235200050655940010808012d101403080d22e26a4009a3c6288001a15ccc400780800a210019e4804648bf5800500462c8003c0800f17031eb080cc3497180070,
  0x1d56b40034364f4400140806f0d00d90c80300800853003fd48166080138b324690821e0f75bc03f625bab8000a0800a13011964802408259ab000bf48020b765fc00ac091c74022408005b300ec3c800c3a048c00220805a850006f0800e082411b00095c8048080045d08004a90067dd000468bee4001e080149900264080061404e4006808092cb00041c802808009d9005304807e080003508000b3083b39001e08010c900705c809c08011f500765c80140800a31006194801805128c000a080011b0617b88036048bdc002a200000373d908802c080006b9d42a0800a080744100057c8054032ed400d208001a5a644c08128a0a8f0006c0811401000a8882dc080582d000b6080100805aa30012c080202aa4000016080177b008d6c8080751dec000a0802bf9017c40800810000177d07d0805808020c300ba00801e0802fd103af74801e080c509005dd8809208003f100e954802808018c7034524802608002691efba8806c,
  0x8093e500021c80260802861033b38814e0800425763014818c0800a4922571482d208052c902b2a08016080147108ffdc800c065f34002c0b483c0016080d4e10010688030080a88f000828801808004430408d880080802ed30176d8808402623000b208007d300ecf4803c0800ef900452481a6080daf5000d88808a116ffc000c22bd64006071637400840802e3708c74480160800a6317d1c8833c0804e2b01ec308180afd9100042163bcc000c080035f0a4a84803c03eacc003e08059ff0089e08012a53574000608005d101ed30800c0286b800488182480100080136d0021d8828a021bd4003c6e632c000608f487900001080fa0800bcf003894800e080051100ffe0805408000832652888012084e0590003d4802a88b100000c0801d89004f2880369225c40016080015b01b990801e06afa4006808038c500ea7c801c1dd14400d808003fb01844480540808f2d00cf3c8044,
  0x3025400660883f000060808db5001b94801e0805a130002a8803a03036c001a191480006a080108700558c80140802f5701313c80300801af30054dc8018080046300c0d480ac1e9ec400420d0908002c080016f080028305f6c1001c080229f0ce50880080804ac500098880941aa870001e0801f1b0008f4803608002931aac188014095c80001e3f438400240800f6b028db4802208000f1223c08805a096635100002485ba2edf5001a4080023302303880640800b9300a380801808aa59d00003080020801c19005bfc8010072b6400c60ee56001b008000e301914080c008005930228c080088d2c50004008004c700ce10801a080037700c47c800c091ed8100002c801e08011ab0b27f88016c6a6bc00081b19fc0084b06d5c00040806d7300068480320a9cbaf000008806a080042d09ce9480aa0801b41001490818c028a78027008013d9000db88028080da230003788030a25fe80012,
  0x784dc00a008032f9027a5c804e08005ab0098588032080063d00c79c80b408082cf0011e480040812f8f000b9480360761580066bcd8c4024e18c6d0001c0800fe9001968804a0805c0900902c81540800119020a0c80140802fdb002014801608058d50033d88038168de800642bfe3000a4080010700f74884200802fb30692f88078080009d0354f8803a08006110c4b0c80060800ffb004ab88024154050000c089bbbb000048806207f18400f48068ec00b00800b89066ae480220803aeb0103c8800e0814e430001e48060448274013e26e550001c080a4590039a880020801d751816ac8006827188012408001c9033ea0806201d84c001608000bf02d690808a2226cc006608042e3000690800c0832d950003788002082a1e700075480360afe2a10000088786182f0c00a6081d72b0004b080181a940000142e03b8000a08028510a0aac8024080016f03e814801e0800e210461408002,
  0x82c80700006c803e6d6f0002740259f8001e218d840024080071322ca3480420800d2b298650800e0806887006e74804e0800e7d004ce8804212916400420804d050036d08010080031d01e6908212081aed300058c8262081154f0035e882463e4c3c005008084cd00c80c806c081cfb500017c80220800dff00120080501738a0005a8cf05c003a11b488002a080064993fc84808a0b2830001487a3d8011420a68000ba084fc2d00007480e2080f925003c7880200693880046080877f010adc801e01f8c0011408001c108002dd00892900506141380556080856300a6ec809c0805ced007ecc801208396eb0005d0800608e1aa300006c805632f7f800b4391bb0003a080044505f364801e080d2b30035a0804a27b2ac001002ce14005c08023f3006cac81bc051e24001e0825e9b000080806a3d098c0002065fa8002a08009f700a93480220811791000330800e,
  0x805ae501c3f880620825bfb00011c830a0800059045ba080b41f60f8003c080025713dd0080020801607000cdc80280804bb500048c800208075f5000ae880a6083925300012c808a0802add0007388060080132d002778803807bbd80012080dd89001a9c807e084de3700008880280801549048b88801208e5c4b000024830208000c5080017b0a238100700801a05000ea08032084a54007c0805999002a84800e0b0d95100000880342c19c0000e08251650005448024080a553000214805e08005514ed0208054080004915f3a8820a380000355154483a80212dc002c05f8f40006080015b194fb0802a083ccc00060251300066080362304449480581ce7d4000e937148008a11aa94001e080074f00f398803c1912700058262a40000c08001df0ed0a88068983d88008a0803209001184820a08059f5001250801c3026e8000808021a1038428801e080143b001cac8048afe694000a08000b3080043f0289090006,
  0x333f0c003c0871815000054800e0807bb3004168806608037610166b4800aa14d380014080138b058ba080b20801af30052ec80560800b65001a308106bb272c003c0800de5030d2c8068081a453001e04845408017cb24441c809208ecda300001080a25c52c4012c080443b003584805e080555102bc388042080ec1b0007bc802ac58ec001ac0819a470002a8804e86cf9c00040366cc0002023a40005e080064d0ce49c8048080163308d5f4802002f6a4006c08002ef0053d480041fdeec0018099870100000c800c10179c005a0800397b158c8802601f83400cc08020ff001ec4803c0f35a400d0080acf90048e4805c080069d0163ac84ae02e24802b40801cc9012be080587332f0001e01bd1400020826833000070800a5b51d400020800a3d005108801e08018df011a4c80364a1cb00048080026b0159a0801c5b7e38001e01dbec00020802b9700066880b8,
  0x8b57e900003c80620800da3808918802e0808e91000e04802c0ac7140006d12bb8004608129310016d481d4094194050c0806caf016aec80b2dc05a802a0117a08003c0802947000e408036081e26b0000cc804242a7d000260843d210004e48012042fe00028080052f144330804a4deb6400240804c33032384800408127c9000ccc80260800bcf0057a08042081aa370002a480361547f0001c08003fb1530d880441a8730001610abbc001e0adc2800b4081ce650005a0800e139aa40012290da0008405eef800360c14f0700000480160801a23011580803008906c700012083a40800f4d247d1880f00800c0b0d90a88054062e700102086c6f7000034832822de2c00080803c0d009364803411abac00080800bfb042b2c80180e3aac002a0819c390000b0801e06bc2c003a0803d21044940800603905400200800b5700e90c801608055b7003c488006,
  0x7832fc00060ab1bbd000008810e8853bc01480814aa900017481d608035b70004c08184082d56f000258803c02ea40003008006a1003f60805a0803c89008814812208003fb00504881e00814c9b002758802a2cd83c001e973d08000a04fe8400180803c5b018954802c0804c0d00158c80820800f293eb4b88032080041b0434bc8090b75f44012a080006108000fb2954a1003c080e14300025880085f6cf8000c139700001609c36ff00000c80240804ac500c4148098080253d003a0c80160801241007a708006059ff400f2080033d04cf4080b485a40802f2393bdc02fc0832da30006ec80161c75500048080648d0011408098024bb00060086e7000f0081ee4d00041080226bb13400a8080107906951c80202251c4000a080178d1bd998801408004930b6a208010867540001e02bd040084080022d006e4c8020ce1b9c004ea8b7a000240800b47009d288016,
  0x140e1800782354c8013e1f09dc015c0cb65c500000480de080051510fd38814a080094d00265c81d40812889000344819202e3d800540cdde0009a20e83c000c0c7bb40012080024b080040f01a55100061717ec003c240c5400146cb6bc001c080025701b3fc803cd5516c007401977400340206340036080163d0176e8806c1fde8000121e0474006891d70400dc14a4d4006004f61400860829bdb00044883880cd4b8003e0801807033914804005118c00060830cfd0000f08012031c74002447597400149cfa94001254b698004c08002a1081360816408025f70ba668821a0805e310006fc81b6080002508003cb24d309003613f7c400080802add000ca480460800287033390801a0858297000254800a08002f500bef88038080b1190041d8801e080b8930001b480189bc9e4003c08000ef034a5c8016081ba090005288062,
  0x94a43900000c809208317a50004f0803c04ba58002e0f6eac001408003a900997c802e027948008a369bac003c08001df072e0480b0087b36b0000ac81020800281a510e880160803d37019f74807204cc38005a0811ae5000e34802a5dfb10006808000c71298c08042735e74016c70f49400a404bb0c00fa93184805240801c330702a0801c0802ff9000b28806209a63c005290dd4000602cf700001e08000b503dcec80020803b110008c0800c08058c1004e58801c080027708003d1005cd10048083674b0007e0808c0800cfb0013e8800603265c00160c6ed0001208305d10007d48006080099b674520806c078d68004408006850bd100805408000a308000f15260d9009c11ada00012215cec002a3458c8001c0803d19025e308020080038bbf3a10807018f3f0011a03480c0128d17bbc01360b2f200018085c06500027080c2087fa4d00001c8072,
  0x97aded00000c80a2080b0ed00acc880060800de72084c48036080033bba4c5082940800329024fd8803203707c001c080cd3f0009cc802a08001a3080067f011c59008c0800d8153e340803008003a90e52208058042bd0003008002e3d3a490800c0800977058098802a0800fbb0e3424803208211a9000080804e1b538c001e0800445007dc8800a0801e6d12e3dc801e08102bf000168803cbd966000d20805b2b0009248020a8d7e403fa4b994801b208621df00005c802408009c7027bb4800a0800cc708b7b880260806c7d00038c800a08007cf00af08805a01c3bc00a408007c30058b480ba0800b9300167882fe080010d1a39c4800610dd300014532618002a022bac002812b00400422f976000200800305077560805808001370800199137cd100426935f400540801a7b01592480182b8fe4006e08004ff00e378824608011391a313481aa51dcb80076080481901170c809006b07c001e05a990001e,
  0x802c410154c8803c08004d50819c081ca05f56c018a3bb6c8002a0801b2f16ad0c8014280184008a09f73a1000008809408022090014a08020553f600012051e140018080015b08002570becfd005e08010b1042f30804808059bd001e0080980801777036c7080120846d590002bc80480caa5c003408b440d00006c809c080018507fddc806c080016708002cf06f09d004a08121af001730801e01abcc009c0803cd100156481b00800c4102ce8480a201b4780016080e6e90050ac80300800067080026903549d003e925930005403a05801da08012d1020884803a0801b3101a2208018080385705cb50803c08009c7004ea8807e08001a300b0f481d0aee6cc001e8c68a00028081a9ed000ab0808a080082700522c8096080c24b0006308014947f68002848b418000208086d700486480220800095474570806602bfd4005494b954000e080061f00284080281f63b000fc2f8938000c0806857004860805a,
  0x1c3ab8003c0803001014550803c05a078007208b7dc001e0800565055d28806001df88008a0800eef02ceec802c13da340088893bd4000e0800373008600815c0805419000f2880761fbf8401224822e800782d774800f4080040f3a3bc0803c080017f0dec4880380bd1b8000a1b3a2c0048080002f080006111d5dd015e08027350007a8801c08000c13764408018080512502475080c80816e41000700805208006475e485c80e410a4e4032c080235903c194801c043c14001221f2a00014160558007c4efcc0003215deec004608014a113e270808c2b872800060800c6100e024803c01cbec015c0808e5100e6a483ca080098502eae8802a08010f30056048050080032b00cb0c80760805aa90010f880482c0bc80086080152b034dcc803c08740bf0000ac801e1c2b3800240844621000230800c0800329c50de880580ee3680036080124102991c8042,
  0x146620001c0803161001f38809208000674f983480364474e8001c0810499002ee08026080a5fb00730480040800125170a3c80060860c9b0001808056080d01300532c8028080198109e5448074c9f89c005a0806b5f002c38808a38320c00dc083c2fb0000e4811408056d5008ba480421a3b50042c08576a30000d8805002ddb80006081d50f000464804e09e54f500001080126ab6ac002a08003c7456a58801205a0640016082aa810000a88006b26dac0020261a4c001e080980b000280804808004b144baf08048080c41f0039a0807e080016702402c80e809313f900000c80780803509000534800209ff20030c8aad08004e080028700b7f4802403b24c003601e3c800640803b710273f0800c9723480042363c24001e0800a1f0016f880f20800c1136323c80a6082c6810003a8816a082745d00008c814403bdc401500802e0700922c8004271f2c003c3a1c1c0042,
  0x801d4b0134ac81860b775000b4080047f0502f8802a0800083036b1c8002080664700d5b0813e07037c001229df10003602c2ac000608013d5048f588012080099b036b6c8054080364d00136c8016080017f4dec80801a72228400181bf6f4000408008e90c7fa4802c0826e5700043c800a0800a9306de1880c81b0d88030031b20800e484bd70014a029f7400d208004e1008ed880b4355670004c0804b430009a88036206574007401af14005e080f2330004688048d1233800c0c84828003c068b800050080002b08000f120042100486a6450002e0800989260cdc802a08043c70011a0806e08003b900b4ac803a08007cf00465080cc080003b564228821008876fb0001088188081994b0000b8816c6f78f0001408a1c27000088801e080766f005c5c8112080cbe90003d882a8069f0800420814491000814800ab0dfc0002008004a91edc008046080009d03b7cc804a,
  0x8090e9009224805208067df018d5080c203e36c00180801fe70657dc800608000ef0105b0800ab37b7c00b40803bcb006e0481dc03b0a4004217d6f80046080023305490c802602fba000dc080160f000ee880240bbaa0002660b01400420800745149570800c08028f70013d8805808003775898a880fc080021d035bb082a008003590c5730819a080061f15d38480a2080010f04958880040800b9b0014708042121c740006080003d26bec08048610a10001454d228004e08078ad0047cc805e08003130082b0802608007cd0056b480100805e9f01a3ac81d00e91f400600800097022a6c80f043967c002e081ecaf0001c880500e2ee800040800a631aaa80803e3495f4009a0801357002250804a08b93b70000ac800c0e7914002208259370004e080061229c4000e064ee801a208082b100957c856a08001a501aa60805603f5e4003a29b680000c6a3ab80006,
  0x9acbc0204084252300014480a8080f0c5000ffc803217000000ee043ddc035a4dbdd0004a080068300b1ec8012569848001602f0ac00081cbefc003c0823ac002a0cc1d0000c066f68009001dac8004c0577e00030080562f0031808008081bf79001090801218477400480804c4b000a3c8094043ac40032036490011408003cb01668880887970e800bcb3378000cc26c0480006083435700041c815a5f1ac80078080016f0297d8804e0801f1b02f99480b61aea30003008189dd001b7080d00804ded02193081b80825ae3000140805a0800f6b01ba948018117fdc003a4f7718003c025470008008311e9000050828c08014b70c1248808aabcf0c024e0800b891652d8800a08046c90014dc800e435ec800400800c957deff8805a646d7c005408089230005f4805c080031d080037700c1cd002208009c70367208086,
  0x377c80016084d33b0000b4802cd252240010080006508514c8048080025903570c80420800427005a90803c0cf8e80032247e740078094c24037218574003060800347010264802448c75400407ba2cc002408000a708002090234250014081066d00367480280800b8da7727c802c08004270cdf04801e0802851000b98807c2ca66000020800c0744fb2480ac353ae400ce080016700b7f8800a0805e0d0025ec801e3bd5b8005a322cd400360800a75032ad880080cd118010c0516f002be96f83404049d2104004008003ad0108cc80ba08003e5584ec8800206c7dc0066b87ca8000608060bb000394800408002f5021e7c811622eea800480ad0ac1000008802408008bf004e50801808078dd000b00801c04a9e800180815e470002b8801408000a70a871080360804a45000f7480f408008bd249b64808c2d593c009608013ed001708801c0d70a001f2,
  0x7e9064031608003b90d5408805a5b7cdc00b608085e1003ce8811e07d04c002c0800287dbb84c801008000b308000d34dc3050042080108500baf08042081e15d0003fc811608178af000160819223ea9c00720cbb58013e2840b40166086d300030088e20d00003080540801993000a38801a080048b06b14480180225dc006a435270003c23be48005a0807d1d001cbc81dc66d3e4028e3869b0007c08030fb000e5880c6319df4003216d618005e080716900045c8012080799300cac880bc08029ab08647080280800b6f04a4c0803e1a6384001208000ef010220802808009a364aeb0801296d644002c0800f3102ac8c8010080014b080015d0d78bd00180806f6100165c81ec02060401ac08004d500895c80240e57e4005a080b23f0009e880240800755008990803029b07000f010cdf001181aefe000f008000c1024b40818804bd10010c08016b50ca0388038,
  0x80486d000320802a08052c900030480340800a4900441c801e08003d700781881160a1a74000c080038b0042ac8088080017501ca348050038e64017e3d41480008080157f03491880280800c772c2ba8813808001915e9d58816a0e00540096076e88015413d4c0006e082bcd30000d4802e20686800202aefa8001608047c302cc4c8038080138b053d7c808a03416800220802da10009fc80382fc0b4002408020b900070c806a08143fb000ca88096080121d008a0c80620532e801360800239080037701932d0054082861500008480d829e0a4000e0802e7900230880962f855c05100803dab03fdac8004080018504386c802aac8d50005a0800959001a1c801260fe8800265a7db401120b84b8000608000670f2cc4808014e55c0024080132710ee3c803008015b50016c4801608006b9181f68800827cb680046080582b00b76c8012c32148005c0805a17001eb0804e,
  0x80015145b1a480180800b8d3c07f4815008000bf9d1674801e081ea450000a08028100002bcb1ab0c2426ed5ec01b408059b102ffdc80862b1fa800343414300120da823002de969b24000608169970002788040a72938000220f1f4000415d044000e2b42c000c619067c004008009350235bc801a0800445024400805ec044f400300800fd9002f04801e0477d800d80818625000318803c080011b3cdc80802a0805e69000564801e08005113d1c108086081badb000194854a080006b28137080022fed740408beeba400120804613039d28800a5f88cc002006b524001c0808be100a08c800208004a9008e48800c08005cb00abb080d80801f7b00104080ac0a4ec800560316fc0004082285b000084801208006c5008d90801e64e89400300803a670005c48032080819b002770802208005ab121f2c806c07119c004a080be7f001ba080460807969004764801a,
  0x80092b013140833c080062b0713b88002080107352ba6c80a60856af7000048816e08067310025ec833003ad04000212f7880012aa61bc000a08010693309008020080008908001cf21b6c100f6518abc0048081e925000e24806629b588000c3608e00010312cc0002661238c001608001df00a578804e082ff4d0000548056085297500008080185d41b000240ae3639000008812a08584b30000cc801e080016f01ba68801403ab7000ee01ad24002c0801ebb001094803685f6f00018080005912a2808060121340001e080020bc5647480f408010a30042b481e008055b100075c827c083e7130000e48002080011b106ee080541ea6480006132194000a08005b3023d488014080588d0248b0809408004b107cfc880d80536e80072080007108001af31f5fd000c08002a108002f5023ab5003e09bc200078ce1650005a03626c004208000d3080024b052dd900362488cc000c1ccd440024,
  0x8005d50090b48050080576d00110c829805331c001e080ba53000240800c08000ef0311b8801801a508000c080022d23352080120803ebd0004448122556af80016080108519878c805028d23c001e0800611509470805808002953a4c4080140809e2700a928806a4c0b2400740800b5107b5fc801e08013430046a080288f65b00050080028106b5d08078cd0b4003ca08005bfc18aa48044406d9c001e0808ee70009b8800cb01530005208002810d58c4806e08005db2274d083723c796c004e01e7f0003c0adbc35000008800a080022d013d348032029ba000060801acf0bd4648022025410008008000470d223080040801237003ee8801442eea00004080010d013cf8800c0807e2f0003c080660399e40080080305b0580fc807c0800a7b181f2c805656c570003ac8bf74000c02ea04000c0cb9ac00ba08001f70195d8803ed6944400b80800047080006505834500c6,
  0x80a427005010825eb7f084000e084b9cb0001788060163708001603615c002a08000df04e8e88054ba8fd0003e0802135025a6c8012026990004c0710580038080115900e0d8802a0364b4004808006cd021e9c805e620718005608027ef00073480a6080015d72c63081b6080189d004884800245fe2000340803209005c2880440eba5000460800e096f79bc819a82ef100162080a805003a6c838ab221b8000c0800829553dc080123e5cc4000a08011d10063d8804a080aa350015bc803a0803bd1000c008096080341901620c801e027738002a080cbc30008f480783c3dbc0030081772b000534801a09d9c00052087df990000b48008a442ec000c080042d0800a310037650094082d5bd00093c80140768d40112038e80018c0222d8000e080dd53004d9c800a2d0e58012801b2a802f44a210000102e44600002d75f0c0088,
  0x8004550045d88026080246b0d13a480d208059f300065880f4082554d0008a0805c080011907ffb8802e113424003201d128001c06ff30000e2d5f5c00580c5db400c2597020018a080004908000d30a820500e051ba64007e080669b0002b081c805ab80002408004a9025f5880165fd864007e080118d0af2f08036180abc003014a38401760803841024bd88102080b8c7000a04807608000a708000ad207c190014080b107000140800a19c6d400120801dc5024af8800c076890002622860400dc095092b000024812208167cb0003f88066080079d003994801c0802e5b01b03c802a0803e050004b08044084b89b0000988022082c719000bc4802408113b70050c4801e080094f002400805a056ab4000c080d103002094801e080013308001910205f900ae024fe401fa08005810488c881240800a8b0d0920805c06d5e8005801d02800666c4c5c0032087a7cb000038805e51636c025e,
  0x80005977dbf4803c03291c002c0e0f440084080568300035c8028080023302f0948078d1b5b405a20801d35004a488064643740008c3da84800960572e4006420f4e400260805e390014c88012080079f025b1c805e08157990000a8801a46ff34000608094b50102b880765842a400083e777c00160800277a90860800c06cfd800240802ae3005dc08008080007f080008b0225510004462078003c080b28b0006f0806222112c003408017d500252c807808023f30d9764813e86fbc800bc0801ff300d9a08046504d2c002a080021dd3eb408068082e1270000b0807c19f18800b044e8b8015408032cf016650806042b490057c0800ce3004ae8801a28c6340004359e4400500704b400120805a5b001c18801c043800000e059aa4001808092e70002848010080247d0039cc80ea0814959000240805c0806dc30058e8801266e4a40016,
  0xce48c02aa080085131cf9880920a8634008208001f705178082a20803c89010f4c801c0802a250061448068080051b008f6c801e08102ad005a68802808011693b4eb880fe963fec0034ae368400080800371026744802e08005d1088f38806e02be34012a0d7688000c080628d0131d0801208034af0086f4802408021c70d4f04802a081c900068171500004e080351d000ae480820819cb10001208012089fac30000b4803608000d308001015c6eb1002631078c008a0b4b9002b0046a10001407b008000c33761001da0483ec025e606ee00174aa3c08016e038fbc002a04d878008e0811a2500033c806c080059f82b7d4802a08023b106cf00801e100004f96611480120808ce3011ee080440800c070056988016080327500297c80300442a400060801f0d003a8080080801727000e908016130a04000608150f7000f788062080a0db00031c802a08054c5000320805e,
  0x35f28007e08016e101851c806ea02a000088080376101a8508060083cedb0002d08018186c000006080018d080029307fb0d003c8129dc005008000d3080013305cc25002808063c1000f3c802a0800ae51a6ce88002080ae9d001b8c804e081076300128880a8103da8001c19fb30004226d264049808004c1a9c19482be0812ae70004e0800c08060ad0004c8808008fb7cb000058801c4f83f0006c08163d9001c3880480830d5d000078800c0800d8d2c0bb080147fe3e80012080432700fe24800a0800b51010590803204559c003c02678c00546ac88c004c0800c5f5190b480325ea0b00072080ac450030ec80285d5a6c00183edaec00386cf7c4001204dc18009c02b00000180c425000120804df9008444803601f2400010080010f01cf20804e08000ef010cbc8056541f58002836c378003c0800d0f3f3ab0805602a1ac0066053068004e,
  0x80118d4c0914804408476e1000094800a3df410001a08016c301156483661926d0004617c0f4003823f62c00160800f1703a6c88030080937300133880360cc6e400180804eaf00309c80147bb53c0010125f04001208221330001808060084cfb10002408098673f9000f40858f210000d8820c08001fd0fbed080820800fd101f7f48036080acf10080a0809c082ba80038be9e68001c0912c000c805dcb000700886aa3000090802408000e308000fb04099900180800287130b188056082ef550004c4800c912a9c007e9a5988004008008dd063fa880ec084b5270002c080ba0800ffd002924804c290acc018e31b80800f60a000c004e02afb00058080061700db60803c41e4e801560851040116080022300a0f0836003b6b00028080059500678080560b903c00340800025080003b0ec72500067dcfa000867be45c00ba08002a50165e08004,
  0x8042d3001008801a2bf40c00b208b1f130000c080123580a4001e08000e51fc0208104020af80094020130003e08001af09dfe4800a0800199080063d01752100126137dc0042c1bcd80024080008930cc30818e0800e5d00124c814e08001af01cab88044082682500019080040a12c8008603cb9c028008002bd00768c81d67a2730017e080018508004ff00c775008a080006d5a4260802a082647f000294807203f618002c252410002a7f574c0030080095f00fea48064c96bdc00360363d800441b49a00054080aa8300027880240b5bd00018080025f45ac0081c01d3e80000c0800a8b0a243880d2082eccd0005f4801e046ab800260807f390001c480a2052ad80030752ca8000a7fd3c40030080010702ddd4800808012cd0e06a48034047cac0020080351700157482641c3a9c02400980aa900001482523e3680003a1040340030,
  0x7407d402ac3f985401362206080012083463d0001d48002080103f03d060802208005571ab1f4800601b810000606a6bc003208019b10167608030b8ef80007c080003b0800529047bc9005a080095f71013c803c080055125db44812008002510074f4828a77cab8012a0800b2303ef04805406ca14001208016c3001158800e08081a7003de480a8c0d42c002808017b91315bc83aa022588000c0889c0000c7535d8002809c9d8004e0883039000144804e51162000360219b40074078c1c00120800a9f00252880640800581002820802405e758000e0218ec001e341cc0000c080023301eb1880486be80800640833d00104080015108003fb00d80901de08001fdb1dc44804a0800955037958805a3b3bc4003a054630054252a8e40060081a0290005d4801e0e74d0000403c6d8000c0608100020064b70004c,
  0x8009d92fcb748006080009502ab70803e04859c007e09fd987000008803606745c0024053e7c00dc070dac03b6bb03600060302c20001c0801981001a88802a080d951001f74801203c210006e08058df0004cc800c08006550b3284801e080058f00a4008006080088303857c8048c8a4b400e808379430000548012081a0e10007b080848768b8007e080013d013434800e080095f006670801c03763800200807939006fc8803c5590a0000a08051250025148012086d35700013881ac08000ad6280908124250128003c209790006c0803eb903fb8880680800d79001cb8802e01d13c005cb0e9ac00de0801459010ef8801c128e200006026ea400500307cc010e083fb9500017880ea021ed401ae39b92801829ddc0c00f09000dc006608010e73a8e78800a08007510a8174800c085d8f300015c800c080089b00a83c80540225b40020,
  0x80079d00555c801a08002e70fb00080240802b13025198803a03fa2c005a4496100014a42708004008000350777488032023c5c006415b25c0066087ae49000030801a2452ac008ab50e88004808005fb1c4918803a080c6850053dc801808004fd05d03c807e0804d8300082883a402aa30001e08015410018c4800413ebf40012487bd8001a0878c4f00007c804c080a061000c0c808c08d237300005c809c1c8fa400040806cfd0005c4846e08022ed00bcb8801865986800080800a6f0016a880460800a631b0c2480684cf1cc00220801e6d002388807a04f664000a098b20006208003ad005b24805408b769b00007480061c30880042043714003a0800815010fb0800208027b30006bc800408086d100095480fc08398390003fc804e2f079000ae062e1402540236e4000a01a62801b802c008009cab4b70000619e5240004,
  0x56ead0002c08008dd02bd38801603546c0018025df4008608a4543000070803c08a571900005880de6b76dc005e0802185091020804e094fa4000c08018d703cbac801e08692bf0001b080602ac33000da06689c0048080df3d000c948408080374f0605748066080065300395081da2c6c2c014a1f36d80022080013708002bd031fbd001208001a50097e0808a0840b2b000054801e10e8d0000c0801537006c48800e08007e12e162c8046a0b99000720800f0b10a8bc801e0cd77000d41010f800040801fe7019b0080060800551029b4480200809127003a3c8058177e4c0096033c480008080de3b000508802a47999c0058088d98f00008480061dc2c800120801b050dc704808c080040f027e6c803008043bd00e95c812a080146f09b958825e08013bb26679c806208001995b8d88808ab582cc031e024f2801960801e4f07655480382916ac00300800ac122139c8064,
  0x80004308000650580150002416f180028081588001e42efdc000c09691a100000c801a028630004217982400180800641c5a8cc802808000a30221948078085a5e300006c8434389614019e0669c80192d5aafc02523c8f90001207b5a400160800119012d2080080a1e300016080048b00f48c80080330440030080113919a5dc807008011c5001524806c01a70c0020080022d099464800a080015100cb88801a08005b30aefac800aa47c60005c08043a501d678802207fd04003004fee4003203622000640809bdd003f188006086d47b00006c80fc476b5c006808002ab0203a484fe0356a8003a0cc204000c0d932c000cd073dc00c6080125f002fe880149e083000a0022b9002780970c000360849af50000348022080069d005430802408020ff0faa88802008030fb001bf8800a0800eb90071ac80120807b55004b908060,
  0x27051000801cfbd0058204058c025e19a530000a0802f6f0082ec8092061828004eb732cc00343050340054080069d002ed4802c0c1f8f100000480361c1a6800100830709000138800c080021d1fa6d0805a082925d00021c8026064070002208011a70024fc802a080038b0047588044738650002e08763c000c06c17400a4120e14023a182560004601976400120803fe90003f0801e56d12c00127de650000c0979f47000018804208121c10014ac809005a96c001401d33c000a028db8003c2c7c60002a0d6a940012080004f113e98801a080026b07a99c804601ac28000208003b900580c8244080006d08004eb020905004404366c00104ff3ec00060d46e8022e08227a700006c80c801fd5c0096911a500010036b10007808013430c138080240800d2b1a7e5880201c1e1800a6,
  0x800a1f1e23a0807895bf50057008002bd05f8b0815034ad3000a4187d480058080049301a838801408447b300005080be080042d06a644802603a918000649deac001c0800b03001fec80027e6c80010c08b35df00004880320804c550016f4800601c2e8000a8431740098099b2c9000014800408000c50db7ec801209c007b00001880620800a750b9a8c80280800c5b08576480c20a06d001a238766c003c08267bb0003b4805c08013af154f54803a082e3030001c8844a08000d3027eac82008046bc002e035208001a080156700d9548046080058f4df53880267fd534003a6be518001e0800e5922653c801408015c500a92480660800ae7016f28801e0db67c004808155f5000134801c08001515c51dc802a080068505d6f080360800a8502ab64801e080004907b2b880143272c000a229764c000a31fa88002651e074007e056960003c08005d1042b38804c,
  0x8000c10789b0806c16e39800ac0803a510021c0809809157e900001082320e4cfc001208001af0252788020080062b145fa8801c058590002664c72400120800095080023314caa100422776fc004c0e964c004a037a300004088308002005426800720804847003094809a0825f15000090804808008ef005a00800854fbb0007c0800101016818804e08007d30300fc807a0800c072ef808806c3211d000705fddb0003008005fb008bb08296ceff1405c42e3b34004808b224700008c801c080102b008c1c80020800059080011b0bfdb1000a085edbd00003c80120802735000648800eabb884000a08005a76658988032080020b05f024803008000bf06ea8c80283202bc009e080172700f6f8802a080119b0634ac80466cf5e8002a14c154009c081054001808418c00020228c800420800a5700a8d4808208000972d663080660801163003dec80d208003551efd808030,
  0x8162c7000da88456080193104e56c8252086cd850001488006080580f000934800a082e28b0000a88036d67dcc000624fed0002a084fe5f00029480300809ef90018e4802001f004002808002870061bc80e60801f97039760805429c1e8000a08003970051b4800666d488008a0800e211a62a4802456820c0008084a8f900007c804e0800ab50e849080ae058744000a8fe3e0000808003b300499080129cab4400301b9b540088039d5c0054081539b0005ac80560809d27000298804682dd84022eaf020000245a8c58020a02187c0480092c940080040b8c0054080118103ef9c8022188178000e080052f008b0c801c0800815001cd4805c1305a40012080029500b4c88066708164008a0b9c08000c082642f000530804e08225eb0006a4801808191710013cc8022080062f015d80807e08218170000e4804ece43d8009e080018501cc64801e,
  0xb4804015c03647400143e5f8400060800dd51342c0801008021b5009de0806c080009d50b758801208fbc6300003c805c080952d0001c480f60801d3500d60080ac08000c52a1548811a0826c270002348038100ba4001e08125ad003d788042a1c284004008005650135fc800e0800fef16fda8800a080128f0d0614802a08002a500f6c0804449d288001637c4c400080993dc001c080002908003cb0f4c2d0096025d28006ca82c4003de594c9c04280802831001d5c808805640c001408016f91c8d048018597f8c003a08001cd2515988008187448002a141fa40048310a5c00300e068c002208075b500bc40803002556000083cb3b0001808003550195e080240800e17163f2880b408046810057d080ee080913d007ac4802a08000ad08001010765c1003c0800d4f00cfa8800c081c13900015080380800a75007c408004080326b020598803e1d320c00180336a4023a,
  0x6012000a2080092fd4100c8026080de590001308042925f3c003a0808a0b00a8d88032414ff40058080118106c80481444c6914001a08005a701001880121085cc00409ee16400500800679055204801213b460007c739ea80014080035b0bda4084ea07e6b401920801a87005b08816e08032b7002c4c80841a65d400320802f0b036e808012080c1150035d4801e0801b55000be080300829cff000340800416b82800080806f65000898802a08018df00358c8010094e75700000c808c0800e8f054f5c801e206d20000c0c08c8007208004c104ab94805e89cb3800660808225005a3c803e08200f50001a0800c6b0b5800400805449003108800225f684006408003018de154804e08003d7014ca08416080195112b75c818402c37c038c08014a101c78c805403994400100ebadc000c08014d5004494801e0808baf00046880080800eb96e45d8803c080005308000bf04c6d10022,
  0x84508800140800e716f9a6080d6812b5c003c0804b65000da48024080428900045c80260801543005588803a08005b30083f4801e8399880044080a6cf00305080100804d650016b0801802bce00054080044fdb39d8802063237800241745300166080d3fd000174808c0690a405b619c2600002080380b003d94801c08002b301bfe4802c080137b0010948024080399b001cac8012080fe4b0006208004496f68010205c6ac001e080755f001e78803041fec8000c080004708001370718e1002c0801607003fc880060546dc00400800f4d002f348008080037300447480520804561002e388042081bc850000b480689e8ab40054174bcc0006080026915d40084e0080009502dc40800c0a1138000a080007f0c2e2c806008003df00e4fc80b4043a94004e0807a5f000cf080381ad26000cc0ac7c8001e5fa73400280805bc90046d4802408076b50001ec808a080ac45000ea08060,
  0xa7020001e082aea700061c801005e43400140ea86c008408123df000d7c80060800de7003998802ea20f24000e080036d0a4e90800a02409c0020080022d084db48054072cbc00280835b2700027c800e08173830000b8859a0800da313369c82e608003591c1f28800808013c3009058801208029470443cc801c082d6d70002ac80780805a4d00132c80ae578fd0009c01bca80054080007f08005e70317d1001e080134f33080480380a52b4000c6ea154000c080410b0080248048035e4c00241442cc0022080d157004ea88026080172305f68c800a080019101f398807e0807bc7000a5c8006080365304299080360805c33003abc8002025e40000c08c52b7000038800ab82744010a0800821060980827c0800fd900b858840c01bb70001e2c5164000808016db000e3c80367dd658002a08068e1000934807e01b5a8013e090fc3d000034806a08001a30098e8808008d32800e8,
  0x801f5100192c8020053d2c0066a25ba0008808022090347d0802a0800d8101bb34802c080030508007370066150036080109321add8800c08023bf023d20801e08004fd90877480d22f73800034528048006e08032cb008edc8238082419300012c80aa3c3bd8024c08016e50009e0825e0c739c00541c9d5c000a0808ecf0013c88098088c0cf0000288034080023b08002810124b1008a5d21cc003008022f7013d64806e0800397016480800a19cfec00060800641008a60801a01e0dc003a083ada50001c8807e095250f00000c8026666a10007e080fd0d00052480340800269080035f00f4ed0054caebf4004e066588002a74ee6c006e08043270014188046082f85d00006c81dc0854c2900026c8028080048b738444807a74c45002564bf8ac00300800ed102eefc802006845c0034080664d00555c82048a9e1c003c0361440176080b4c10052108046080235300152481c208000250800185072de10020,
  0x80049d01b790803c0710d8000403ddd0007e03c774012608009350028f88048080175d000cd88270080568f00b5c880d204242c01da08000d30597c08120019c80003272626c002a08007f7acab78801cae08d0001408a6880022080159700d9d48056087a2bd000118805408061570193d080d832aaa0000c080c829007958802a0800af11545448030081cd6f0000ec8012080672701577080121db3040006080006703230080c432089800122b00ec007e01b9a8003008183f5000678808a33057c051c0a24bc020a080663b000348800c08007c388878081c20802e0d01b024807e0804c61007e00801a61467400760800287007aa0803e05935c003a0812733002a908002457ae40072080052901f498809604069c000c05c0e4001e08019fd0084f8803008b590900005880340800047060cc080360800239080041b00968500325c02f000120800dfd0041548010,
  0x988a380088080368f009948800c0813aad0000c080300800095080017f034da10030080028101d400805608039250636f4801c0810e530003e48002080f4bd0055d880040c64b0007a1ef1f400ac080035b007d4c8146080010d080048b01d849007c0805e1b0084c08048080002f0832b081c2080e2bb00408c81707610d400d808332590000bc800608006fd0651b0801c080023916f2a8802a05bb84006e098998003c2943b0002802b9e000320800a39001ec4805a080fb2d00033880c408002f9007bc08186aab02c012008010a300faec807a0802fed03278080180933b0003c0a442830000088078080013d00b63880b8031b18002c393520004c5f7c7800840802a5f07a58081580800761006f10831624a2b400aa0269f0003a09bd8cb00000c802a1e0768002408002230189c0801235436c000e11c300002a080c031003ac48024209734001e08004eb006a188018080005908002f90306094054,
  0x36bbf8001e08e01400320b5c2ed00000880a60a6dc400e608057a9001400808e022674009808006799eae3c8058081a0a10001d48008080078d00652c80120470b000060807d450015ac804007107c001e02bb7800b6080f8b30009c4875a09ac98001e142bb4000608000e3020e208014080014b02e4f8802e35a0540086098ab0007e082c9f50000bc8064210bf4002c632fbc007208002ab02533080524cf59c00e6194360001208961cf00004480100804f2d03b2ec800608004c7032a308050082823d000770800408021e90230e88018041aa800561a989c002a08010f1060d88800a9e2bcc000e077728002e081b38900056480c60209a00032080206302b094810028a7b4029c0800ab503ba3483ca0805551004b3082724cd5b4003c1dc534008e0413e8002a08ff7b100002480140800359027fa4801249d5180018,
  0x1eac7400840804ecd00e04c800e0802dc705a7608028080298700a950801a08039ef00858480fa08007cd01786880480802af10023e88038060b680004483c600048022cb000c209d2f4002e082bd1b0001b0801208000b32779bc80b60801241011ea081a427c9e8022c05640000620805aa90078f481da08021350028b882109e1808008e63fdec0066080008b08003d7023b81004e044a3c006e08087c500d018802e0285e4002008005a705b874801667e9c000560800b9b21a22c802e0ac458006c7a2620002008007db1408a0803008007730aed4080a67c6b24004208003f51833908060077b50002a0801b590af95c803e0801f8502ae20801232188c03b8c05a0c00140800e2700464c802e08545800300803ba7000798804a0800493589c1c802e01e0d8002a080007f0d2ce4805a3fbb50000c049c98005608014b713ad5c82140679440126,
  0x806e9f0003c08192116484000808002e73c687480040e59a400564f04980022146e4400860800191025c788036080325d005ac48012213a1800280804be5008778801e080595d00083480300800a39013b6c8092319918007614282401e20b44480030080064702d388806408000d3095670801a8d3fa4002a2d8728005402d920001808fd100016baa46400e41aa9240018038b14000c03c8dc00060800dd36d8828804e05bc8c0048080014b01f554815e080004307f3008082080128f000e4c804a0e77a800a801ba880198105ce8000a080062300a9ec8032d35ef000120802717002704800a23170800fc080078b003fc0805408026cb02545880064a36340014080049d05468c80780800119080025704991d0070107acc007e024e88027808000e315a838805a080bb97000e9c801c0800259103c8c8036b198d00006,
  0x2dbfb801e008000bf08b5d8813408021130143e0803607d3ec002808036af00356480203f67840108080005302f12c807c0250740012080118d0320288008137138000c08b23a500005080708fbcb00012100d4c00320d17b80022087009100006c8036080004f14d55880680fd558000c0804e2b0119b0803a080048b0068948042592ea804e8411aa800820216fc008c0839e0b0000a4839c58f2a4006406c6e4000c08003a9786d7480620801ec70007f0802a08008330b665c800a08000c10306d8802c5a5170001c080946d004cc8801208009a951813c80320800d81076750807c092b6b1000018802c05f20000224d9ebc00786f00fc000608003b90278408006099e66d00000c80bc080b8b7000404800c0800c912f3b8480ae08fee800360838fbf00005c80300810b2f00017c8004080015b00ed3c80501f1df4000415303c03f2083391d0000688214,
  0x7794000840dea6800180800043080023b06aae9004209ce00500000c803c10f614002c0813d2f0002ec8010182664000673cb480026082603b00022c805a885f38004608005d50d4574801a5d8558004283334400221609800086080250700bbf4801608017ff0410288054080048b03996081166143d4005208002a107b5d08170080078b0027d080109cdb900038080050313f160820e08000fb0800265010f2d008c0a6784024c08054fd010e5c818c0800cf100c8ec80580fc0b400420807a23000738806e0800eb9002f9c802e0ab8d0008008346cd000530806008005ab00be308028080006b35e500805a080064d014d24801a0803491000fe8801008c9cf500007880cc0800f1700516080180800d3f006b70800e0482b40024080017f080044500a64d0046084fc000e00803f3d00568081c0080025100b40082a008023a700ffc0803279de7c003c0800f07006f8c80280801d39000e1c8062080003508001df5617110064,
  0x802659053b50821208010bb086e94801e66e33001600d7d900068031d6002bc08125d1003f18811c041390008e01e4bc0014c78034001c13256400240801b9d0056948002080124700ae3880164c4904007a09c84800108576b8001e080ba55000b7c809e081d5d50000b080466c9bf40002084b20006c08035e7000d8880400808e7901264880f808011d10015b880180bb4980210081d8e700012883b814eea801080806d7f0060a881b808004cf0045988004a9bbd0000c08000c10642d8800e01eb1400240829dcd0000f480603f113c00702cd9fc00120800f5961d91080de08117f700015c801407233401720803dc905134880bc0be3700040080008913cf50805a06957c002c468814000c786af4001813875400762a7a70007a4896ec009c65c23c015404205400e008261eb000c1483be,
  0x1a34000a2080035f0c7764807e08001c908001df033181002a0801c27196e84800c08046cf000b348030080ca930006b4807808000b3019374801e1a7a380008080003b08000590f0489005e084d1370000cc806c0813531001e9c81be08009efa5dda880103193f8006e02ea24005e0806bef00c630801879ed8000264979ec000c08f69a300002c80161143f0003c080092b59fd78802602b454007e0801b410966d080841fe57800e805a4f8005c15d9a003dc03cfd8002a1852d4001e5cd408001e1ee5bc000e8203000006080380500100c801c43bbac007a06fd48006c08e9383000010801c0801387015b58806c08084050121208060118f2001d004fe80000608c709d00002c803609948800480801d3904049880a008011d7011b98801408045610009b080120420ec0016056f40006c07a7a8002408003050c76e08024080b165006d388084,
  0x8002837275e0802a080105100179c801e081037f003e9080520800c41052f8c80440801b2500208c80301f14f4000a080022d05f37080d408053870066288006080022300a2748028276144000c0820095000744809808040df0007fc8150039f2c00460bd7380002080062b070e7c800a080c3830001e0804e0800fb51b011481dc079fb400be1ffcb004400d3e7000460268ec007e0800f4300a2d8804202511c002408006f7a3b90c80680800be93ee274804c13d364003c080b58d002544801e0853e250001e0802c080011b029678800a09f600100000c80420890d000ae12450c00080846ecd0000ac807e0809c7f008e18803608089ff0007ac801e08303a300016080ba08003cb005d44800c0800d03001e1481260846507000038816e01c4e4001c47cb14000e2dc458004208001cf02c0e48688080150b000c6c8030d31e5c00380805507000c4c8006080017b029428802a0838d49000184800a,
  0x7314000860ed784003c08001511bc65c8030080250103430c80160802d65036e1080d2c91d1c005008001c10520cc810c42e88c0014080214f0252a4800a0818efb0013088012084a44100003c805a205bc00014081f6ab000d488016080a6cf00462c858214cdd8010a080999500167c800a7e3e40005c080415900a3488004048d8000725a915c00f00b262c01f4026464003608022ed015db88078a0c04800700800ec302c05880060800cf1003e1c80661de740006c4c006800202ff5d800340800511008040801a74f0cc0004080974300039c800e149ea800360c172400480805cd700609480182d7e44001e0800137408380802a02b5340078080716900503c801c8c699400ba0800a8b005b5083240f6a38005c08005a716ba70836a068964000808008ad001fdc805a0800551406ec8802a02881c002e08008cb0104288014,
  0x87449d0000a4804860899c0004076eb4001e0817cb300037880249992a00062085ce2500028480700800bc3091df480301ea41c008a08068d10002588068080077900d2f880721b221c002206fe10004208004a30c5acc804a03fa780118464a780188393a18004240def400340801a6908211c809c0852c690000cc803c2254ec00fe0422e000a004e8a000060800047c20eec804a083acf10000408070080230900c7e081d61ad46c001c080067f180bf480960800cbb01df70807e0805c75001c7480840808215000654803608007bbb586608198080008301ebd0802008002d7017e7080180e2c4000420804285009b5c808a1ddb3800161b798c001a0803899006ab880040800815274bc080440804b13000f6882ee0802755005fbc81c808013af002ccc802256a9a800383970580006080f5950050cc8060080042700607c801226b0a8000a080076100a344802a,
  0x8024dd00167480068bfb7800dac500cc0016088d7c9000078801808018131063088026081503500011c80840805a2900c934801c051e94021c080026b0a89b4811a1f368000ec080016f00d6d880f0cbf45801a8080454901273880380bb648001c08005810226b080360204840012080e35f006540801482f2f80040514ae80006252e34003208009a3002a58800c0800ad9026470802408001f7080035501923900820924e4012608008050d708882188205f8000c080310906f130803a421df4000e0805aa3000d60803c080303b00ff68803c0faa90018c4a23e8009c03c22000408da320002c080368b071c9880580800a21027ee880c80800fa7001798835229717400a21122600020478b20001e080722f007cfc80460801f750277988060080069d012d68805408003e51b5e508036026cc4004a68a410000a02955c0042c93ca8000e,
  0x840d000460805fc500030c8002030820007008000fb756300805408006850422888036083d4470001ec801a080631d0004488024256c900022080049d00ffcc80320d8728000c62147000ee21dbcc000208006534f0330800a08061930032dc8002d270b8004808001bb08003a90089d9007802822800c6af492c012427a89c01a40800827069d148036141b10005402116800741fca60000c0809ebd0002f8802808000490877f8804ea91cf4000c01e294002c47e0240046080006b118c2083620800161080019111308d001e0800e2703f16080c0080041b006f2080422573a4020808b02df00006c804801a25c003667ac70001a0b38e4000a0805a95000438808c08216af0014f080820803c11004164804a01d618015c2083a0001c199d580012082c05700018c80c00808f150003fc800208015370018808192080144d003a54802402222c0040,
  0x4974801bc09071ad00001080ca0811da700489c80ce030f2001bc8234c802260800e8f2ff8bc804a02c6a8004008010bb00bf88802408006df008b8080149de80800040807f6d0004508048d40f4000e002f2000178d63ef000aa3b7a0c00100431ac00080716a4002e08020470d2d5080140800cfb06f4a880222651dc00780a3ad7900000c8020392d1c00341016040006086e453000060803c08013d5360af880320821eb90004b48022025e00013408a7443000028835a18ce5c019e0814780006080d48d0036d4800a02503800a2080038b5ee4bc802a0274b00002080249b004e94800a0800ad91f12f8803036bdd8005c038240010002d3c00162080009508000df0a44b5013e08016e501e4808044080010701d0d88004080118d01a73080683285e000060801d75002fb4807e0800773b8de1881ba08005b3002b44846a08004b10035908030,
  0x802ac50028e48006049768004808004b100a988807008000e922d5c882f6080621d001694813e08005c93e7ee08010080001d0a800081140893ce50000788048021d08004801b858000608006d3034ddc8008119fd400100e7b6400120801795003858807408012970100108072a94ce40118081d873000eac819a0854d33000058806c0550f0001603012c00061a87e8005477265001aa0803979021f9c80ce04e88004540803f91006ca880120230dc006e07cbc800301819b8005a0c181c0040363264000202adc00024080b40b000b68801c044040001808007c9011070802a08c6c40108080033b1c8084801a6d1518006012662800180800a61001dc8800408043af0009008002080049d007ae48004080051b08006b9002c3500120802dc502f4f080b60806f7d0173d4813c08000ad080010d1a3e5d0018080085d003dec80561c9f30005a1ca78c008a,
  0xe469800040800137050490800802cf60001608008ad003b04801e49d9e800120801093344f0480f00800821002d3c80900800b6500348c807e08000a301975880840803b8905157080488e11c0000e080051b0473bc800a2e47f000500802c4100ee908016374c7c0048864a140008080044900a49c80ea0804be500c1f0850e0882547000024819a080006d02e00080520652d4003e0800ffb01ece0800a08069b30225e4801408dd54001c2ad6a4000c715c2c0020080086901399480064588780012117e8c00040802740102080060d26419880306bd198000e08004c70090bc80b42e44f4001c9d48ec003e08003a12f20408078025090001e0808ca700950c80f6249ba800cc05b690022e02ecfc009424e45400de214530000c086078b00010880a2242cf4002408025bd002184801e4911f0006214a79c0054,
  0x9f003c003005966400e008003a9011d1c800a6be4d0004208003c793db5480840fab3c03d20804133030480804e08181ab001bfc800e080894500023880160502ec000e080300d00aa80804808009fd004e70800c0813ae30000b880a04ec6a801dc080110b03ee60815a03ac5c01aa08001b710bbe8811676c24c00063d89a0009408004b106f738801409ea10001008006470063f080024581d400ae080044f003cb08040080017fa51ad08042080743f00971480187185fc00744b64940064080a00d0001d4801899867c00420800d3d09a1b88074080038f0c0e90804608004c1080082700396d024808044230065ec809608077e90003f8859291107c00180800e4b00a50c80060800a1f0900d8803208000d3c5cefc804636b1180020036068004e0818e4500067c801208013910343b8800c080033b0099208058094dd000923fb1ec00ba05f168001208026ad000b6c801e,
  0x17435000ae080279b00101c81ae2f7f4803c804aa2801b4080326b003cc0812e08003a10135c4800408000c7016d348050064f4c0018080e41700049480420805701000388807c08038b700405080063fb70c001817d8ac000e0800833012f5880286bc02800b40801b31000d80803e080834d0085dc8022080251303d4408002080a07900152c80d03399e4006608006790d40d080c808000ef035d40803404a1d801e0063e88006c080dde7001a40807a830134010c5f6e1400485b7b4400480800709002a9c80126ecaf0029001a650023a0800529064afc803401d22c002c080ac150013dc808229e428006e02110c001e3aaf00001eb770e4001809605b900001c802238c130001a531904004c08027370014f480560810f7500485880ee080017b13cd1c81be08003e52aae8080ae080622100092c800a083e3990001b080ec5ede58012a,
  0x80260f0457348004080036d008e2c823c08034ff00e1d481840804531001fd483207da704003c0801e95053ec4801c0d4544001408039dd001d24801e0801b6b018448c0044d76c0001e01af3400c202bd8000062e2ab4000a40aca0001a08286930000dc807c01ce0c002408016cf245ff4800e249dd0004e0801a210016f48084077af4003c0803c85000b0c801008008714604c480720800bfb01dcd080180bc58000500621e00034080008b08001853eec9902524c48bc02e8080059f01ad848002788c00012a0800e7110aea481c803522c016e0800071239c4080441382480010080327b002f28801208043eb0018b480240800b156bc46c80020801c0900219880120804e53000d64802a0800133095a10801201d444001608000fb080017513aa6100144e72f8002a0771040030080d2f100026c808a0808335014cf080360810f6100013c804c918a74000208020e7004ad8803c,
  0x8000d3772178802e08028db000f3c80180820b4f00039c801e032d30006c09bce800200807063000c88804008002b30422b880c00806ac1000258800c08000e31fc8008030080008b4d706080084b7bd000160800c91009dbc814004ff9c00b808011d700870c81020804bf100081080ec0801369007048804004b4c8007e0805e85002754804a08003b309b8b8801c032730006808361150000808022080acbd001a1c80140546ec000a1d34000072086afc001e0f0360013e30780c0036080166f0046988074a8e21000a20805a9d0009a481ec6b3f84014a080006103e0e081bc1ddf280066080be6f000b2c80c00d6a8c00160828015000330801802e5c0000ea3ba1c004611e12800b4080010f02fe50800c08005812b3c0880566b3e2400a29aa90801668abf4c0102080150502c1a8804812b9e80090029e38004e0806d93000ffc8074,
  0x67b8080016080cf7d00546c80260800125128c20801603c9cc002403032400242c2884001e628848001a02edec002808013ed004e0c804e0800a21004b48801802fb3800489c3288002408011d1260700803e0803dc1000404801c08731f300003c802a065e6800244e28b00024020d1800720800623285d2c807450dfdc007608637000980804453010d8081de43241402540801e0b00237483c62fc71000040e4948001808270c100010880a208024af00b55c8042042db0004408000890800151066e7900ae0803e6300b024800a080038f28e528801e08002a50460a4802a02e698002601fb1400160f8fd0004e08054710302c4800202dc10006408009a96dd928806e080a29b00280c807c082a49900005481080801d9f008094803208379910005608088080058f032790802a100002f223b0c801808009055f52b4801a130fd800700800f29138d688020,
  0x80b27b0008f4805c080181d00097480368ce648003c01d960003607cdfc009a080c5a7000180808008003d7267c808022080002b085a4c80b402d27c004e7338a8001a5e0fb4007208e0e3d00002080e2080006508001b714ada5015e3b4fe00366088d60b00004c82c8037e24002c0b630c0040084c7f30000cc800608008cb03e5e0803806d5100064592d8800da09b50400f4080051b0800557005f4d00620cf698001c1d6a9000020c5774000a08007bb015018800c0807d53007b60801216bf0c0026081f963000070806408012cd01a538804208003d10059dc8024080042d00b1e4805c0800aed43d0548066279088026a35143c00160855b410000a885244413d0004808004c7106a0080dc08080bd001398803e08000c1062fec81f808d1dc00100802d3b01083c800eafb26000220806c770059ac801a4081580004049fe000300804729023dc08014,
  0x3aceb400180b77a4000805120c004e0802c810047d8804c0801cb708d2a080360804aed0004bc800c080a7d70001a480204bf644007e23fa2000220291fc00380fce9c00160801f91000780807204af040078456e34009076c74c00f6080210d00bbe0801208001d306c45c804208047390364f88014080025f08003770077f10036080384b0009dc802e2e9d8800200801b2301f9788018375bf8003cc092e0011e0800cb5016b0c812201e32000e408002d7006868862e12f8f4004808077c5000a7480260800f4f0fe060804808004bd0e88b080e808008270afbc080c6080017b080025101293d00021a43100004080298f000a08802408004fd4b46e0801277a78c007a0b08c9f0000088022330354000e473a08005a5ff02c002a0331a00018080060d066af08024444428001e45016c0058080134300282c800c080146b0347f4805008000b308001331b0c350004,
  0x8004270db20c80100800233025d4c800e0497080022a4e704001e14dee80032080c06d0013e48094080003b08001012b5ad5001e08076db0001e0809662db94015811a104000408006b900606c801e075fc000480800e1d7995f0802c04dbd800040801cc90da4f080845b33f8002c0800241006350807208033eb000a7c80100629dc00ea080068301048880ea06c3fc010208003fd479640802a0802b8d000f2483c2080a9310001d8813601e93c0036080132d0319b0803c089b57b000018805008005b300bb28800c086226d0000a080300800049080028303a181002e082e9c900027c80260808f15003c38801e080e73d000164801c3cb52c0048249e7c001a08050710027208010067680004a08007793380b480dc0846a65000084803c03d9a4000e0800fad093920802a0815a5500031480e40fdf9c00660800713015da8821008003ad0079d8805a08265d500005c8058080acab00c95485540802861002114807c,
  0x80c23f006078853c08010c9001cd08016080164f0d7cf4803823c04400460800745002238800c3f9db000a2081fc970006b48026080170f00c20080a208000c108000e918514d01020818e710002988024097c9000542b67d800e402080000b8081d86f000210800608051c1000744801eb2a958001e08008ef049f5c801e02a210001808031a90836a08012080387d0098dc806020c63400500322cc003602c7b000300800bddaaeb508012080378d00acf480f408004194c0adc805c04befc029a8f540804f88170880012a69bf400b20e3220001e228414002c0802db300758c8016bb3ce00006080928700ed6c80480805fcf0017dc800c54d32c00e43d3e540032059cc0002808002b304c7d0800c080374500196880507e44f8001c080067912a5008006100002964cd34805ad6c8c0000c0621d8000c052ef0002a8e3fa4002c,
  0x2b9e0c001e080139d07b528801e0801613007674808a09ac68000e71813c000408010bb241e84801a080006b02266080100803d3f05154080120800949006d2c8006080025f0a5b708128080223101cfc08012082b17d00005c800c26924c004e080994700365880040800cb504fe60812c080b477008aa882a8847748002a129e74005aa7ad700042d212d4000408004c101ad0c803043746c000c080112d00810c80060813f9900096081ce0808105000aa4809e092f1802e21c95dc000a7ad1500038356f800010021a20000e08fa14009665be8800040800065111e70803e06208401ae527f88019e08008330fb5148032083ef65000068803a526c740006093b187000018806803053800060802c7700074c801e080004f05800080040764b8006297e154005208003f5ba0ab08056adff540096080029520d278809aa4c1b4001e,
  0x800eef0883e4807002414400840800b1101c2548014080b1b90003f48012080064d1beba8801807f1a8009408005cb002d90829c03b6780004641f10002c080051500855880040800bb7010110800608075b901a034801a5705f0004c2ad1b8007a06a2dc022e080160f022ee8822665fe14003062fd9c00180f10bc002a657198004e2f979c01fe08022910427e0804e080038f08004a300b965000e088bd4d00003880360419d4007e080708700a3008006080101f016c24801cc7cf8c009c167cc4004a18bcf00048080010d08004b102f2610046039f6c00f208133d90010f080a6059d84017c08d4f8300005c800408002874f8e4c804408004d500a5dc8018080f341000214806c64552c05b05f6a24002a4af6a0003e08009c700f91c8028080526d000ccc808c01bf040046382d10006c080021d00b388800e0dc864000608350770004108016,
  0x802f09004a4080de09f683b00000c80c20807ca300038082025fcc1c03da218d5800a609eff4002c080970d00130c800407eef4021c080124103041480260800647aef7b88064080010102eef080123e769c004a065728000c023b00006408019490018a88014508eb000040883f8f00010880607049b8006833f57800060800e4b02bf04801e295a3000300803413052510801208028bb01a3ec8040224844005015b5ac002e080030501db5080540800f5b002fb88032512ecc00a01c8a8c0014081773b0006bc816e11eae000d6bf8f8c004408441df00016c8138044f2c01f20800f53003ff8847a0435d4004014466c001e11d0a80030080001d0800065554809005c08005ab00ea508084080a9b10027f88010215d180018ad5788005408021b503acb08024094d4f7000018801808018eb0127f8800e146f84004c08002ef019f2c8014,
  0x80032908d168805627d7840114083373300008c836a080285d016410804e0ca2fc0060060b7c0146a05bc800100803bad000ac8807a7f82a40030094a211000014802869f834007a02d79000520800fd93b82fc80320a181d3000008812a40bd14003c0801bd104218c802608909e5000050803a0803e57005e8c800c08017cb029964800803f20c002262943000080805a67002620802a080211301ed4c802408031a9073a6c82be06123801ec080091d0693b083d6063f3c003232f92000760800b230026c480bc08004ff00885480040800923010044801404ba9c009a080010f017148802a4798d400cc2c0b5c001208056ad007c6880445a2080001c069a08001a0802f45005dbc80040479040002080210d07b5988016080157d0fee448050b2af8c000a08793c300004880144d2900003a08072e300468c803ca3122c00141b22540016,
  0x9b24a300001081da0809103000de480282e22c400146ca564000a08048b9032c70807a082e61900026c8022189738002c09232cb000020802808b17000247e877800a80806b87001fc88008021bd8007c020eb0005609d3c75000014800c08009f51557a48010030384001a081dd610011388090080026900f4188004081d107000270800668814c00723f1680000cce86f800367e0e1c004a0800a7f00ab088052a4262c037a10ac900208080016f009cc081340800151016ec8800612b624001608000431d42a08086c997cc004e0800cb90210b8801e2f17fc006a0800607068fb880427a2b84004e08002875eeaf8800608791bf00006c80180802fb3088ac48042936678007224e07c00d2080476f037200816eade3ec001e08000f1429648800c0800283013bf08008080096b003ec080c00247c00058080fa6d000c9080c81bdd000064,
  0x800529076f00805243a9c4001806a164000608243890004e0801a2b9abc00360802b99021280801c01d748009edb90ac00a008007cd004bb4822a0580a801da2e9fcc00c40801cc900171c81820812707003908804e7f3dcc003604ddd0001018efd0000c0f7a58002a080008905315480060805e49001278805c0826725000fa0807808000e31a10d0804608004fd276a8c802a080e2d9000330801a080689900fcd4864cbf5d4c000e1c12d800120800ce3023684801e3e3218006408001510e52008020080146b1595c0804e36d7bc00e208000a728566080060804d330018b480f00800949052b54804a080033db9b460802a024964000a01add8013e08005db007e9c80180801eef0009e4803c06a494001408001c1080035b02d5d5006c0382ac001e08021b3022858800c451400008e08004eb0040a48060080064701110c800e080179b09011882da08f2a403f2,
  0x80059f00d92c800e8512f0001009bf1000180801cf302f5e0800601da54004201b150005a13b3b400180800493004fbc80560801a51005c008040084d69f000180800e04a50c006a0812fcd0026d080ce1cbab400ee20029800ce08f372100004c81800800ec302b504802808030fb019dc4857608009d91ec6c08030081b6a3000120800e260ec4002a080016f01c1f0801c10309800f80800043040768800c08031b101b4f0802802b6e000660800257013df480724232d0000e1279ac001c0809199003444800e0800b6f054bc0803a2f1dbc00440800971035d04807803d3c4004806b87c002a06c350006a6f03240054a805f4005a080127314274080681e80b0044e05d354013401f96c018c0908377000044816c08005fb08008230034a5005c4b01cc000c4cfc2400060b12e0006a097179700000c80120561780014,
  0x806e750130b8800a084871b00015c801808025bd01143c80320e9300004c1fd118006ca06230003c0837097000288802a080222100b01c803808006a30028dc80220806809000d50807e3991440036262e1800f0637a880482061b7402320800709d5c5a0802a0532a4002601d9c0000c15d5b8008e08048130011dc804e128190008c028da80048c5e8b8001c080399500045080d2080619d00087c8048080009d080029505a4bd00c81093f4000a15dd28001a7f95f400280b27dc003e53ee080042080a0b50004648028038424001e387438001e080189b013e9c803e08035e70005f080121138b409c6080138101aa408036080d141000274800a87fcc000441f7198002a0801faf0008448006080082105dea8800a02da14000c1a8df40030025e54000c09ede400a2811c5000080808bff0001a0806a,
  0x9736f500000c80d803201c00d4034774007c0801d95002fdc80080b01ac00309391e404a40802e5700adec809a08515f30000d88254094cb15000020805a0802a9d00299c802408002c500694c80640800ef9002f3480080802443004964801e080655f001b50806ab9649c002a081be2d000168801409efc000580804db100063080360800c950021e4800c08000e5080015d3213fd00089208fc00940804a0301f644800c03a74c003c59e1ac00ce05cdb801444166e003666a991c024c16010c01fe080004f02fbc0801e2ecc6400300805215001624806a080007f562b308018080175d0052e0809c080074f049338801401bc40004c0801e07001c98802a0800f53174edc802408685f90000248096b2d6a0000c2ef608002008020510732c8801c0800ac10069f0801e080004f7fe7d48072080a493002730800e57b204004c13bd44001467dad4006c03ded4002a,
  0x800b5d058f9c803a0802c0f027b2880500800313014b18810e08497d5000064809408005090034d4817c08030bf0048d480101acba40026080038b060e80800a0801d090203ac80d40652c40060080016701543c8030c3d4ec015a85bff0010a6395d400b88913fc004a08037df005d28808408000651a8510849e024344000c0807edf01793c80582f22fc001e08092d7001f5080380b51600040080001d08002ef2bb6610006917fac0036080464500c22880020a676c00229754e0005c095e5f90000288094081ce47001500802c0818fb90008a883ae7b1bbc001c1e7a4c002404db44003c036f3c000e040fe8001c20760000480205b0001208011a515840c800e08008710020f0801e0804e6700f67480040800acf650b5c803612fd8000600800d81003e40801e08002a518219c80540800aa906e4fc80980d6834004008c8ebb00002480060800f0d072720804e,
  0x48ee000121554c400182321ec002e0801a23001110800c080124704acb88048080008b123fd880624a743c00040807f8d0176f4809c0801df506efdc80449af33400100bbcbc0024080166f12dc5c807a080107300ef20808288bd5c003023472c00360d7bb000060800c610227f4800e0804adb029d0880c60802dc70004dc810e3ff10000dc025ab800020802ea302045c80220804e35007500810801cad00120143d90009002a1b000440806db70002688042335eac0016430d2805ac0800097185d008026080900d00042480301000049227b4c800c0802d650055dc80221c52b80060080013d1f54c880022899f4006c08efb31000014803a08005a7007ed8812cc391b0002c08007cd0180e8807e0801ebb0187dc801e08014e3000e00804808046b1014d70805e08012b941a1bc800e0802335006118800c029180000a88faf4004a08000ad018278c04e,
  0x80539f00171c800826bb8c0064081c3df0001a480020804e53006488801c08000ef0800101189cf10020557c50005839e040012e7ab97c000a08112a50035d080122b59e400780769bc004a02a448001002b818009606f4140066080062308af9082a81a8dc000e80800fbb029af0824208015f7229ff480120800a1309ea98801c154ad0002008030df022330800a0807be9011bd48066760bf0004472a9e8000a0f0384000c14e1f400620a2788018009c553300000880e20804a41000dd482060821b5700008880365a7514011a0800269007e08800a0275ac001e082296d0006d8800808004ff2aca1880483bc938013c0a60e002dc0b46780146132d8400060526900004048f48005c14dd9000220808fc900a374802c08023a70ae03480100802d4d04089c8014080011b080077300d09d002408001a50eb99c81fe080006108000c71cf4090384,
  0x8008c3002cf8800608010af1c3b94805806609c003247874800060832e4f0000bc8088080144d0192e48012080563900a098803c08000e50800107060001003c09d038003e08002c52a781c800a1b6f48001e080006508000c506ed8500260800907007a9080160c2a9c001e7955b8000e94d17c00eac77e5800280d4d4800e0089c74f000038801208005fb00472c80640a5dd400364ffad000860800f4d0a5d3c8252080472f000b0084bc8e9448002e0800eb109540c8066054c600030080015d0f7800801e0691a40012054ae000420802e790023c4803801f57c00180892cc30000a480821000f8001e587b5c004208045ad04d8c8800c0800371009360800608013d520892c807208007b50e26b0801e0803b210274ec802a0801dd70019208050080070900aa8080100801c2d143160801e082a7e1000a14800e09de777000008808808003fb00502880080b096800ac0689700066,
  0x161ca0000c080161503de48801a089f8cf00002c80483c409c0256a3bbe8003e0800dfd0204f4806c080154900250c816208016cf0041808160080071f0051c0838a1d586c003008011ab0023f48018019e84003c51ca140038086fbcf00002c80180802c0f0051d4801c080062fd49c34804a0800a1f23ad28801c35e200004208af14700008480320800acf4cb29880be0805c0b0068dc803e0801591001d6080340b479800080600b80054080002b093e00807c08011a501c7e883a8080138b0fdb48800e019a740072082b82f000328800ccc83200006081b6d1000794804608004cd0133f88054b18ee00060080033501ffe0806e080062b71f2b4800c08002e308008e1005eb500063a2fe00066081d2030008d4801c0800a31004eb480360800c5f002e5080024fdb04000a64f06800560801541003d54802a080031d00df188034080568d0003f082f40800e8f21a548823008026f5000e3880302ee0f80498,
  0x8e330001e080080f0d9384801c088a2b100003c804808013eb00786c80060822f99000300800e08073c1004b2c800c080d4b10009ac8046080025701974080b0082d34f0000a0814a3bb30c02a6080006508004a906af01012c0212480036080177b048a7c80163f11d000140377680010083bebd000258805a08000c51b707480080b1b8c0046080056546717880b408000a7080014b0470d1003808001f3059e60801c061638008a08019ab006dec8012098c7000181d7300007408005510af928825208173d70003bc82e617d0d800380810e17001dd880a008017c9054c18801804381800063c6aa400185dc2ac003808017631356dc802a089e1a900003880640806e3b001800808a0809ebf00d3a4801e0676b0001e08003a90058d4805408005813c5544801e08010872293b0801a0e527c0016100003b664650805c080c7cf003128800a08013df06716480aa080b4bf0015b0812c7a83880004080020b20e1108048,
  0x8006530264908002085e08100005c8042158c18004808025ab0b14e8804c81b34001a40800fad005568809c01a4c00032080085d006d84804201ef280012775e8c00060825961000998802e08004932ba46c800c0800be9004bcc80200803941001a4480fa197280001808000e908005170120910002036844000a02a648009e093994b00001c81240821d3f000c6c84a6080008b080041902c94900361b3824004e1191a0005a02f78c003a4bdcc8001408003d70ff5f0800c05c608005208006bb00270c800652f968005a080881b002ae4806274869000b4dbfd48022c0941ed1000030806eb0b3e40094152ae4000608000839a68008002080044f0e0c2c8016028ef0006208001f701b1ac8034103194003c080006d080037304a425006612f36000260801b65070c94801cc3fbf4001e08238670010e08002080010f63a91c80341a8b2401440802a01000dec83ce,
  0x1a3f0005e9a5bc40006253e4800060655a4004a080c39d0015f8801208004cf0dab548058d43a3c00480808be101268481460802cb3000c3881740801a87000cd0810e04720c00c60801247002ed881da08041ef04567c8372080391d0014908004107a78004208bd449000054805a01bed0001227e3dc0024080020b068f1c801808006a3004fbc8006080229d0b1498802a08000e33615b48008080e98f000efc8006080c1490028188100080006d0219a8801803b4a800140592c0002e086437b00003c804e08013673a6818811c0801b250894b0803c08003e50059c88030c23eb8000a080edbb0016bc80301b2ff4006e0ff638001e0804b8500ae6483060801ca501bc2086160800191179ae480200807861000d548034080045509c3e48012080c59b004b188048139f6800621f68c4000c045ea400220800e6b01e88880420261b400ba0d5c00003208193ff000b2c8016,
  0x802969003820802808019b10008d0802008009559b4970800c231788003a08023c50032dc800e032ae8001c0831a0f000150800c080127100fc1880a8b39238003208329ed00011c8030082888f0004c4801208127fd000220802a01b364010e6fd1f001e008003b3013510c59a080266507198c80b23a7058002a08002c501454480323ecb60010e05815c0004080007166adc4804208009ef0ed3d88008080074f022d388034080188f05f7c0800e080072753ff74800a31c23000a20806d2b0027248036026220006222bfa400160803f79000f30800808000c12dfa608010080bd670009c0803e082b4e300058c80d00955a4700000c803e0800d21133d7880641400a00276037d34005c0831f2b00059c86220800449b1c8e880300800f5b11c628800e080039700452c807e080254304b280802a0800a7f935aa4801c0e89a400629efab0000a0800269015e048020080028303fdf4801606c0900020,
  0x82a70300006c805c27d09c00460801d7d0145b08024080438d0171d8807808032290075a8800808167110002d8807207748c000a0255f0009e080095900187480180806f610065b4804c080bd410016bc801e024bd000300308700078b715000204082676700055883fc0800371b7b70080244bfac8017a138f540236080346d004048802408003470099708030080201d136d30800408007bb04ad48803008028bb0b6c8880ae1d47ec00440903f40012081c400028080375d007ad08002080073705a89c8030918944000c172714002e09a188002008077050102e8807203b2ac00120800d2d1c92708066082427b0007c480c6044c08001c0201c0002c08215f30004a8841808021d70010388024029250026408000a301ba0881bc08353030001b080804fe8b000103b0f7000ce08031610996a480640800fd3019a3480440dbab4000a086d5730000308038,
  0x8015cd004e788042029d6c000c08069e5010af4801e66b34000664023fc0042023fd000027c44440084080157d00ab1c80126322c0001c01df58001e080033b0622a4802c080044300c2cc803a09f600000c2ce0f80060080648500ed48801abbb1e40006a07288003c3cc2b000520999b6500000c80d21fb76803d20835cfb00056480320801b7300d52080ac0ad748007a080285d0103cc80580618e404260804e1d011898801e080504500771c800e08000530d23808006239ecc0006080138b03bc18801c087ba370000908056080363b00aa848028080d283000bac801a0800ab5007d00800a0801273001cd480120800a8b00808880020c1534001e08255950001188030081df1b000b788052081147f0007bc80c21c96000072353d2c05e211a908007e0a95ec0052080ad800320800b3f00b0fc805a0800de73f27e0801612588c0030,
  0xb20c5c00121a1be800e608020e30769e4808408023270f82e4803a033450015e0800269245914800a02bb6000c00b9220001a01ee8c005a0c6b08004821e96800a8080db31000bd88156058804001642570000b0067460007e04c8bc007808000f10301ac804ca0ae74004e0800bb97be880802a0825bfd0001a480024cf44800960ed9ac006a080013d080018d00ea19047a05340c01e61e77880048099634500001880120ac044000808079a3007a2c80100800515008dfc803808002330069dc801c0978bbb00000c8002080062b0283488096080e4550030ac802a08011ef0dd39880060b8ae4004083b9bc003e062870001c08052e500e0b8801408012b900ed50800608027d100133480a652d59800b00800bc37fdd9880b80a57c8000e221b6c00ac080024133875482f608000b502ed9884c808022730ee4c880420805c09000784805e,
  0x806c310022a082b808f79b50000108070927cf0000c246618003e080191b016e94804e082b6db0000e0800c080783d0004b880580801069002b6880a20985ec0030078bc4000c4af1cc009203608800a0080029343b8b880da0800151640dec81e07e45bc02620814485001140803235ec7c007e0893269000020803a4fbda4001e10000498a7cb0803203001c000a059058007e0839e57000624802a08000973f1b788014080005908002cf1e064100b408009c701cc2880704f75f800240855e3b00009080420800e57048744805a0802f45001398807803b058019405a7a0002831a7f0001e0801b4f001f74801a080247900e8a08006080037774863c80120802dc700bab0805a0826dc0040080927d003d74804e08003fb3cf5a0800e084a417000284812a0808ab300021081e8080222b000aa080e804023000840801a9306cc1881940b582000347e2b38004e0808f830005ac8180,
  0x800dff0dc434800608033830071d08026080ac7f00403c802808031c300296480242d26040060025dac00080806ff100023c80120803b9f000578801e083a8eb0001cc80400854c4004a07a528007c08009eb02c6d080d2d5045c009c080315d04d94c802c1041ac002e0804b0b00f30081380800925173e5080f808321910001a080600800443003ee08222080042d62bdbc82ec033474017608031910090c880c019058800120f622c00160801aad05aaf88006081c44700030c80181b081c0032027d78000a089cfc100006c8006080002b080052f0ba2e900440f6ac0004208026050006ec804e080fc370009a08010081276d0004808192080067f04572c80020800cb3146168803c5ec460004608003c73fb09481e20800b651e4f70805808016ed00fea08014080136738a5f8812a08010f3001194824e0801f850228f88012725af40052080003d320a0080480859135000210801208af81700003c8098555fd4001e,
  0x199fc00128f926000361d1ca4001e087002d000038801c08015050ef340802619c51c0054084ab4f0002248130103f140006899fa00030ce7600005a01fb24000808002650800665008e950504080010706a8d4803001d02c01a4080ddcf000ed4820e080187700093080181f944000120304bc004a8b59280036081aadf000094806a08336650000d8801408b95df000020803a113ae4002a080011b62e4e8800e1cc724002a0800acf0ff2a88022414f3c0042d326600030080013d0800223046741003691121400742cad3c000c080116f003b7480048565b40072199098007e03b9c4004e0830d6900009080a80800257019c8080d4093d7e3000038816e0800a9f48e4448034d51e8401a608002e3027cc88148080098987ceb880320800f670af94c81f603a518020020f2a8005e080031d05b88480380808a35012904801c081689700057c8024,
  0x800773004c8480e2529a2800c60801b310045fc803208007eb0110c88010080305b066e2880781853e8001e081600f0006b480140802a8900a9f48018084da07000134804631f848003c0a86f00408080b04b0002a080c60a776c004e0802a010006188020081058001c08026d5004ec0801408010851274d880128565140004268134007e242e5000a40b595b50000088024082b9b1000260800c065ab8001c080083fb5d9d0807aad069c0136081d9e100069081760801ebb0014ec8058080e4cd0062c4801a0801069003fa08066b45384001208008a501373080960800ffb00398c80e80800d0301910481f408070f901589c812008000ef065ee480fa0817879000be88014077750005a0800c6100190480043978240044080384b0018c4800415f7a4004e0a21f8002008010791d50a880360800a8568980c81b402fcdc006c0801c7303e0ac801e0801c8b00bb20800c0800d3f57dc988062,
  0x3d44c8002a17916400ee01c938005a080035f29541c80ec0801edd0009f481f8080074f00625480301b1a5c0016080013d1a03a0802a08000f1267e94801408069d3000e3c8088080be8d00288c80200800a571f72f4801208022f70082f0803a02eb3c004a02b438002808001390150a880420a60ba500000c810a080004708001371799c1002e0c8424003e080004f080011909ed09008803a0680002080150500148c800a08001e70f7bc080a803a5300126080009d0ab62480128d360003f2090651d000014800c36cba4004208001072d058080528b70040062080026b029818801003f0a80012a0ee4c0008080177b001fcc803a080260500d3508006080067f002574811c080457f00cf2c80421cd03803fa083de670001ec809e0d92380022623f4c001a080316709b1e08004046428002c0802f7d050d80804008052a500120080380802e2d00067080540acb29500000880c0080078d0078e8828e,
  0x8048a100096880060bc78c00360801d3f115700802808e110001a0802cb300143c805208383d10000d8835c08013af00152082e0080028da3eea08014738e780006026a4400900804061000d04800a08004090896b88042122d5400060801eef016788806602f7fc000807943c00a803499c011e08011e70099008044080041908baf8800a049e9c0042080003b0f4c20803608175850005c48024082bc2100014481103a6a74005e0dfdd00038022ba0000a0820e8500021c804abb2dd80060080a2470005c8801e08002dd080056500ce2d03fa1f3398007a1edfac00d00865d6700002482360811cff0000e8801c0800ae704b7b080060473dc00240806719002064802c0809caf001bd4804c074064003608005c925c32080240812ac70004c880140800cf102d8f081ea08001a5073e54808008016eb000a0c801ea0f06000fa932ea401f4117644008a032c30000c,
  0x31b0c001408011e70017cc802206a008001e080064123151c803e3db160000a08025e101355480185713ec0066505410004825c800001409da38003c080092f04ece0815407312801820800151155ffc833007220c007208fbd000d80800f170a28c0803c08001e77ab288800a0809bb1000954801e0800971002268807e080480b02001c808a080e8a900136880ce204d6c00d6080087100432081220215e4000c8452c4001e17252800167728cc00480779c400f008018e500183c8036c4410000360801e25017ba481a00800d1f7d2c64827a114c6001d40800a13002c88803650100c001401b694001802e6f4000609d739500000880360377d4007e08001cf52528080300813b2b00016080b208001010408e4800208011d70f88a8805208004c71a6b2c80740804fd90016948094083bec00f0c6900c00140803c0100fb8c8042,
  0x80048b0bc9ac81c208017d5078330807872a320003820b610005a080545300a4248012c0e81800186274a800060809ea100d0e4802474e02400a61939f805960800de72869dc80de0808095002fe080240802e3f005798802a0800a390cfcec803408016b5011934808c02eea40058090b49900003c8068080429d039464801c8df894007e0800fb3000ed080203e4d10011808024430027608012050b5c005606d1b0001c08010b100cee880080804513024d88801e6032cc001608058f9002820805a093830d00000c801a08341710003b88064080fe9f00057080200603b000d608024cb002a84805a0800fa35a06f08050080024b007ff0809cc70cb800d60801933002c7c80a4080009d05491480fa0806943002d30805c23d908003408010bb000d5080604c09b0001e0874567000084800e08007791027b8804e084701700017c80e808095ad000c0c804e0800581331cb080a80803d2d001b00801e,
  0x800f5b0109fc82aa1cf368000c056f7000240800511040e78809808005cb07a46880780b51a8001e0800e71009a9c801e0803335000f5081ea08000535ad7dc80bc0800d010067c4817e01b0a800300c53b8003208050d500b4ac802a08014e3014f508022080d577006f2480388b3c24004e08015170038c0800ac21714005a8296980002080010d080016122144d005410d2dc000a08007cd00694880800800bfb01f16880ac401760000e103654005e033c78001a612ee4006401c3bc005c636cbc01a4a8cb2c001c22b8dc006e0806b93000e188220695fb803a401cab0009a04c2cc00c00800aa90039e4806202eb98003c223f00000a080010f08001f30ba51d002008003fb00404c80e80a3914000c08005990050f4801808001b1080021d00f93d001a03bd20000a3d4dcc00060800623017340800e0360f40004080121f0046bc8024,
  0x3b11400220800c835ed5208038133d50006c2f26a8001809dea7d0000088048080452b001168806c080015d046fc0801c0803f3b0072d8803e08082f90139dc800c0aa06c003a02ef80003e1df40400100802b4b0177b4802a080d597005d30801e098320f00000c806001cefc030ec25f88002a0807f8d00185c860c7547d4003608000a70a666080100801e17000780804a08114eb002b4c801c08023450018e4802a980fa0009c0801693002b98800208036590029e4803c0808261002efc800a020da800140dd2d0001608000b508000e30ad455001ed6b858006008006c5002418800e0470bc002e080092b342510801486445800580804847000498806608001d300b3c48072080071f06052883060691d4004a077428021a1441140194035ecc000a08003f10e21e880384c281800040aecc0002c08004ff019ee8802408005e71baea0803a2b23cc0038,
  0x89c28f00003480340801b6502b88480182e4b14001ea8ac98001a094aa4004c080c39d00030c815228ebf8007e08006074cda5c81fe82696000f008016e10031008114100018d015a18808403515000ac08006cd0131e88006083bccf00003c800c14b65c005610ee4800f03ead1802a4080bacb002880803601b3cc009008005bf7d43b48006080050b003798802408010510bc460803008004eb750fc08012b39034000c0d152c009208956c500002080180803dcf0008f080100509d0001e153744002a60ae00008408892f3000108806275ab5c007c0800ce3025be4801208004430d70b880ba206fc4007857746402cc080023b0e174c8006d4b3900018080187700392080900802a0104dec0800c080c6230022d880281124e8004e2c49fc003e082746f000dc0801c03dc3802f0025fa800d63dbdd402b8080a9df002b5c8014,
  0x2fa8dc006c08008ef119d3c8002103b28002205dbf400a40800175068bfc86d01d019c000608007cf01c3b0801a0801e17004ce480460721b000060837dbf000474803e08053f3002f38811831cc68009208002330a8e2c801601ace80032044ad4005a2c4430003a06924c003e3c62c000280b8dd0005008382ab00023080700829567000150801a0804091000a8480520802eeb04b708805c080e449002f608034062f88008c08005cb10a7e080720800c913ea7b480540801d090012bc806c08006b911211480640e5fec015629b06800de026ae40216025ce0023c08013f90101a882f2080085f0031448026121208003c080065502cc808028080363507cc50806c0800761018858801e0800083080011b02a33d0066080075128977080021e3cd4001004c0a400320801c4b025cd88036342a0400120bd29800f00ed928000602a7640018,
  0x804705008fb883200800269007538803a080377f0288e48042080015d1cc47080540802a6d037008806603666c006c061adc000223c1a000101c020001203de0c00002080032904e9448012085a6470000f8804ca533000014080024b00d658809c080034700a5a0804e080119b01437480280ffc24008c0b6384001e04dce000480803e29001c70802233a2b4003613032002f43d8438003204ca8c002e08000b50fcaf883f010045801400800ae500f068808418f2900004081ffa50006a8801e0804b4300138c80600807a4b002364810e333150003606d11c0038080227500e4d4800c078c2c00060a2612d000010806008009a94688f08042080033d0354bc801c08e8bf500006c80021b1ed00012072f44002a183508008a080a805001ebc80d20800805098cc0803636d9b400100831b61000054801a086e4f70000808024034508000a,
  0x3ce6002a60800eb705fb9c802808090530008c4804268b44000120bd774001208001eb00a75880203e78680016b0efbc004e025e3000b60aed04017a0800443070430811e08086410003b4801e080183b1fc8d8802c0a0f40004608000ad080025f06c205001e08013c3001bd8802a019df4001e030b580024080002b0e4de0803c08d084300007880780800a93239f88802c0814ecf0010a0801c0812ddf0019988062081541f002b3480120800557007240809608a695d00001c84500afedc00240aa60c004c0805f5700204c80780800d0f3f072c801a0828cc30007d0811a043b4c0114254614002a080008b0cddc080280820f090013b08030b80b30003e08002410151e4803051fca400a61166b800f808000890a84e8800c0800ed5010960800a0800ddb003114803008007f70b5e9c800608011ab0c92a0801808003351a5650806608012b500107480d8080030100a6a48188062224017e,
  0x800b8d0021e0800c0860b4b0000388006d3b364015613d11000100803b5301e990801aa42564007608045550007b0803e02e4d4001c8ae19c00840808cf3000b1c800e0801951209d588066080486d01a2fc80660e19e0004608031d50183248056131498008e080004310073482101af6dc048c08107ef00213c80023b9d50004208006a16b75ec8046080003d080021d0a79410020300400008235df24004e01e1e0006208004c10048ec80220800641002ef88008142be8000c080352d0797b0801208058c70003d48018089175900005c80e20541c802a609680c500000c805c2a5fe4000404bc5400540805b4b00417c823c0800265008a5c80122becc800b80802da90007c88026080644300562c800c08005ab011a4c800a080015d32a12080060801a2f006a14800c08013f300227480365ec410000e01d1340036080290300beb880660802581065eac817a08004270049b881d4,
  0x803c1f0004f480820801f0101ca88800c080004f4ebca0801a6b0954003c08002d70123f480340f09fc000c88617c00420800bf501545080c60803ae100239480200262b4007208001b12456c0810c0801885001368809e1cf264001207f4c801601560a8002a08007e102a0cc805c05d6bc004e0806a2b006020801008019970273c080061411140068080cca300809c83703ce2bc02d608013ff002028800e8092540018332fbc00120683f800d0080089b1721288006081ed970008f48026080016108e610800a0800c9d02ddec802608005cf006ef080220803a1f0033e4809ca39ecc003608017c90015d8830605471400025c5f58002ac9ae44000c080cabb006844801803ae3400220f4cf8004408002b30d9490805408013af025718805e9d361400240800313cb568c8026080507100fb9880780808509001cb88382080095500a44c80d2771d200020,
  0x30900003c0af008000c576930004824cf60005a080291100237c8026080fb3f0006e0805202d414007854e634002a080602300148880b40807a23012090800e3bfef400344dc31c003608003297ebca082d661a094007230a710009c080010108001fd0ad0e9020a08039a100177c80a269978001940d0e3800360806dc10008a48030196e640058080031d03e49c800208252850000c8803c03c0a0000a5cf2740086080353b030bc0804008054d102e4408014080018d0414b881721f32240074849cc400600800e1d00385481380c36f4f000004812004013c002808007db0885cc804a08000b30355588028081452b00010880e40802149004fe081ac45fbc803b817a018001208002579b2fbc807a66e080001e505cf40048080027700a0ac8004034164002a080d3a5002f58808a02ba04001a8fbf70025c280968000e,
  0x2936c0268080215f009bdc849408072e3000574800a0800bcf1efc4880420800061466d1c800208009fd05c62080960801da506c854807c02b5e400ae08073df01bea0808c044558011808052270034c8800616e78c00140847d910000f48012857300003c080134500605880065efabc0016081f8b90004b0802c0803899000958805805fad8002a085659100009c80260821f19000cc8800c080236b01b5b0808808030a9000780800808219eb000070800a022a6400a2080156713ada8802c08003fd016840803c0801cf30049d88148023d1802540800ce306a3908246080015b161e1c81f801b2a4001008006c50cd17c803e0802ff5005b288016080b0cf000f8480060800089038f4080080804771000b508028091fe000d43897f800580814e610001c8805a09722a700000c8098ab9244015609d3687000008800c08002e3155ba0804c48b77800260801c5503bddc807e064580002e08001df138c9c8012,
  0x55c3c000c080048134c5ec800a0800257ce614880ae08004190800641007d4d002412af5c00f808004fd04d1ec80160800a9900c378805c041ce00034080031302293885ba56fa2c03ea080014b00bb10800c0803e6301dcd8801c08b7211000060801e08028ed0026f4800219cea000360800295006f1c800a08005db02c220801a5c66fc001c0c8094001423c9e4000c080078b055724800a0b7720006ec2fd04002e0820add000348804a55b544005a75016000100800283039e40803203fc64001808214bb000874800a1e27480012080c575003a8c80260811c1d00039880a8080089f0078e88004065eb0000208069b5005ffc805e080099b18c210805608004492c10f4801c081843f00054c80240800cb34cb09c8054080018519515c8084304f1400180605ac000c0f8cdc00300800b65003294806617f340000e5ea5ac000408a61d1000024804201a1d80032,
  0x9fab34005810c71c00060800d8111a9d8802008042230004d8803413ef900096080124703cdec847408023f30168cc81a4071bd400020699d0004c021f48003c31506000120a5dd2900000c800e0809f3b006e608012080116900c18480b210ae9800420800dd30056c48044080090500613c801208007db122168801c0801bd90016b0803e15e474002a080035b1bdb20802441672800be080044309d5cc82de5cd8e0000a04281c001408007d31ef09480060803be30005d8802808024f5020b388084080000d08000253f48010018d697d0006e082aaaf0007b48006070eb800d2080624b00b98c853e08008bd050598801a0803d75000cc4802e080b26d00b688809e08094090037f4808808043e1018a5c80180801183440ab4805c08076df00050c800608003a12ae9788030080214f030208800c70148000160323c400740800095080017502d705005e4ae350003217318c001601a520000e,
  0x80033b004b008168beacd0011a0801c3d006da48078081275b000bac80080801ad50018c4803c0801f4b01a414805808003b306a74c81460887f3b0000588132083e38900006480580802ff906e9f4801a0836749000200801808047830019d0802e08ad0f9000024807809a9bfd00000c801a080176304a0b0801e5c298400b8080047f01ed2c803806f98c005eb69f28001e08000d33ef214802c081cde70002848054080051118b96c801c08016c300819c802a0808cab002370800208113b70000d4805408099fb00be84821c01c3fc021c080246b001f3483ba08004c71336a0815c08000291ce0588030063428005e86d8340026084571f000500807c0477d80030340ed80008078a780028062d18000c19d790006210fd9c001c0e403c0038201094005a08004b117eb10801010f3b00018080038b014040803c080539500193880182b22b8000645e094007e083310000e,
  0x1d4f300008a96dc00048080021d0302b0807e1a1fec00040449ac008c02ec7c00600e314c0034080001d080002f116995001801f1f400320803fbf0019a881f2080480703c304820430be64004c080214f01a58c809c080a5a90007bc807280017800300810c9f0045788156545cc401ca08016250080688064080529d00051080ec080010708002f90510f9001e08005ad038e04802a01ecf8001e0aac4401240800d8b234cb48026080392900ff28800c211300000a24099c004260d7e80066080244d004524806c080286100eb5c807408dee5300005c8148083c869000174808a0840387000168801817d3180108082520d0010088282131c1c0002080020b06bcf0801e080013746b154800c08016ed00281c803608024dd000950800c080094300ed5882b0188778022a0f4bec000a082b2d90006f0803e4d9b4c0022080228704a3108002080044300fc948012080091d01b6088034,
  0x780b4003e136658001208060650042f4800c080089b0d40ec802808001f700adc4814608006a3076150838422ddb800f40787e0002a2ca60c001a04e958000408001c10a9e308012080433300171c80260817d71000460802212a98c00540552cc003e0d7e88003a080232f07a49c803c0800ce301662c808601fac000703d9ce0004a13735400fc0800e9b1314c482e808000711ee0b480780802351005da4800608006a1310df880340800fb30d42208098655150001008173d700069080264c303c00ca08002870800295005af10012080184d000dbc802a083645100016880320800b57a85bc48034080250100879c81389132fc001208048e5004728800607f08c005c113654004e082cb310000588048045a88007c09568810000308006080100f072eac86f808001b1469b7c80220800089133050802c0800c1100f35880160c8afc002486d8dc001408535630001048016,
  0x8001e70f274080e2081fab7000ad4818e0b58e0003c080d32b0087b8860c0800125042590800a080004308000f10ebf1500542fef8c00300850a5900015c80a2080052f1d61f0803008006a103d110805c0802b13004c58801001dcb8000c08001a54b9a2080064b9e04001a0808fb3001520801c08036af0675788048419a4800067cff7400628904f80010080375d00184880060dffd40066c25170001e32589c005608003fd0485d8800a08008dd002d0c807e08171950019f8803c0801af300f420809e35120c004e03df18001c3ea270005a0a30e1900000c8024085f7ef00015c804e0821bb3000a6881e8826838000c083221b000170800a2bd15400b40801b9100e1848014080260b0014d480b40c05ec02220248800088be67d00030080062f022230802442c078007e08d8713000024807e080001311da5080120800139d50d44802a080db4300034880140802c350022108046,
  0x80438b02889c8012080002b08002f5351d8100e00809ce300284080e208007cf00f654802c1e99f4033c0ca05f9000004811e2855d0014608180bb00088c802e194178002611f57c000a0800dc703eda880140d1780002ad23ebc00ae01c4b0004c0800f7f31bca8801e0804c1b0345e480080801999119254801e31c010006008161f900011080280800c5b0015608104734e780022080138b001a34802a0800f4f000f0080a425374802380bcb680102080002b1c8aa4806eb2847800224729ec003808000a30216c480300811eff00097c807c081d71f000444845c08003a9015804810a080148d05f890801c08011c30042d880240394b000021a962c000c561574000c08000952f198c804005a0e4003e0808495003f20805808096d30026d0803612e5a40030086ca5d00003c80120808f230005408014084722d000128804208069c10095e480420801393004b50804808005fb02f7808060,
  0x30351c013808020e3019d34855808002330095f480de08004fd456618803208016550076848030512684002408008e1013f948036080061730c200800c1501a800821b185400a2035a600002080052f1cc01c8024127ec4003c08002ef00db4c8012080078d03b938804027ba4800328b226c003c081348d0002a4801201b238000401a970002608008050f0124800a0417f000e403c7f8017608009710acb7481c2067238004014e878005a05493c01b2bff0000240080526d000380800408000710800527025f69001eb54814000c080013308007ed00b9ad0038c15aac00540800d1f0025ac81aa0312b8000a08e0bc006e0810e7f00048880e808002e327e6588128038d580028d8ae4800485f386800ae081c2170014f480062e3ce0001208005930329f48072041238000208032cb00077c8024c15fac0028080293f04caf4800c,
  0x3d2e6400ec04868c0606080003b040ab0804608005810064148030080016702fe14805002396c0024080077900ac3c80180800a215a9b24805208d9a59000078800808004b10294388022062c7c005a2939a00024080087119daa88048100008b233fe880f21cfd84001208001c10e1500800a0829cc300021c805a080060d003408806c080ca370058e080863feac4000c08041ef0019248010b7d7ac006604ccb0068429e48801940bf2a00018080ffd900061080360801ecb00550c805a1f34b000160801b4f00a494802608006559daa3880421da634009a019b600048c32250009008001b13096f0804208000bf2147ac80080800ffb0270f4800a02275800241000017c513008006722fc4000e08024b5004c28800a90e7e4004a0800209358cd0802a04bc14004009f6cc00200e5dbc00b40800e7d14116c80fa080007f0cbac080300a6f200186,
  0x8189cb0003248326029ac80262080316102124c81945db2ac00b40804fdb000de4801208050d50272e0802808000a7080016f029e51008c1ec4b8003a0801eef01d094809205806000640800fbb00b2f881d4a03bf00014026a28000a08000df046c2c801a24230000f008004cd5413a0800a1559c400a22f7c1800620b905400160803209000708802c1a9480002808c1f000720d18ec0174080026b71ed6483f2020a80004808022bd000ef080420800a7b016acc800c111b740076080009702fad8811a08000ef0194c480c2080125f003a9080067deb64006c08002411c8b9c8042164a98013e083cf7f0005fc801c0800a7f07103480027ce41000707821300060037b90001408030e5001c488054080014b0174a0803a0805c4700033c800604a3a0002a080020b03663c800828b7e40004768c3c00320804aef00869080c6019bf400e8,
  0x800061096a088006080020b013674801465086c002208008590021f080a2165e4c004a0805827028828800a0b943c019e097d28012e90664400120429b80064080142f069180804408056230058e880160802263010b24805a0846c9f000108806601a214019e29a2d00108080357100810083ae080028300cd748026049a0800ba0813ef100113c801e080caed000e988018085e451000038806c310a600012067e2c001e080c3ad00764080dc18a848016e08007bb047d6c8126046620001a61f12400220825a4700019880020804bbb01a4dc80164adf180048080020900d2d88032081caff0000ec80a835b2bc003a0800a9f216600803008490a30000608038080057701dd108060023a50005288d64c001e1003500002045a3c00463681000068084e1af0001d0805a020104007814c974005a366b0800641505100036,
  0x8018d11c523480de08116f5000f90803808025b1007760804e0bd04401b40800dab0fef1c815e088ab81000020807e081a0ff00076c804e08009e3172c48800c0809a1b003430808e0354cc00960800dcd001de8803c0cf750019a309ca403b2058c38001e0802c2f02264480380813a3f0001dc804203cfc8002202c4b4003808087cb0008d48054763e7c003a223128001e08011d13feebc8012081412b0005288014049ed000180800283007220803a1a26bc003e2275f0002208000a77242e4802c021c34002808a5d51000024801e2eda4800560275bc000406f69c00a810fcd400a20800dd3001f8080fc0800463c5a2e880a4130fc0005e7e84cc00da064370016c020b0800ec1668e00436019bb400385aa09400120ebba0002eafd6ac005c306f4c0004639f24000e080130d0317c88040,
  0x8013c3109bac803c57da0c000a0802b4f07a7f0801a080274d0042f4801c09322dd00000c800e0801669013558800c89c530001206d15c000a9df2a800088128d8001e31f54c000c08164a70000bc805a05ad00004801c79000402c42700312080006108000ad07548d0026080004317578080d80280300036080b62f00016c803408a0d5f00009c803c0819f390000fc80c60800dc9003fd8807a0800c41653d8c80040800ceb00a6ec80985eb5b4001e08009a901abd0801e082efaf000154800a08017d51881c0800e5feef404a2080003d080006d03c1e1015608003f56e144482d804a024003a080044f037110803808012c10042a08006080027703dd9c808e92e638000220df3400223c28b0003c01f1e80056814d6c003a080769f0018488056081b52f00146c80160800eb9013ec0802cc01e8800120801d4b00eaf480520dd520000e0e4cac003cc92b840040,
  0x8005bf008dc0807e08002ab080035b01635d000201e8c0003c0805e45009f888012080681101760c803c08014cb33673c807016173c0026080055100b0008042,
]

theorem S0 : RSFrame.seg 52065360000000 52065360996772 0x410400000110500114000114100000414514014415515105544105555105055554545555545145144145555545545555555155115554145555555545154555555545555555555555555555555555545555555555555555555555555555555555555555555155555555555545555155555155555555555555555555555555555555555555555555155555555555555155555555555545155555555555555555555555545555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065359991808 0x0 D0 7555 = true := by decide +kernel

theorem F : RSFrame.finOK 52065360000000 52065361000000 52065360996772 0x410400000110500114000114100000414514014415515105544105555105055554545555545145144145555545545555555155115554145555555545154555555545555555555555555555555555545555555555555555555555555555555555555555555155555555555545555155555155555555555555555555555555555555555555555555155555555555555155555555555545155555555555555555555555545555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065360 * 1000000 ≤ n → n < 52065361 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065360000000 52065359991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065360 <= b) (hhi : b < 52065361) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065360 52065361 RSData.cov b hb hlo hhi
