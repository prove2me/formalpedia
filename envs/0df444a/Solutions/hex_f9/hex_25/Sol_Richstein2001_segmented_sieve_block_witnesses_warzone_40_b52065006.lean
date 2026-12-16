-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065006
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:13:57.40553+00:00
-- url     : https://prove2.me/submissions/a43953de-ed0f-4c7e-97d6-83e1037a9dc0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065006. Every even n in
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
  0x49ff8006208003fb84609480520527d00036083215f000684801eae6678005601d93c014a02a7a805c203ede4001405f3e4001804ce7c00940800dd502d03c802a08007450346b0801e02a57c0032080078b0708b0818401bdc8005a83430c004807143c000c15458400140801a030009dc80420800ef95305c0800a0231cc0014435044004e0801ba7000db8800418ed60003e31ae6c003602d6f8000a084ce670000548018082cd9b000bac8092885dd0020e080161503a64482300804c6700ac34847409f2fc0088080013700e6dc802c0a06b400a8080668900eec4806076a24c002808031ff010074802001a6bc0022abf4e000300802113145680801208003350958bc8026080637f01d1d0800c080044f06db288034080009d64d6708020cf62b000220545ac0066065f4000a20800269080026b0206c51602,
  0x155b64001010b90c007208099cb000660801e42777c003008046d50267b48012019c200074062b780064d16f7000264f7ccc001019e9e4005a08919000320802ff90005bc8064081c045000414803e043a0800d2080079f002d8c813608000c708002230351d900de0801fb500b994804e08001375811008618080075500e1f0802c08002690171e8800402709000060804c150014c480123e48400038080017500e77080660bd254001e080dd39001bf8803c01a4500046080c6cb0040ec80020803a03003040804608422b30000e4800822757c010e08005ab00c00880840817821000800803a01aa5400260802ff5005240803c0843cf70004188048108218000c08000a7039b60808a08816c00280800059080008305ea4d002608008cb0420b08004080030100b9b880500553d800a00801159010ed880440532000054682c7800040803bb7000b10801a9e9b4c0082,
  0x7c2f0001e0808ebd00054c8030080017512bc0480260806c35005f98800605b924005808027c501cd34807e02b95000200800fb305f0508028080034700c3008054030d08001a09f8bc0064080fac004e1ae4400042080316d025e84801a2a956803e20d167c02e203168000060800a9309d1f4801e080b1bf000768802a1ba7c40032082677700028080360800bb7019724802e08000b301d538805a0af53c005c0800329008f9c808e01b9f0001808022a3011a00808408018d702d9d88062082fa3b00007c80240808a790119148036080068301af8080540800bcf1847d88156046ffc000a08017f5011f8880aa080013901181c803092a76c002e27ff18007e094f99b00000c8014022b1c06300801b8304717c800671aa28001c0837ab70000c0801e122784003c0802e39000864807e08c6d0006e08004c728eaf480460800125080015d080bf900ae080e90b0013448014,
  0x800b5d01f57c804805622400460805d3d01dec880da508afc00ca080016f31a82080801b5da0007cda53c800122cea0400780800b930019ec80020b5cd0002408005fb0ca288801822a31800c4020490022aa55c2c04f039cc9c000e080151f013340806a080da0500147c800c0800a3d15bbd48026080a5c10014f880287cbe58000c080368f045f60801282806c001ac1c888001808a0855000038800c0802149006e00818025ff00010805f110003c080048b04ea18804002b068000640b63c002a1b78a80018167ec8001e086654b0001448056808b8000ca296dcc00800801bd7003ee4821a0805d790003a8802408166c1001b90800607146c003c0800dd30022ec80f208000831ec09880b2080384b06f7d4831401aa7400961bd5d001920dd75c01087d19bc001e99356000180800b4705e7f08040,
  0x508da8000c0800fef1da10080940804f6301b888802a095c7c002003e7940030081da7d00062c8036080c2ff0071a88076051f6c01e628ecc004800811a1f0003c0803c080031d4c53d8803c499170000e03187400240647bc0004080531500051c8008082a4ed00059c80820800dff375b1080140af78a50000088046192054006e07f3c000281392900012080139f00c8dc80c0080259300b3dc806e080049d00e930801c0499f8011a1e237c007a7da5b0006460a2a8000e1eff7c0006049ba0002808002570800469012871002c084d0b100027880060800c770161e4802e0388b000320800c8312749c8084080d8550042bc803c0801e8f1477dc862a080bfb9000938809a08054f70163a48024dc33a40012a1cc88004a08040eb00979480b208000590b61c0800e0800959d590f4801202978000f67d4e2c000609f1a80028080007f02daf8801a,
  0x80067f6a2c008002024fbc00946b538c001e08011270c9b5883e00803ca702f97884a801a778010a08ce4c003a080471700570080ae05d8ac004e038748000208009eb0565e480340d608c0026373c10000c080004f44e8e88018039a880054cea3a00028aa6010001a5751c400540804f8703ce44802a0801a6b007960801e08665f500002c801e07d73800d00ca278000c028b30007831e9c0001e082d7e700036c800608005bf076368801e08004693171e4816231984800f00928f8020c0801079049a80805e084eb810000fc832a1c401000205484d0000418f7f800c00531d80008080024b080046901b6b9006a01a2ec0026080015b01ded8803c0c4100004e055424001e08010a5102bd8801e01deac0046080132702bf2080020800e717245dc8010401de4012c01ac0400b064727c0036,
  0x80970f008f5880240801a7b0009308026080089b140fd4804e022fd800760803bad01893c805c09ebf4700001480226c9660009c0cf288001ea5918c007a0813a69002f18803c080050bc2a580800608000a3038d648006405158004e0802ec300056c813802656c00420d7618001607e8dc0002027008002ecb747400680811e7300043c80820800b930a546880e002eaf8037e0356fc02aa080f74f000d0881040c84200022080015b079e9c806808010933565b4801cda343c001e080048b00ead8800c080696501d7c0801e0804c7300332480bc09ba13b0000148096081d5670000a0800c0e0828010c04713000621dcd440022210df8000c0805abb002f10801408026050096f8803a081101d00033c801e0807e7100253880380800cb9002e5880280813381000af880320441ac00167e31c8000c080006b08000b3067831002608013c301651c800c08009fd4e4a5c8076,
  0x4934ec002e02d8400060080017b037f8080440831e0b00038880420e2dbc01080219ec00100ec6ac0024176124000e0803a2b00f160800c08b808001c08230d50001b0805ac83fdc001e0803aa903d02080542b23a800200853dc1000298806a83133c004e423c78009c0801b6b1414b0816803ce4000a808de10048808006d311ae6081ec08341290000588010080015101f338806202746c0016080144d0026e880723af17c004ac13480003608004550057c4807008053f5002ebc80440808f4500040c8028080088324d734801435371c00c608f4f800dc02a210001208019990008f4801457948400647ff3bc0018080e6d50065dc803804b97c006608004690171b081248120e801989f6f78053008004bd01422880be082260d000204800e454d00001608006f700acec801a080003b08001a503c0a10052b952240042,
  0x1184d0001e08008f9003cfc80320805da3001e10809c0800115029b78803c902d8000720804045032c84802808023a7000f9c801808002f9059afc800208003e5066f68801c0805e8b027de0803c080153d00a7888030080003b94333880080810f7900032880728fd85c0100080348b00315c803e07b778045624087402825165680064b318a0003c08002ef041358808408001610bd36080c20806d7300086c80d808077e900046c804e080150b005ef0801c08004930f0258801808004bd025638804a0814e0d00021480a01b018c0024080001d0800151211e6d0006080e6ef0003c0800c0808e15000678801a0818f6d000e44800a080b21f0003608020026660002888f770006c08012b900163880cc0ea4e002900804879000bc083d808a530000a08001eb7fdf1c8042080f4df00013880140906b3d000010801608165b30000b4802001bac40010b8f55400540800853010b2480b40888835000084803c46e8c40050,
  0x6d2ff800280802a5f00d03880b408000e50518a0801e080002f3a0e0c80087a0cec00120817b870005b080480818251001360800a08012fd233bec8032080c137007f5880463be23c0068080346d0060ec8006080009508000a7022881000c0803b39000698800c08530e900031080227948140066082b06d000b40802c0b6848009c08001c104fb5082ce04a304022808073c90005648090688cd400bad8225000440801f4b010538800c04367000760801c33034e6c80360801727001098804e048d8c002a0803bb9003558803c08016db1ae11080200802e37001390802408002cf006a188064080061700528081e0031ec000140800f67003278808a0801ddb015164803c080326b00163480de08093c70009b0800c03be78055007495801820805d95005d8c802a1192c0001c0dc8d800b00818bd50008188046080094315434480120803fe900694880b408002e70140d080020809eb30089fc80221933f8003c,
  0x801b3b0047ec8016080131904b25880122af1ec00f2da1dd0000c0811b150000f88048080b5df0027e8800a0801f010102b4803613dfe800186bfa1800200c8be8002808001cd00f468800874930800160800a81019dc480a4083b7a700010c80460801c45019f98802c08064c700cfa0802408024cb06828880a20800c112fa1ac807c085bf67000144818208000250fe03880840800bb700e5f086820813c0d000aec801a080025105ccf8801e080358f00688c800408001b100defc8024b59bfc003008051f50157bc80480800a610f332480500807e0500354480420845efb000208801c16ca4000380242b0000a040794004456e09c00522e74f00008080043f005300805801df1000120806c5f00723c801e52f9b0005a08002a58fd174808408005110047f4802608004cd01a588809008001c9013b88828603ca5c02ca2fddc800f20ec4f40364be722c0006080059f6afb90802c,
  0x80003d08001a52970c100660a3be400060b37d800e60801a21056674800c2a8f1400542dde74001c6d3aac003208001b103e5c08006080358100a00c80280801e0b006d448002083b73d000320810e063ac40054557ee400060800371055cd0800c18c80800060800a390539b480367a2c0000601de7c000fc07d9d8007208007db00595c876c081129100348c80720398e8002008004e100a5c8800c080010102cd1080061e64fc0004d326cc0026084be6300019080180803b110007c0803a08096e5001d04804808057d1030ccc8086080092304e730801e0dc98400ba0816ab90004008024080052f420a18800408011c50369908036080047f0205ec8018080749b0001ec8012164310000c08003a100685880300801ef70019c88084080008908001990d44f100480800b1b785ee0829c08002e706161880120809a4b0003d48058d599e4003608000c708000fb02bc0904ca24b1ec0046081afe30011288032,
  0x815edb00082080160800551080080f003b3500566f9ea8008273c71c0366080badd007518808c01c8a000529372cc00c226c4c800821245cc000604f8a8006608011e71aca54802615d0100030080089b373670801042a830000808000130daf80804608009492cb89c80ec0803dcf0008cc831208002c5d6cd9880300814e2d002a288154080048b012e10818e07e0a4001608004cf00f408801e18615c00fc0802db300273c800e08000e50234f8801e0993b8b00001c800608023b1006050804c2db5680030080033b06fa98803e0800aa900481c807008096c100152480320801741002ed881203e88e8001208702b30000348024079f0c00587aa0b4006608001a3053310803223f1dc00be8eb5d0009602919c035a758430036c08000590cb7a880de08001cf439194803c08002bd08003730209f5003689b3c800681bd22800181be7680010080051b00c2b8800c,
  0x52f7e400160801bd7184458805006a928000c080010d08003a1025401003a083e1050004ec801e0800f070069f0813408031b1016a4881ce057f940120080254300262480225e381800b433daa000800805585000e60801686d30c005a5bf98000f66f8d84025e08000ad094c3881aa080018d00f744803e0800679007298800c56f7b000780800c2f007c00800a0f91bc000e08054530004d0803c0b42c80034080041b28d610804a6e2154002809587e300000c803c557a9c00c20814add00095082040326d8012008090b90019d8804e0800a990047cc803063aabc001608000ad018060801826eb3000180800e1d14a9c080542b4d18006c080017b18024080fc7c84380024080013301458080c2080027734dffc805a12c1d80030085d6b900002882ca08003a9244f0c80464cb588019a08073df01c604801c080035f00969c803c0800b8d00221480420807e670007e08020,
  0x1687fc000c080144d0a1b1c801208001c917a2d88036701fcc0196975fc0006e4ec98c0310071fdc018808b70c00a02bf9d4001808004250f1bcc800601f578005653aa0c017221b448001209ce1c000e080beb1000128801e1695dc000c06c9640012080015d020bf080940800bc300520880200637a8000abf6934001a229940009a0622ec0008080090545f074827a080046900505880a80804b43008a1880a222b48c000e998be8007e0830b4d000554810c0a0e3c036c08007e1016c8c8014029bc4000615296800060814c1d0028b4802a15e6d8000a081b1490000fc800c4b28d400aa05d878001201d8c4008e08020c5002298809002b9380054080756b0085b08056080a907007dd4800c0803ea103d07c8190080034705b644837a13bfc8001c114840004a5982140024,
  0x80baa1000b4c804a08022250149e0800c0f5be8001e080618b00171480460d2fc0006008020e30a488080200800eb70f4f408046080380b000714806208000f10426d080de1872c4002a244ba000721e6cdc00366e3a5001ae06473400020802e3f000890807c08000df047238801e08003df080044f00939d000208008ef001b58809a08005d1603f3c8030d713e4003203e20000880eb8900024081a2f30001c8808008024df001958833605df1402ee08026690157a08240080055701b260802a080746b00050c801c3977f400720802263000bd0806c0800b150128288014a6e83000702bdcd00032080f0f700286c80100892740036246f6000d2080283d00156c8018087804001408000e9080010724fd0d00280ab59400180806e81007dc48008061fe400344216bc00a20fa428004254900c002ab952f0016e08030ef0012cc800eb6ec180042,
  0x811a55000f48800c3f1a40001e0b4dec0012b89320004408008a5001b08809408009f70b74508098023c80002a07a1ec0010066f0c001e0731700042080314b00411c80080253cc0088080003b3b0724806608000e91748a080a21d810400b01c7fbc0034790f2c004e080545f000d08806813d2180012be409c001801a7a400c422304400f82ce03c01cc0801d9f011b1481a00802e5701de24841a03649000600800f290093d0805e08011fb00db84800e46fbc8000a22bb1c002008000c7080038f05d8cd0022111ba000500800f67014cc0800a0801ad51ec5ac80300753fc003808001cf01267c8088128cf4005a033d9800080800f07177e1880280842127000288802401cb90007a08001a5040844804e0801855004ca08022081b6c7001c44804e0801a891e6180801451254800360854e7d00016c80e20800c250a3bd8853a,
  0xeda6000c4025f38001e09e685d00000c800e080269b0046c0803c10eba8004208000df02cd74801cb4c7440044080afb700026c80900801741001244802208003d71807208018893c1000f2b90a2c00060800305005f0080049f0348000e4ed53400480809b1d00053c801e0800241422b1080301398100066080d2e30006a480281203cc0018080321707b60c800e47dd78001008039290194b88014081548b001a00807e0838e1b0006f4808a0804253001bb080280800065132a2081102d4880003c0819b2f000898803c08008cb36f830801c0dbb88000208029e30040248028d404cc003e0344c8005a082166d0001ac808a7385c0002a14ad940066082475d0000e080060807ea70018c4809a1396e000c8080006b17495082e8080075503ec00836ca266b8002e0568ec011c080006d08d63480fa080440b000c60801e080028d006c9c80920802ccf0044c08034,
  0x80164500fd888012041a140018080e9030020b4803c0803901000f4c8018080023b08002d700f94500480807885001144800a1da498000c0f2e80002008085630001c0801c18de48013808000b50375a8812653b224039e40bd1000065de74c001208011634398a08016080667300693c804a080004308001336b6fe1001008006fb61ad00806c0801c73000df8821808002ef040fe88010080015d00f8e88062080006708002c514f0e50018069efc001c2126f40018082192f0000cc800e112d60005408100800300808acd007be8818401c59000020803a67014e24800c2eaabc0006084622f000058804608023830802d4802a08001390800251028c0900e088bc58002808013690098888042111bc4001e0800d0f233598803e080bafd004aa480c403f9fc000cc20754000201fb9800280800af117a288804208016690017f485ca08010a505ae10811a08006a327b304801a02bfa8008407a0800030,
  0x71361800e8080020900eda8800c080085dd5ee80812808187210015d08078081f3cf00044081800800923009040826808039bf00c6f0840a7f1024008a0800e09114608800a08057d300972c803e0f4798001677169c00540807a2700593480207c153c000a0800a679349508062080a729001924804c080187d00156c801808031db0011f480380c55393000004806a08044650003c08066084b0fb00011480200b2694006c080051b0e0e3c806c25e1e4002208057ef00fe40803604a07c007a0800f43001d6081061c737c006008005abb0b44c803c0800107031824801a415918006c08041e70018d0801c0800281008e0880320818ba10006f4805402ad6c00ee789db004ac08052430005f8805208205bd0003fc8030048c6c005608010fd03a988806cc148d0002e0502d4004208002ab01ba50818603491400c2080bed90034608040080df85000ae080d401a848003c01a20000e4,
  0x80044f6cfd8080480800083080013d04335101f20812ea70012b4825e080011908002ef04b6f1002404198800e00800c73005df880120829f3300049480104bd71c004202e980001807b270002a0801b730014dc8002080fd51000158802a08128d70000d4801e1ed4480058080040f006528803e096c00900002c80540dd6140084080835100e54c8058789abc008c080399104396c8078082b5c002208a38f7000090809224ba7403e4020264000408046b101e684801e2795a000200802b3f02eea080180a19f5500001080280fbe20001e1586c4007e087f919000078830202644401240a8114016e080735b00ffc0801a0285f4000a080bfad003fa8803808031c301e488800409ca800024042b58003e05bab4002429f53c002203b6d0002408016f90010c88038031bb80006080002f0a247c803a0326e8005a0800241013dac803808008f90c87f48036,
  0x80059304b7088026081d7a300025c802408047b1022f3c800a6ced90000611d0b4002602f42800160804a5d00038480ea0800f170149e8807e0812c6b000924800c0818af700078c8042263340001808000a30800251016c5100840303780030080252710fd588048093f729000018804e080230b003a14800c0945e9500000c80120800445020040801a021d8400d69efd6002365961bc00f6031c4800f60800a3900ae4c80760801cf90044d0800c080007108000ad05bd89008a0801ca3009dd481140801c270cd374801e08040250013e0804e082b66300014481161f4258006cd0b70000fa08069a300cdec800e0800d8502cc5080841f1938000a433fbc004208106930000f0802a2227a400a208017d5014b0880440c24b0002acd2494002e080dde700078080ae054a8c008014d4cc004c0823917000a74805c080405d008da48054049a1400040d1a84002a08004fd38f13080a8,
  0x8030df0210cc800804bf140066a5566000066b468c002a080098f01b800800a0839a25000384811c08044a100539c808a094d6000100802beb03618080840856035000078801408194bd001e508076081604b0001bc8068087554010e6a424801f2082c94700071c80820800305014910821e0801b3703a3c48148080fc65000c6c80900800067080017f046315009c080005908000e90aad0d0180080130d0142ec80300800107080033b083c654020080679100223c81080805dc700836c802a0355e800360800dfd00d40c801e0880351000040801008000a304dee0805a0813f19000294808402cd3c00120800295085d40802c0f8428000a080ef630015fc80360800b1105cfe8801a03601c00040800ed115473480ce0800fa72082b08042080548f0029cc80904d4ddc001e08023290069d0842c563278001210a20c0138080202d000e1480e46ba7c4001219a42800cc0805d410005c081c803a5b0002a0e3e540082,
  0x2a45c004e53dc7800421c3e0c000e6c1f48000c98e1e0001008000b308c280801e08038d5059c04806208141830008808040038a00003c08002dd625b188012512d54001401d204000408001df027bc4800808026830224ec8012250d000022080448f00276c83020b4698023a02b30c01da08002e7085690810e080121f05fa94804c094fef300000c8006080246b05523080200801343009f70805a1d212c002e0802e9302718080a408576800a615caec003803ff4c001c0800dab006684801e321588001e080030500e8a4804208002870beb48800e07dddc0034c18f6c0158081297d00086c80280800b6500177c813808021af000ce482ac0806fe900174c81a408005f3246c5481da080006b08002bd026401001a081343500106480120803cd100ce48800655b71c0016080000b08001153f723100683d9360004237e164000c080014b02d9348042080026900da808022,
  0x802b4b00063c807a5cd698004608003cb0072548018082a5f90005ac80420800761013ea8801e4503cc005017c4340006060130004006c870001802a24002640802c9f026a48834808005b304e7c881563a9fec009e9b70800004967d5800141002d0001e18091c001e03468800280803401040ed880260e431c006c0ff4c400124b98c000040800283009f788062114464000a0800515027060800e0802bf300738481000204cc00141932dc0012080027700b468802e080048b008f6480440809da5000f4480de080043f02d32880300df9b8006641b2c4004e080178d000d9080301dbe1000340846ea70000d8802402208000ba122dcc038c1c4ca4001608c5519000048806e08081af0002a4805e080f2ef0065108054082bde70001f88002080025100ce24815009256d1000014839a38cd3000d80201000006,
  0x919a35000010807c08506750000a881140800481438750853cbd5e28012c0801f1b02b220806a080017b01c584800808024f70006ac803474a144002a08009fd0105c080321a08ac0102080074f153d5881a42ff35000340805ddd001488803c0beb30001232dda4006e08075910009108016d765ec001ad2cfb000408d5670015e080008b0800097d673a5001c03843c0054081534005a08001af0189008122080222100dbbc84b00803143003cc480040823f1d00039c802a08012d1006900801807e750005619fa1400360800b890d5b68802e18ae0c001e080004903c1e0803608000a70459548062024e3000062c30a40016aeb0280036080079d00aa94804e080329f04893080200800b5100349080641000107038238807eb66bec001e0fa9b00026024974002a0800c11004b508058080003d624360809008000c1626a00801a0ccc340214b9bdc4000c,
  0x801837029cb881fa0805cbf002f0c826840d18402be077bf800440800c7312b8308072083d6e500007c804e11d830000c5845e80064081131d001d70801a0808a190015f4802a0a4f96b0000088042082c77300007480220801b41000de08024284568002a25c074002a2ed0d00030080031d01167080200802b2701b7d08060080013300d2708048104c8000b265befc0326080030505c2308036cd02c4000a080035b02871080143a7038009a0800745a7712c802608000e906e348826a08009e30051dc81740802a9703de8c81741b12ec000a080890900fb10801a08000e94216e48082080006508001cd137779006012f1c80146080042500fd84807c08075a700252c801e0211080032371e940012080051547aaf080064aef5400340808819011b5c8068080136901466c802208002a110d7a8801808003df0205c8800c08ecaf1000060802401e61800540bca300018408fc00038,
  0x1a3fd80282080086909f74c8190304fa40026087c1cf000028800408042970371d08014080121f007bf880280803565013908809e10d564000a08047c30059e880060913ec0014c6edf400602d446c00220800c9d037950802a06b094003208000d301484880169ee524008a0800565074a18809008a501700004880240800167063ab0805002b610002202b2240024047d24005aa8bb50000e7ae79c00b20804ea1007b30805608115ff000134805208001910825008242096b01300002c8070063d44029408010393fa5fc82e8041964001a08ed50001608059bd0065dc80120385e0000c08000c50800251015499001e0800b5d0801fc80081bc844001808048f701001c80180871b4001608000e301a31080140801b0500327880360e1b7401020809017003628802a0851d09000034807806542c001c0801b6b0476dc81140810799003d14808c0802fdd0577948082,
  0x800fa30f584c80ca08014450016088158113a0800820800065096774809c080134f0f13ec81680800bc31040dc800c0806a7502094c8026080296f000848800cadb48000c0021b00001212d084004c42ac8c0038026ecc0058391f8c001a0ec750002a0800a21006194801e08022090415a08036083e34003a37e780032a12773400b00f434c00240803d2d00055c801c062a9c002a87f19800680804d33008828800c0e3ad0003456c028002608002390d55fc82ce08006cd69594082e8047fd0001ab2139c00885a3684001404d1c400180254fc000c0734ec0076081d04d000270802405faa800321c7804001008005510805d4800e66461800820866119000024804242bee00014080006708003550716d90028080480b000f7880320270ec01c008008270049148092121d20004e22084c031e,
  0x662040092080a22f001b0880461b03b4004e5709f000ea0859b9f000084819a08001eb0fabf8800a08003b373ccbc80b48243ac0044080010d0e5e5c80541d9464002213654800c008031b100313880200804847019778800c123aa00042080002f08b75480a2080a5cb00dc8883ae0803229011f3c80e408002398b4b6c800608536e10001d88082080067903675c802a080d8670002d08030080332b030810800208001a3112eac801e22cbd00034bbd6880080078208000a080512500713480442b978400a25c6278001608143d70002f480480370bc00240823a59000a8c8066789d38020a1d80a4015c03db9c002008062d5015244803608001df024aa0813008002ef953c4082120809929000a04802e08010510324c080960b8e5400a212bb5000180804549000720801e080b4b5000264803809165400f03d4d5c0018042c8c0042080933d0006e0808a,
  0x800c5b00192c800608027c50009c0803c02d0180036080189b04c4f480745f32f4000608000fb080026908e5f9003004adc8000ac6c5c40356080013908006fb0164a90052432b1c00240800445023ab4802c01e5cc00180817d8900121c801808028bb0c2a148012080007f2d8480804e25e28c0042080063d0035e0849004df400080103c400022093ebd700000c800e3079a0005a02a8cc002402ccd4000a080025100fb70800e08024dd002564808ebe723800840800d814ab8f0800608355990000cc808c08d91c002e080346d055cb082ba080010d7fbf7c809c03e62c0046080275509808880f608797bd000054800e080a243002ed0800a083064f00006c802a080010d29ec08808c0804ce100aaf0802208006852fb17c80b0ae24140040022b6c005a23869800aa08002410069bc818a080ddbf00015080200823c510007d080b80846bc500006080baa97ff400080aec340010,
  0xaa8f2900000c8018080002f09b7848020bb56d4002a0748f001060857061000054803808000df435db4802a0800dcd0124408124082f47f000378805a235a9400ae0805a3b001e18803c0800b6f09bf108018281c4000240ce148005c080016f00b2c0803003fbe000366918dc0064094c7950000248024080013307190480020806a7b0015e0813e1173c400dc08003fb003edc83a42294440148081b4af001bfc802008058bd000e2480121264d0000cb86e88004e08f44dd00002c80a0092d81900000c806033306c00081fa5ac010608002b3006660802c0804fa9002888801008049ab00f1f88060080037700430880025fcc5c00766b26c800d201a9640080081023d00506c8108494b4c00d208001c102b4e081144f0258001608008bf14dc3c8138080229d000aa4814008010870d23ec8046083808f0000908300b73630006e0803ee1000884801c0803835008ab48078,
  0x8101230002a080440381580076080013d163824800c101db40048501eac003e2589580102c8312c0250080470f0056ac8074312a0402160800a673b9cb080baae9fac000a0bc958000e0800b6f5ef3c4801e08006df02da30804202ee6400180800eb1000f5c80a00844ec001a080271704319880cc08018d91b8c9080d084e3700204292c08000c08260f30004b080300808cad003210801a0800bf50dd83c801008021350010a480081f54f4001044cacc0012065148003008005bf031308805a084ac9b00003c80aa045380000c08494f50001a880660800595078ca4814805417401a608002dd02eb4081680800859164c9081f210085c0240131f5400f67a7820001028000038c2f8080480800fa7367230804e080704f00927c8032559d300016080269f04dfdc806c027ccc007204e0a80012080033d00d2e48044080121f00e63c8004,
  0x77ad680012080022d080028d02c9ad000210c4900070080240b0d3cb082426ed6bc00300800061171a24827408018b9054354803c05fd54014003b75c00ca2000005362ad8823c028c400066095cd4012a080074f01ea20808431b858000808ff7800160619d4001803759c000206e9380016080026500a734802007a624001c6da2d4000211a380001214ec9400160800a75039ab080d80801aad00bb80813a135584042a08135e9003e588050081dbfd0001b88018080048b00f338809464a1c000066dbd2c0032418fd0004808009e30017c08054086bbdb00006880882bcde8000e080015d04cf8480040800745037af4801a0801d39001570802e2c97b4002608006fd08aba882d0080083f019738809608002ef005674802e04bc60003c0318d80006083f5db000474800c08000f101968c80120806da50032a080a20803b39010d94801e,
  0x1987402f21d515802bebdaa7c00680805897018cd4802a0800853004678804808b0d590000888028080089f0f217880140801d8701c040801609fcfc00060573780012080624b0005f480248af6fc001a022718001e100004704e4e480c60807441001120800c0805713005cf880660921025000044800c0f013c00040808a410017dc800c0800407d5d644800208004439d5380800c08001af0a5418809608e3c7700001c81d408008151384fc83e80800be9044904809e0801741000b1880ea0800ce304a10480ba08006f100f640803c0675e8013e080028702212c800a8217d80048aacaa800a80800abd041568804894b498005c17cab0001c0802f57005118803208000ef014384801808b86c900001c802e0800cc7001428800c080008b026eb08024080025701b048802a08077b9009d44805408076c3001d1c80060304800018080689900153080b0a29d100078080037708008f50046010022080885100b1548012,
  0xb2b8ac010a30f070005e083cc8b000234815e3c2e8800c4080534b01059080800800a63009df08220155730033e080031d8a430c80c007cb4400ba08422690000a0801c08018550013f88024081a453000360807219872c00320ca4980034080003d08002e315da110086080003b1c013c804209772000460fed6c003c08021dd001d4c8084d24d7c00a2adf2b0001e08010690e1cb4807408109b70001cc803c5b02d4002298d1500080179a500006080645d00227c807c08062a5000f2480960811395000540809e0807f1900eeac80460825f81000078800c1f7ee000c63ab81c005a0800761d6bd20804a1c223c000a542448005a08001f700ca8c8012538ce000960819dc900026480600854a2100005481aa3a6f200090080028308005770057c10074080004908002a104f419000a080048b07413c803277c7a000100813d810003c0806e082714900026c80ae788068019e,
  0x80013d013c2c805a080028d07f080800e0800095034324812c04574c0286080007f532500833c1dea28010a0b9264001c07d43c002006611c007e44750000220800c9503c954800803f0f4001e08004e105d59080060801ebb0c107c8048080a3400d0080094d0031a48006497f8800240803805023be081580802beb051c50801008011d72aa17080500800335006310801c081cec70012788006080732b00e5d4801a08000250955d8800c02b060001c022f3800a208038e30044f483b6068618000c0833b23000160818a080025f08006cd0074ad017c08007735203e4827a0801db7028fe080f8082bce500091080044ba4e800120805a5b00d98c804406f7ac002817cc94002654a16000882c87d0001e0801da505be6c801e0800d55004698800808400030004288042bf7a5400640e3afc00320f2d68002a0803d2105b87480340319ec00b0069634004c,
  0x8177dd00018c800205ab9000660815d450010e4822608774fd000138845c0816e41001c80800c080015d92c59880180e0ec8002c74daa0000c080568300e218804808084800120860cef000064801e6d238800180c2f98004c05235000508b385000660299e4000ab6b71000080800f07004880800a52533c0066080e507004b60803873d350001e08023b103af64829a08086b70091c080dc080c3d1003ac882f60830dff00020c82c40806b23009e84802808003cb0048e480120800599056760806e08005118f774c80660800a6f0745b8801601dfdc008408003fb7c557c807229fee000240d19b80090c3ed7800e0204688001c080000dbe6e00806e09c824002a0899f0001e2a2a44000a080037300828080201091c000104f5f6000d208009e301ed5c800ea24de0005e0800049583bcc805608ca5e30000588088763ba8005a,
  0x802467014054821a0814441001428806206f7640004cb0e74005c0e94c40004050544003601be70007e0807877016104801e115398002a08006470b14a4819a08007eb1a315081d80800c6138c6a082764b933c000603e4a80066080025f018114801e08029a10005a0808c0812bad00048880640800049080013d18d081000e0800ed104ec1c800a02dd50000e53024c000608ece80036034004001e1e1280001e1c2764001008d210700006c81460800b65012e0880466d2c840306080002f3fbd0081b80a351000600381d000c608007d3001e7480a202bc00002208030c7020c34800808021a1009ba4801e1408f0000c02970800588d35280038080dbc7000dd880360814ea300052c803a088e7800020800bf502ae5c8006080431f0067888048029c48002208000650314c4801205e9b000501e4130001c080004308000c129cef90012,
  0x641fc003a08006ad008fe880440802b69006070820808001a50d85a08054081f5e3000588800c7b6360001e08001f30cd95c802408022630268a480f20963f8011a086fa6700009481d408715f300004c81ae080045505c640803808051cb005f9080049670c8005a0801147018744800c08042c5001a94804244da68004e0dfd94003e01fea0000a472ee4003c0800f670b4b7c801401ac0c001e083fe5100005080700bdff000bc187478007808000c708001fd0598a900640814aa90005a0821cc6388800a4059ae002380800eb71c33508026169964000a0800abd007710808608e28c002808e7b81000024802c080e453001aec81080c3d98100000480100867dff000024802a3142c8002c070d80003608011630257bc83404c5e640032080d531000190800c9d7f080028080018500a8a8804808161a1000108800e0802b9703a484802808008f5004884801a0199e8004e,
  0xf8e8400369f0130000a080018d0699e480069b0a30006808000e50180408012d486f4000a080229f0046c88030330ca800320804c0100088c804c080095900b6dc811c6829340024080cb590016348010080023b006e64802c0800fa700824c80280801edd02c244804e08000650f69188030081d861000078802605238401b0080017f08002f901714d00700800b3f0726cc803e0802911006920864808007bb042f70801e080e07b00570480340803d7300d2e4808c13dcd4002293ad100078b821e0000c0b8308000202e7b40058c89ed4001e08010f101c90880180801b73000b28803c080082114be3080ae04596c003c22e3e4003e089a1150000a0800a084151500030c806e3dbcb0001c08b34370000a8803e080163d0023b4807805b054004608000c73951c0802008000f101c400806a0804be300045c81c408047e1006c5c800ab1b25000080800617002780809008539b3000160805a,
  0x1d7028000c2b7c90004e06201400240800fbb0682c480044635cc000208000a73ad140803c0e8988000a08011ab2aab3c80240800ef900120c8018d079ac000835c77c004c080023b0382ec805a080163305e9e0800e6ab76c00642e8594007e02fb80010a083fd405dc0802da9034b748042080154304d5d0801c0857847000048800c080025f009060803c080034706286880306f7f0800b601a39c000a0235c8000c08004430039f080240800e5909c918800e33736c000c0804a8f00325c801238cef0004c19e5b8003cc1a64000180802dc500189080086330800046080005935361c80d471737c000a5e9128018e0801bbf07c7a480183c07f400648599d4000e0803bf5017df880640843f310000c0807e080029500759c80681fc14400ca03eb200234089340d00001884a6086f11f00002c806077e62400a8,
  0x1926a000f602525c027c08021b303eb5481480805cbd019a1c801e08001df089f708008080005308000891a8f6100040801f0f0218588038083cabd0005c8801c01d850004808004cd032be0803c080041b004d5880080801a21004418802e08001cd08001cf06d92d00060801b59005eb080360421d40032080044304262080100ceb80017c7a0dc804cc01ad90002c0866e2f000038803c08011ef000f20800a12d1dc007e0800d550018f080560e713c00180b81835000004808e0978d800900aaec800e0034f7800520bcdcc002c08004190e336c80063f6a10001e9889c400041fcf8c004409ee34005808011a702349c800e02975800b87901b801f806d098069804f808000408000e50b4900800e0800be9946cdc800c08000ad080021d0ccb15003659c960000408013af01c9c8800c39954000120801ad508c274802a0802c5900e088806e0a0fdc0192,
  0xcf038000c0801a510311008028087037f0000f080480b5da0005008001b108002a1013781000c080205f00104880100834b3100034880620800e950fc4b48022107c40002408002692c3f88803c08032a7078a80802c01ff28000a3b89ec001e6140e8003005566800140802b7b002b70803c0805597000b68807809d918000402eda00036b12034001808055b1004a1c8008099f039000014804608017d500142882103afb4801920df1c4045008033730051e4823406ef7c00060803b9f0228f080080800c3104b94080760501cc000c53afb400080805afb0053d4808a1f2718003c080539f011aa08010113e80001a06a784000c3d858c001208010fd006d1080340800d2177e518802a080e003001d948014d5e5dc00880800065068e5c802c0856e8100002c8060082383f00008c80d20800fa1007ee0824c094077d0000388042076b7c012667fe6800cc,
  0x47d4c00640819b350001a4815608008dd010d40859c08001670e2cd88022b09d9c000609d4ccb000018805c278f800028286ef0007a0f4c64001208011051e22d881ba080412100069c80201101a400280811167004bcc803c0484bc0014129df40012080189b0a7dd080fa01c3bc001a237da8004c08003f500fed0801e0a8e34003208020ef000d308060035570003c0802f51002648801c7fed80000c0246a80036020bec0038459b2400120800c7317b8b88022ced2c4003269bec00186080d17100059c847a1a7ec0023405d1e8001c0800c110cde60801e08002a50800359006fcd000c080249b00e9f48030081075d0006cc803004500c00840800b2d0013ec804e081fc150004f880484774f800660802c57013a1c80420f2c5800540be260005a07cf14005c55f4d40010d3babc00540a5e75100000c804a,
  0x8040bd000f2c8148080038f005124804408039830571fc802208013bb01342880440807a59002b108064080ef93000318802649802c0058029f34000e4e113000120801de10008fc801c083577100009c808c080c0bb000c2c806a08019b5006228809c09c810005a05cb5c000c082d1fd00051c80020dd80000640800c9d03214880c208007e10e1094800c099b02300001480640809b63007c74803018eab4000e09d35f9000008804e05fd5c02622a09180176080269b00ebfc823e0810ec5003c908362094781d00001c8006080024b015a4080346eea58003c0801e0114aae0800c118b78000e963a3c004c9015540006065568000c0800e75094b90807e080521b00039c801a7b02c0004008006fb0489c0804a080015b080016f038c2d00f69163c0000c08886eb000028800a08000495620d4800e26fb5800240800dcd00401080900610f00076477fe40060081f7870004448098,
  0x3185340006041e38002608002ef08e07c8124080007f06ab6c80b4653a24004a081b2ed001bc880ae08029a7008af4806a0f1f38001a091ef8d00001480848f471c00280801655001884808a026c2801e8060868023e6ac7f400620800eef00dc7880a8c70b0800f07b23d800e208002a1c540b4826c090761d000034800a080524b0014e88042080150b194d6c800208067370127c0805808338990004b0804e02174400022192b000c009eb30004808000bf31d4208064080b3870005e8803001f1b8009e028e4c01020977c8007c08002c503c600811606e6a401ba080bb4f009de080c808120e9000170801651fc6c000850f33c001c6b30dc001e1bbca0002010ada0004232d784007014cbd4002c0905d40042033fe000040802fb301e4c88042086126100003c803672df68009e0804ed10020b485ac,
  0x10189001720806ac90040148012080ed2f000258808ccf4450001643b06c002a028590000604b1a4007a369a30001ca079b800a2099993f00000c81dc1a245c04ec0800265005dc48070080a423004b3c8032080002b080006d0ed581000408007eb00c768800803f538001201aaf400703196bc000208175eb000220801008065fb01c5c0802608020270012948108a5dd3c00109d01f4006008005bf5de6c48042091c80001808073bd0101708018080002b07656080420c25bc001a0802c5706eb18804679656c001812c1d4003c072edc003c6cb544000608c3700014080d0990010b8804608012d100198c80c608063430018f0809608016f90092dc80060850e370000d8817cdb1e4000960802b6f00197c82b8080024103abc48106080127300118881e246f2d4004008026c30005c48042080005908000d303b911000808011450361c080781814300016,
  0x8566fb0001c4807692103000ae7b2c040018080326b0083c480060352980014080281300239080360dfd84002411628400cc2e8f14001803d10c007669f078021e9bf98c02140803611001c7482224bf780000e08080db009f7c80246c532c0058080019100bf4c806608044d7018f60802608011051cb53c80ea177b80003475d8d80014044fb0002e0800c9d493c5c800c0805a170169ec809e0802861002440803408422ad0001f8817a0800c5b06c96c802c080079f556e04801808001bb0f4cac801008000650a51bc800e0800b9303f460802e084dff50002ac80aa080616f000e3081781000065080e80821008013d53761a0825a080314b01651c80e4043804005acfdb500090b122700082080006108001a5126e65408c08097390004f4807e082c66f0001d880160800e7d004f74800e080dc99001d90802e081f5b50006cc80180804d0501bdd480aa89a2f0002808005990acc808008,
  0x800199388efc802a08079cd00051080200800137080033d02a1f100d80805cbd0006e0803676a90c008a08005157b13a082da08080a50016a4852a0817161000e18801805375800160808209000a8c80180fce64006c0285fc000208005bf01ac30806a08001fd00bc3480080455bc006a02ecc800c220ec94003c1ba6e4000a1662d800065e4e2c007208008f5023bc8803e085c075000064801c05ec14008408021e5000fb4805003d7d400e4080addb003824812608569b1000088812008001e701dd58810e173554047e0a09b0004416acc8000c0803bcb028550801c104d180006083c6df0001d4805a5444b800240820663000870804e080074f8211cc802a0800557040ce080c80506900064080011b28408880183fc738008c0806c2b000400807c0802ddf001ae880064179fc000e040ca000240802635000ab88076149d84010e0d389000aa,
  0x449780352080317300e8d4802c080298300495480702f637c0032462f58001c23151000e00803ee7003710801282dd2c0004c533040072a4a3c0000e5208440042030be0000604c8640006233f98000404ad00004208836b900003c801203a48800600800841048ca8800806063800a60798e400560939f5100001080760800d01076d1c832a080056512beb080247054f800f05732b803a4080013302c92081fc21a848001e30e13c000e07bfd00066062e0c000a08005d100321080440c206800100801db700c2b88024080045d121bc08044522fc8001008b5f790000a8802c080232707d54080120800ffb22f2f4803408019fd0031bc80022491d0004209856c006c0f748c00dc080103d0088bc800e0801619001600800a807aa4002a02ea88001e0803e0f03e1cc806008011f5014a3c803c,
  0x8107c3000c788012082268b000d44807e4b13080024080011905a9308006080c43300021c80800801a890cc61c80540800aab00514c801608002e30800455012f3100ba080108700c8dc8032080107b009a88803c08001670283c0807c08000e306a99880140800d7912c860804008030a90007e0805a0952d400245de37c00a810b9b4008c08015bb084f7480d202b378002808000591015c8825808040250058c8817a136adc012c034ddc048c08012792865e480620800f4f001af0801e0284cc0028080026b01133480020225e000400335a00018082068d000090803808001d31574c080160803497001374800843d42c003608045f5005ea88030081f93d0002a880a80e40c80028068b68000c08007eb060180803e0b56c4000c0801ebb12a5bc803c06149c0006080013d08004550100b9000c02d07000068b78e40034080023b07b08480e601c4300412104d54009203f8380060,
  0x2f9ec004cbf2c5c003e0802e37000aa080a880b430001805ffe000120923967000014803a08008db35a768802408004b108005a7003a8100304852e0003e080009d0b4dc4801808ed65500001c80baa32d0000780806b7500065084601436d002a2080629f002d2c8072a96238000a223644005a02a66000600800115080015b014ee100661f89fc002a0800059080017b03af81000808004450cd37080c68abf54003c08009590383b480160800b571b95408012080018d08001c908d655001401b37c006608002a100de08807008001190dafb8808a08184c900021c8012206730004a150494004ec6d720000c8b38680060080043f39c158806608472c100008c806c0801c2700194c80040801e8f07274480e4080015d01944c808a3a5a8005ac080089b026e08817015438800480800dfd008b88800c080084129cd20801e080025704a00c802a1a83f000b408012370ab20880181bf5c80010,
  0x800be9052b7880300be038032c65f980021c080065301df7883960db4c400b4080127d00122c81141f9a240004212694000c0802d1f00cdec80383a76cc001607c35000200801307068890800a467874005a08026b3021258801208006d915c84c800821fd540028080006715093c800c158ba400320800f59003da88010080b7a9002a4880180800f53010998800c081756d0002a08042080c49d00038480020801a230027f88070080260f017628803606b754003e07d9b00046080020b080021d01c0d50018080164f004cec8012080279d0053d08120080291101e0f081680800443005fa085ca3a5924006208030bf09ee58801e08000bfac9d74807ca4424c000812395c004853164400300800c738cdff480123241f000220805a3b001b0c80861d4560002e0ac0a40072080146b316b6080020800053310d6c80b403898c0054080468b000b8c802ed2d110003e,
  0xcd6fec002a08008ad079590801e080193100102c802a080382103c120806c30de78002c49bc5000760800e7d00348c83f80806475000ea48060080ae9d00100c805e0331380002080074b0047a4800c081909300025c8070080092f0020dc804e080179b019f80801208000a3080076d023dfd000210e3080076080025700e6dc80c291d4c8038a08004fd00c47c81f204d11000040d1e38007a080cc1d0004fc80280677c400540800dc9003ce4800c08de01f00003c800c080061f002ba4801e027b1000480812be3000900806008011ab0099c0807a7f78c4003a051018002a449cdc01160805419000fc880640800013080001f221eb100a40801d89183da8802408007130c6200801608041f3019efc800c0803fe90183548012080858700964880200806d0f001288801c0818d8b000120802602d5b4000406a674001a07f19800340b91300020098f0430000108010081b0b30004b0800c0809631009ca880c0,
  0x60f500042080ecd700229480ac1fae14005c5f98fc003430f4d400cc09e5ec01144319040276860028024c0800101011790808a080e90300012c802c0d4fcc0054080071f0041bc80660800acf5a1a90801606dd7c004408281990002448066087ed03000070810c0be758002a104f34008008bd6c002a031fd0004808003b9003fa08018033dd0000a09399c900000c80a2147cd8003e05c914000c08007b50c5dbc840208008bf1fc0c081fc0851580002080125f019154801621ddb80014082887d0001f0804c0804c150034c88014470c90001e052bdc000a080364f070fe0806608832ff00003c803c08009250ab6e48008638294000c03c58c000a118aa00104347948030a080151f2e5f3c80500800f4f023b848022088c30b000060807884fc9000086e30200028cb5e30004a4c8d84007c,
  0x80751f0004d880640800067080011b2f5bc140541368d800a808005110050e8801408341950003e08120078e60000408014cb0fcb58804a61476400ac080024b1eee5c81700a02c4006010c81400be0802a7300d950819401f778009658e2b4000a0bc1a8000613c3a4006c080499700939c8002080da71006580801c01f21800440c134000160846eb90002ac802408017b3003234807e08001077a2b9080f00800c2500d29082f4080715900e718804a020ee4005a08047a5002cc08030c830e0004208407bf00016c8052082b907000078802a3dc6bc00ec0db82c03240800c5b1c17ec812a17e530001408016db058fe8804008007bb08a85880322cfdf4001008000bf080012509b335004804d76c007a4e7f40002808014bd029490804e080139301425c800603b0b801c401a540001e0805ea500fd84807208000e590c0a08028080098f2c3910806c10bf480014,
  0x8002690bd9b4816808016db0016a4812809dce4001258ba40004602780400da08004cd119180808216edec00487147a400263af52000640ac3c8000c080dd69000240801a15b2640036066aa0008e083e3090000548056163ca8002808060ad01d538802609686c007e0917c0004002dfc000fc0800ce3007788806e080220f009254801e0331d0006408205ff00007880620bc5b4007c05120400985c84bc00d0082c32f000054804802dd2c008c1e2fb4007c029db4021e0800d3d01a90083f60ba854014e2cde58000609264c000e080fc4f0002b08016081181b0032dc800cb88ce4006e08011d10bab90807008008db00b0d080260802fcf0152b48024080004f0c391c805408003470c05ec80a608007c901b108801a05acac003a0804be50404a0815cb254f8020603912400222d3f180008,
  0x80031d08003fb005ee10006363f24001a08e5a000120953a400461b447000f0138e700014080049d009328806008095b7000458801607e66c000c080364d0318b4806e1630b800700816a5f0000a880ae8e143c0036083b5d5000120804401ac98002a022c34003c49a75c0124b1ed0c0230080979300074c801008051a300099c80cc08017270080f4809e08012290d3070803a08006110057e4800805065c0046030120002008230f90000a0805a0808e6300044c803c0800c9509de0482f808004eb2d9aec80fe080064d262e9880a60800f295bfaf4800c08000e3185d0c80080804e5f0200bc801e080179b02cb78801e0817daf00060480041ea8cc005059452400061065f800300802ff9049a38806608036e901a66c808a0809319005128802209831c00060564d8001e0801ae300564c805080f27c004c024a8c033817507c002a12566002ce,
  0x40f74000e05790800369d4ee40018099d940042080438b004f48801805a178013c08063b3019740802408083b1003a38801e48087c0024080087101818c800e651188007208144950001b4802808003fb0762fc80d40807fcd008a3485a40485340204085c2c100003c802008991db00005c804208189ef000098802e66fa74001402409400b40800655002c5c8058080169301299c801a0821c8007e0aa74c0058658fbc00120800ef90066a8803c08002b3c695d08054b92fc8000e15718c00161c30e0003259ead4000c0c167c004608000e3010e1880560806d7b004534801e07d890000408001cf1d2668802a01a9c4006203bd5000101512300018080169f003180805c280a3800dc08013eb011f1081ac147e480048033c0806a008f688002c0806a37000790801808006d30623608004024738003c,
  0x7aadf00018081efc1000c2080220801ea1002a9c801aabfb9800420804a8103a8a48064080001708001f325d605001409bb9fb000014801c080094900ae0c812e0867f8d0000a0800408063e900fd08804208012df0777cc84b20817a530006d08010080013d357b70803608002e3018d14805c04246c0060080785300206c841810b474001403f9ac001608060cd002418801e01c494000875c26c00820800469616a2880180802b27005e088006080148d006bc480200803b7b036484804e08006f1aca600806008063c10014c080c4080098f0017e880080a4127100000880040801d090055e0806602b554008c23755c00ba080172700101880169ab4d4002a08000f1014b98801408000ef022520801e0944fc00300caaef3000004810209790005b608098870031a4803008005d506084c80540beeb4000803c644011a0809bcf0003c8807e080283f0054748052080169700b4d880bc0441b0001c08eae71000048802a,
  0x8147b300018c801a08006d30a1878800a0803f4100077480500868a07000044803a01ec0000bc0803eff00048880780804b430004d8809608005cb0bf82481ec080158302dc8c825801df2c01560ef438021c0801253075b0081d40267b800580800bb91d9c2880180800511002dd8800e080060d00bfec80160800e590d7550800e0783940004080228700096c800c3b5c2c001e03dd88003e08000fb0205dc801208010bb48ed3880580804b0700238880de08802c000c08007bb2ac48c809e0800be91871a8805e080928700453c80e452959c00f0bae1b4000608006fb0c7ab880d206b8a40014a4203c004608036110021908024082e41b0001c88068080017f04424880346b3af0007284fb1c01fa080024bc60688819e088a3c02c404c844005a080113902714080060801d89000964806a0afce0000608000e502790c807208002231a3610800602385c00544bf0240056,
  0xb845e4000a0b6070005a0b6b8c005a0e4df800c60804f6700120c8066274b3000ec08041ef0040e881080802c690136d880c601a4dc01ae08001250574e080120804c0700090c80d40800a8536ba1480940224c400060802c590493208036d77bf4002a1c5660002008002779c87208028080b201004c508174113a480006080406700056480020252e800ba3fcc4c001e08001bb024698800608007f70077a4801858495c0180080013d00b1ec80e80405fc050a24fd6801a40803b710309c08018080373f003a5080141308e80006bfc4140012080031305daa8808804a028008c093f991000010801e080048b036784800c08004eb007b34800a0800d4f00ecb8806808007d3007628802e080089b004074806608022030316b0803c080aee5000a08801408156fb000130803c552c68005a08257f50001fc802a0f4e1000726cdd14000c08630d70001f4801c,
  0x6d7f8001e08016eb0a0994806404ed440002067c0000340801c4500cfd880020cf21401b408a3e9700003c80540809b9f002d2480620865f7100004080c408038d5000fa8803601a5d4009c08036cd00153c8014080a693000184809c08009d9001da4800a2daf2000620804be300371c80f6090bc25000010838e080257308b31480ec08674d700002c80280f4e24009680cd00000e080076109d6dc803441957400320800551009e9880b8080d45900181880802da1d8004808001b7175358800a02f4b40024060a2c002a082a455000d0882f402868000500598a000061b5e84001008002cf0a66bc801408004cd4231b4802208051c10008b880ba080e70d000744802c02266c002253c38803b0b4b5d8005231e1a400ec08019db1140f4807cb6a84c00080800425009af4807e08009550881788016675c3c006864432c0078080ac6100c13c81d4,
  0x8cc82300001c80dc32a02400c608000a72ebd3880060802335001674801a1261a8004080e728000e0424f400a20803a8704883880d20800871709d54822c08008ad092f04830e4565e0006008004d500bc60803c08013810029c880480800059045b7881e00805395006928805a08012372b39b480220832273000060800609188400027180d001420803979000cb4803008001cd635d248024037eb4002a08004630e8530803c0803afd06af688012080483d00057c8050168b3c00b802214c001e612f48003e0c5c6eb00000480f608011d700ba40802a080426100eaf4803c080163901c5bc8034080281300b85c80540802d4d0b2e8480e6b0e2b803760800443077124804e08002a11867b08224a5930800cc16e250010008000e9080052f019231003e6b2fcc0028bb046400b4082d6f700068480440802755000f8c80342802cc0138080018d01158c802608013f9001a50801c08004eb0098588008,
  0x80597b00072c800e06a8e00036029f3c002a0800f07017ae0807e08000a30800101063a25005a08000833b8210800c080433901ef88808e099adfb00000c809e08003c71ccc008012087456100008c803c3bc48c0022080052708a8a080860805eaf0017a48048131e4c006c080457f0013dc80e86d9d0400c01d21dc0060081716d001854801e02df600032085bc21000214804813a86c007c18a62c03d2084c319000030806e0800fb353bdfc80100800a57003414801e6449280020042928001e268c0c004e0344800060211640000408000c5081828c4980513a800320efd74000608015650ff4d8800a080032915345c8002080b819000e00806665e4d400f60806ccb004ad8801e08001c905cddc80300bb54c000c0802b8d00053c8034080440b0008dc80023f57e8001237115c000a080010d023a9080200803401000490800408371800ce637c240078,
  0x16a7c0000202560c0018098306500001c8028070704008a080099b002f2880f001e918002a4a466c002c08047c3001b74802a0802f1100845880a008172990025f8808c127550000c14af8800a8a39eb8009a08002330af83c80b0058dcc017a0800481b9cc0082e02f19c000060800709be035c80b4080396b000a1480080846e5900029c80346067ec01523bcf50034c0800083080038f03dc39003c0801fe700c7e0803033c0c0001e080112710acac8026b9dba800060800833cc889480360cdfc000060427c40012153a30008808001b71db80080c0047b800008bd57100022161d0c003c0800b290076bc8030081059d0008ac804a0bf5c000240800da300e6c88018080029500f51880240800fa7035c0080467048ec01fe074fb8037219707c02c40806fa300477c8068d9eaac000408010f3013374801a0800265008e008082,
  0x8055070198fc8026080060741ad40802a08733400be366c30050ac0123c0012088f9f5000048803808ed5e7000058804c080036d08004fd00cf31004a8f0e54001808022ed11d1ac802808004cf0b715c800edba900003a2edc04000208026530008188006080307d000acc802208150b900226880d2030aec00780800d8d0dbb9480bc082474002a1eda3800a208027ef06742480e422a1f4007e1bbb7001ae0801ac9000da4802008002650259f480642d2d3c012008a32400200800125664ff480460812eb30005a0800e08007e10db7ac801e080187d2579f880760800f4d0711fc8014033244002e080d98b002fe8800c0800bcb005280802008002bd00a540801608017b303693c807e20b81800d41479700288080007108000e3050e6101f60802e6f00a074802ac50ca0003c314b98003208036610012bc803c080700f01145c84fc6fa464005a3ce6a0002008f1e00010,
  0x80090504d28080900800b030037e0804201ea2c004408086b700049480ee0805d55000ac884a006215800b40ab0d0002209cdbc000c0e80bc006e08004cd639c28801c0800f7f050220800c080edc5000ca8802a08656c300015c804204e5d000b65fd5840120097b3b100001c820a080f0bb000550800c0a3558001608a81c0006966ae0003c081f7ad000ac8808a1869e4000e080063d0023f8809c36c08001ae48023402ca5526f0002aa2458400422eccc80104090cf2d0000508016080bf7b002a548026080067902447880040812e1b003db0807e08002390cb21480020801a51037810803c0804cf3024cf8813208035bf000464806a024a8001b80802ce3000ad08118b665e000060469ec003e0cc54800343b55f000140807f8d008c68800a031c5c0014261adc0030080ae6b00066480104c6734008c080780700af548034,
  0x800ce5022308804402ea600042080103d0022b4813c08002090569dc80023059200016a04904003c08002f901203c84ac05fe9c01de1e0288016230bf64002408244f10002048032080031daff918801008010f3001008803840f26800fa03da7c006c1ce984000207c5380004080017f0f8e50808608005fb055a5c8036babc9800b4080b1dd003770807824ad80006c08002b3169b08801c08060bb0003f080ec0801ac902f6a880780800241012f38800408001330dabe0803208311cb0009ac801805b0fc0034121854009c145cbc011cd465e40360080139d1b0b74811235ae10000c08041f30320588038080032b00b158803a08001df00bf94802a03840000200823471000440803008058df01efa080160802a65006e7c80f20806c7301a7108150037eb0010c080fe09001db8801a08006cd13ccc480060800aab91575880dc28000055777a0807a05f89c0016,
  0x806e7700393080080b0ba000460ce5bc01dc0803a6d051544809a080061100283880240805d6d000360802c08002e701c508801009bf36b000018803808003c700813880e415305000be7cd66400020813997002cb0800408036f700aea880302aaba8001e0806871004e6c80920654f800060834c310004ac809a0213a803260800f9500d1cc804e0ab640006008006cd16e20080c44ea008006008000e306b238801e080059502709c803208004078665788016085a6eb00005480560822e730002c0801e0819df90002cc84f60801c99007ea880065021f4007e0819c550002d0802a08003590f0c3c80081b6a0c00520809ebf0003d880320801b6501c0048096080303b00f8c880a86fd448005808002ab0f9b88805c08a5c00028080aa35000870817c03afe800301c76d80016080e44002a082b50d0000a8803e08014590830b4808a080259d060e08804c0bd3900018040440006c,
  0x55dcc00100802543092fdc801a11d92800f029ca380204033d6000ee16592402ae389a88006c080090501895083ae080040f05f82480240801acf00125c801608001cf16fe00800c027048001408a74f1000040801008002b303dfe0801e0801f1b02b94480260801ce1010c588042080047f02167c800a08000bf64038080360c5e140018080042db488d480380807a0f003ddc80042067fc007e630ed0002a08000b54c7304802a2ee7680030080055192d49881b88432f801a4088db1500005085520801d210335b4802e7bbcd0003801dbc0000a5ce3a40054033e1c006e18d4a800100800b2301ebe8808c08004bd08007cd0031d1007c0808dad000738806e2a3b74005a42efa800060bd0ba1000004802eaad48000300d35600006082950300009c80060816dbd000168800c0800f17004cb0803202e54c0016080008b0fc660807e04df94005a,
  0x800c110104bc80120896fc700002880cc10000655fbbe0802e080135703f084807a01e0d0001c0800527ae67f8801201cbcc000608002692bc5d8803c080083f11edd080f00273f0017611b67c01322e00c0003a2eac1c001e267cf0002608046c700a8d4805e0800eb1058d88800608663b30000b4808672a0900004098332f0000188020080031d080040f0049490004078c6000241f9938002c08003e509bf80803a0b2ecc001a086324d000038805446333000a00800a7521ef1082dc0800b2d010548842e080174100188c81c008001c900d374801e080008301fb608050082737d000380809609e5940030105e3c000c08004a305b59480100c1b84000208066890016588054166270004008004270bbb90800e0d6a84003a2d1e00002a01bf3c00020802f7d08636880180a080800100804e4f002d488012080052907b294805a080008b05ad80802499c0a8000e,
  0x2ac6c03b6250b28017815520800023a32ac001608568a5000048808c080100f10600080101a66a0006009db6000620800c9d001fac81480778bc007a0800449017468801e080016106415c807e01f3a00004080022305b788801e080361100609c800c09f86a300000c8078098b77700000c807e08016ed0019c8801e08051f7020ea480260812ec90001f0801e08000fb012af480040aaebc000808004c1005dac801e0803d730341c0803c08000e5080017f095f3900b22cb07401d0021d4c035208020e70038a0815208019791362bc8046080a0df000e10802c08be075000038803c147a60004001cda0002433eaa800303173e8011a0805197007bb480260802da90526788024031910002803f5a0004a084c8cd00020c80b2080247900070880900800a67011748808c08808ed0000d080180802d3b001280800c08003f5004da880dc0801999005730805c0800137019dd882940802e01086270823a,
  0x800757537370830a6e89740018080f3670000fc80fc1c8b0400560c311802500800a390022f8803c01c5f0002013dfb00042250684001c080008b02c8d480a20800d1305ae10806c0a8f18002a080003508001c9079eb5004a0800269009130807212856c004c0332dc00e008007d3d294c480160dcc08001408005035100408058080661d0068d08018019860000206e48c00962ba6900054080202d01f0d8802e01cb0c001a113c08001e0800eed2e3574816c080095f04f8cc81ee080567100293883ac080e851001f5080140802e37005a68802e080c541000cb4800808015f7000a1c80a21f215800c47e94b00084084e0d300028880082308e800220800e87005d9c802608000e3211c288034083990b0000c0801808001b7020eb0815e02fefc0048080ca55004e34805a22f790002a034bbc001c080173300210c807a08091850047b080c4082dbed0002288072,
  0x8001cf08b88080480d541001960ce7e403064806180390080004f080006d04e46901d4080003b072030800808481c30000a0805e04bc3c002c08026dd09a2ec80180e3b9c000c02c5fc002208003731e234080381b1c90000a080025900c87c801a0802051009038803604c97c0018081d0b7000c64802e36747000ce08116a100062c802a096e799000020800a0858699000114804408021af06908c8018080a213001dd4800a08005cb0498c081140803b5f04e31880d20800071220b3c822a0800557006b6080f6b9c0bc00700612b4001a080033501fee0801808012b901be5080162ca774003c01dfac02060640c0027c0adc480114080042d00662080220800593009174800e7297c0006018ce8000660805579010e8c803428f40400ba3725b8003e23a2e4001e20000056437e08022133f8c0036433b30002a08078fb0069b4806c01c08c007a,
  0x802965039cc48082080030108003cb009d0900bc6d480004a808006f70031b080e408175130012d8803c0803509025f50800e181cf4000c0807ea700def48028080238f00ec1c801a01e48800040801b911dc730801e3c18fc0032080582702a5b080280801ddb00f2408038418750002a0803ca7001624803c08001df02ded48012080199300eba0803459d228007e07acac000e0f81a0002a3fd124001212b728001ccde33001f40814521001a6883a603a4640338083b12b0001b4813018d5cc004e080179b004830801808027af02aea08050080163d00d540801c08007cf189be880c008001bb00c948801acc1d5c00040800d2d01da0c801a080c827000a7880340737100038080309109f7c080220d638c0006462e7000b0080040714c470800607c8bc00301d1824007c03f1a4001a039d48006a08147dd00090c801a0801813021610800ad2d3a4006e,
  0x2f78ac0080021af4000603bd70000408002bd025db880383898780006149cb4005a080201b000ec8803a73a9ac006e080103f001208804e0803095019d0c800444883c0024080049351b97c817aa193b8000e08010a30276d48046081a9ab000420800608003f10131048066080019908001f7054b29004a167914002408011f501933480780820bcd0014b4803c081b45100067c80ea8eb8b001d2081fa5f0014dc81e20800b9b01212881780805f11004a2883088ff248001808030790008d8800a08132ad0018fc8056081f7d500018880460807f4b00732c8036025c20001a0a031c0012a31438000a08304c006604e3780014a291c00028085df490001b0802408006bb1bc1c8802a43c9ec000801acd4000a0800e4b04d0d0801e3b86d4003020df8400020805551014f508048119c00008a02be940004dbdb24015c082c94b0006e482d8,
  0x80063d08edd080500a41d000940976680020084c3bd000358805808015b50022c8810ea6c8e400260800a75c51f708028080746b011940803608007571c15bc80f608000b50800133066199010803fc4800720803e3300213c805a0800ab500e940803208111710000d480780c53ef5000004805a02e208002808036d1001038801ad9a384005a1a5d00001caf579801d404bd200048080095500777080ce080029501d30c804609ad95b00001883660647340084080c4550002948068080d19500694c80300801f01039b9c80e408000e3010bbc805a08004cf1681b880660330940070697b6c006eb41a600042693cdc003a0801c810020b880860800e4b000fc4800c113e54009a080024b04d3d0808c080576d01e06880780836a250000688232085055d0001a4800e080a8b5000188804c08011630b6c10801808021af001d4080545f98c80086082d8090007cc81c008004bd005eec82e808018130047ac81e0,
  0x35808003008000a701e1f8803c080003b05bf508002080064d00d9248004369a8c0042080654d000de0800e080269f0eeb94804006d464005c0809feb00559481f2c5126800de08003df01060484b6080412104b8c0807027c5a00020093cc0d000020802408013270724e8804608005cb10d40c8030051bdc007a08004930247e880300803497003b98800a03cc3c002018e674002204ef0000960328a4001408085fd002da480581e1c2c00c6080202d025ad0806e04379c005e080078b004608809c557760004a0d9f2400cc080281f00058482a00800b470c7cf4800409ab83500000c8036080a4ed00054080200807271002a8081ea081012700029480a20803b810071b88008245108005e08764e100008480c6080094f0023108002082223d00082480460809949001380800808141000a608059030009fc800608095bd001f0880140b0710003c08000bf017a38800403d1100060,
  0x803ba70047c0800c3bb6b8007c189a5000420e79b4002a080016f951ee8802a4aa03c004e080026501cff8801408a0405000040815c161ae80022080279d0c773480180800a13002c7c803c03dbb4002a0800e8f009678804e08030d706a3a4807e08003c7077c1080080801ae300bb6081a2081bded0000b482a00800d01008a54812e3ed740000a0583ec002609d0a0010c08002590080e88066115b6c016e453f6000020813f0300017c806c4e2a74000a1beaf00048080024b0ab720800208061e10179b4806c84745c00e40c60513000004800c08a7c1100008c808aa9d7d0002e0803d4300045c808008006fd14488c8088b5041c01e20c9fe003540cb10800341cacd00036080050b0800515005b15001a080e3770007f0800a01c83c010a080194901b7d8804e08004c7004964808e0800989045ab080fe09d834001003d464000e0801cf90020488028,
  0x837c3900014881ea08340070008c480020c4310001205cc6c001608000c5080010703e941003e081d8f900074c80be080011502c23881820801607005f5c8040082f2810000fc801208198830005a080800297e00004aec31800480800fef004d888120081520b00010880f208013430031ac83ac085d94018608012cd06de00802644541400581d22fc000e0800edb1d417880180803ae1002a28802e08817c00560804b4900893080462a948c00680804705000404804208005bf01a1d0802808008db002580800e080384105b09c816e03a958003c2aba70003a137e440098042acc00406f3c3c0056096640003407945800062b743c000e080033b324530838a08117050038d481e01ba1240144082b17b0002ec822e231748003a08024bb006bc480980810e8b00076c801c080e287000684801808000fb20bc2c801408039dd06c184802807356c001232db100008,
  0xdffac001e080023b0084f88016080da590073a4803219fd18006a080118d01071c802a06b49000020800151013fb480460335a0000609e369500000c8098033284001c0833cc700009c803e080f377001e5081ae88ba4400320801c8102e9f0808a048cd400280837b4003806a28c00f401c29c007401e1c401800381d400540eab74002408020111129248060032bfc0078200f24002208071f5000378806008007e11414f88054080feb30001808038080314300911080826a808400300800cbb006e04807e0804973000ed08020724ed00040bbcb300158080079d03b14081bc0800f0b022238838e083dc55000054800c08011630eb85480142d00ec003a080115903a3988020890bb8001002fb98009001e9a8004e73814400300802027000a8c806294d0780090053fd8005204d3ac005a080014b0177c0802c,
  0xe15c4017c08469670002a4827a192d80000c0800cb3028de88044087f53d000020800a0325bc022820ae7c00b4080049d0651e4802a0801db30b2440805006b2a0002808002e3a694d08002b4f844007838cefc001841e054003c0d07e400fc095aa21000014809007780c004001afdc018808003b9b0c8f4804e57f79000844c1198034021da88009c01a5b0001408039af00072880343ece20000c086b3800f608010f127795c80320236c800481c0138005408030b9008900804e089022f000124807643708801d608001fd018c2c806c036ebc00c40801f0100bcdc805408010bb4fe68480200805d790017d480468654e8000e09708400ee03ae0000423949a400680807f6300172c812a080026501f428817408498f7000090834e41df9c00200aefec002aa58740004c095293b0000188002,
  0x80096b102040809005cde000762d48e400300804faf0336fc804208009710049b081b6080055700983480f80def1c007208052c70205908004146d78002c041c90002e08591c500015c8072081dc6b0015f0800c08000b532e248800608315cb0000b4803c1a6f1c0014021ebc00221652e8002408131990001e08054081e7e10012d8801a047b6c00220381000024834438010e08001675e160481b0082058b00008480141c8b0c019808000df08005930150a503ae080622100b138821c30ee300034079c68001a0800d0f025d3c80400800d8b005214800e08002e705d7d88018250bb8000a0802b3f0005348012083a42f0002d0801e082616b00030c804e08000c12f5fc88056080189b002dd480180804c150008b480400679ec001a0800e27008ee8802e31d0c400e4265e0c003006d77c00f20338200106080049300921c8042080059932e4708054081715f000228801e,
  0x2031d402584d643400d867802c00ea080df4b000890825808002691495c0803012452000640805e0702bcf8804213566c002a0800061025bc0800c116aa8006e08037d50048d4806a348408002a08004a33861fc800e0827f250004588042080009d06d22c803408162ef0001ec8008249d34003408053f5000ccc803c679704002a087c1d50001088036035a9c0078019fec004a042b480052080017b2cd75c803c76fd6401d052337c04260876e00028080179503f93080480803d3301038080480800d0f01da90801e0e61b40042080b5a3001590804e08d37b70000248074080006b0d48cc800495601c00720801693111cc08012477c3c000e08000c714a6808042080201b00076c803061d9fc00bebc42a0002a08000bfb61f848030c7b6b4005a080049304a418800c08000593827a0812e2d296c007808c9b401d4b5ad7401b6,
  0x81082f001c6880200835d5f000578803a2fb3bc00c0080277f0285b4805c0805c8900dc2480246c390400360a071ed000008801018a728003e0800d5500d9e4801c0801efd00905480660956280078390378002c0801541163120802e2ba124001e031e480030032238003e080233500116c80d208010c920c2b88012be28bc003453eb840048081699900048c802414c0dc000608022ed001818800605cae4007a09ef6800d047362803ea0801c3d1c64c4803c1ec474004e0800ac15621108096080c98f000ec4813404d5cc00180f3acc0012080055dc17ca8803a1644fc003c0800f6b003984802413547400600804f190070bc805a080004f08001751abbc100f0121ce0019e08000c50800119175ac50026024c68002e04218c002a3847f80014080007f052d008016c62bbc001a080927d00b420802a11588c00125666a80042,
  0x80115f2f7e70806608157a5000bc48006080032b0056e880200800d3d002828809a5572bc00e42ae10c0042080e875000228802a10e7bc00200ab1ac004889d8ec00061d16680064080018508005cf019e61004409cf3801bac5ed4c00d40800bb9002c84801205e178002808000ad11c808806e080032b0e47dc804608015cd00276081261bf0cc04dc081b0b3000094801e085af830000e0801035b140000e0ccc5c000c2218ac001c08003e500e16c803808136250017bc804208006851a1b2080460801a7d021084808008863400e8583cd4000e89f7f80006080491f02d974805202e578003008533ad000168804e8d5dcc010e06e160000e080089b00d564802e3ad71800b00800a970aaa08804c084686d0000f0816a03b7140592080bc8f0005e8800e08037a300067480421dce18009c1b33a00006080314500814c800a0808ddf004ec0806c,
  0x80037103bdb0800408001196b7198801a3a499c004e08012b5081068802e01ca64003c40728c012e08261802f84cadd8002c1127c001780803c010004b0800c080094900fdf8800605c7e400200801a8904ce14805e080959b0008d080f60800f4d0136148152d326a000ea080c149000224816e080009708002d703ce51001053409000361f617c00660818bef00025880023aa2e400780800e090070fc808208001cf32dae0800608001911a003481ee08007cf02414880f010002a505d898801c0805047002b208012080023b296f64807412fa04025202f1b00036556244002a0833dc30005b0802e10cc8c000c08028d504ac1c801e01dd00008a6bd30c00120800e3b002e08800c0844fcb0004b0800e080033b066b44802808008cb01a81480621000025c66e80802808003d111949083fc0804d590006d880f20800acf0330bc8112261630001808005d114a60080500b82a00058,
  0x7848fc00da061108051a143d2400060e3fe800b40564c000120800bcf0374dc8056609250002202e74c006208041f3003d1880480285f8001c08000bf080016f2f5261001ea58b74003608003c70087d8804a0264ac021cd66e7c0022050bc8002608008cb00652c802a08000a37dbe98814204001400f00a397b500000c80180811ec9003ce4808c29ea2c004808080ad00e984801e0800f0b0019f08028065b8000300585600054080201d000798803c1c7d000014042778001051e9e800020805411000eec8016080050360d1e8802628d0d4012a0800821004f6880ae081ad050016ec802608019b5042f40805e0800e1d300eac807e1aa10800cc08b880700003080e011f89000180803c89001d00800a080ecc90013d480060800151040aa0809808372d70007d081f608006498e260c819a488090005ad2cbec0064734d0c0002,
  0x80009d0555948570080018508001f701246d00461205e800263b4ff40024651eec000a0264600042086a51900003c800c08054df0073bc801e08002ef4760b8806e0806c590015d4803407017c001208021dd003ea080020832bc30003748058080024b7a98bc800c080021d1c40dc800e14c9f800900800a390073d880301c16780046081cb7300111c80800800fef00118c8022c98ce800620800d2d00c1ac808e0801d890194288296081993900010c82e071f19c004e080001f135f0082160800751003d5c813e02e428000e0801d63029fbc806444ff1c009e1039b8004e380be4001c08015970e355c807eb45b380026b5f4240042098188005208002d7006aa480440598cc00489e686c001c080039701f8fc804a07d030002402cab80028072408000e080526d006514802a0b87f8003aa2c1440014087ee710000a480960a23400052,
  0x8018c7000e588062080013708002a101ff050040121b2400180560ac003e205be8004e09512c00a623aae0015824eab002da0803ff1006174814608057890006b080060804eaf0003ac803c080204d0010f48012080155f000f388168156bd800fc08000a308000c517c141005e080026b050f4c8024081825f00102c80840800cfb003a8c8014080383302341c80340a149e700000c8012080e5a3003d80800802d5f0000a080026505f604806208033f1001dc8808808165b30002b881143ea120004a2c2a4400402cc64c04e808f06b5000044802408001e7007d3c801e2ac3f8006c263aa0004c083ed1f0000488042026dcc006c08001cdd4d8dc802a08004a300c918817628a73400066c8ae000040860215000198804e090cb4003008047dd001644800208003d10b29d88088080015d0d9ab882300810f330005088004026fa0001e075b64005c098d4c004c083d0c300012c8170,
  0x76fb0028e0800cb30236dc81a008079570032848034100000508000a3d5e2bd000e0841273000470809a080011901734c8054080c8d5000da480e608005d50800905002759013e081cc030002bc804801a5c400280baa44007e080ac2700015080381706e0005a5e3844003608017bf00194080c40ae4f800380309080136081006f000384805a1df9e800366aaeec001890039c003e057850003a2fc2ec003808000a708000e301d9b50028395994000e080b7f5002cc080ca08023ef0013ec803002dfe400565b1b60001008000c10800137396c010176080217d001f24814a037180030008034ff04d480820e080f8dd00066c800608005a7129f7880a813bfa800380806ff5016c48803c08043e10120e0800608073bd0179a480107c10dc00020800a97004af08042080260b00065c80be08492df00027080240824235000b28805a05d75c0036456a68001808005990094f8800c4ba44000e4,
  0x800599160f8880040802737069f60802a0825a4500108c8012b903b800060803455000bdc800e080730300f040801608006b90c5b44804a916d80008808f239900003080806b1350010c080020b05863880ae084d0c50001d4803c499674001e080063d037908801408a9c1f00002080c60800301080031d00500d005208602c900027082ca08084f70002c48264080018d9a0bb4828208007ed1f4850801a71967400063c61f0001e08021dd00cd548010038d9c000802014c00180804a1d006c4c802430bf8c00aecc67700030080032905401080549b1c680018080015d00e318805408328a50001f0804808004bd0e2ca0800a0261cc00ce030bb00016080008956bd348038080063d0041848022092bb0003e8e21fc001c03edfc00083dc9e4001c03b61c00201c640c002a080700f0005808042081a8f9000344802e080268f00cae0800e08178510017a480a2081fdb90006408148,
  0x80438d0011a8800cada5b0003408017b3040068807208447010001d48032927ec000400812f5b0000c08062080007f0800137046565005e10000256eed40800e01a3e40322062520001408a2c6d000028812c08007d3073960802a0c274c007008050c900a16480121bed7800140800aed009820801c08000c5b9002881260824db100015c80c608000bf049410803808021410382a0825e01cd14021a019bf0001203609c002a080016f08001fd0f454900600670f8006e08039e5011a64802e0800377590b80809e082009f0000ac8042080901700c5c081085760d00058080009702b20080c608223af00036c8002087e553000050801686dcfc00145a731c002808004d512956480022976f8006a2d54240062030c10009025145000160801273016e9c80da080169f064f30804607c6440060021a44020001e94c04680c715c0042082b0c9000790801e080157f0036148036,
  0x8009ad0086f8800613b38c00a8026f3c002e352ce0001e0800d4f551e4480de019fc8015e02617401ea037cf800cc4c5d80018e0661dc00e2080074b012c608174080af270080e880541c9e30004e04e7bc016a071d20001c0806b23006f48800217156c00180419bc0010029064001e53e668000e0e182c00720801b9d00bc18801659ca840014a526b40060519b2c002a08042dd00e6908160065d900012080009d3329f4801a165bd8004808003050096c88034080002f0fefa0820092756001c60805dc7003d7483ba650460006c0644880020095008001e01aa14005a1c1f680052081013b0020c480082ea54c003a376ef00044080d939001fd88036025c34012406f954017a080089f002a00805008003550747e0802426f708001807b3980030,
  0x800751220bb4801e08135f500016880149565a0001608016d900a68c8048080090701ef0c80ba08002f91c9cb0815896b440048427643800120881ab100006c805c0532640084247a440274083260b0001a4800c0807e9d000dec80aa0805b9700038080a8087370003a08000c54da6e48002081d0930000c8804808085e1000b78802a0806cfd0029fc8004080006b52086c8054080021d014cc4801e08d3df3000048804432bea00022172524003c613494008c08001d308d844805e0800083080015b23ff710024086755b000048807e0800d8100173480960800061039c60837e080bbed002934804e14d078000801b6e800cc080dac9001b2081ae080050909663c81a008f71401ae45139800020c43e25000004800608020c503ff588016080020b0dc974804408dda9700004c802a030c500016080006705844c803c080046320f3c48006080045505b020802008024050307a0802208014210071f480720818415001f088050,
  0x82c44004e426c48002a0d884c00260801a05004c888054af71a001f60803c2900488485e4080037702d4f4800a0805f5702443880127adb7c0014368bfc00b48b3ef4001c560dfc00ea05350800060801591000e7c806008002e78e106480600800dd5756f0c803e03d69000dc0e0e38001a0800d0301213480040863cd3000024802a20fa1800380801a7d00ff28806c68ddc0000608036cd00048480402e4afc001a080396b000580809a03be8c002a0800049039738803e1e8cec008a28d72800ae24423404ea0509e80164137930003c1b87e800420e67ec00b80800047540c6c803202eba0004c389b98009c50ac30000e08012b30025848136080064d013d88808c0be67000460800ffb007854803608198670000a88014080d94500017080344576f8005c08008270069b080100fbbb00066,
  0x800827026fd48040022e9c004a0800c5f196eb080527b807c0002024cc800a808001af03a6d880360a2e84001209de39d0000088028080fd850009488048080a0b50004c8801e08017f30e19cc81460d6880006662e0fc00284f84d4000c0805449000f24802608004930a8a0080120da8cc002a0812d9d000418800a08032c902166c806c33093c017a0800577007848800e08045ef021efc80280850b6f00005480020800a63085028800a080006b24737480140828c4b000374809c3e0954010608020b10006d884b60c5ed402b808003711013ac80900802923005e1480180801c8103b154805608005a70045e080240802e250ac74880300efcc800420800f6b00190480100833fb500063c801a296da0004008149b1000420801408013df00a0188010bf04780194080891b00079080580801e17000840805c0801f1b0889d8803c0800a5707b590807e0803a6d000dac800c26a74c0012a90fd8000a,
  0x161760004a049934000a1720f800083493d8000a8b0ca400180800bc3109044809c080011902ddd4802c0801bd90013cc8004080074f0050f4807ed45470000e0acf240018080d8730002848076080041b014d48803e030e3c001e08010250620e0803c09f18450000088030088960f00002880400803ae1002fb880863e8d9c013c0c2cc4017614670801c2131c2c0312021290023808007d30897c0800c0875faf00019880240800167427020803c080133705674880482651e8000c05c4c000260793ac002a08ac31b0000208004080062f0cb92880200800ae5009178800c23ee40006a075ce40020182eb400a808637400040804fa900b8bc80fc08059d10017f480500c51bc016608001c114b11082040800a1f046cc8854258bd9c001c0800859004674802aa764d80018563e38001802860800a80894180032,
  0x8013ff001708804008014d5001128800608e4c400304fed140048080af57002dfc80081eb77400de081234d001510805a5a5b4c00720a579cb0000088016099ffc00206b72ec0058080142f1064f4802004e80c0016080422300585080600808411002670802008256130002508088080023300a08086cc98008802ca0f2ebc001a080103f0169a0800a080422f04965c800e080199300229080120800f4d00358480163536a0000c02be180024039e4000320272cc00360800cb50755b0800a10000b503846c803c08011fb0065948080036b6c000c08c504000608031730035c0802808000535eecf0802a0801871071244803e080ee810002208028080726700021080680800a1304dc808018174970002408079cf0003b8801e36e0cc03c408003a123a62485300819def000b2c80a00800dd30043bc8014080715901057c801c089129100009c809208010510161e0802e08006b906a4dc8012,
  0x83c97100009c803e08b13ef0000b082580801afb186b0080ae7cb85400360800b650027c880a031c18800560800dc70024d480a6051000001e080202d017bbc80685d843400642eb9fc000601caa00024080026906a338800c140c40008a04cd4c000c3aa60400026aae90000a26994c011c0801b730058cc80040825a4700045c80060805d05001a108020a158b00018022640018c080006d3e091882c834eee800060801b2307869c816a4244d8000a0800035080006d04bfb5003008009251e303c825801d85c000c08009594d60ac81e801cd740022239928003208031c3003f1c800c01d00c004e4b967000662e41ac000608346c300020880520800af30b1fcc808a04d9400062085f01d00004c80b41cbeec00ac08020ab025a1c80e6085093f000050814e0812b3f00033c8216080100f3f79988032080ca93000674807e0800cb90173a88168,
  0x8263ff00009c821e043da8003008051df002938802aa3e7fc000a73a400001a080107312d16c8028080004f0330548030080079d39099c80543b109c018e08a7bab000028831008000470800071070ba901020800f4d00240c80208cf894016c3b24c400140807aa50029bc801e2f5d18003609e66c0012080011502be588072088c047000034804008005d132921480320eb160007c08b132900001880020800a1315bb7c804c080008b080031d0adfad003008002bd0a6524808c11b60c01f616e888005c01ae7000ee080008907092c800e0802ff901ec38819e211694000c0805cf9005dd4804803991c0292080074b16ac10801808001b100dc808030083313300006080129a65b40030020ed400321899c8004637662c001482763c002ecc8298008a080cc8b0072b4800808007270023b480de080e84f0018c88070095dbad0000188302082492b00011c80060802a5f091a788016,
  0x80004f080006b04ce79001238a12c0006133278003c2286600006083517700021c8084080aca9007b6c805a4b14b8005c02ae6000a6d53054000208001611555f0846808015d701c84080220347dc000608020e7033f908048084a3d100006080200802a6d0088a0801c0800053064ab8801202538c00de029358031408075b90003208120109760004208001fd0800281061c3d000a03bc5800380830b210001b8807803b5d800220804b4005003d12c001007605c013a0800e3b004b10800404426800387e20a8000a0801615002a84803608000fb080013d017ce9009808ec60500002881b04c0198011e10fdac000c9fbf640096080249b00bb08812c0802abb006090805c0800af10a6c88804c080007f109800801a44d59c004602a2400018080118d0124b080387446a00028147f9000ba08016af004a4c8008080042d035e5480ac31e78c0138,
  0x80052f019a88800602a09c00201c22bc00b80807a9f000b1c800e0811975000a40800c344d38003a0a7de40014080be9f00072480060800bfb01988080047b2f88005408000a301d6d080140800a31109eb8802a606d34008a10000a70fdb408066082bee30005cc80b4085aa3900004c80060807087000500801e0801b8300a85c80663ec698003c082db230003808012d9a6d4000c080118d001a6c801e0804bdd00666880600819eb3001498802408266a50004008004200000b15c2e8803c080e7fb004c80800208058a9004eac80161c82d000145cf0d8004e04cdec003008c7c8500004480521dc7480014028820001c09b9235000018800264b2d4001e08028130600b883a00815a5b000318821e08001f7009e0c82a61d21e000ea0c39d1700000480a242ebe8006c0a64df90000108058080154900ac808008080062fb731f0800a082d955000054800208006650065188018080c8dd0097488010,
  0x8323530002e8812808000bf26b408800a0800611128664802a08042d3015540802004dd800084080d20d0039e8833a26712c0210254c94002408006cd5fbbfc802608006c502de3080661aa9c400ea1e8c90011a08012b31b7f4c80161c8c3000140838dbb000098805204b444001e0f8bf8001eabddf4000e01f250001e0e4364009a67398000240802335075858805c08005cf045880801e026f5c06f6080314300716880940800bb70c0b708054052ae8001808025310931f880141395b00066028514000408000bf29ac5480060294f000bc0801337002d8880242d3730001c0800829005f588042a1abf4001e767ef8008401ce30007a0800fb500cc2c80700c4704002603b4d0012a08004c7080051700a2e500540804297001dac80b008ce01100008c80fa0801edd01392085be05e61401ec10000494456a48020080224b00ecfc803a,
  0x1f1658002a080015108af0c803006ea84002a0801343000ff0803c17194800b60806d610192c48048b7a30c003002671c001c0806ccb014514800e080f8e7000218813e18c4cc012a0235c801922c82cc01bec8ab98007e0801ec1000a7c80d80801a4d1d216c803004f18400400802329006b64800c3f939c017062ae5400169ee458006836366800041ea1d0001e0800f5300426c802a0800eb10c258080d808007d311cf10801408001f30d52c8803c0800bb9361910801e080438b00adfc8028080007f0591b480188f3de4003c0804a890012b48578080008908002e301dcfd00280800313012f9c80600829a8900030c803e0802cef098380801c0b3f880044b03cc000de36d24c00460cd7580008281b48000a0809a4f0018fc8074324dc4004c0802d4d004704806e0800bc3008d68808e081cb49000c3c807e087debd000120805c0800409318e1881d8,
  0x8708b30000a4808e08006adc7621880500b02d800100801a69047568800c080015d08001d3012871000c045318001208005d10535ec80300806b9f00b6948018083baaf0000cc80420800c7706efa0804e55d544007208101f5000c6080560528ec002a0380e00048758bf00042287ca407481468bc002a080040f0163088006080002b080004906318d0012b5e76800921691cc003c02023c00b201b888004e161214004ec0450000ce08c81eb00001c805a08003fd06fa708012080694300064c803468802c0008263a1c001c84d884006e080aa470005008012081018900018480240807591000584800401fa4c0002080094300f4d8800a0800b2992780480f208710210001d08402026164007806714400b8070fec00de0871b00042098904003208037ab011a0880220550ec002413f77c011008ef66f00004c80e8085044900023480ea,
  0x301b8004ec22f84006a08000d3080010705c3b90074718c400064080191502d4c880385f2af800a80469e80010080204d00424880440841f001b0ce809000ccc24a78028e24bd44001034dfc4003666f6f000120807c37004e84804847874c00147cb1b40030bbbc1400a80801d9f014144836c081d66b0004ac80e4080289f003ae4800a080e131003b7080a87de1a0000e9c985400a008002e300b2a480240800257010a04801e01a40000668549ac004e08009a964b88880200807907004e688010b72bf80036080f82d00084c80260800239059d8080043c77e8006c0232e0000c3a2c780090122838006e08003fd00b5fc81b408003b92bcbb4826c12afc4018433b394001e44c7180050081af530007e880120801bd101e3348040080566b0046bc808c0855a9500003480cc04922c01da7b8ce0001e,
  0x361dc8003c08001070322c08034082ed3900061880080801bc505c8488022080235300813c805a08005bf9de4b0801405e4a8006c02c6f0008a080055d0067e48048080144d00f58c8004080010708003a90242f500442f97dc004e082b7b700050080c660637c0006081dbf3000538804207b49400181d14ac00a006b4b4000e0800971092198800c1e2e40001208011d70722b480720801471001288802a080bef300064c80a606dd5800440804ac500fe5080160800db700abcc801e08000953aad1880541f5300001408035bd0029d880600802c23015ba880a241185c004e080fc370002f88360080f7cf002108812c08002c50f90e081aa08008e900a0dc800403a7f4001208079ff005e20807e1c3a34005005203c00280801cc90014ac8096080988002c08006df009b90803c08005f3004b38806a1518240264375ce4005a082835d000168800208018df0087f48058200000579695c800e,
  0x609a3800180d2a38000c080019908002ab045d81005c2d9f9800280801a35032ec8800620688c0090521514003c2ae7e400029d8c500010644f1000d2080ddf50001a480d21443a8005008f9c05000028811206222c0134022624000c400d5c005408019db0ff86c800c1061fc0142080071353a96080840d0e18010208006f705595c809e08fd98700002880a23b476c00e208003df006570805408030fb00310881fa20e51c002a08186790015e0800c0800fd30015f8802403334000dc080275f0077e8c04a5bb60400c408045130194ac803608000e3081c00806c038658007227815400c2046fc0001e0818fad0015ac80480801529007db4802814d78c01ce0a9e780198080003d0fc55880140800115055af08058080024b2f4000801a08016af1d8ed4809408001d300e34c858e2131c800260801b23006afc80125927480030,
  0x8007cd01c2c0803c08010e7023a488030022128023a080101f00be8c805c080d0330068cc80240813e7d00284c8036026fd8003a0800a61006edc805a0800f0d17b920801408005c9016aa880121074ac00340c5ae4000e0802b3d00e2d0800a080069d00ae6c803c0eaa44003208185f50001a080d65d936c00c813fe4c035208008f51eb340805604c12c00e40f45a4001c080026b09db84803c08001eb8ab9ac80480837b9b00066c8044080faab0008d48058c1889400ce08009490d7068816e0840f9900006482520800cb32479d880280440280026080089f010db4800c0801421001204805408fc5c0034080562f01e924807808007bb15bea480c00801091011e14800608011ab00c5b8804a629aac00a8a511bc00220800e570010b08086080dff3005f6c8022080035f006f00801266eff40054c890340036080044f0e6628811005e1c80450080c311000da8808a0a2af40016,
  0x800d7900125480b40800c6d05676c81be080031d012478800a0800f470049148002080181d05b810808e387a2c003c080033700aecc806e0800761071440802a4971dc00182ce7840048080004308000d306b7ed001810e4ac006a019c08008008031c30401688070080025f01f6f8800e2462a4000a0921ce7000018815e4e4c6c0064080089f3f1764801a084b0fb0000a080480801079003ef081f01c27b003f808196ab000b80801e02b79c001c080fdc00140800dd500aebc8006080033515c6b880340a6ef000027fcafc006004a14c001ecdeef0000402be48000809ecc80034080042561f650801e08027550a2ec480920801f1b0111108018bded20003a020cc4000808054190006ec8006025d9000be0b898c000608021e90019c881b0085245d0000a88042032004013a24cdf001245b0188009e0adabc02b83c8bdc005e,
  0x124338006e081aadf0007c4802a08015670047188064080017f03e67080183e29e000081d4cb0006a0800bf50068ac800e1fef2005700800425287a408046080f63500051c801a2ba98000160801c0900810c80120800e2f008bb080181821000080080006d08000ef1fe20100100eb020003264839402ca0afcb801e008dc07f000038806408045110033608012157ee4000e08004190083208022082a83900006c80540480cc0012083ffdd0000f0800e28ebfc001e2024c800c4080031d01b3f080020819883000164800a0800eb100b418811408bf2ab000090801a951044006408001a35e98e4803077f364001e0295f800ba17456401f81b6984001208001b106cb1080180c096000140802969005a38809008039790018988040080022308002cf006d99000208010af006034805407f2ac000a08050c90027a88032080264b02396c804608a55801820e80f401fc,
  0x80094d0c582880040800af10067b0804ad3b3ac00360801b05000df080d007deb0017c1e15680126083d019000344816624e3a00240555ea0031803147000540540780062b0d6bc0066080025900d508801c098b8000200800287046c40803ab01a8c00080800d0f04df44801e08002815589808028080076d057210800208007ed0099c4804c08025190060fc80142888740042afa3f800600800481011be8803405ae40003c08007c900eec88014080138b004c60806625cba4022c080010f25649480e608000b5020b7084260375d401a432093c0084633c8c0004080031d04593c807e08083410008d0802c837c88002e0800683003654801836873c00360839b5d0000c0802608002dd00b66c80d636e23800120199d4003c03ceac0042080005908003c703bc29001e0801aad076cbc8038081de6d00025480106687e40044080098f0082fc8046,
  0x34707000720bab040002080188f119d88801c0815fe9000150805408a79510000a880b68e148c04a20800dd31f6968846208007610b919c8048300684001a0802e2d026ed0802a080417b0102dc80107e32dc00660801147005190803e0555d40012045dd000040a7ce80018a8ef88002c08013bb003860807e082df7100010c804208102ad003c208004080694300f1f8804a080283f06e9d4802a08000e900f850809005ee1001e40800c890d0848800208186d10008b480180800305021c2c800a316680001e080002f080009705a4bd0344aef50c01aa0801a21017f98839608002c5138d6c80420918b8000408025430a10108002080010d0800503011b850028ccc2340014080238f033e148064084c1c300012c801862fe1400060800035080003d172b910066475f74003208002950a2b0080640802db50013f8801401faf000280801271000cc0801e0807a050002ac80a21373400026128a94004e,
  0x801ca5002c04801e0809851003f30802402596800ae080c6410018b481da240618045c247da0001808001cf01da30800c063df8013a42fbcc0100080110500182480545d854400301c146c003804614400100802b4f0336fc8018425d54000e080230b02488080960800aa902ce3c806c0306c400360800581587e70803a0800c7708cc7c800808001cd03eb84802a0833ac900018880060dab34002a1a9348003408010fd00d590806008003770279f084d008000c50c1bb080e402b9780246080ffc700062c81b025f66400105c0ff4008408008e9018984802a16d8e0001e09e305f00000c801283b080002c0af1d8002e080005908001511ebf05000e0969f55000010807c11a3a800361298ac000208d344500003880040800a63006b40802406604800081152080024807c200028024e70001a080010d0355f4801c087c649000114802a,
  0x8000470bf40080080800dc75ddf70802a08030d100eccc808e08090e9009a8080200802add01f0c08006080dccf00314c800c0805633000d7c800608016f70213d0800c1466a8003c0801393054880804e0800137028f0480b4080006d08002f907f1e5002a13f0d8002208044ad0295bc800828eeb4001608012af005388802c0800a7502ee10800a2534ac001a0800493009bf88004080098f107a0080b408001990104e8806e08002b300d02480721d69f8000c080d4f5000c40801e0802c2f00054480185ac25c007e22d31804d429333002ac080083f29b3a8804c08005b300f3c080544acad8006008022870fa2a880020800035148c54800a0803e090075c0803202854c000a022ba8006e053e7c000c2204cc0028080169700a1c48072b07420012808ebe4100001080240f3a48003c1ae7300046028e24000208000c57d3e00801c08b8a8001e080d7a7001fa4802a5ec0c80066,
  0x800647305d90800e08012470a9c648010c86f04000e0804429008a2880b40800b57003fb0801e0df48c007e0815589000c58803a127be400480416f40012080045dce2f5080ec0a0588003a0cd4f400ba080089f1ab470802a259a7c00bc27ad5c007c0800dff024c5483329adb480094080006708000b50b98e10110080025727fb00800408019792212c880080aaa5d30000088030080097119e8a88070255e58029c080100f001db080780801597139e808012083829f0000448036a610b00028581760008c04799800120803bcb005ec4802808b0ec001208fa900054d4d318000c6232b0008608022b7001a3c80520800013711d80c00208014b107034c801608002d7080042700c271004a080017fa9247c801e1a578000280c129000ba4e3684010808031610006fc85be110b500240026a30003808001fd02d6408028d1e2f0003c0845d97000078803c,
  0x80201b00276c803208023e3053c80802a080082100457480c001ad6401f20830d57000a28814e080050b00b0648008460d440010082327f00036c800608004191e7a70800608026c900201c800209743d1000020806a080016708001b7017575010415dbbc01ce08008e90b83a881026b2124016849e9d400643cb5140006080010f0204c0801808000e90800151356431009608335350001bc8048cd9e84002a08011ab00108080fc03ed1801dc136eb0009a2913fc0182128068002808338b900007880260ce614000c0eb9c400720801b91001d00802e080061f01d7cc8020055c5401180803e87031d04805607913800420bee241000004807c081a61d0001bc812e0802735002b7082aa08004813f6414801a080e369002038806408003970f8e20800608b089100009c80320800955004210802e1c562401522bb61000366fedec00840800b89009f6481542cfa3c00300803be104485c8012,
  0x80193108cf44802e080071f0070e0804a5f5a5403240808ab300b16480d2080560f0255e080163f3804002c08004450110548018172a74008208384970005b8802408001a30b64608056778dcc008208005bf4b6c908012086f4970001148006080006d020ac08042d66a7c001e080008314cb80804a097b0400101759d4003208002ab00933880a829177801ec16d440030c08014b7007078801e72f22400040800e4b12c8dc801830702c009c8ad224006e1199600004084d68002a080026900a3ec801e0801aad022668803c03baf000060803f650122dc804e08137a10000d8802002262800541706000004080042701864880420801ead013d4c803808000e509068c80220df140010217b29c01f2607ea8002a0822f9100009c80660b5ae8004a03be3c000c083d62d00017c801c0805a5b0003b4803c0244ec000e049040002e,
  0x24ce78004c11e2f00018080009d080023b0510c10056080a03900680c8012d765f000d0080299b08b650807a08005e707d83c80e408001b1089b0c8052051990005008018b300c5f0813c08002f500b0588264024090000e0364cc0012065ad000243a5488000643b5bc004e080042d06326080a0080556701a8e0808408000e31a69e8803207aa34002e08000a308000b522ada900ae099551100000c83c6308310009e0813c790000ec8018020bdc0048080a6c100089c802208002e3016950802406ce88003275472c00c401efb4013a06f0880172046c2c00120800029080003d081f01000204094c001808000c702041c804c0820275000624801a0805c1d00aa008048302a7000de59b2d4012a0817c59000120807e0f036c002a0800ceb3635d0833e04728400be08008271851788030080c3830077b88002080017b080048b00cd650028180001152704c812634b438000e,
  0x868b0900003c807a1c122800060808b0d0001ac802a080051504c97880400801091038a488038080c4b7000578803c080007f05f000800a084bba50001a480360818b57000180804e19dcc400600800355010ca4809816bb24013801f72c01a231344005d2081ab5500026c804803754c0058080300d00756c803c084d18300003c80080804bb5000a9c808218a2300048080001708003ad14dfc1000808000e908000fb02d2510006081390d0002ec80b20806023006840800808000710eb0f080903aabd0003a04998c001208007518dd5d8805408095cf006150803c0802f4d031d28801259e11c003899603402b8aad56c0130080792b012fe480320849dd70000708042080191b0f65848082afedc800420801319079a7c802c08007e1ae65bc801008000c703ea6c80f00800dfd01da9c80360801f1b002f40808c0815e450008188022080245f02daa4807835f904003ccaef6c00fe0802975003880819008001cf0c072080ec,
  0x8025970017c8804631d70c007e024900003c161a48002605770c003cc2302c00100a8f44d00000c825494ca8c000a080b5df001e78840a4eb05c00360800a13002f6880b405170000161f3ca4002c0803afd01b58c800a6c89880062080519700e6bc80280804d8d002eec80020800445032330803c1d37f800963c3194005e1f6a7000d82c79c0006c9c5028001227ae84007206cea000a808003d101daf08026080010f0221b480827c0740009008b3f41000060807408d92800900809caf00212881bc0c0fe00004080023903280886f0080017b00a5d8800c080f359000d20802602512c00180801ba7076e74804e05426800700dd088008a08002ddc8229c80080803a03000b84803437350c001280ce68001808357df00022880080824db70002088058406c380002d65a4c003a396db0002a,
  0x1eb9c00180806c19004a4480300800355036e8480040829f3300015c8006b6a210005008018710796d08160080003b8b7fd0811004e23000600800c070e1f50809403fcd80312080003d08000c7065b2d01e608047fb002e68803c0823e81000d20806e024e3c002a0809a610001f0801e080343708b094800a132c60006208000c52ed54c800408185890015fc80600d122c0072080be75004050800e080010d08001bb015f35002e1213c800262b2d540006080097703a4e0804209576400640a092c006203ab70001e896704002413cf9c002e06def000620800a5700a90c80c01c8014008808003d10bf874802a2b768801a68fe1cc06340760ec002a08001250800161292f81001408010f1000d28801e9f593c00240804f670015a4802a0803f910143808030080132717a8e080300574c0000a0802e19030aa4802008055c90060f4802212988800420ed4a4000e,
  0x91e7c004812766c001e0cab08004670ad54008001cf540120089c9c010818a4140574080055d6145a4801818db2400540800dbd1f457480021359e8000c0806467002500804802a47001c008013f90024f080d40d70380012080720700ff4c800a04d010002003055000460801acf0028bc8024061fbc00028f132800580804c150043f8801408004c701f360803c08014210179f8800a080027707fb0c801219d910004a0f2dec000a0807d330003a88014a01260008e216d2c001e055f38001a933e7400700e7594010286835001b008007792be8108114078378023a6fe46c01220813adb000430810608023a700585c80986909bc0066123118006a5ed97c01d0da594c002203e9d0003648ff84000236bbc000120804ab100a8a4801e4410e00006,
  0x9309100022032214005c1c63c40024080038b00fb2c80460860c590001e08054092678d00001882fc2c78c0057a0607d4000c093ef8300000c800c08000e3029afc8018080a351009fb4800c082f4530000b480e0080044305ef0c809c509b6400300804c1b00430480361659d0001c08005cb252768802a0800757019e0c8006080079f0184f88042ad7684002c106d2400184dcd34004e10000290cad5080181443e000b41469a800781fe178007808001f308005d1010aa900280617b800381d2798002a08005d501d5b4800605cab80088080031d027be8805011507803dc03e130047a8a24cc004208088030001c88006080199304a934804808000a7080011b03a4c5002a080e1010023588014080438d0082c0809a0824c2b000c3c808c081f8fd0007cc8036026128001c0739b00068080ddcf006a008018080011b029c5080a21048340034080f9e90003e48050,
  0x3a1b14000e080094f9e1d0080100801843289ce08030080036d00828080420a88ac00240800e87009bdc80c6080062f005e988090087b58022202f5d4000e080bfd5009f9880660806f830151b4806c0800649141224807003330c046eb83368002a08640c00a40444d400466f3ae0002c0949b8002a08273b9000f14807805846c007018f21c0006044b680014affed00054166eb8000612506c00700800a31010f2c8062050f180034020a30000e0301cc000405c6c4002a08004bd012b88806e96358406ae1e410001245b34b800125c1bc4000c080478300687c8066336ff0004a08095b10036ac80427540e80022036d8c00020250d00048083ed79000040802e0801d3f06db6c80380802f7d0034b480180e910400348ee0cc002c084c2c700032c809a0800bb70170d08050,
  0x80468b027c24806ea10ff800280801f0f0008b880240802291019bc08036080de610009b484b00233640062080c1e70036b0801823f80000b80d9bf0005c5b4ca8005e08020c50081cc837a93e90800100807c73006e28804401c8800016159f3c00180d9c5c00fe6267f8000c080a9d9000230800c089777d0000b880523ed4a400060836881000438803208019c700d96c802ac85d5000480802ba900c500801c03dea8002a08010f3004a64802c0802cdb0089ec8034080023b0682a4801e080571f00d1888068085dbad0000b880f668ade4008e08c9a000140804963014c3880b20801f4b002cc483c8058324004058ff440008903544004e083d6e70003b8800c0806ebd004240805a08003cb0e4afc84b04e8f54001e01a81000482d832000c6100004307d83480220801e4f001470803c1468f8003602d0e400380963ec500001c8010,
  0x29564000c08000b50a2c7480220800a570bddb080080a65a0001e0800095080050b01865d006601c378001e080addb001ad48006085b08700005080ca93d224001e08004490800517008c41005cb8a88800308d4df8002a822f74006008048b900cea48052337e900062090672f00001481f8080661d0104fc80ba1a2b8801620802e03090f0480780ad89c059a03e860001e24517c001008065ad004494803608000c508000ef01b76900060800209c282548008080277f06524c801608039010383d080240800c250052088072b8dc1c0042080473902efe0801e0801343000b7c805a0800c5f36b190802a03c9cc002a080daf50003a880240805e0700ec4080200800e21002000803028000059291a08016080107b00aefc803202027002dc0809841000ec8802e03852c000c08000c108000ef8eee1d00620805083001220804801c9f000160800aab04a61c809601bbb800d802c26800080807f61007a988022,
  0xaf08a0004c04e138003e06b02c00120804ad5000c088018089bc4700006880cc0800c73002960801008002ab03b40080421d62bc00020800c0b018748801c0804c730003c080506c43a0003405e45800140805a850039b080160a2747100000c8056080033b03a318801e0800fb301651c809608040b7003d90801e1a3ac4000c080337900c73c810208005171e0d48816c0801069015de082720802e3300597480f4080563f00c804802c08018490050ec8018080f8dd000c7c800a0802cb3000858803203acac010608001a32e48c8808c0804847014650801e06bb4c00640824f8900006c808a07f428001e15548401b608002950199b0814a0800257007ddc802c043204001c0800347005e5c801a07641800b457635001002aa0b0035a203b8c00840800b6f019af4801209cff0000608003fd0513cc8048080ff5b0004ec800e08009c70028e880a008c62ab000018800e0924eb90000348078,
  0x8003010130b884260708ec0010080004fad073c80ae0803f8b0077a0801a1aed84001cb60f4c001a3a8d40007801ac90001c8052d80008096fc800343ea420001e0800b1507d6dc80080815a990001cc80160a1418000c080015b080022d01a731005408005ab00b9e8800229c764000a0801537198ed0800c421248005626c5e4006608002a107c4c0803002cc6000487f963000be0800e8f00c86482460276a8027608025e1001944801206cc78006c080f871003c6083a2080009d341484804a080630d001ac8803408011ef001560806e0800f31000f04800a8b509000420805bd500461480140800b1b05af14806c08002ab00f01c8016080cc2b0052808050080004fd0f160804e0800b5d00ec9c80180dd2dc002464109c0042080383502a4a8800a238734006e082af6b00053880960823bc10008a480b2889f98007a0662fc00240b31140036,
  0x333f240050080d4c5002ddc802a644980000c080b6ed0056d880180aa4bdd0000088066288d54006c05b97c005e388f980014080286700323080106550500050045e30002201c3ec0062080068500cd28802a08007d300bbb480780807b55001d3c800608da1c7000058801e0800c8305bf94803408003b902edc48020236cbc004e19df98017a0800e872ab1a4848c9bb2c40124080d169004a3480560818af9000c0880180807cf7000568801203d9940148146e8c021208060ad0013108052080475100fa2c80080800c770032b480160205b0000206f14c005a081610b000128801c0f72c0000c08000435f18b88006925914001ea7efe000302f088000206c8540003a92946c002008008050073b4801c08009a300462c80320804dd70058d080c408017d52192e8806c0954c7f000030804e1b6cb4015205657002020805b9702a9248212,
  0x2648e40072081c1170005b0800a86d504002a050aa800a808a2f8b000018801e08012fd03b82c8074080e17f0001ac809c0801b591876cc803609fed8d000010800c08079ab003368805e1c94940074080803f0002bc83f60b2c8130000088022026cf4000609b568002601feac0010080014b080015106e275002402df0c009e024ed8001e0800581084d0480e85beef4004e08004d5033b40814008002d7007b4080d0078960001e0800059076494800e205df8001c0801a4d0d983082c472940800021d7d34002a0800a3d3c1030801e08000ad08000c701a925005a31e740002402d75800540801003001ab0809a0802abb024864801a135b08001208007ed00d364809408001f30203dc809608001df0f00f08018085d5db00024083f025866000620800f4f00a1cc80520800dc718dcf880026d35a4000a080013d07cb608060080003b08001a355956100120801e6d0112a480501d1ea40034,
  0x80007f064a40806e0e299c012a0800d21135d5081ca02b46c001e080085f012d40802a08000b313fef48012080070944b448801c080546d003d50810a0330c4000a08006d99f7db88074080029501ec8081ea0800047529914800e09e690008208007510146ac8006080002909fd80804aa7d704006c420a84004c047ab4002c41fa1c0088080028104754480188b9974001408032990021ec807e08005f300aac0838813b9f000020805a5b0232f483d2356668002e077514001e080631d0005108002080cc8b001e8c809623fb40001208153a700257c802208001df3e88188080080205f036358802a0820e150000c4801c0c321c000e080080f01745080424249c400580801c8b02ca54800e0813c930010a080464463c4004208002510a1c10803c080071307b558801401e6b0003c08004ebaa2768809641209c000a0808fef00bd18802a030d2c009e65d478005a,
  0x81c8c5000bb480a6085a00b000108804a0807ea700b3d480241626ac00720770c8005208007ed9a3e54846427c3a4003036d91c00460808f9f0008a080080a77b0007c080094f01e228800e0282a40070038c340072d89dc800541199d00050083a751000290800606bf2c006c0801d4b0d90cc801c08015c51d01b4802c08002871a9764800634d8700030083f3470000d08004b0b7b800b408001f7199aa0803c0800757001f388062080307d0020e4805408011e700244480780958cdd000034809408005d100744c80f2080060761730080e21041cc0110085b9c100007481c2027388013c02052001be021c04006a205710004412b9c80028080006b08001191ab3f90020500de8000402de7000180801ab904548080665dd98c00140802ce902194480360800e4b09886080060ab5a4001608043a501606882b2083bb8b00008480600807a9b0034a48042,
  0x5a040000a41c3040168080766f00384c81a008003fb08004a900d18500700310ec01ca8217b803049331e0000e3c766c00282a27fc00720dbed0004a0838f6b000554804815442c0022080c119006498802c076f90003001adb001902f0a30002c080015d0800269010df9004e080a493006ebc802a080031d206438806408003f5160e00801208002b326c12480b002370400462e8ff0005027b9500024053fc8002808008270044888014080095f11cb10802205c94c000608165ef0018c080c80574d0051438887802c40e6d0000060c557400502917cc00ca3f6240006c08091270044b88002080044f01a3ec803012a844001e0801de10a20e8807c08d5d000020e665c00400800cf7001b9c8018080284900072c801a08001670389d880060800a3900d31c8006080013703abb0800c08429f70003c8809c08018eb012a00801e,
  0x56181c0084080308500086480060800137163c80806cbc1d980014325e8000fc08002dd08003010141b901843178800056229c1c005e08001af0776588084ce01300008080051102d800801008dc60000e0cb176300000480160803079034f088020080074b170d38800a4a6e14005079987c011e1bbdd8002c03b170001c1657380048080038b043d588020075a88028001d98801140800e1704c0e0800e2017fc00c6082d78700050880101cbeb805960379f400221538280026a81cf4010e272cc0001201d9ec00040800cb500afa48042080023904dd90808c259078003408042dd0177f080201c81f00046080152b0202d480923684a000961a6fa400360800347037858801238d614003a0801039011f1080362f6574006c01c32c000e1973b00058080103d0227a080320bc17c001e,
  0x8003138b9cb0821607b7740138080032915336c819e0809ca3000dc8813e06f0fc0062080018504e9f88022d292c400086bfd5c00660825fcf00050880060802077004664800c22e364004808013ed000d7c801c080489b000f84804457162400280809b1d000e4c8138047e74017a0800761005cd0802a60a62c000808000a3080052f024f2d001e08007f7941e7080360f5e54005808005fb60e484808c116824003a0809509001e788008cfbeb800424b025400247abbc400340800b1b00878480e64ac8e800120800493004ccc80347614e4002408002870100ec800208000fb022c4080126a1e94002463a454019808001078e74dc813c098997d00000c81882f923400fc43057404920831e17000400801c080b95100061880260803b230087bc80040809c4001e033e58004211b1dc002458f11c000e0808f000400800c310c7e30801e,
  0x8a852800240800a210015d0804e4e76640010080050303819c804a081097900160080c00826315000b80809c1b8438003a116d24000e08000ad080016105f8b9006a49d79c00fe0c86f8007808011a703a4c8804c1f16a0007e01b66c004e1eda280020040a08003043c25800845f0a20002208103ed003cfc801e151020000c197c88007208003010116048006080232f00115880680c6da800ae083074f00068c815403dfec0290080bd6700079c816609059a900004881a0089ddf3000098801001d3280032080d375000124801054aa4c003050106c00320803ae50241f08004095f28004e080267b041334803008034af0004d4803608538d90000c0800889c290000a0e130c000e074d80004c0ca78801da06243c000e03564800060801087003f6480360800107080016126a22100540802f2700b55880f00801c2b0028488124,
  0x11d6880004129db0007e0800a2100231c80364ae42800240800f0700cae080a20800511004d1c805a0243d800780985f801941af1b000f473bca8000c0805c29028f50801201f2cc003808029c3010a3c80540803f6500cf4c800608008410841888012042fec00124d1e80003408006d3006b288032081772b00082c806c01a89c00220801e6d003558801a88dd94003008000bf080022d094b350010138384005408020ff0e09dc800209e3680018081ab9d0015288108083ba590002d880fa08000b3066384802408009710212c481a40800cfb63981c83781c44b40246bfccb800180208f8002c080e4550006d080420ab5b4002a1f2ae8006c0927391000040800608003730dc6b48096080c1030023f880120801a2f08da3c80b409473c500001c80280802ee70024b480064a0ee0003230e4ec00ae08002830cde20800608024cb000cf48018080c1ff0002cc8006,
  0x80046901d604808a54c018000e0805e2d001484801008062510060548026080020952b31080060803d1f001e94804c08007271443e4802c0809e9500484c8006137c480036698ecc00464082d0005a02186400300813ee50004148098081e83b0001348006080004908000651c8e01004e0801541003b2c800c20e414008e080052f04eab080141c02b8002ad4329c001267d2f0016608008c32ddee4807a08004d5004bb0808e080017f00e58c80b008002dd08002ef0280dd04620800b3f0378b081741db1d8005808deb800f86c8018004e0810237000524802204ce48005ab7225c006e5ec3e800102023c800020cc164000a0800dc9001c208008082b4570008b0804608098e300036c8060097700d00000c804ac1cdb0000408001fd08007db007f6900120af08c0062080076100ce80800c023a280004081cc1b000ba080180cc1b000ae036b7c022e0295680350,
  0x1433a4000a1aac48000c08016092dcae0801e080100f0c7e3c808a02f670001209a5f3d00000c801a06831800060815a57000244805e6293d000b40820d710000a8801e0801b3b008ed4802c08006c5a23ecc806a08027e30028e0804a08063ef0177048004080664d000894801227f7e0004e0981cdb00000c801808376af000594801a6de3200630080006b022e40824c0800fa30042b8802a08000290f310c80a00802ce100107480060806e03003858805c3e3230005e08097370037ec8024080051b0167c4801208001eb0a33388006080070900c66c803822333c000c192bcc000a0815dff001500806c02bea8001e29cfac000c080483100bfc4802a080001f08000e507ae81006827f070002808038b70007e08006080698900051c80380800025893f8c814808022870081b480141a52f4004833591400040803c970005c4805a08002e701ce60804a080205f039374838e080567100057081c8080018d031b60835a,
  0x800223048e88804e44118c00305c247c000608028ed02ed40802c080210d001808802808003d10286388020d12ce8000a08343c006208000d3015880804608026d50045b4800608068ff0002b8801808010af002b0880cc080015b01f7a080f202b2d4011408310c30000dc815c08008ef008c5c820e08009ef109d4080aada8384015c081a88500041c805ab078800010547aa0000c0588180078054678001e029f0400bc08060cd007f0480240805c1d0035b48006d84730001c081f2710018a88018a3a988000c0800191080049300d5f1000608055fd000924800c3e63ac008aac14a8004e0a5709300000c804a0801e4900f0688034080580f000c0080240802615066738818ebb17f401c20800b1101efb8839c08ea1c900002082d0080263b006340801008005270208e0805a08003df01a574805a6164880002080033b0069148040080059f0c88bc801a024e0000280800025080004f1ade710032,
  0x801915048360801808002e70085b0803008034450667b08030247770002a08004bd1a985c812e080023b132dc0808a02a2ec00a2080019900bd58801c080133706c1b080140a46c800340803f0d000c60807e080759100033c80600816b770021b4801e08003cb080044900553900a8080003d16c6f88032340fac01d4080014b08001d302a185000a08436b7000078803c08000110f6cc0801405c3c800f008007270c0d78810208043af0026a482a408057070017dc810e08003fb610c5080360800bc32234c48024093b94002402745c000c080732b014d24802001bcbc000466ff0c0036035748000808068570002a8803c08128ff00050080121e5d1c000608007cd002650804008027350008d080540801709004bd880780800151020da880844f04d003ec0801645002ed881002a13f800140c941000760807c19007cbc800812ee04003621a5f800a80212d8010e0802f1109c23c8198ae78c40232,
  0xa6634b000008831c080032945c480827c0803c5b0453a8801408a96c90000a0805a08500f300006480220800655003d3880560802273000794801e728080001208039a70031f48064080300d0013bc806608003df019c08803e117cdc000a8b50780002080011b0f7f24800a0f7860006208383f500010c803a080009701abf8800e026e2400763118e0001e08144ad00054c805a08003a9018450805608024a10f0c1480100800a6f001974810a088a57d00005082e608dbdc002606cb38010208016f727de44828608162170001c8809e64293400165f838000ae6ebe240074041e7c001833046c00e2a12d8800065305d40050080015b74dde480128c4b1800540240d0007008027c10184b08018079bc0003e0821c010000dc801c041364000c0800161012534805c080100300577c81d20803f3b049128810404027000e2080065b003984800ecd27900028,
  0x146ee000361008540056042f88000a0802b13009c84807a08001d304dbc0804055e6c0007e08007377125b480ae080048b0890e880120802f8304965c804281c3c00048080358d014af08080080a02100697080b824ccc000f807409000780801d99000fa080580800b1b001fb08006080089b00ba3c809024b7e40042080052f006f0080364ec24c005a0849600032d197c4005208d2e800e4080235904a070844c080044500ab08801808000df080062b014e29002408005d100c400802e0f29dc00b4089153d00009c8120b54184002408018a700bafc800e080009d01d6d880967698a40052329fb800320c24651000004803c08d08c00308e670c00160800679008a608042080137b01872c8062362af800a0080157f00e9b8801a0564ec00c408008ad0258b481a6098121f0000108012080098fbb2de4801e01d830008e0b69ac003004aed4009e,
  0x992f40001808009f7d68e1080200578b000120f59fc00b40815d6300019c80b2cbcbe0006c0b896800660a94ac01220800db71529f880ae08633f100022c82e0080056546ca1c8342b80f9800922e2c8c001c0800071042e3480060802159017af08032910264001c9d37dc005c0800ed530344c806a08001b708003d100cbe9000c02b71000020c79b85000004801e08000c504b1d0800608001c100f80c808a04c87000880803afd016a4081700803f3d00986080280800281006e1080b40c220800020880f5900002c8018171d0c001e0800bf5004168807c080061f008f40801250d0fc002008d8bc500007c801208024bb089eb8803003e038007876eed801260dfbd406ea03cea80024081e00002a0269bc005a2458d8002a0812fe50007cc802808001c100b0dc805a0a7ca0000844f750000a080009d08271c80180be7dc0036,
  0x804d330100c883ba0801df5017a6c845e3dd588007029c268006c08016750577b080180803199049e00802c4b92380022033c6c00920807489000340801602e98c007208272350005d0802c22f318000c080002f06af40806615910c001247f77000a20806409018bd4804608002a500540080bc088c66f00002880220604ec00240417e400180803091002cdc800e05a8f0000c0800133937f88803611dfc4001e564490014e0801a2f047c04806802e8ac001004e21c001a0815ee90008b08024080268100c4b88004081ea97000ea080720ac16d300000c800e219c20026e05c40c034e4599a8000e08009f503af64800408014bd032a0c802a0801fbb0f5370807835bb0000120801de1000a5c821c0803a15003ccc8098234844001204685000600801e0103cfd080f61ef604003c082c8c7000064801805195c004c080015d00c8648012,
  0x81b0d7000708801808000c13109688044779f9000b408001330200c880340800b230b5440843e56a39c00202ac4e40030080051708007c3004485001208045f50225808034080163903cac8803207bfac0018111e54006c08072d70121cc803a09256800623b55dc00720c653000343f26580014d6d5000028080a63d002370806018beb00002080b599001ef48088a710b4002a62fef8002c150eb000b408002237bd288800635aa840012080468d01cf78800ca980800030080078b002aa0801e16373c00360ee6280012c6a55c0012094f95f000010804608001e7033d8c81c8080011b00ed9c82164e10c8004a24afc4004808083d700022c804c24a5540002b8bc380006b6d944000c1c316c000c54656c001208009e321c3988016081082f0044948012080043f09049880140802cef0005f0800a15ed0c0012,
  0xa8edc0024080106915fb048018081a2c002a059e9801580586e80468035f18004c2204a0002408000c50800301014b090006080100f000f3c801808005cb03e9c48006080a699000870802008021fb0071f08034080016713cb78804a032264002a08319c90002808070286b60003008000250648c0801e15f75c001808035d5016f2c800e0e4a280054085227300007081500803d03005390813008008bd04539083140800a1f04afd8800408001cd0a9620805a08003d111b98c8006080e3570001e0801223e9440042b2dc5800b00a0c5802ce10f95c014c3f7b04001208005032de3c0805208091c004a08031a901775880361d82dc000c080dbad002bfc8108d7ef0400060801c81001c4880120c548c001808006ad33f74c80100804e9501c68c805a08024c502874080ae082675300009c8138481f74024c0803a630012cc800c08895bd00002480420800cfb01be40803c,
  0x8265f900032080300803f5901358080160800043080014b03d82500fc0a1534100000c80fc02fe5c0006080065513e40881ac08005a71bbe008052215a8400b41aa8c40002083f9bb0001d0804e08002e300dcb4803003fa54001e080096b011cf8802e0800577003024804ac2f788004c0800c6d01a9d0817a0a6c140552080025f00f6788006080109304fd9480620800aed003e18800c083b243000230806614b60c001e2a3b3800122280bc0016080994900be08803e080ae670072dc80460800cb9012990801408004fd005858801e08123d300208481a2081209b000e5881d60c3284000a080044319786880b0b2a1e8004605217c000289faf800720813b8b0000ec804e080eb850009c8819603141c000208005814a7068806c212a1001000806b41007a1080420806c8f0151448012080014b037e78801a08004690b215c80a808333ad00005c80940891a8300003c81346bcddc0084bd57a40094,
  0x1022a40024080073705bb9480160289500042080022306105c808c08005770654d4800c08009717b7fb4801e08004b1afb7c08022051ccc00060800fe9013bf0800c0800e1d01ae088006763e54007208001af0a4748800c0fb7f0005611d0dc0022166860005408004a300acc880183948a8004e08008bd00d6ec802a4f8588001a6f266c00160803bd101b648800e08015c10016cc802489c6b4003a08001015b0020801e080011908005ab0229ed000202666000d608005d10e05bc8030080637701bdd481222c653000644da1380006080078b80ca24800c69f9240048564c3c000c08294670003cc8018080038b0048848020080048109fb148096100000b6987a0864c080351d002f8881d608009f7011c5480120800745010bf88012083818900022480720802e79062e10800a080299b008d9c80260800bcf745c70801c109a5800209b10b8001201bd840028083cb2d0000848002,
  0x907c9f000010864e099f05100001c801008714d100006c801a94e3e0001e,
]

theorem S0 : RSFrame.seg 52065006000000 52065006997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010010511055114514445514554504554414555555554555554515555515514555555555515555515515455554555454515515414555555555555555555555555555515555555555555555555555555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065005991808 0x0 D0 7502 = true := by decide +kernel

theorem F : RSFrame.finOK 52065006000000 52065007000000 52065006997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010010511055114514445514554504554414555555554555554515555515514555555555515555515515455554555454515515414555555555555555555555555555515555555555555555555555555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065006 * 1000000 ≤ n → n < 52065007 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065006000000 52065005991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065006 <= b) (hhi : b < 52065007) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065006 52065007 RSData.cov b hb hlo hhi
