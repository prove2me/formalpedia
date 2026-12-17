-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065477
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:45.237677+00:00
-- url     : https://prove2.me/submissions/d0505d7b-7600-4e9e-a715-73732281ffc4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065477. Every even n in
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
  0x10e504007a0811677000de880400445c8001808055fd000b28803e080444b003d7c80220803d6f012f1880c80801dd70012888054043f10001008006850202508054080d16b0002888024080006d9d7940801e6e5f2c000669e718004408182890013f0808e08002a1073e9c80a2084545d000150801a25255401548ae84406e60867a7d0000e8804c08055c901fef08026080078d00416c802201a340003068c9a00036ce4cfc001a080079f02e7c0807608276f700006c801a0808447000ce0804c080157f1606988014598760003673411c000a08010212582a080081069d000d208002510083d480109eca8400745fd8b4006c01b0ec001203d4c8001814e8b8001cb31240010408134810006c8800a080042d0106ec802a0800d8500e7308080080018d08002a50485f1003a100007f86658c807206c2b800f808004cd0500188006080da7700074c804c0812d5100045c95f6,
  0x81864000e08ae2b700009880700800d1300aa28800808032630034288018080042d01845880100801da507f548803e08001d3183f448018080095522a0b4806008004bd16ebbc80360800dfd16fab082f808001d3035940c28e18d7dc000e0372e8008a0801297003dcc803004795c007009e19c000e0801b4107c6a8803008041ab0102b8803a080010f080033704fe0d00d40802c230090d4801c77c16c000e08000530adf188028080276d0991c88036097314300000c803810fde40166089af390000308014080069d040c28801ed721b400de0a91300040c12150005008001cd1682f0802e165bc4013a08018130829c0802a0800647006554864e08000df08001370190d100789ade6000222bfdc4000e080033d02f68080160882c3700009c8006084eb710002588018080410b024ee88012a399ec004e0281b80018080051b008208807e084a77f00003c802056177c001608006110042c080860804ce1001c9c8064,
  0x8001a3034d5c808208adc71000030801408003550205288024080813b010d0080f0c57620002e02265c005a1ef21002160800107080025100de55005c06bf4400222ae9e8001408003590f1840805408128e1003b9880d2025034021ca363240022082beeb000a08806608001c1080028d014fad038008002233263248046080068368d8a0803c7b5c28004e4e2394000e08020c305f45080760811645000c6c805404530c0036080016f043950801a92bcf40006892970009608120d300053c802a0dca900064080a2890002b8806e426734001c0804ded0292d4809e177b4800be49cfbc00e0081bd7b0000c482443d4d5400440b318c010870cc0c00a608000a3929af0803e082b2a900005c800a0854d09000060806008003d70ce3a0808c07623802da01bfcc01bc02cebc00240802a6b004554802408001c900c5dc8074080066500323c801c0800a573a28f48024,
  0x3161c40110080076100733c81ec0800cb501846481860b61cc700000880ac080015b08001af0f600101580268f0008e0800a2177fc7c80b6106ef8006a0cae3c007a08024af030700803a2c6a24000e094870004e0800a13001a2c800c080abaf00194c80300807b19012bec801c080043f03f81c8002080a53b000be080400e9460005a1c23e40024080003d08001b10466a5007808000890ea02480da0800971017300802808f43af00003081b008175db001d1081d62632fc05e6531948006e08008bf006bbc8106080292106c63080021b56b40006080025701fd60803008000b30800101058b810016081732d000a14803604669800360817fad000d74800ec55460002a0800dab1d04a4800a080009708001bb0bf4490026082228300046480300800617006af480120801b65131798809a534324000807150c004e09e79800360803bd7015904800a08263d7000f48800203ddbc001ed91158004e5b8464003c,
  0x8084ef0007e8800a08048070014f480c2080033b07a9c0804c02bc08005a173d6c000e813de800ba0801915005504800408069f7001c74803c7bec6400300802a8902d99c80b60803af3000628801215b044000c3144740024760c4c007008002f5007b8480980864a210000bc807802d4e4014204bcf0015e080739300bf44803a33552000e4adb3f8000e09baac004c051a2c00a4023b64003a08002d737fa8880140800fb5013180800c080013300b82880b4020b00001c08009350067f88078080019123b45880c802502802e60803e6301689c80f806c5a400063d6880006a08ced401fa2d00c80040080509f00c408801409793a700001080060803571001f0480160800b47001f088032080e21900209c804c0800aed118554802a080ae8f0001688044818b00017208010f1001aac813847d72c004e08057a900237080141370f80046,
  0x800a9f280b7880ec02305001380805d79006ec080c40802605044268820c281c6000160800c0b024e94803608001a30c3048801408006550039208066089695900008c800a0800d3d030c0080140b8d08003404f1d0001a0549ec00660800053080008905b311002a63038c00760810cff004290803c08017d5003f4880cc080af5d0004e08302080fa21001a6c802408006d90072c4802208005810133b0802c080376102ecb881723d6fec01e2090b29b000050824c080025901797880a20815cd70002e4800408020290061d480440fc21400fa3e42d0000808006cd0218e080340298f8005cc410000010630420002009a618f000020802805fe500042495e7c007e08014e3002730800e081a77d000644812606ab68009c0821ea5000670807208000e90232848030080010101e1f48190160a1c00180228b40078080040f070a0480060806d3f001fe0803208018ad01796c83e20800a3d0058f881d0,
  0x3a18c8000808728f5000028804ebe1654005408006f100bb848592086729500003080604078500036065f1c001a08ca70001c0822085000678801a2165b4002e080015b0dfd28808a0944d6d00000c8020080098f001cf4801e080013901a5a8808a0d697c008a0b2f70000a08001c901ee4c80fe0800bfb9f422080e208000470be35c809e081ec4f0002e08118059e50004808010a503e3a0800c080273701fa58801e08024d70007a4800815827c0072156f38001808085db0006888040085709d000048803e02af1400780c93c4b000004816617e2f0026c080738015a031fa400ea0800d1f00231080801a347000160803e41009a44802002698400720813ea1000a4080460802c2f00069c806641fc58020661de04021408064c900459c800808011d101b964801809178400160a20d8003c14751000140a2874300000880dc080608500057080b4,
  0x81d52700159c800e03dc00004c0800061056b98800e207e9c000a856e78005a080088302f7b48084080021d274d048008081041b002384802409730c003016122400060477580010276888001e03789c000e8df1c00018080045500daf0802a7378fc001e08111eb00038080880e79f0000e07d1c4000408001670c057c804a59ef7800460ce58c005c0800b6f066b74803c08f64bd00004c804e08181970004a0804ca061e8053408005db686be08276080701900f924800824f604008408c976f00006480d00881bb700002480320e0548004c1800c0002c08002ab02376880180805e8b0008f8800c0de8e0003c0803df3003d88805e1d03f400381a533c00a002492400080800d2d11ae9c801276cc58001626b554002440fd04003e156e68004608008cb034134801408023a70181b4803a3384300054,
  0x8001913bdfa4801009f735d00000c8030081095b003b34801208006b903586880680a1745700000880120853b3f000094806a08016750333c080aa5ab08c004601fb600066087bb0500012c8020082f4fd0006ac801018dd34000e080116f159608800a0817b930003b480d805958c025402aac4015c401a2c00300a049c00f009041af000014800c080cea70005d4805208000ef051a988060333d08005a08001a308006f700fbf5004e08000e3080043f0113590014080f7bd003c40816c08005b306c76882a80857961000068803c08002510386e080121f831c0016747d50001403561800c40460200032ad4604001001ee6400248cefec000808c169f00004c803408015d70332ac807208307450000d8801a04b3ac001c080009d0cc51c805612c6a0001055dac004620800fb300d31480740255d4044e40783800260800641003e2c80285379cc000e08008712fdf408052,
  0x813eef00052881380802f75003a08800656d39c002406a9a4003209f2b00022052494002027ba140018082f4430002248024086e84009025201c0022080230b00c93080567d62e4009a0801b2503e550806808005fb00e20080a008041ef0252c08314144c68002808002e70056b8806208006fd0028ac80f00802e250b441c85520807c19011300801c1e5ef8003808022630195e8800a080062b00453c8018080402100255c8006080999b0020e8804e08003b3005fac80123134b80026080349d0004f480100805d41003a748024d72a94000e79bdd8007c400000353e28080c208afa3500007c810c0dd0f4000208008050401e0803c0800fd1003ba8803c080074500c470804686547c0092080002f074140854c0b59d8004c31fa10008c021fe8003a08000e501704c80481800007277b6c806608adc330000188042044ae4001a080229d01741080280803fe9050a60813a,
  0x36539c00060800115b15d50800423c928001208008ad05b4ac800816a6840022860e50001208012df003e64802608000830722e0800405fb980038080178d001dd881605ff478002a0a89ef100000c80a8cfc2340062695b4000fa41c36400180800b5101119c8026022250005825eae0003201becc016029604c00f20800d8500234881121dd66c01be08003595ccca88012021cec000c94b67c007608000710bdf90801208003d10040ec807a0801aab000d8881a204086c00f808001f30109e4802e3bd49800080800755005f68801608412450004bc8042306a38005c02bd30007808000a72a82408222085661b00014c812453a96c000c054a2c005a08005db0800761003c4900380694e8004c0dba20005a4e2d24003008000fb12dc448042767d180018b8c93801e8080015104490881c6082793d0009cc8042,
  0x809931000d5c80120280f800183a54c8002a4ff284004e0803a5100c5288026080017f07cc54801e0800035080048b05bcc100760800d2b16b92482cc0803e2900089c80640800083080042d0a617d00e404c1dc009c06fd2c05a246d1100004b5708800500801f51000e98804c1536f0004801f0200002082f77f00018480360800a85001ab0804808004450258a0804608000e51467848002080f9310017b08042080cd510001dc800a0e96e80006080120d02a3cc806e08001071a6d10800a080230905acb4805a080599f000768804208175eb00038480689e045c00720800c1195d5508024084f6df00003880c6199f84000c1675840004049614003608004fd0119d0805c080625f0017a88054082d60d0001708034080da5f00025883685ac6b800a202f3a4014a080457f01ac0080b4052a68000408003130210f0800607f10400900800ceb00393c805a08002572fa810810434296801e6,
  0x81458d001194807808100ab0001a48020080eccf00295c8042080803f0154d08036080900700122c804e2c1b68008208009ef002ea4805a08008e90069f080e0080941300115082f2488c3404c8086670700002480f25ca488000415f030000e08014592f4c9480340800623080075100417d004a196dc8000a7a184c003214bb40001008314e1000060800e08166a50004dc80ae5bc0a800a20811389004a2c801808044db0010dc802e080033d02980880060f32dc00320806989000988801674bdf4008a0800455052008800201b52c0006088e799000088805a0615f4005202db4004ec116e08037405cd8000780a2ad1900001080280c6b40001e0f7b9c00120800a3945cba0805608022b70087ac801008004075d79d480260803a5b00fff88042d38f2c0022098700008c0a9b949000008804e08125db000334804e0801e710295f08018080169f061e80802a024dfc0010,
  0x45db0002608010f3042d2480360803865077af88036081f36900031c80ac08024df001554805a08000ad08000bf133621005413fbd800f60800061cb50d4801427309400a008001cd08003ad00b4b5004e118d28001a0800313a0d57c800a080028308002d70231c100ea0809e6f000aa480180817c59001a1c800c0875ac00141f44ac00883e06ac01e827b38c02e8080197905f824804c08178c900015c803c02b2e4006608014330de210803208001392329048034080016f012474802650868800f408015d70080d0804417132801ae0adea4009e047d1000f008003fd07bf70803a080074500db84807e025680002c08009eb0019b8802e200844003008005d1d2048c80a208004bd0121c8804a08065a100cc64800a080042511a78080902d43e00014057128000a36af1400560807ba10003b8800a0800a210204fc801867095c006e0800737027e38801001fc08000c08231b50001e0801e,
  0x74448001a080024102482c80102c8ddc00025d9e3000483ff6e001c647174405c40804f490062dc8008054ddc001208021b5001478802a080594d0002b4801e11d8f800880802185000dc8802008001af1471e8801c9b58000054080026502c11880060e5d040050237c7c00040c86ac000232aee0006408029e900ece8806e08655ff0000348010080006b6cda048014093ced3000014804e080077903fff880283c196800063e49cc00aad9a9780012c24ea400480805045004e1c801e093e37300003880580820f5f0007c8805008008ad1881f880060c316c00960802303000e908078080003b042200825207e39404480838cdd000504804a02f2b800100668580038083d03700006880f610d3e400280803e81054bdc805031900c002a0807ea7002258800a0871ba9000114802008236230000c48046080094d3538688080080eaeb0030288064,
  0x2ab6e4004c0846e2f00003c800c1abfec005a2c98b0006221481400be08024f70388b0803c08166db000348803e5e4ccc0006cd6430002a1e2044001c0800ad9006b34803664837800020c4c4c0030080569b003f0480425745d00052080460300d8cc80020800409007c78805a44667400420819a4d0000b0807c080095520c8c881862caf54013208003b300b62882ea060b8c0046080038f02d6788006083fce900012c804436349c0010080160f00872480620815f3d000ad0815017d53001c81a8360008a5a140c00300801feb0534948028080001f080060d10f5cd0002043438007608024cd01089c80aa08dd8cf00002880761713fc004808000b308000c503f00d0098081119700087480280800d03008f1c809e0dba600030a17b8000be08018b900da04804212288002f408336d300016880800817a3b00035880169d3adc000c0800b6f00c30c8006,
  0x804207000660806011f3a0004808001d36bf43081e6080f9710008dc80907c49ac026408035090014ac84b00800241010e9c801208002f9013ba880140801163001390801c081a81b001428800c08061390071a0805a0800b1190a9bc80028d0b98000608064c7004934802243d2c8004e0341f40008258c9400400cbdb400268ed66000780846ce5000110804e12f28c004e0897159000058801e749d9400060a267c500001080ba08020e70021ac803c08005cf37b3c484b0147cec00d208283d5000140804608098fb00092480029886d0001c1aa3d8000e080312d00164c801e08000fb088c60807605fa9c008c08021b302b6fc8102080052f073d4880d0080222500c168803c0804819008880804a082884900020c824a1ce048003c0cf4200024083a5770000a88006080129702e5cc80140809247000f148048d723ac0064a6095c004e0800f6b2708d0806c0a97880452,
  0x44104008e0800cfb113af0802adb6414007a2342c800e23b1b0402000801e9509f97c803c08002ab005eb481a2080006b530b3881380807a2d001938823c080052903718082348d0ad80028080059504534880020197bc00040801537000cfc801e0800bcb03e280804ad6924c000a06a5780014080062b2c953080460800dff0010d4802a080c07f0002d080840807303000588805c2e04b00022068e44002c152af4004808372c004203c82000ac0b63b8028a08002091e425c806a080261500b52082043ae76800443876500154021c18011468454001a00800f5b021f8080ea0844c150000448016080085148dc808050080006564e560803c0800c11006b08805a3fc514002808033a1002274804801acc400024b4f90001808e060002a41053c0018080c8110001248006502b70004e550e04003c080a6df00047c802e,
  0x6829780292094051300000c842867e2d4014a0807f630030a0811a0800ce30052048046081633300162080b4080149f00f828800ebc120c00101848b4001209a2c250000188096057744000c069a5c00360834f570001c8800caa7f3000366ed384000e085899700006880220806f85002f348080403e7c000a739fb0002654aebc0036080549d0016e880b208012d1002184805009f7bbb00001480160842a670000488062080971500017c823e0800581066df8859c04a65000ee02b28400d8080329f000fcc8006361938002c080788b000c20801001b6c000080800a6f076c108022080004f07caf48008081bc770010f48082080009d0fd368801e0800a814c78a48068a38fdc003c464a5c003c08149c5001184801c08f31c002a0834e7f0006308006080671f0004748002056840002e09130b300002480060800f170013c8802c28cf00000c433118004e,
  0x108f8c03e4060b0c01e058691c0090080be75005aac801271b588004603f87c001e081d75f000c308030080276d001a7080380805273000340801e0800af10304f4802830279c000805240c002e08a14310000d880660c597c003608006c500e2508024019b18001208108c1000dbc804808012df06732c801408e0009000014810c92f37c014a100008b0771c0804208021e900d9148030093ab7b00000c8120080031d0048e480145529040004041a24009208710b90001b88028280000308000c556a97944daa4c01c0050025e1400580771b400981a2bac022ea9fdf800720a3a6c001804528c001002f6dc001228daf000206dc250001020d0f0005a08147d10012fc808c0801b9d019c1c80520800049080021d076ec1006208014cb264db4800c02f144001008013450103d4800c0335f4005408ae679000054808a0b34900044,
  0x801e0100087882c40816c870001408250048ea0006211eff4001207c79800700801b6b049ae8800e08170bf000c4c800408002a500df448002082044d00073080ae7ca9ec000a080018d537cc0803022206000a2a8ebec0018087ad4002a0800dff007698800e080017b022d14801ca8efc4003c0b823c00b608267ef0000e0814e0a44e4005c09926a100001480ae0804813001eb0874a33edac001610c410002a3af1dc00ae0825e730000c080420800acf1a25e4801408022ed09351480068e7d08001c6a80f00024080081500cc788044080f04700160080100800a3107c9e0805602002400180800e1700c9148024080bd8f005f9c802208063eb004ab8800c080fe4b0041a0807a080dcd3004334801c08051f5003264802001b794005808003550c34ec80c00802f4b0333fc811005c7440042080026905cc608004080359901f848801a0801f39001b9480de08003df5afae881c2,
  0x812143003fdc81b698a698009a23e284071c22526c00581087bc001a08203d100045880420800c89629d4480100bb224005a080088313038080120212ac000608032a7002af0800e1607540034194664002a0823da9001188801e0800511005454808435fff40014102ac400ba5444f8001e08e63e7000014805a87c3c800047810200006529e3c00080800a9308ef2480340802a6b006d748086304270003608010210019ac801008004551b9f0c806008437a50002948008034b1c0022134c1000c601caac00181eeb5c022e01fb1800de08251dd00075c801e0800e170020a0811c4b2f3800183a5518001c080b8cd0003c080860817849000cf480b408655e10000ec802408005b359fefc8076080491902ef98834e0ede340012080052705f478805005e4680010688c08001a022b94003a0800185068130c014,
  0x809f7d007a0c800c0800623bd2734810208024fb01fb70804008007cd2b2db080260800be1a80f34802843de74014a085e0c70001e080c202656c004c081152d0003fc81b8080017b026d7c832e0490f800360665640056083df4900022080224cf9ec000602a630004239885c00480800a49001a94807a080123103bba8810c0803379004b30807808000ad0800161104ac10116080214901cd2c807201feb0005456e7380004039f000014113908004e080628300259480fc0833c4700014c81ba0800a930282f082ae0800d7922ef5c806407f5e4000e08018ad019e7080d6080049d00cec4809c037b24002408037d504e1748008080106900886480220802d65001e90801a080105105b894800625507000308c5090003c0804e910198b880823866dc003004e2dc00a2081bef30001b080300cce7000b405791800020bbacc001e0816e83000158802a145e640030,
  0x4f08ac003a08007d30271f881d6030d0c0012054ad8001c0800d8b008a90807a0800251080041b01cf35005808007bb03f84c808608014cb00238080d808000e50800455017bd1007830aba001b008000c1080026b01d38101ec080d6a5002fd8800c01e07000100408300030089cef9000030805a08001af00917481821360b800720ed4ac0060080016f08002b305b625000a08001eb0080a0803c23b9980042270f9c000208001e70a6a60802e03b6c4000c1382c400980805f77009e2c808e08000590f47a0806c0804eb3007c08814cb1f2f0016c02cd180072080006508a594807e0800281029898805c0803b230005008054037298001c0800859087de0812c23f8f8017008884cf0000288052044d8401b808002413a7b6c803c026404003a0460c8001e08023d50611ac800e81b5d00012080afa3000fc48028080953500f33c804e100001fa8a98080784fc95000e03f27b00072,
  0x8514f10000408298080b44300189083e445bfb8036e080028d015b0c800c4535a4002407c5ec000c08c569900002c801c080139d0899f4801e080044520c100802636370c002e080940100b5f880ae080023900cb9480384cf574001c04ed5c0062230c300064080a349000348800e3486740012080013d080058f01977900be0931b5b00000c8056674b60007015f18000500804459000820803408004550353e8807a5b4b3c0004bcb35c003e0800943012700805408303bf00009881fc145b600138cb463001200800e9b04011080848a9408038a08005fb1444d48050467864001e3430280036080091d0b82c4801e080a2af0004d0801e080977f000ae4801e080d66100060880940b2530002498adf8005a172c5c002a08050030005a0803e08000970273ac800c02f2fc003a15b6b8005013a078003c54610000060bde0b50000048024,
  0x818a490002e8806608007d33623048018969594002404bb940042080f2a7002760804839ad100050081def30002508066080cd67000344805804a27400504603b4004e08003b904db48809608004cd5df6c4803408f9640008080018d0460b4802235a15001f2085628d0002ac8002081435d0009f88712067adc001a080010d00e150801e080045d014d3480b40fe894002ab18048003c028ea00010041e8000320800d3d33500c800a19dcb8002a0805f0900c15c8072080c301000f90803203bfcc000608238670012208082396624000c75ec7c000602d1980020323db800040800043335610800608000c11ab8b4806c4a3d0c007e0e30100062ced33400122c7ce80012082d20b00061c803c08011470017bc802e080061726f55080321faf14006a1a29f800180611280056097324007c06603c0032,
  0x80491903ac4c8064030f24000861b05c002a0800067031b708058080038f08003a10090610018080acd9002250802c08004c1004d98804008e818006e0800c832a671c8010080241900528c804a0801db302f368805a08019b1000a84847a08017630f076083e808bc1df000030800608003d166d2248092080063d1806a0805208028c100324c8008094062f00001480640800371007a94805a898b90002c081a2730009b880580a21c8000601eedc001e080055100f360803608132d900123c8008080044500e09c8004b01cb400501b8c24000608002950e515080040801aad0d3e4880320a59d4001e38a8c800460829e970007ec807e08009850a8480805023bae0004e0800269080049301aad50004080771b0005ac804208001eb083ef8801a0825573000544803a0800599585f30805a76809c01d60826d2900017087500370900010080005308000a706b6710014253a78001808005cb06fcf880220ac434000c0806db100102c802a,
  0x2bef9001680802159150fc0847401b3a803d8080011b08001a502d9a9000e080fd85000704804208008c3036058802208003df01bf0c80081fdf74000c0bd143d000004801e0802f6f001ee0800c0b01d2700000880762744dc001208000677cc6f8801203030c006e080179500a2b8805e050afc001232c9b80002146a34001e34a9780042080657d000a0c8028b24694000c6d734c0002d2884800661f6f840024080096b14f12c807033015c006e2f0b2800c002e70801621fa65c032e08016cf0102d8803071b6c8046e26b914000e0800e2109fca080cc08070c7005408800c796690000637ec2c0016d3efd800240ca3b0001e0800305032bd4802a01f860006c080e3690002b88050dbe3c80048cc5d58006401c110008c0d33880018028568004008003c70e3208803e18694c0048,
  0x80254f014b2c806246ac4800100801d7d013ba8808072eb1800880801d710076f8801406e8f000a208005270dd824801208025e100a1f8809c08010870013d080880800049ce8380803c0800a75001ba88072d0cd64002688e14800580800f0d0efda88026030f4c011208091c900571880f20805c7d0052cc834c103794001808000fb080018d01b80500623dbb9800040804555000e4080260803a1501d7bc801208032b7000730801608003fd05ff7c802a080289f07aeb0809c15cd6801fe080120d2a0a4481ca0802d4300518880ac03633000a802f220000c08129fb0008e88036080134902468480080fc6bc007e839530002a126c7c001e08024df044fc0801e0805a77001cfc80180803335006454802208051a70104d080200800ceb0d9d5080300370d00006083b4df0000f4800a0800cf1814e90801808a6f6f000060805c4b0b18005e0800ffb014b14803c0805a0d00ab6c802c0800c610070dc80a6,
  0x1056400198080094d53f390801e080007f03a9e480520801a690435f080b00eee50012408172bb000258815e56f0a403b408002772f15e4802a0802cad0029908064142e18000c0800e1d04e030800ca08d38004e0800f6700197480120800137049ea8805408239c5000390801e3daf64001a710fc000c619ef5c0132323bd0000608009eb0038cc8052096720002a081c43b0002f4801e03b9d00036105dd4003eb701d800125c9b5400182d353c0094183b34001e08447110004b0804e3821f4001808005950040448102418f20000208024af006db4800c080768500038c8046080a53b005538805a08057d300219c807814f43c00300802627010c8c8582240ed0015251a07c0174070514001c08000171aa324800e0801c3d02d530801e085ca3100002c80121a5e10000c080010d0a01c8804c08001af82f5008030080002b43a8e0802a,
  0x33d740020080026921fd1c801c080002b08003010556a5002608110810003a0819014d00002a01575c0001408023e3041ca88022ca62cc001a0800095033220803c7127a800184ed1480096080028101c5bc819e01aad001c20803a4b0698b4803482cddc0026080e833001708802a040aec00220800e8718b4c0801a080a54300017c8046080016f080031d067981006c08001e7011208806ebeabb4010e08001b707c390805e026a6c0002080c1e10002908028389d6001343dc2e8004e02d8840166080489b0247b0816e0801b4706092483b40804e9b00c0fc801e0813e650001b0800808002810fdac0800a021b4c001e0800ffd216ab0809608004ff0670d480140800e5d2daa148118354774003c0473c400801d18140022080201b005f1080240801591061b78802a06d7f4004a0c3080003601e90400420800971410470803a080033d0391bc805608000e3017d108018,
  0x690bb00010080a2f7000690803611c4b400fe05fd38056829cf2800200801a11001898803c5afb20001c09b1d800420800ae56685448038b029dc014e08000bf0257288060080ab11003a38800e080045d003bfc80703e475c00140807e0500f85c80c004846c0010027f0c00380802ce907760c8018081b2c50003dc80be080072705b6688018080e2ff0067c880500801073003788802a090adc001c6d8c0c010e08040430156c08008080dbf7000190803c1defe8003c080ee19001cc08328359cd0008c0a68280018080343708ab68801c080096b021930800e068a8c0022081661900081080201e05f0013e0802e19036e6c809c0803c0d0019248076060ab0008c11b078026809812e5000018811c080033505ff30803437fba800080cc95800242c819000643a29a800d80800eb1004b1880240801acf0013b080840207480012,
  0x808923002bf88062080070933c58484080805b9700d25c80b208006833bb9b0804416dd28016c085774500003080a208009f7056d548006080061f0288c08014080bb97001bf882800a0a28002001e128001608009490047c48096080001708000890ae901001e129b940018080241700794480ba8c11200026083d427000124802a0800dc90578808010080c8110090608030080184d001200803820ef70000a081a7fd0018b48018087a7c500006c815e0802983002b908064044898023605c824002803a7340008080031300617c803004d74c003ab2f5a8007e081e9402660801edd0084e083340800a99057c18800ea72474002e08268c90004808066080305b072b64805009faf93000014802a019ac000580800755030ed0803c08000c7017868800208002d70319cc805808038e10486fc80480800e950012e4800c0806ee300086480600801d53002f94808008022f7077e7c806608004ff00f7d08166080023b07587c801a,
  0x1a59d801cc5b9a400042bd612c006e08002870506e080e8586170018234375c007008007db0844a483ce081b3dd00047080ea080ba6500016480460808a5f0095d08066080001f08000fb0d26cd003208020b103c2808004080013908005150258a9001408066cd000df0800408001cd080060d00c439000ca531b00098082050f000100802a08098bf00049480040b6bec005407457400020803b710167a88058339588005a08038c9002424800608029e3005448806e0304c40034080411500ae2480547c290c00120802903006a9880245de430003208018d9000a2480280235bc014608015910012b0811408000ad08000c7022d09031e08243af0007cc803408000e304248c8078146b440020a982bc001c080384102d99c806c08067e500ceac800c08010c1070ddc8032080040700ae38808208003cb0096b4800827d42400062741f80028080004f08000ad07a989001e041034001a080f4c3000e38803408015492366a0803c,
  0x63c5040012080007f0cbc4080480800eb900ab90806c0c40c8006608000ef018f9c80d4643a14037013ef9c027e086ee8001c080be750018908056080c145003a64807208025f9033bc080060811ccf00013c80e44b4804007006f96c00cc0801df900110480680808cf300a68480100db804004a08035810067f080485e00a0001e0801fff002aa4803c100864001008032ed0008ac801e08006ad10f1d080360f91a4002408001e7010c5c82e25e858801b2080a9d9000d6c84540800071080031d0587650008080040f08005c9007c0d001e0814c59000e00800402fe98000857d618005208008bd012c9c803c08073e500024c807444d9f4001008636fb00006c803808001f300afb4815408000a3604104801838e98c00500808ba90011cc800a080b01b00a158808c08002ef049490804c083f2890000788008080531502bf5880600806295000da880401708380018945348000c1be8800014,
  0x815c650001e08002102adc000c080025100d654806003abec003c2c7734003408031db01868480d4080880300e42c848c08221c9000134813012fd7400a20805fc50009c081500e0a60003e08162ef002fa48042569420002408000df0f55e8801808ecb3d000058805e080039703105c805a08064db009f4880240800c95072570813808005770778808002cec81c002414ba5c00420821ce5000ef0802e02c4fc000e03d55800040816dbd002a90802c0809ce900033880300800ef9004678800a08004256d392c8096086cb8000860cb4800d208e454b00005c8372080163927a7e080de07d7d4008e089b84500001880080802353000ad881d2d5b01c002403fe7c00060806803005dc0805005bea0005403a1c800109ba438006c0568800006085075500015c80e003805c000c069dac000a0802ce903a638805a0809bc5000564803208008830023508046,
  0x83ca570003d0801008000972f3c10809008003b908006f10044110026080250701142c854a080285d0e53b0820608002ab058784802a0802dc7001b1080040a9458000c0800dfd039f30801e0800d2b04671c804a08010bb01ca60806c0800bcf020e88800c0801843000e30802206db9c001a64d248003637bf940022048a68000608042e30003e480360800b3f00819080420800301080079f00768d005a080954b0004c8803808f9d80006085cd970000dc807c08018850bf1b4804a080221b001970801801976000600877e330000e0807c080110b01b0d883aa01c73c0112080042d55185080320d179400460800049333fc0802c06b60800160812be9001a7c81ec08772c01460803f91009548801818ab38005a09005c500002c804219cf90003408363a100016880660800be10324e480421fb0d800180804d6b010848800808417a700011880720bac4c00e421ab5c002809a505b00000c8042080021d05de28800c,
  0x174f9400180fd66c002e2f17c80026080fe41000284801002004c006c03e574000802c254003c222ff4004008005ad048b0480440818c7f00041c800c08002771e776c8004147e94003601e0a80026080e22d000154801c08000b308006cd01425d003883b19c0010080092b014d0c80440802077119a4480f001a9cc003c4ff51400160800cc7005c58801e080098501faf48036080011b15d2c0806207208c002808019b50433bc803c03300c01400800f7f2c730482269c382800503314d804f21a46ec003408009eb488a3c80729f7db8002c0800067023440804208004c72b697c8058080065b0300e48006309d80003e08035ef022de480461c1628004e7e9dbc003208181db000c6881300800d1f3e11c88012157f5c00686f8d4c0004052df4000c0ae18c0104ab9ab4009a020118009602fa9c0026,
  0x8012c1081a3080ba08017091e0fd480060802231014e108016069b3400420800469103620809008000fb08ce80809807c8700004079ae800a406cb00001c272a18000c081e2870003f0802602218c000a0828aab0000f080ae04682402ee07f48800120803ad5009fe48026080096b0029688084080c98f0024a0847e0800e71000f6c810e08022db01b8e88014080015b01c820801e0803a6d00069480120800593006e00806cd102d80006080047f1e1b34803a62e248001202826c000e341af8010074ba5800e6080009702c3e480ae39b4400010080000b1960e080186936f0001808026d5000cc080200e7680003008009c7001f6080720af3cc001e01b100003c08b2f800640273c00030080020900cc6080302d81000050151ca0003c0f7e38004c0800f5317a27081580809eb3007720850206f48c03d2080030500c7f88002,
  0x66557400240800aed08370c800e13fec8001c0cc21001100801a0322ba30809a08050a10031a480240df20c000e2fd92800040204f000b00a2010003408b0d6b000078813808003b30554e880bc08019ed0613a0800c168f38000a05cc34005c080120d07d39c801c084cd930002dc80080801c3301eab4803a08000e34e4200806e081490f00061c81ea0f48f0009c08001070cf16880a4288eb0000613690c013c08013933b4d2c814a08009fd1ef8e88174ceb9b0011008006b93a1b30800a080023b144fcc8080080015d08001e708531d004e045b000040100003d138d8080080800da3006d9080840801fa5000fe8806a576ad4001e117ee8006208004552883ec8054080078d037024803008098cf0033048022bd8fe8003c0800d0119281080440808e790130b8808a0800d8500355c804004605c0326080010f1880a881360801f9100c42c802c080013d080041902ae0d006c14d61c007e,
  0x2b5fc00120bf2e0001a0362740012080042d09230880460807c31000624800601eab0003c0837bf5000048804801d44800980803b39028d7880420ce0bc0010080100f4402a4805a29e26000241092a8001408015bb0057d080be983334013a08016af00350080540835671000598804008025e10161b882b208022e500aa1c80c608090df000e8883780800f670018788038080727101cd38806008003130368f8800408005db0492c0800e11de2c001e08010af20576880ac03e2b0003e080c49d00218c80301697fc0022080019108002930333310038534580001651ce4c00aa0857b9b000200808a06098c00ca0804eaf000588802023c9080018082c8f70000e8800608049b5004d14807e058a20002a7339fc001cb88864001e080002b08000470797e90044332690004808007cd0064008076080065b00264c810a0800427062900852c05e8d80032080135d001484804c,
  0x44cecc00c60801ecb0032f080280800191043260802c11e358002408000b5080017f091781002834305000303854100036356e44000c08000c5094164806008c6ba700003c80020802113008a08804c080134500a89081a055b2b000f00827e990005308030080ae4900c83080820883b8d0000fc8038080028d00ca3c801802382400be0800c110696f08060081e20900027080ce5bff3c001c0803f0b000e0480080800b930b3f248018056c2c006408001bb0188dc806e08000fb0179d88028080024b010db88062026abc00dc09a997d00000c818201e9b80264080007108000ad3e60c10018080010d0294d0800a19d2ec0006081dca5000c30801408531fd0002f8809a081ad490019bc801a08006070de260801c089298000c0220b0000c0790c800200802a250009c8808a71727403a802692403fc08013af0cb5c4800408008dda9302c800208308030001f080280800ab5003f00801e07578c0060,
  0x66882c007a086b8330000288040080353b001758803804dd280040080049d022008802609ef3c00a8959f8400160aa7f00042121974003c85899c00364beb0800388b4948009a0804c010003cc840238b3e0000e078a04007811ed4400348f77d402180801cb505f65482b0076824000c178374005a4560f00050080061f0082f0801608041770031d480380b9562100000480160811b6300016880320704cc0022c12c0000560438dc003608010c10014988010080010f63184880086cb13800720428bc000c1056640018520cac006a080009d03c4f8803808002ab005938808401f940012a0805b010004ec81800800bc30302ac806008002bd01f20c801e0809b4500429080bc0805f5d0005a880060804df900089c80280808995002d54800e953f00002408000a303e8a880dc080033511eb00859c4b8a980066,
  0x805639000a3881080800cb97ecfd880300800293087528800c0841bc300015080560800e6b002084804208001fd96940080a8080059900919080d80800259011900801839b7b00028445080008a0803c9700111c805a0c2f88000e7c044400b40806bff00047c839c04d32c008e0801e13051ae0807a08025f9000944828201c35800e404eb2000100800449004500802a08001e71232ac8032080015d011be8800408006f10024c0801208004a30343ec80425dc648002a0800d790043448018590b74009008072550014ac803608000e3023e98801e28b0fc009e08000df37cdf080a008016f70031b0801e0802363001b6c801210d9d0001a08bad2b00001c80063c8e3000364a6dbc0010080432700a014805a080020b036c90847603763c0156283cd8003a08027170058ec823c0801b73001c2480b4302d4c004c1ca30400504967cc00221abb78000632f2440030,
  0x5472f0000808013ed035f2080044612380018082033b000648803c080009d15e8b080ce080d745003b0c8012080033707a750800a0a84d4000802bbec001c0805f9500033c806e08602f900029880520801b05000e4c82e808004b100d6bc80440d19cc00960803191019fd080eea7a6fc0002080038b00f4908046080063d00525c8048080044f081a448044684ac401480261240120080026b00767482120240580028080041904fd28805ca09ab0001e01f93c003c0806c9b0027c4803404ec6c003831c8bc000c080094f065414801c047a9c00cc30579c015608009ad003bd082580801d691af4c080aa08000c50b17e4800a0806d310005e880aa08054df000a0c801c0804e1d00ce94802a08005cb022ea8803808b948000c01e0d000963c667c00121730e0001e0893d3f0000648034190e0c012c08167cf00017480620801085000fa0800c2ed1e80088,
  0x8009c7043d58802408007550081f080c63fb19c00200cc2abd00000480460813b6b000378851208128150003a48012080267b018f1080345e23a8000c0800241ccb970803c083bd29000648804201b954008a080a5f70057c0800208003770085fc803408192a7001df48066082ad21000888805408023270c7aa0800e08000c76072348084029ad4016201cda8002408002c502b670800a080003b04f1948074080038b01048c8076095ce80014080da5f00256080486bf990014a0b8f9c004e08040a30005e080160356c40072080139f00105080120800c0b00165c80840802513037284801eb3cb68005415ccc0001e0e95a4003608000ef05df78803008000a305af78803604dcf4038a0801b7300dbd883fe0e68e4000602eb50001696a62c003045e24400321459c0004808037c9002b70803a6a5f24006e9a2b60003408009050064c8806e080023b017e948016,
  0x8007270adf7c807208a918007408025e1000c20802e08000c1080048101a9650002085ebd9000080803c58b23803b4080785900ad208258c607f0003c080075104bcf8802208003f503ca5c8012091a54d000030800208002570062bc801c02a47400060381d8002a0800d1f57b64c801808303dd0000548062080ef45002d80804c09ef58001a0800089080051102cfa5001c952f5c004e050be0000c0800305005ec8801209abb4000c0802f6f000d8c8006080002b46308080d408001a30e5678801604203c02c608023630e5d2080340e6dd8001401d9f000041d42b8000ea538e4001009be5c0042080042d027be880181427b8002417ea70005402a2b8002a109f8c011a0802a1d03d1a0805c0801459006cb8807e03e83c001e0865947000050800402fef800c2095ffc00420b4860002215a92c000608017b3002970806e30ffec005e,
  0x80008ba7e374800c08000a708002bd08295d000208092d5005c18804c08012710daf708008024ce0000c0804a810118788004081889500024080180802da10268b08024094520700001880320800b15223714801c08006cd007a648042080958f004758805a01cbcc006e1b14d80022044cc400066d7f88002a080076d013d1c80540804d27013284805608002a5080033b00d66100fc08002b30113d880d00800373063678806208017410036dc8022080036d012a8080300800061080018d110761002c0ecff800222082cc00de01a38802e41000047073f0080ea084c45100029c801c0800a4900cfcc8078080597b00126c807e080337905fec8805c15b990001613163400320a18c000ba2b15f40018080015104472c80a61ea530001e314c04002c08a784006a04f818005608107630005848072db993800340800251018c90805a1ebb44006cd68984001e10a50800600801b6b0a25e8801e,
  0x48f748002808006410070c8802007eb38000a08024df023994801a08002b300b810803c08014b7000c088084080303702fa708046024bc400060801d21000fa8808c053ec0016e08084cd011f54806c723d5401060800053d39800824c076878001201b4a4050a08009ef00e790802c036668003c0cc3e0001c080074b0372d880060806f1100ea548078045b94000e7cc5100030100000b0800035d74291007031f9500012c272340012080d9330001388002038b9400843c460c0064111ccc006c079be400140857095000154803c03d66c005401f9ac0018786fc400401cb24c001e08002e7b6f35880140800067023680815a081f9ed00098480200806d3f006c34800a080178d0009d8804429e57000360813aad0003ec813e08014e3074a6882a02ac0e802100801ec5007148833c0694900064080c3670002b8805a348cb40048,
  0x800e21002b5084ac151a480024080186701c93080120cbe20f0000048036081906300040080580837f210000f0800808118a3001dc0804c080115906db488006080009d01d9ac801e0801aa7002760800c08c98cf000018808c08000bf027a30804604f41c003e03b2e80028080015d1fc218800e0805da9004634801e08025bd040580800a0800b4723f0f4801805ad8c00061409d0005612e26c0042080001f080017b7c6a0100ac7e889800c6084a2df0002948336108f30011416fc68027c0800d210039f080600cdf50007a0fcd54007810ab9c0024527d5c002a225bf00048080002b9994c080a2080cdfd00761c801e0839a6100004080300807fcd0045a0807e08034630060ec8018080e90b000524801e08016931b31588016080006b08000b310e63d002c0800a85010de4800603bcd8001ec9389c004e084266d00007080b208000970407048012080fc43002fe8805001d288007026ad680020,
  0x7b20c002e02ff280014080e34d0063e080368eba0400fc080122300169480be062ac0001e0803e770349a48036202d88003841c3780004080080f0827a080ba080eccf00369c80b60801181338440804c0800517080059900931901d604fc6400060800acf10f150801c072a980012058b9c000808f8ac006a0802c17008a30805a02508c00120a906800200ad33800421c43b400d2080015b08e990802a06c8fc0006043b5004780e9fa001400800035080019110c06100060811f6300029c8016080059f24f3d88036080013d023ebc801e7e4440001a08038dd00062c80b824ae9c0054c9f26400426b59500032080428900568c8108081045d002ee481540876031000024809001bda400060800581065c88800e5a755c0012dc22d8002a080013d08002bd01040d00160691f800428fb34400320805a6700028081189003300210,
  0x80e525000854801e080bd17006088802a0c2494001208004d537108080ac08b7e800060813bdf002ae480180801ee30007d480c2083131b000268801008002412d04c8803808015d7003728803408005772d7d70828208123dd0007a4800608091f90010e080260f7334011a137fe0001276558c000c0800a13d56754801c080090700a0bc8036099900002609ea1210000148048043d84001e0800bb70086f88048d2bf7800401397e8000e0a19cc00120800d210e837880360801e4d01201480120800061d01ed880c4a4dd80001a080035f00d67c80221482d800200803925000488806c0801c1300de108040080b6ef00015081b808023b107610082580806ccb001e70811e02c87400b670dcf8002208005650116f4806083f9640026b2dc780004080038f013710800c0f12d8002c08294670000e080a008024f701cc20800602a3e40006080017505c238824e6a5eb400e4,
  0x217800005014a0200070053e80001202d81c000e080010137c640801e081e2e3000f7c807e08003130257088016050ab4002c0e50fc00640801cf3009b34803c09aa3bb00000c801a0800c7300ff508070080035901ecf08020080637100047080900210b0000a08017ff010bfc80141e95e4006004ca14007808053990018bc80180b8a8c002e08346c30002e8810a08000c508001eb028eed007c080eed5001134802c0801b370019ac8072080023b00a8d081907e96f000260800b891255ac809401ee34013228f9680212080061716ab5480ba078c8000782ff7b0017408330230000b8807608005d1884d0c8044593f9c005a01d7800010080006106d0e08024080041b00d9f88044c2bc700018082b085000860804c0739680078080010d00d3c8803208003f50046fc80ac080568d01e12c80a2080071300790881b0c38dd802f40801dc5001d10806603d17c00c8,
  0x258c0005608014710893b48066d5d988000c0aa5100012080015108003b9020165003408002cf8bfb54803808016e500521c8064380a54000e772c9000a6080017f092acc806608003a9534ac8803c080090701b540805003f6e000880800281005b50804202d324019e1b96f0007808004430932a08518080240500ddf0806008034e1074050801833aac00078080a8970002b0802a05b8bc005406e55400523ca9b0000e7eec3c0018a5d114002208002f50523e080020ba5fc002e61b0c0003026496000c008010030da160800208001c10283e4802a0800a6f069ab88082081d70b001a4c800608d88b700007880080803541004898807008000e503c61880860815af100043480cc06913c00280801f9d022764806008012790fe87480d208ca900008d716a0004206945400525b9de8008a6fee44002a0800c5f275f1081bc1d34d8048c,
  0x3a2f0801620ca0040006080f791005f088024037dc000340805123005688804e08023dd0076d4801e0d9080002c47fd080010d5b8f8005402bda0001a08028d903c884802a0801147018608800c084c4000ee08036b9001794802408082b500519c803609065b90000308014080187f075fb8821a08004ff00df5c801857efdc00124a9880007808001010100b080080802c0f004d80803408009eb04a9b88006080d21f0007748054038c1c00d25595c0009e1548d4000a085b4cb0000f0800c01fff8001e08002810c04bc80060826f3300057080aa175a5400360801d6908ea90804e89b0fc003409ac44002a18a18800262e1fa400480a235c003c577234005e082356f0001f880364a811c016408024c500458c801608042430023288054474a20028a081895f000cdc824008026b3009e5c80120b135800e8080008b0a48f880cc,
  0x7cd6000242fa87800300c32680016088628d00003c80020801faf003e38802e1983e4005a08006c53556f8801826f628000c0751b00030080006708000f13f3031001a080039700437c80100832e7f00006c803c2e878c00120804c93003ae0804e08001919e9094803208000490f83e0814e1a8cd40006080349d001c98823a080083300dc14852210000650800067023041003808013df02bbb0802202c76c00a80800377043cbc802a08006a302b608802c020f5000404965f0006e05ec34004e0800665591f28801e08001bb00dcb4806c08002dd00b564803c029ef4003c080176301357c806a0d80c0002c080092b00dd08809608029a101aadc802e11796000140800dcd03b7f8800405a1b0008c044528006022e0b8003a0259ec002059fc6c0006073ca8000451c6300008bcff0000640203580084080560b007c50813a08039fb01a8fc84f2,
  0x9bf500066037414001c08006a30aaeec803e080a3a5000170800c1bf068001e0bf27f100000480cc0805d470277348034080080f03b22c804808210050003e4806e0802beb010ab080160c0bdc002c06d29400400800c11064eb480800803b2d03193483d61ed6e00440079ae00118080683900be50808c0801ad5004fd88012086c2510001e4800a08027b909fa20800e080061f0a557480280801aa7008c948014080f3770033d4800c0818271000164803a67b480000208017cb000a848018082bd4d0000a4801808001330ed35c80ac0b05140018082b6c00200805171021a84801c080f48b0007d48042080010d00d9c8806008b9e6300007880187279f80008adeec8002a5a21a400ee497388000c03dbf000b008002f901ddd0809609278ad000014835a080158f157c90800c134b8805820801f67074a7c801c080148d05439c8050080195102b03c80420e27c80024080368b07fd508018,
  0xc295b800f604b27400c00802d71083a0480120800257014228800a408624001a33b0c0001208b1455000044801c080ee63002ea48026047e58004608012b506a6ec802a872b98003008004c1163ab8802408005650051f080120b15c4000c0b3dfc00c606afc800f608073ab0136a480ce0271c000be08585910002f481140804b5903d98c82dc1e9e9401e8025c9c0022080472900291080aa081082300308c807e01a900000aa713cc004408000d302c8cc801808000952d2fb4801e0800c9d001a488028080043f00862880142d9b80004601df1c00120802fdb000870801408006bb0bb738807608026cb001e548002080064100269880668f525c0208021c0c001a080046901cbb8800a07eeac007e01cba805f408036af009e108054080049d013938801a0e425c00101f93440026080295d009418804608020fb00f90c80200801159009a948006,
  0x80189b00520880620800463004d8c800616e5480024072fb0000408006df1532e880389dd70800840d8910002e080016f10f764800e08003f586f91880340806c8f001cb080420805d5b00030c802049676c00420d0cb8012408009f50079e0839608011ef45e75480980800cf1010cac8004080040900b8148050949bec00420b84480084080026519549082320801139025eb4814602dfa0018417b84800020e64ec003a0c88e000360801e1700af7480200f092c00180867f3f00010c8016032b6800180220f8004a0808e1500658480187156cc00522b7040001e9758940006080108750e218801402a2b0000c08069d30067b880a29fe83c005e098d0cf00001881ee0800fb300c86c812a080023304db988096082101d00030c801808016eb04d1b4816408166e10005b4808a08000e932c1d081560f81ec004ea3523800480444f801b0,
  0x82c9db0001a48026080039708006df0065c1005a081123900013c8018453304002a0803fe90014188046041ed4003c08006fb0169748168031e3c079a08000fb08001eb0c0f81004815b0500052080006505f79c80240223bc005c3a3de4001c0808fb90001a4801208025e1050a908038080312101678080180802e85001ab080067eff1c004c0801aab002cc4805cd2a40c0060080836900127480220725d000200802c9f02c450801208072e300aaa4800a080072708a978801a08cd940022152d00008008003cb29ea008022080013703f74481b60a73d0005c0f6d48001e0802a2f003d0c80d0080136700c63c806cd11fb4001208000592cc640c050b8df20016cdb7128004e0800a6f002f9485ee08000d308001eb0260d100180e1c60000808023830086b0805a08053ef00733c804e08008f9006ec080060800ae718e29c800a085c8c90000608068080151100a130801802ab60001208000354e3d24800a,
  0x86255100003c808404b84c000c08001a3009a5c801ebc8320004a329b7c004608001f3007500807a02056c075c080099b00842c80ea08047bf001e8080160801297032154800808004554e79f4802809a8fc000c34290c000215c928001c0806d7300096080fc094c24300001880960821b0f00018c805a02bc08000608000e93645b4805002c5ac003c528944003408006df03521480120801fe103e3e8803208000c70516648052037410001e08343a90000b48018080387100e7fc8026935e780010080076d0021d8800c08017331b7ce0802008001c908001e704486100c6672adc005e08053f502e098804a2d3e7400ea361ed001c008004c70ae8d081101a461001cc4ee5980410080834d00cde8804608078e500dd1c802411ca0c002a81afb0001e08f28c002c080adf9002374801e08009770028608024034fa8000c0800581006f808016082fa050001bc8024,
  0x3289000600800047061ed080780e8ae000b8080b58d001890802008014d5002bf08018121fc000e84740f0001408008c300e3a880160808ebd000a74802a6add78001801c608000e080101f153b74808e0800a6f4949a08008c2ee10007608000ad03cf3c853a210ab0002435a6180392160804002e1193e8001e080015d080017b011e5d003c4282d4000608009595015b88002080468d02161480480e375c001008000c508008150192e500020858700060080bdb30001d0802408274a50000b880640b4a20001e0ff45c000e0203d800600811f6f0018b880460802e250aef3c8006061e900050086f6d9000050801e0d76a4005208017a5000b7080660814c8100228c80261bb308006608007c9003514804205dae800a80a2ea8003c08008590d8a0080180800c8904e590802a080169700172c803c08113cf002a7c801c080125f008d0c806c0893e0b0000b4803c,
  0x800095023dc0801e08003370182f4801e08001a5088608800208003b90e8c7c804e0755a80040080112d0113b8810405332003f6080cb3b0004cc801008007730990b4803c08002930117cc804a084e349000188803c0a1ab000369389a4028cd71f6c005a0806253001bd880184b9a980002029dec0070830154003e6b9a38001808021f10017f880c0080082326595880360b8ad4004e158ed0000657d51c00240b0f44007c450e7c003c8482d4000c08001c9022b3c804802139c00a848b73c022808000b50e9ae486743d4644002e080005914dfc08002885db4000a080279b018528800c547110001417859800182d93e8002e0800bb7003654800608025bd000c3080b6a3fe140012082169b0008c08012046e04002214365800329aaa7c006413a49c000c8befe40006085ca05000168805c,
  0x802069007c5880662b1254007c080015b00dc2c8014856e4c001278996800480215d80024212000001c0bd318001808003370876a8801a0f635c002a0803d9d004c908046020ea4007208007cf00e760801a0340e400220474a8003608013d5018edc807a0800b1b337ef880b47bb7e001ba091993900002480382f878c00420c038800e4097021b000010832a18f17c021a1f82b80018180e5800181312c80002080187d00f2bc800a08019a3022dd08018100006109bd00804a10045c000c0b705c005a1a3560002a02b564001c08e9d1900003c8192080012508002b302c8b1000c083b3330004f88012080051b003a74800808008e100eb64803a085864b000030801a3227cc00401509e400320800139038a2880fa08349e100018c82f0097dec001c0801c7301c0a4803e14f410000c076a78001208005fb007364800a,
  0x8028bb0012dc81960805b79001ea8814408086d100e460805a176afc001a043928000608001a300ee8480160818f5900048080081db910003a118d040036031170001e48b24401e004c47c01dc085f9c007e254620001e0815a5100014c802e031e4802a208000df08009710130ad00e40805d1300208c82da6d342800081c72a800123ca2ac002478e08400640805a85002b4480240800ac10912e48018081193900015c80244ffac4000e0800883048e7880b205a15c003c2ad164009e070850009608241570002e4800408000952239ec816e08000e5080037105f64100180cf6f00006595254002670aa68001e08013f3035e7c803608de30000a25d994001e4431c0004879a5b0001e080d15d0001ec83960800e1d00121883d42cd1a00012080055d0e6564801e08001511d77c0802a0ba094001c082fe5b0002948026,
  0x8009f5010e0c803c03b81400240803e4103965480a88a64ec005a02d510006e080029500e3cc80fa31a6400312084a4f500009c801a08000a708000fb03c9b90054d90fc002bc08020c50196388018080051701267880080805c4d000de880be040614003208174eb00089880344e42c0003c023088008aba6a440050081160300060480040a3c2c00380a157c001e616a20000c0803335040f7880d24d09ec002a08008cb01c9f082164914bc03540801c270057bc814e1459200008080756b003710803c0801c7300096880340856c03000090805a083634700014480320800c5b081638819008000bf12ceb880188395f8000e10298c000a32a4f800320658dc000a616c2000d232e194001e1b3d800026059c540030080103f000f4c801608000132571788078052008004e0800a7b006fe4813ada4ba800a82403880102,
  0x5098400401a5134007e0800223035af0803c080042d1e88f884640800f4d05dbf0804c080065b002ef880381a72c8004e01c3e4000c080016127fc04803608088190082d8806c08fa13900001080f00800971007310818465605800bc09b49d9000010806408000df155aa8801e02145c0024081b97d00039c801408053db0005fc8012063698003008000c516c3a8804039a2a800e07cce88003402805000a2384aec000208008ef003ba8801c040cb00012080024156fcac803601fda001fa083399500006481060847e3d000060825a672bb40360a3f85c001e0801bd10a9ff08096082d4550000948010080011b080044f00df2d0014086f6310001848064082d1490000e480180586d40036029778001e0800ddb0022d480aa040c580010162918004202571c002605d748002e02da5c004a080fc79000158800a0806737001c448026085d6550001b8803a,
  0x2d1f4001602461800261ab7ec004018012c00720e02f8003e081e1ed00134c8004709c8c00260b8b38001c0807d450004b08008081886b0001a0806a08000f10800175065545009e1025b00010081aa550010b081e6b27acc00240801b31000b04802a6cae180008080fb47003a48801e08bc04000c7a5ec4003a080393d00681080a408001cd3ea80880362bfeac0018080244d00f56c803c34e3340028bc6e74006e0ca2280094080006d08000f104ce01055a0816e730009ec800a083866b000168801208000a7c18d5c80741dca44006009b56400b806855c000e04fd20001809de75d000010808808000c104fc208002080018dadb40c802a08006cd01e728800638337400340fcabc000c093984001e0934800026080031d0849f4805a080107b00898080f415e9b800509d3f48009408003b311655080b40507d8003e,
  0x38dd8002c080005308000a3073c61003015e0c00012082e8f50007e4800408023450e5d4c80266692d8001e4b716c00483a1aac00ee0801bd90022208080089ef5f0000a0801607a0c400302fcb8c005408000b50d5a74803c7de98c009e0800f0b021b68802408006f1b5c69080540a0e0f7000008804e056e3c00b4080002f15bfe48046080020b01042881221a703400f408017d5000a5c800608063eb001680875c08bcaf50000188054080029348a4a080020805fe300071c801e080616f000aa0801c0800df36ba858808c081708d000610801608010f3001824800e08004d507185880180869dff0000588036022cc400527aca18001a43727c001c080161302be84821208006f700af8880600802ec301fef880184552a80006080688700034c8004343d4c008c0800137015ecc80161f0ef0000e055814055608004bd005c5880180540a8001408012b9092110804047d2d0003e,
  0x70a2001982c88500058a54440003c04d9280066162d44000803787c021412da0400865afc38002816d8f80030068c880042080890900051c813a2c87500118080512501ec6080060800241162c0c802008148a9002e7c80d6250338002c0812037000970803c0a1408003408017cb032eb084a60801af300489480540802077003d4c820eb5da6000500800fa35cad00801e0806bbf0006f4800408059b101067480621cbbd8004e0801d7100a94c80540801c0900196c800a0812ea5000ba080140a295800104eaf9800180803db500283880960930e7d00000c80441ef7ac00d00b99c40018063c84004e08029230543d88008081c0c9000578803407287000f8080002508000a70762a1001855e670001c0858cf700019880e40800407004bf081680814c450005a0831aa332940148080089fbada348096080165501ca10810e4e59ac004e,
  0x8038d500a6c8806c080c55100831080de080157d0dbdec80060800dfd0091c8804e0877311000024800c060414003208009f71cf070800a08002e300adac801808002418e15bc8008080239508a83c800a05aeb8000c0470d00014142228003a034e0c003c3315540096100003559ccd08156080b8af001d648042080003b56d9c080480804d65007b908168a1dc60011609395c1000014820827c8c4008a0800277944e50803808145f3002de08004080023908005d100ab49006005ab5800080920a8001c080013d0b8830801408489df0000c880760801079009bac804208000c108001cd014f5900541c245000140800b7b005ab88096019ffc00c4080030100dbfc810a080015b0e25e0800a0801567067d7c805ca8c4f4000c0806377000df4805a085fefd0000588030253df8006408001374856a080420800eb10069fc804a0a21507000008806008000d3152e78807c08197bd0003f080dea8ef4c019a7315a00120,
  0x529a4000235ef10001008012bf1aa150800e0800481cdf55c801e039028001008004cd00c5b8801a1024c4003a07fd10014a493974010208004c70038b8808a01d2bc047a080725500297080260803b03001ba4803a18000072a5fd080260801e25014774802a01af900070c5c67002b80894e5f0000c0804202c33400240800805016cec80260aba38f000008800c080005909029080280816d3f000b40805c2e0fa80006080b2490003dc80162753d00086080097700b69c802410ec1c003c08193df00067c803a08008530055b0807a080092f15235480480803121004e64804208016ed0981c8804608852c500002480560835b73000070804c08002a5617448803c080fd510003c0801e08001a3033cfc800c0710c40020080098920c3a4808805a654003e0806c9b01dda080420800c9100568c82f40805f270067dc827c5ddf7c01ce0803413045460809c28aa9800f608010f3004814800a,
  0x694ac0054c91ed40004023f94001e15aff8000204ab240088035b74004e6a4ad8002a08001a502bb9c806c02fed4000c2d201c00720800067038d9080125fcff40008080a3b700017c8046d07910015603d62c00620828b0b0000a0817410e9280016b5e8c400360896fb500006080840800b6f3cd638805a0801c4f034c748044083f3970000c480222694d803aa03e5e400700800751a7f3ac804e08000430800049072a39000208006070ddd04801603c5e8000612daf400b4080010f1bdbcc804aa757500036858e9c0040080006d08000830290650030086c5fb00003c814401e5c400320304880498080591b000988801e080007f34fd3c8048292f4c002464dbcc0040510bc400423e31f0004808001330e7900800801f030000a080003b080037306bfc50006088ad0005a0913a400183403a4000c,
  0x8000b50445a48176045e380004080026bca2a8080ba08003fb01529480784443e40596464d70026e0551f40008080063d01a2948004078414000c0802fc30005f4801a66a670000c6f471800a608021a1000aa480021be9c800362f4224002e08004cf003480802c0800959023608803a080006116aa54801ab70f8000be080087112fc24800e026ba8001e08046450072448082ccd3380048080072731d178800865d2a8001e03a9ac000a0804a6b00e7488030033c48000e080254304914480e2088ccbd000078806201ae0c0006b67728045c080044508fc50810209249400480800bb9005294800a028578006c08000ad08fc108024215a78001e08035d5002b448026080011b02246080060241b4007c0800fad0071c480480801d4b00393c80240ae54c0012080031d00fae08060541ce0008c080085d0805d88028080b215002c588032,
  0x55c72000064545d4005e5288580014081191b00487080281b4f20006c5c7618003001cbd800140804e9b021980801c0824c530005b88090080002f149ce8809c46ef9001080503a0007419440800428ae854001e053768002e08017c901d5ec80c884781c01980488d4019e0905e004f20199f4005402e20400309a360c000a4cf4a0001e08005bf0c63cc808a080129738f730801e097afa100000c80423719d0001204de5c003c080024165b734801208029c3000ff0822a9924f40046080030103cb708008080102b0122e0800ca92e48008808000e90800161021f49001208319a500042c803e0846c370000c8803a08000dfbdaa64803609935a100001880560800fef24730c800608033f100b840805e0c42cc001a0cc6d00028081d98d0019808024080187100c28880302b93380032085819f000224808e080a11b00ca088072,
  0x30dac00f4080268102703c80427677f000740a4a28006a08003fb12bc0480a20803e0904497080140800655005af8801604422c0038080006706082480180800b930052fc8082d7e818008c08000e30bef4080ea02956c005208017232a0dc8800e080228703f3d480180b01dc04bc080bd1900161c804008012b9004d04804a01f07000e202912400380800a1f009de480a201db1800a06c23280134084f64500005080182b80200004034998000608001a508001cf0d6ddd0006d810800198030210005a634ca400060800c5b00381080263571840016cd3698005001fd18000a080904f00123c802403000c005c0801253005374802801dbbc0014037ffc00c67486a001ce08001cd08002c50649f502e005be5401a6049f48001609403c900000c800608000f10800259060481001816cad000020f66dc0006041b400090,
  0x801ee30019f4800a080b10500057080240b10a8001e20358c003c0802ab900684c80320805b0f0052d08066082bde900016c805a08001c101177083f4083a1ad000048801860d278006008002a500b8088024d15fb00014812d380030a75298003c0807807009a70802a082f8a900060480300805aa900084480060470b00060b55b300012145f5400280811e6f00015c802c08002870152bc81ce080244d0047f8815c0807d8f0006108078080a69900be40803c080c827003418802a0818929000304802408007c90c9af48040080095501698c806019a334001e08000e9080010f01db51001e08002a10de33c802c176764000a02c7a8007210761c0002080085f003160804608004091f58c4802a08002b308002dd012e41009808009ad014510800606df2402aa275310034a222d84003a080d60f006bb8803c0808c99000b1080749901280052080049d49ce24807208196e100054080ae0801e6d00ab848014,
  0xa6829000181fde00017a79190c02e608002cf005f40801208003fb163d04806c080661d00030c80860800527011c48803a6b53ec0002080152b002840807c0800b23001938802408000ad01ff80808a033444000c0ac95c007402d80c02380802ee701a4fc8122102e48007009d3c800147d8610004008082090058b0805608000493884d4800408009c7006e348026330fb0004c785e980180080203302ae28849208010f109a49480028dfa10000a1d778c000e1d56c000100b38e000240801fb501f9c880323c7bd4008a46a2a0003608132cd0013fc800a5d10e00002080032908004cd010515007e33a9a0002205fe440338080b46b0006d4800a0800067080058104195900480255a8006e080016729048c80480817585000eb4800c1a5d6c005a0a51d0003c08006bb0f3b9880f404311000de0ad30400543055440014,
  0x80017b02ba10800c080055d0316c880187c16e8001e080059393bba4805a08034630280088092080004708000d3299bf50058046284002a08015830013b0804a031f840108052ce4017e0816211002a30800c0810f07000a088048425268017603b2b4028251a018001c08040df001260802008000e502c7e08018879c100028081c2790001208030080003d08001d31740010110083d87d0002e08004019b78010808006d9006408803008008695f23c880780800c9104396881d60800089080013321d2350282b5d108015a0800043080014b322345000608cfb8004208033f100567c805066a0e4001c080103f1072bc80840800ef901b9cc80020800061069d60806c04107800f00b1c8800b20800f9500ab9c80ae08019cf05b54880c03538080018cfe95800144d3030007e080277f000a3480a0099a10b00000c804208035dd0040b080080800959001880807e1d89dc003a08001df4ce7b0808a0800c7309f3e480e6,
  0x8007c9b7513480f408004a300669c806808151c3002f8c8006080076101c040802a08006410608748168080016f31b76c82080803e2f0051cc81201b779400860800e7d00d640811e18cd5c000213ab00012aa1790c02720800355025c78809a080763300c4bc801a08013ff00e4a0802e080002b08000e908d325001e08001fd25e97880080820dc100045880540420b0003a080003d07911c800c098331100000c806c02a774000804900400220806dc1000318805a0802419000f9c809e9d0378000c0801b2501b0b0c02e0c2ab4006e04be08021c080172303c76081ec224548022e08208850000d48070083bd2f000474800206e4b8003a08117f700362482ba1f9d60007e04ecac004e0800377004ca8804c19a43000208156f0000a08000a708000fb02790d004e064d40006008005e7043b008018080163300d5f08006050acc001a08dd1b30000508040080081534f3b0806008008bd028b908030,
  0xb731bc006c0801b3103f41480500800c770047e480060802add001e38803a040cd40006c9004800240bd300001208046c9001aac803e15a7e00010364d40008a080268f02eb3c800204850801200800fd9044618800c080006b08000c73a57f100a008000830991b080540dd1780038724a98000a1dbc44002c08a242b00001c8004080062f003aa4800c215bec0066106f2000380803cd1001550802a080467f00beb48022080de4d00022880060800b1116989c8048080102b05214c802408026ef01206c84ee13d00800b20814bc004a080356f01ed608058080004703f75081da08001152e14fc81aa080a98b000ca880a20fdadc005a15a9b00050080848b00137080066e2984004008017d503a074800c080015b0478448026088c0cf0000e080067c2944000a08001c9015600805405f298001a080149f002194800c027efc00120800925d55ee880960d4944009c,
  0x8cb7ac00a20809faf009f0080a808009a901ac7081d0023030025c0bddc8001e029fdc005c7b325c0004b13ccc00120800281005f58800625599c003c0800c952834f4818c080683900597c81bc090ed63000054803e0298d8005eaada2c001a01cc7800281a95c8004e0802bf9001d6480cc0801e25008394801a08182c5000100800613c12400240805363034a6c801208003f1003c8880100800083080012508e39900445489200048080771d005210802408019450024688016081374d00026480960801c810396f0806e0994f4006608009c7635bd8801008004a90117d88138103fc801f40801e8f0da690835a02a97c002a0805441000ae882e2434c0c0016071bc800a80824f07000348800c080091d0051f08012080008b080059503ddc5004a02457800cc0804e950079a080342c242800084ed2b8003408000610800167027601000cc89ef8003c038fd00012,
  0x800e3b002c108012264aa401d6080a09d000160803408009f5053e088080066748005e080e875000a4481b0080c29f00234c8216080069d0071d080320834d1b0002cc806643b340001601a81400080803d79036a2480160801ff300bf88800609620a300000c801a08037a3000608801e089b7c027c3716bc005403250c009c080035f08b4fc802238c4c0000608764e100003c806e0809f5300098880ac94410000da082c5090003d4801808a25d7000034813608050c9019650803c0801645006588802c0212e000425eae7c0022080009502386880fc080026902706082fa053c34009c080162514916c80d80850bcf00006c806808000c101e69481ec080015dd5f9bc8012080247f009698801806d6a800420314e4002208002f50928808048594ff00044080783d000f68804208d61400720802209029200807e080055d00f39480600800851010d6c801c0809cd70001bc806e9d33100076,
  0x80008908000fb059685000a45a69800ba0800f5900116480480da7b40002080071f043540846208a75402ec3fd134002a080035b0153308054080049d005598801e3b03dc004208012cd0023b8800606b97c008c02c3440018163f84004e097498002808d4f800328b1944002a6758b0004c08001397bb26880860803c9702413480be0923ab700003081640801afb0e6a28804002284800c8080151f1e069880422709ac0492080d1ff000230805e0809ebd0023ac807e080e23d000258802608cc9c002e08006b90af710803201f1cc006a080129705df48800e27547c00100315240062080011b1117a8802808ad38000c0ce310000e0807c810050cc80220f6cf0003c021b280138059538021c099ed000080a1e40004c2090880008081cd41000098800608017f5006e54801e01e590002a08044f90014b48046,
  0x80020b20f4708048080089b163700806a080006708001a506615d006c0801fb500cb7c8002080033d005870801edade8c0052085c3e7000030801e08003c72107a4803e080470f00b7b880b8060438001a0800fa100d6e4801c5ecfd400380802225000f7c801e0802fe700b2f08064080671900445880240801541028fe080120800bb7007efc800209f89050000088012468f7c000a08db40000208004090214b480360f3b900060b2f5b00240080337f005b90815c080076d125938833a08003598fcd54820c2a67fc00c0080a00100a99c800a0806845000ac880300800301042af88042080797300285c800608009e36f1788803c080009703efd080180800059080010d10bae1007e13ed2c0030080124100150c803269b26000a2423cf4001e08010fd0a2620800a0800dc75f625c803653e1a0007463c658002a080460900e3d4803c41feac008a080022d0a35988016029454007e42f33000480295e00002,
  0x80253d050c7c805a080156704ff688024080003d103e00803c441e2800680330e8008208005c90030e4825a03f700000408003711fbd98802c1029a0001608013ed0894cc8044081a6e700070c801e24e4500070080005391fd7080b61585fc0186063de803d2081a42b0014b4803408072b300264c80120800481017c2880180807d030009a880380800199030f98802239177c0044081456f0012dc803a08026cb00ddb880300804b3b0003d880480e0808008c0844dd70001408040080977f00c240801a030e4401fc9fcf3c00f2371810000a0805747000474805c0802f6f0081dc804819888400042ccfac001e1b62d000067c7754001e1682b8003208272e30003c48006026278000c0800c6100304080586634b0001208002dd0e37cc807e08006c5016f50806885442000340356880372068e44044c6446a400700806415000ad48026,
  0xb2a210000c01ed480036080044373696c8054041804000c08006b90b912c813e119390001608004a9021f0c821e20595802bc9f1d1001e603f27c004219c68001200801cc911cac0805c6cdfa80022080075100294c80540803cc70169d4801421cb5c00b20800139014910801e0803a31000834804a085dc0006c0f86080060104ea8000c0441b0007665691c003208540710000408004038a48000210f8a400c6080221b0169a880f60801aa7001eec83244ff17400a608016f9001128801a1e3c5c023a08004e16ea680836c080008308002e3133dc9001698d1bc0030c14db4000268750800120bf91400cc0524d400100800359abd86c801808001f70a8bf48024080020b063dbc800208012b905aec080520801843002b74804e080044f0cca808008040150000408069b50172f880120800c1178f1d48006318e28001e,
  0x3405f800121959a40034c9642c005008003f1005d5c81ec4128d40010080bef300806480aed74b58000c0a91d000f692a5f4013a13ae1000dc080099b0d79b880263c881c001c03474c0048154ca40002080047f01010080ee06504c00d88f031c002c0800ceb004ce480100812f7100242481d66d84f0019e073dbc0006251c48002209dc76700000c801208004ebc0a62080a2083ace5000054801408007c901347480a033b8bc003e2ce7d80076080010d16338c8002080032b02e0d8803c135d90000a0371c400360800bb73124b082d2081a3bd00080c806429895c0120081eb150000fc800e0802e25001a78802a0c034c00220800fb30216f0821c080002b09e5c881dc141740014e08044bd032b44803265134000220816249000a74807808024dd01536c8026080063d07cc40800a081141f000d5c805a08018350a52588044,
  0x8000bf08002a10e07d50174080410b016c4c825c08003fb0044dc80600800097037f14804e043ef000420c8ff40050b54d44001c036dec008c02e36c00b205abb803960800737096e04802c0806c5900460c804605aa680002023b6c004e0806a7b0009b88016081f34900015c809010b1ec00680a9d3c0088387e4c0092698d280072b2270c002408165470004b480549aa8c400340802f4b001734802a280d2800620801ad500607c83040805cdd00042c81b803e08c000c1ae2640010056ff4002c0800dc711d57480460214b000a4080040f0c8818806a0801ebb0024fc837ac3b6e0001c080f223000a68809c08001b1047070804a08013bb000c048058080024104ea5c8018050de400300a22aed00000c80380808293000d24812408000b502a24c80140de0bc0090a78a9c001e3bc3e001445e87a801863bd0ac00a2,
  0x801ec5010074816a08b727b000068816e08016f715c7b484080802b6d001394803a0802ff9009858802c0697f0000a0817ef900059480360800ed1025470803808006534fdc808058082cb00078080268f00cde0808408ed88001a08063e900094c800c080796900027480480800acf05551c806c95e0cc005a080040708005030096d1013608002a50056ac803001de5c001e0800115070f08801e0387fc000e1c1810000a0802203000774805a23a1c801047b7840019803f830020a044d5c03a0023db40020085cb4900013c805e080010f03ec408020058e80002a0e359c011808017bf009fb48020081984f000b0c800a07ed68002602421400420326380028b47de8000c08012b5011fd0802a1345ec004e08000e91c3680801808001012d3090800ecd0174000a080336b000720809cb20d2800260801381003fbc802ebf85c000064f767c00a4,
  0x1c21b0004a113cfc005a259a98008ebf66ac000e0708b0002208000670e610c800614d120001210ee3400064acdf000061045d40024c1efe4002a08014e71dac488030080b9f9002f588008beeec8000a080771d00036c800c10593c000c041a9c006208035bf002350807c033d98000e7629d4003c08530e90001dc80220800c2f21ab00803808000fb099b9080fa13839c003e0800097080043f02ed6101e4080096b002c58824e0629ec00460800419054f30801201a3f4006c209f7c015808003a101e70c8018080005303086c8004ca3554001e4a18d0001e08068110176ac8078080dca90009fc801208002a5150cc0808a6d94640036080ecc9002040808c0801723000da8805a080062b3657ec803408005f301ebdc8018080110b035f6480560529300006080179f0014b48030080543b000664800a053130012e0804fcf003dcc80ac,
  0x22bf0013a0804d41012db480cc08046c90128fc80ae3c28e8001c9c92d00002344ad402a40d0af4047a080009d08000b505661100180800e2f47dde08018ac191000620839ca300017c8022034038001e51abcc000e0806f0002e08021af07626c8008a4b87c003cd7fe7c00101534740042080022d0222a880140808249002a20809a08033a100ac8c80380801079018be4816c0800251013014807a080acf90032f0810c08066b5000af8822208003df1f47cc80080c36c4000c0803fd30088dc804e080568f000350801c081484f000bb8800e024eec001808016690011d48010aad74400622d2d08003408038ff014e808074080036d0464d88166080008308000e9527f7d00c0094a3400300800dd31f33d480aa0c044800722bfff4033c0843140030044894004608aeb0300003081e208000b5016ea480c008064c10087048010080193301f314801412f59c006a,
  0x8048f70009008038056e7001500396b0028608003d116c7f4814a080032b2bc23080180d986000540800e4b028e78807e080033508004810127bd005a080068300349880ec080017f080073700b59101980803dbb000f4080a60806e9f0006e480a40802aeb004a2c809c186e5400102940b4007a01b020001e0800463008b6480465b11a8000c080555b00030080500d4320002e08052730070448014080276d061f1c801e8ed6e0001803f8500028080003d05dba08090033c0000980801e13008e3080040685080320083744b0000888028083b3cf00046884040803119052ed0806c08008ef039b4880cc02c14000e21d883c001e08000a722524080680630d00018089baa3000040800c080503501fd38801608002652e4c0480020c0c980028080403f03d0088024080061f3a5a20801883dcf0001e3a5d140042319a70001e157764008ab1dfe000980800cb512647080a0,
  0x81c079000144839e08018850009e8809603001c003412c294003e0800aa90211e880a6080426100ed9c8066080034718204081102c1f20044a08000a3080013d0e719500460814521001680800c080059fa350d880601ff03800140800233c76880800a1534bc002c0800e8f007304800c11d8cc000a080427d0058f8806005a3480020262a08003408001c9b99e80804e15764400d42a83e400040800c2f0849248024080655300aca4802608005f309bce0802a8f4b9c00a608045bb000f008260b647400064080296905a738810e5ec1340048080d4890008ac800e9efc90004c3c5e38005098af580324080433700095081cc81c0d80078992058001a1c370c00160805d17000b58801a08003cb8bdf5480160847e27000078802c080028d2b6bb080120974b7100002c801608009f707d4c08008084ce2f000110800c09b8acb000008805808017ff002cb8803008021e905da988084,
  0x475800000c08191cb0008b880aa35dc7c015a080060d1cdd6080fe040004008808004b1010284806e08002950313a882e60806ccb00171c805c770a8c00280801bf701fd7c8018080844002408099910006fc80542839d400c008003d7a2e4b48090080a42700257480600800935002ae4806e0804d8d001e28800c080092b12de7080105f62500086ca74dc006a0800137279d5080b608007b50051f4803008c3245000034804601f03801760916c401e647926000400803481034860808c08019a9012d78806c083226900005080160805afd0002f4801a0a33100010085a54d000150801e0830aaf00026480b06b0d14005408a4bbd00002c8120080065300493c80b20807b01001068818877a9f800c4080410b0003f0801a08bedc00580800e2100cccc803c07a9ac002408000358aaecc806608011c503714080320fd26400280802ec3000e4c8032896d68008405176000be,
  0x391f3800180fe2f800ae080a2d100966c800c083b8c004a0889aaf0000d0805203366c0374380c1403ac54e52c00320dad88003a087cbc700002480c6080038b2b6c688018080007102a1f88018080006d8b180880325ba344009c08005c9b522a480067d0b4000540800ae5003238807678720c00b00806dcd00163c800408022e10009cc8002084171f0000408006080187f0053fc800a24c6600008080046300ecb0800c0359f800160800097144c3cc01408024410335ec80d809dfcc006a084817b000120836c080048b0888d880cc08008bd004ad080ea080092b0df3bc836c080585b0104c4801a080026564f690802808000591aa900801411a0080090b22ab8001204456c0012080012508001510b1711001e086d6cf00017c8078171fec0018091dcc002e0800035078ca8802c08078d90020e080041974a8004a080035f00befc81ec08008bf00216480720800209ad03d88004,
  0x85ff1400360803c6500fdf880bc9acbd000f40804c79000af881408a7af80004080006708000970e0701002a0800089080019103bc7d001e5ed85000c0023610000c08023270074e8800808a0f15000058801c081a5c3000ff0801e0808a4f000d5c80627e3df0000c081e3d70000c88048080010d010d188046080dd9b000144822e0800cb303840080800829b81000100807008008c3066120805008000b508002c5087c810058099c900068b04800039401f66802a80818449000788802a0422fc00162e89a800660808f4b004974801808016b500d6d4807401c81c003c0fb6b4002e0343500050080010d0243b0801c6e3628000c03f660003c1000107067458805c08040250003b08184080283d0061f880eaa5fe94001a08001df05ee208018080064181d9d080060800eed03387480120803ee1017e40805a08000bf129214800c0da354003c0833fb50002bc80360814e730018508046080064d06e70c801e,
  0x131998001eb6d83c003051377c001c080605f00032480861f8b98002e12b124003e080008902c3308004080026b0087d88044080045d005560800615d5bc000c0832f9f00079480de021940011a2c599401fc0800edb001f14806e98d18800b216b4bc00300800c6101602c8024080136900c72c804a0800eb704d528807c0cc12003e4080172304ac28800c08005d501eb408008c66e50000606d55c00642e925400600800b519a31ac811604f6100048d226200018089490f0000b0803a08a57b5000054806004acc40032046418001601a8ec0014080aa17001a2c800a0813d2f000c30803608004cf003b6480920801537254fe0800a9ad544000e081684d0003d080360800833035a7c83240821db70008cc81b00434b4007e080009d08002cf06496101da080005906757480240d096c000a0e4ed0008a10518c0018026e74009c,
  0x346cc0010093bac00720b10d80078080102500712880cc01a19000064a607c00aa08011a1003bf08154064f68010a08005a758262c84a408560a700004c803c08016ed03d4e480160800b230fee98801e083371900030c8036080046900d74080360801fe10c434480148f94ec0022080017501d2f8802408021dd0553e08092c1c81c006a080022300b388802a08000ef03bf6481f2080127d0011d0800e0539b4005408082f1000bbc802265e5d80006080be210024fc800e0801391005a40807002a1e0002c08009070a27e8800c08014e3178c70807201c7e40012a1b52800c4080608500702084340210b8031c0279c00080086938b0001c080a625cee400082315bc0042045520006a08003974e066c800608000ad039a80808c08054b30113c8803a0514a40002c2a470001608021b500fbac801e0804357000e58802037d498001217981c001e,
  0x8201a100024c801a5d3a400048080006d0800233048291001c1136b800680807e43015b7881180802fd10016c880620de0ec002808059d1000abc805a08015b529b2f0803c0801159002d4880260801eef01bf1c8048088d7c90000448048163f7c003608002dd0156e0803c0808b5700e4c8800c252dd00028080035f09f600804a080ef9b004a8480280874ad90000548042080b43d00511880d20811ca7004164800e025ac80004036630003c7045f800180800b7b00ece8808c103310032a08003d13ebf0483ae110e60023a080051711bcc480464141e0002c08174b500018880100991bf900001880120802e03002e5c800607c548005c162b00004e2a5c6c004608004c719420880c813221800340801fe70041a080260800dd56cacc48016080220f0c93d8802a08000831fbaa4802a08034af0296408018080260f009ed0800e036c34001c375a14002a08000e9da6fb880600800c8900f1c88056,
  0x26d48021c0800e571b5d6080800222200058080051b68dd5080660804bd900251480bad10cd000c0080009701f950823a2a600c000808005b300bf8c800c080275505008c807267d0b0014808092ad004b608222080a0e500048c80140bc916f0000048024248da40024c4fedc00c00800cb9008a94802e0a99080036107a3c0020804334003c080009d06f0748012634900002e0802ce300c00c80b00800445003e5c82a60823d91000628801e08002931390e4801608003a102d33080507f723000b2080086913794c806c07074c006c05bf1400b410b9e4002c94264c001608008f50173108092029374005a31c4780030080083f3cd528801e0800241080059500acad00220bdaf800020823e5700077c809a5fca00004a29798c00160219c00062023dec006a080074f023c88829a080047f7ed884836c080154900bff480144f7dec0040,
  0x8002e3005730802639508c000671444800280800eb10849d880380800be94f2fb8805a3f965c00901d99d400220810cb70020408020059380003c0801b830a0d9880121d042c0034028b54001e0801b2f004740804808043cf03d41080021e9f6400a8070e340066080072700511080225dfa2c00020802d4d003278800a24651c003c08020e3035304801802d2dc00142986340280085fff90001ec82e80817423000ef482e808054eb0032c4805008002c5025e64801c0242ac00080802d7100434c804863499400280568ec0068182e04001202bf28001c0801945001ef0805008051c100c0d0800cc3281800420800c9106d69c8018020b9c01480314ac00300800f534d6d84801e0c9ca8007802a9d8007a08f3c9700001480dc190104005c0866743000214800c0800f0703bbfc80a6043080001422c7980040,
  0x800233048abc80020875e0b0000e8803008013df05ad48802208002ab0800337015abd00083b6c54002401f484001e08000a7194780803c063418000c06559000c039d150003c0b1f88010c08001d302472082286793b001ac080c69700809883640808f710001b0801408002a53f55a88006bb0a3c00100d3e3c008408b3437000084802a080016f1905c080300844c3f000060809808287750004d0801e8a2e84000a080013d01f7a080240801369000bb8800803e9380004b02680009802d2f00004080f485000198805402fca000140800fe9003c388060083d0fd000238800a0803259001b9c80b00b774c001808005990db64c826e08002097f31b88176089202900002c801007cca405cc08001f30ac424802e0801279038928803075f6d80006080033b080042d00870d0018080334101ae74803e0802573015d60801606687c00085e192400160290e8008008011690857788064,
  0x8e958007601bec400bc1316cc000c080094d32c254802a081723d000958816e0800b65001e64819e0800bb908984080040e0988009c080061fc4c680801e0800443004c74801e08000890835c88042080066575204c81c20801d8714190080500800af3040f6080340800a31001878805a08bc5f100002481c40510ac0046694ef0007e08588850000b4804e021a38002a080033501c23c805c51731c005a021f68002a094355d0000348024080036d004c7c80281e783c006c081761d000f24803c08004fd00f024800e97cb80006a0834dbd0007ec808601f8a0011e7f40ac014a01c3b00014100001f080003b2b952900400bee48003201f994007e753ad804e6042c4c00c408c7f03000024800c360dbc00620852ec50001a8800c3d7980001e0800115049ad4807c364f44004208001c96b62c880360805c7d002c0480cc08008510090e480720e2da00012,
  0x804d5100106c80640800335016fd4800616bdb000086143e000100912000098020f30002809858000621e22ac00fa5419f800ea0800f0d54596485120800397027fb0805e253554001208206ff00021080120c35dc016808000f103e36480c80780dc006608002f900d96080160b7d4400083158cc0028c7a0f4004e1c63080018124518003c08014710a4c7080800961300082023664003e08009c702e5d080128fe9b40006db386000481a83d000a821e9c00144059b5802c8080017504e6188038528c5800340800fa300693080320f258400100d0164005003a32400341c302c011a0801537323550828a080074b00bdac812c08f062900002c806a08022e100c1b0805408026c300aab8801a04da0400a6080b39b0039d880cc080089f08ec50805a0800ceb18c33c80023f0e080018,
  0x801d7b009530805208003e500738c809008002bd01761c80424a0178004e0800ddb007944800608001f30f73808024080017f1a78b8805a69cfe400120800d55003ba08020080170f0303e0805808004270282908014080013d01aa98801e08013c301fe5c80101b75cc007e665490008a0804e7900180c80240b3a8400608e7cf4004a08003f108f9c0808202b61400e6137ad000040800be906f708801e08020a100186c805009196c004008003d1006ec480380a039c000a030e28002a080495503000c800e08004cd0318c880a6080042501c32c811a0251b80146034214004c08025270c729c801e08da08009608001070762e48254080e2750004c480223c07200428020a5000100800b7b004c50809c08001154fa268802c39cca00004059e380068080014b2c0f7880460801b7303fce4805c04670c004208006fd002f8080e483b2e800225bd37c0038,
  0x8032a70005dc80023672b8006008001e702fed8803c0800b99422d20805a0ca3cc004608001fd08006f7008ee1000222872400820f18d8015e1f62c40106081dda7001650807e08036110014048038080184902776c814408001cd02720c8028080019905424c80d80a1bc7b00000c815c634d3403260a41753000008800c08000c7036ec0806c0800c95032798803c08f275300001080060bff3b500000480360a9a08004c0c5460008a08130af000b648014622f0c003002191c001208043bd00c560806a072e7c018c080041b21d20c80327d4d30001e08001612b13bc8004203994000e081f6330000d08072087de030000d4808227b6280020080a7590073488064106b0000b0592d6000467d7abc00a8084999300018c800608317c500037880240801ca5003cf0802608009d90de784800c080068501c714800c0a121c004204087001ce459e6c000c260a8c05a6,
  0x8042cb00fee88008080352d0017a88024041fb0000a080018d0696fc80060803b39000d50801a0bfc8400a00804bbb008d548096100000d08000a7369b11003c0805a5b00ecb8802a08b04f70000248024089566f0000fc802aa26f48000c534ab00006065ea4001e0800151014b98808c0b5fd000fc82c32800788aa3180004200f40002c080062f0027c8804c317fd000725c5efc003e0804855000410800a080214f0116ac803c080095fcfd1f4806c805dac001e0830253000270806802a400003413b4680026089ed2900002c829e080118d001e3080620406dc000c06dbac00100801e0b00bb5c802cc847b400ac1cf1040008088b2c008264dc10007812e460028811a2100032047e64008402686c000c9b2dfc01b4a69adc00b408000c10c0e04808a0803edb008808801e0801df9019b248038080033d4a27748010,
  0x4fc0800080befe8001c08017e9023dc0802c080016103e3f880600982a91000028800435d1e0001808007ed00a2f0801a08004d5020b6480405cb2cc0014080078d002654813879d81c005e49ed080102083b74055a08078e500077080280800dff2eb96080140adbb13000008800c040ee00060080a079007ee08004083fe290000d880182f7288005ab290a400780288b4001a4a4dd00006080034731ae84800c080f2410012a48052081cc330001f8811408001df290d60800245767c004e08002d70152c080180925700036092fa8d00001c800602e61800a608005770097a4807808000e3080058f026995003e080085f00b620801608002e30c6a4480540801da5001cbc842808033a108a2bc822801bac4000a0813cdf0001f880ba089811f00003c800cc843840096454da00048327c30001408003d10051388004ac0c20000608008150c42e48032329ff00064,
  0x334240130080204d05709c800829921c05700802975007124808a028be0004603ea6c0018203f04004e3343f8000801a338001ecfa6fc002a080a1a50074988070c7b918000e08cc22300001c802e087ceeb000090805a0802cef05c85c80121733b8003e8329f40006ca26500022080023309a5b480ae086ff2f0000308020027830000a0800a6f0182f4806208009c70f82b88034077b50005a0800329041f64820a42d548006c08017b900681085480800b7b011ba08024080069d0080688052080017534d514806808003730907c4806c080b4670004b480100800b2d18bf7c803608001151d24408042c2a77400720805147000858800808000350fe0d8800a0800d79006c0c801e08002390b84e8800208044bd020e64800a0dffe0002037af60002445012800580801ef7029c58807e0803b1100894c80240863ec900003c8032728f8000180800f7f00b7d08064,
  0x309a000060800617002a34805e08000e5080035b056e990054082140f00015081ce08000c701f314800608006fd0d8e2880f803fe68023e080028703a5e480ce6317000060081d93f0004c080460fd7940054a0b1a4009c08001af0395dc80b03850f4003c09877402280872bdb00002c8028080207d13da54804408005e70297d480700a539c00140208e4001604b1200030019bc00024080003b0e61d881820f1f9c015408638ab000114805a5592a8002caee6c000420808940046080045505b23083f21575740238082179f0001d480320f2d680030098460900002880ee0829d89000084805401ff5c00067c58e8006608198fd0005dc800e080f35f00026080246275780028080047f00976880080a02e8004c08000ad080026903d3e1008008004450079a080481aac500046174aec004410117c000a1825f8005648398c021c,
  0x800371031ff880ec0820627001160805208052c7000c6c8176061ff000301c303001cc08027190ae8e880080806c5500af28802a08e2db900002c802a080e6ad00412080100827ccb0003c0804a01d1f400cc0800137049184807c02fde4008c02163400a23bc84003c0b2e8c000289fb670001801f440000605f784001e6fb1a8001a05d14c0028081012d00378c80720f2370006e043dbc018c080236b0647e4801608000250c76b080a8278760008c09ea9802d40819621000120802c0820f2300009880f407e120001a0f75dc002a081085f0004d880ac080240501ca40802603eabc004e0801529031e5880460d48a400020800151080025900b799007610493400720802ee7057b8880b6169084000408d90db000024807e0806bbd007ae8809c08015bb004fb080fc0806c8f0005b88098af72a8002e01b2c4006608004e1002e8080b0,
  0xb031c8000a08002b3080073700819d005a08205b5000a50803c086794b000078800808007eb0445a8801608f835700003c800e080124701c280801c08636df000108803e080394100563c80540800557004234801e080319f004bf88066080191507475c805a39b048002a08004e104332481f67c4b98022e081b65f00054c806e2d92b00084080279b006808808820203800320902a40118080279d002184808406d26c00020800e57143ed88006082250700015480760b2740002c085853b00003880523271bc001a4af4700094041628011008001cd014ac8804e08006fb005804816c0800e9b1281fc813e07582800800febb8007207757c004e1f6238005a0988f3300001481127f3680032a09bff400bc022c3c00dc19c41c0014039a3c0024080143300af84802808242690001d480d80837d2700033c80086e54b4002a08007cd09beb8804cdb46b0000c,
  0x87bd0100010880c8898a18007e08001f3085da481568b421002220800301b1dc4c800c08009a300aa14804608001bb030318802a08057d30215dc802008ffb5f000034805412a3e4002a0f8ae8000a08073e70004ec80482bf7c4003809460c0010080003d06b0648036081d8e70000d88090c7324800124b40ec004a0820d710000e0803c82fee800a6b9fd0c00500800c412683c482c808185f500269481f2082885f0007f881f20803b23003e4c815805d554013c080074b0224f4805003157c002e08008e1405fc080300cca200044080358d0004d880360800b89089cbc804070faac002a07ac8800303d3cf8001a0800f6b00282480580957e40032080038b05af1080a208064c70011b480540800d8d0097948042080006508f30080b4af2d48008289c7e40134080116f17493481f00808fe100cce481fe084190300057083c00875f19000030803c08000b52d6d688020,
  0xcfa5c000608000950664c88026080b659005084801e81fb600010080667d001740804a30b1f4001608069e5005400803802cfb0003a08018f50030cc80a4081136b0002cc807821b00c00240214fc0006070f10002e081e03100012c80140801a1700d2648058d976f4005c0803a4b000dac830c84f9f400b20808bd500538880360389c4001a633bd8006a896e74001e08065f3000e58802c8c79a00006082930f0000ac8562080032908613080300803067000e108018b9a840000610971c002608012530272a8800a3274740092080008902eaf080306b6f90003c2e4f98001c080003d080026507d821001408001070de2388030082748002808023bf124188800e0807835009b5c8024080a58500455c80780491bc003c083dea100038c800a08018e501ea98800c08003a10132908008080024b0275c081b4839298002408049e70020d0817a16188c01aa,
  0x800b9b00474080b40802fdd003d688032044ffc001e0800b8d13e818801208008415d8a4c80180bc7b73000004800c1597fc009608005d13102a080a60803eef03c03c81fe08000130800017782f5900540800119030e108194081219f0009c8800c080016f016490801807e9400012276bb40042080008b08aad8804608032f300aa7c805408006c50052ec80748d6244000402ec8c0002080003d08000bf0bec91002408004a30274e8808a0335e4000c0804a87006464801c08000ef063f0c806806238400b4081545d000b44831e627f500070080229f004d7080140824b650000888016080a5fb00231c801a0800dfd0094e8800c038570000618b434001026607c001a080458f0055f0810e0816d59001f04801808005ad05393c803ccac4e402200acd87100000c8036080027706f7808024080486d0007688056080c8ed004bbc80460800089037b00808608051470003ec810608014e3145cf8822408070c30002e082e6bb353c0030,
  0x828ed90002a0808c080510b00176880ae080ca93000a948346055aa0003e10bd7c004c03f72c002c072464000a0811d0d0007e080a8080c8a10020d081380800f594ff02080c698808c00c208031c7022870806001d33000042eccf80012080166f15c7a48062030520001208402fd00028480ae082c8430001a0800a084f54d000114804ea976d00078080003d08000490e178101200824dc30000c0803c0800c07003eb88024080276b0244808092080014b038dc480d267d068001e08077d50002448030060ab4007803917c00ae080d867001cf081200807243003610804e08026d5001afc84ce2d7928000408003df0074d0801214a654006208002f5051a78801008037d50249a8800807aa68001c0802c770a4100801808323c300009080d25c6d9c02e80800593091b6c800608007450594908050081df81001570802208071e10096848036080250106c600803207beb4008e0800aa9688c808060,
  0x8038350005dc802a0dc2f0002010b1d000e4081ecb3000428805a080173303f61c802e08f62800420802615017a3c804a175ba000340804c0f000528802a1e9a14006e0209c800060801b37006d34802a58af48004e080161501f65480240377fc005a09c6fe10000108042a5cdb4000a2579e8002008001bb15129880847b6df000c408022750029b8812c75ea90018e08002650800407018305020425641402a40802a1d00ae24800c080099b001fec80320854c07000158801e080161300200c801e6da5700034080058f002838808608130b700298c806049516c01d4021ba4000a080008902a3c0800c040758004214d8f40062081c2a1000b60801008000970fe6408036080071f0b337c8002019870003a0800fbb18f7bc801425055c006a03c7e0009603d2cc00720803ebf008af080200800883038450801608018eb05145c80149c9bd4020e,
  0x800e210045d480c40801a2f000ce48026080928700061081c808016bd008cc0806408002ab2a9558801e1de6d4001208abd9f0000188024080ab0b0019b08006180ec4001a6fd970009a01f1dc006e0807115001880833cbc1b4800c64897340028082875700021c801e5a3390005401972800360d2d8c000c080349d0004ec800c0633fc002411c8a4000608035bd01b04880380801843105428817e0800cf10049a481740800679035b14802cac50640016080ed3d002580808a06773400242deae40134080006b0a859c801208029d5033e78800c08001eb38ea80800c123d2800280801b7f0f1788802c0814c9b000d40800406eec800080dfe5800580383b8009c080003b3570c0857608004c107a0ac80500802e7900064c801e080402b0009f8803a091b54013e0aab0800140801aa713156080480802b3f001bd0803607f21400b410c904004c,
  0x80074f003b60800c08009550b1b18805a0d52bc0028080726701410c806e112b38002a0800a498eb22480e2080006502571083540800b8914e0f8803c08a1221000030802408000c70cdc6880200800089183d788034080451103bb8084a4189c7800e00c7508002e080c6a90043bc802c080071f01825c801c310494001e619ad0000c0800125080038b03b74900261d2c3c001e686e3000660805297000ac4800a0aee1000a408015c1000c68800c080094d021d90804808012d13d29e0800c782ee80018b33fc8000c0800f312eec80802a080103f0e43ac802ab38df80046080715100fe94803604eba001580208d000b2707484009e01ec7001ec08277210001b8803a080045d28f29c803e08006cd007aa8807c0803cd10055b0806008141550011d0802c048d58003a362d0c008a0800a4913fbf081e20800eb9002e9c80e408000c508001190279d500584b7dc4009208008330043f08096,
  0x5d1ce400240314b4001e029788001808000a32a89c880220800cb90029dc806c073c44000c04d67c003094e6fc00682714b400228c1930003201c3dc0010088aab700006c809c0818a49000b7c8356080189d00cb388010049098002001d4280060080036d00baf8800a551fc4006008035bf034e248006080003d06a33880848f7060002a08000a7049a94809e080050b215ff080960804e670003a4806608003df005198801c08016d9041ca080de047fac01c802862c006c65a12c00f021af2c005c080253100242c80121c9400001e96cbb400c008276b500008c82280801271005d2c839ad209c00014a834e8001008002650138a8803208032f90153ec800a0800b1135ca00800cb2fff800c808037490005a88042080843b0021948022782eb000200803cf7052370800a142f7400680bcbac0028176214003e,
  0x80061700b1a880020800de505773c80582e0dc4000208001bb010fa0800c05ba7800180800cb900c20880101af9e800080812980048082b1ad000b78801e1abe8c00300807703001304801208030c7000b68803a28d88c00de08002cf15e208824601d154008c08005bf06cc94804c02391c002008096d10002bc816cbc247c046a0800bfb18f0808024080006b1176c8801c080cc1d000300802ac8e3bc0036406440000809a37a1000010800a02964c000608000e5037710800e08009890632bc8012080259d055370801e08017f300c83c80f008004430d154c801208ac6db0000d0802411a718002208079390013a480180800af1005e5c806e080413f0264e88024262e7000363864c4004e0ec1f801d80802195000b288038080114508ba1880fa080849500606c8084a840bc01443d4ebc003c11a6540038083abef0000dc801208d458019224cc1403b4,
  0x10dee400280800d3d05efbc804e8aa110007808004b10800745004ec10002ba4b14001e1a0000000a098d84002013918c006a0800955036ee8804e0800989030c2481320800623002e3880300ba228004e124d64003208077b3004768801208004550165a480d60832ae90004c881f40802c410181c081cc0801ce103475881220800e8700bda48078080e2ff003c2c80d003a6ec0170080ab9d0019cc80520491100068080065b0fb800807808024050401908030080251900ac9080f608011fb042c2c800a2aed90004808029d7037e6080200801951093160806c54a1c8008e072d1400925bd8e8000ab5fe6c0006080043f011298802c8fcf300010080071f013cb08012284ab401ce0c843000cc080100f16a20885d608d6cc00204aee4c001e08000e5161e1080d0080035b072ed080420a9dfe900000c802c080083f07a174801e08097d300114880ba2637940016,
  0x328f5c004a02fab8002e0817071002ae4800e2c24b0001202a854000a0464e8000625b6cc00385f89fc003a4734a801680801d0901a7d88032057c94004208152bf0019d0800402db580048080042712a038801461b7700012098bf40064057f24001413ba0c00ee080079d00dd40800e02f5f40006080673700cf08803a080428500acd4802a0800133054ab080360607bc0012080118302ebc0801402c3d8000c080042d01bb808078080489b00c59083acbf12b8057295eff400061e3c68004c02f49000120d6b9c000e0802905008f50802817982000306138c0001808003b96a9530800e099a9400480e2e8c001608008531deab8805a08bcf3f000024802a081ab8d00027080c20a3b44007205b358003a08006ad44cd84800e08d0f8001c080009506e880800608006df09c294802c,
  0x1de9b400100f483c002c0bb07c0040080a3b700036c802a05092800680cf2a80088078be8004e080017523d39c80420fc0d800f2080094311c6b48166080059500280880920e55bc011810b5f4032a08059030294608158080b2c3001390801601abbc00860801d5d003c98803a1b989400f8188cec000408003470066cc808abce5180030082c4bf000ac8804e0e186400360ba510003821032000480545b0016c08007cd5e7628806e083d4570000ec801217d7d8001e0804aef0004ac802a0800c5b283768801098cda8000e080325d03fca4802205d468002a0836ec9000654807208388b7000150800e0801d4b0852bc80ea0274000012082c85100094c81180db8940300066ccc050c08004a900337c8034051e7c00320802a830103b88006080dcb700345480060454f0001830d280002e0801877000abc8024,
  0x80557900071c805808016d9004f8c8114080134f2470ec801299a8c000c60801a6b0aef2480960302280104080112d0b9000801818c0b000fa45ffb4051c0804261006c3c8002026e60003c09b8ac500000880a60800be900f7bc800e08002591123408006083bf950001f480280801079004614800821bb9c0064056c4c0014080737f00babc8084080008302993c804808000c102512480306bf60c00f42828c400ba08048070004b0800c08001998523a88002d263ac00b8080095f0bbe3c802a0801f85009510805a0800425cfad648008b77814005a08010bb0782d880820824df3001164840a0980f59000020801c0e2f680044080048b003820836c03a5c801a408051f700164080540800d010092788036511264000c0801fb5062b7c8010083d1a70005dc800c0801343001d34801a0375f80024081885f0005e08012080e5370008b48034081f65b0003b480065dbda800480800d690015a8801a,
  0xda430000e08000df01526c8024080067f2a80148066207f2000160804b0d02f58c802cdb737c004228ba28004c08003d7026340807a2c52dc001e08001c109b1108508080036d1068008014372d280034080823f0005708026059bdc004e11bb68004c88a6700078080079f006f00803c0234780032213f64001c5c145c003e78bc30004e08062170010b4803a08000b3165c608090d395c000ae08001b103f9fc814c0802291028c94807640c7a0013a70229c001204dff800760825e1f000534801808099e500149480120801147001ba8805008f4cf300002880160800527005a24813e0b0f40004408005cb00d5f880420f0e4400100f33cc008609fc28017a02cd5c00420800061095ff081cc1ce6780038080136d01c4d880dc083e7af0003f0805408004c121f55880200803feb000cf880280804d0f0029b880200800d8b62d5a8804e,
  0x19d96400ec0801613000eec818608982804da02ac4400640dc1c4000208001c113d8b880409fe208001e03534c000608003f50520e0805a08000e90625bc80264265e0003008005f321020080a8080564d001070804005dab00012bc80a40090080013d080035b061f750018b11eb4004a95ccd8003026b76800be0d320c002a080a5850004988050080061100396880060897b6b000034800a08ec747000048802c01f1e0004c080d631000138803c08004d5005bb08072080102102550c80600a76f4011a33d4e800a20802fdd05c57485a002cb74000208002d700545080243766a800300800593018208802eaefcb400082216bc001c08007f70d70dc802a0800b7b5b07d080300800fa701f590817602108c011e2d223800440973c000c0081c23b000140800c080ddbf005c68808e0800043dc1244800607ad00002c0806d990002d8804c,
  0x943e4004802860c002401f1bc004812bb54001e2e03b800a60806fe900342c809008005cf458fc4804e08065570018608078083e30b0002d0808a25758c003e080affd0024e0804608002c504f68c80c6080357d001cf8801a0804255000844800a080089f02be00801405cb88006a3eca2400b608007e105b7c8803408023e3001830801a08c08c001e025940000a969114006e0a1f90003c0842f4300011881920694dc02b0092390d00003c80b6082c6a70008d880d2080ba17005854835e0801bf7044478806008000b31f46b8802c085f66b00025080040862f8001e1385640002080025f3ad3d8800a08029a10010a4802a0462c000060816bcd0008c4801eb4d0680002097e1400041232940008a7d41c007008005e700339c8014bbe2b4001e08000b5156578804c080002b17bb0081040809f7300935880e40805a1100289080ba0800b7b0175648118,
  0x66458006008b4367000038804c9add0000301436a0000c08016f9003b88804a1ee5e4007208002410deeb080280802cad002f40806609199ed00003c823c0c5973300000480480a33ac00240800251836a94801e0874507000118805408011d105ca40807e0800b8d073a148124082e32700018c8476631e700028081d1070000c08036082c6dd00009c800237c2b0005203723c009808164ad002b6c80f4068d5400420801a17055770801e29dd5c00a4080cbc30006ac802e0801ab10288f08038080fe4d005b40808408044170054b88046080040f0a1f1c807e0bb3b0000216dec400540801b7f000f0480c403546c000226b838001ecb45ec001c26ada400080800623096be480ac081b0e50001a480300800e7d008c9480864a2250001c080534103379880665bd46c005608000b50800125044381002a080013d023dd48106082619d00042084800812b810016e080ea06d79400e0,
  0x800d131a4e18801008015b505bf6880080807f3900113880be080c29300248480060802e0104188080320ba7ea900000480221270080228080064d00f7f883f0a574e8004207886400063ce268001808014e7008388802c786170006a08b7aa30000248038080013908002590b6e05000c08048cd001a0c802a08141a30006a080cc0802dd301d248808e7ab76400140800823003494808a814210003408001df00d9f8806205c294004208007cd01ce4080129019cc007801cc940046080232f005160805a080bcff000324804e0800d030013b0855a035b9c032e2133c0000e080c56b0014e48006777bc8001809f988003c056710000a3a08fc000e0804ed1005540804608004c71ed4c4802408003a917444480500800bfb00a90c80240645f4009a1d301000680801a2d0f2180800a84d3bc0050080452b0006c4801c885cfc004e21c798001a9bf6ec0036,
  0xbbbcec00243302fc003408496af000054802608004bd0f9790810e08007c90db0ec80463be54800180806e33000228818c0800709010680811c081cfa3001bb880f69ce12c0142083608f00004881f2080006708001850337d5003e08085cd0021288060158738002a08000c110fd9c819c4b42b40002bd69f8001801c49800823716ac0114080006d03d4c480067b444000260801ab10094b481320801e6d00e4d0800acaee94000e080970d00f3e08010088bba30000c0804a08019810d320480720816b4900215880105965f800ea0804cf3006084847a3e8f2000ce080035503fc2c801208004a3008420803a080024100972c800e079eb0001008018d90022b081b078a35000fc080298f004bd8802619010c000602cb40007008006ad00582080020803c350032e48078084734d00040c801e09de10002a06d2dc001c243e7c001a01b0b0006008453ef000250803c,
  0x801e3d000d98806e0800a3d1c94a4834069a83c00144f5f8c051a08069710195c0800c082d16f000348800e080017500e05480120804c4b0011d8803008005a70055788058080051b2a1068802a080001f08003fb0b7085002608002e300c86880840800ffd003a7080c008010fd00b1b08006051d84001605e6c800126fa254004808024850023648048080cd1500054c803c0802ed30066cc8038584a2c00d23121280006080d96d0042ac804208019fd006b0880a201b6dc000a03ef400098080904f000310801208005770710a480060800b8d9afca0803411ef680110049118016e14a19c015008006fb38b5ac801004a93400720803bff002ce880240800493017f708392019f6c01de0809a9d004110806c1d9868001201cf2c006054b04c004202c970000835dda00028047cd00006575754003008008a50033b4801a0456d00028080286102f520801a,
  0x800161213a80803c083472f000138806c080076100f3f080305ce1d0000c0800a4900898880143bf450000a098c04000c167fac009c2d729c002c08070790002848022080f455000f90803208000a303124c80040801025003144811a08001f34b7050803c35eba80062084afe10000bc81b411e56c00920a81c69000008801008010b1000f7880140800e1d03d5e0805208034e100dfa4802008003351fcce480109f5fc4000e0801615005740801c080c3d100019880380832d80106024fcc00840800b89007f1481022bc5000078133ad001ec07f6380164b56430000c080138b00809882140801e49000f30802608299650002e480365b63b800181c4e88015006797801500800469033bf8804808b89a30000988016049fec00300347340020081f96300018480a0a74564005a08039a70015d8800607c8e4003c080005904bfb480180a10a0100000c8006,
  0x8011c3113768804008bd28003808008bf0025d8802a01a144005a02da0001b008000c70800647012da102e00350a00060080025f0071a0801203d95c001a087d16100006880480800ae7010bf8809002c52800100805e57000e88803617ff1c00500802a65017e0c80c408000650459fc802a1ff230002624886c00580d431c000e427b68006008052b10065a8804808010c90039f88058d1af180054020d30000806cac002ce080016f05ffc480c082d034002a0813997000510802a02328c002c08000b30ad2cc800608008db03eb78805a0803263048c04805a0a8670000a0d932c001e1eed60001e098645d0000248050080517100032c834eba07e802ca0bd92c000a081b5650000c0802c0a5aa13000008800c08000e50a8bb080185ab12000104a718000120801e2f08780480b008375c100046c8040449afc007808055f3001e848006,
  0x39a17c007e8df09000020d0b2c000c080b50f00036480a805e2dc00340b1b1c001e5f1240001a0800d030df714800a5d3978006607da2400489875f4000e01df000024080016f0254a8805e16b90c000c0800779053c6480360800829069ee8801a084c31300006481ea0802da10035708030081ab5500147080023bf1140030175a44005415ae2c00a00800b5110401c823a080680301599080301b5fd00504333738000e0800dd30117048072071968000a080521900036c80240811d3500081c800e027430001c0800c890589f8800e3760240018058f6c00424308e80010080665b000348804a0b88a57000004801814939c0070080015d0b357480803f9334002408016c300216480242ea93c008a0800e7d002b0080e211276401be080017b0193c080543ca14800040ad910003e08009c70b96a4804e,
  0x805035000b94800657a158004e0805053000684800208010a50039e8802816df8800320800f470616cc806003eb0c00a8082ffab00007c820a4b3430009a08060cd02076c8018080006508004450414b5002451d98c000e0800623006098807814c548003c0800c319e0ec0805206cffc001e08001615168a0807208002930084b4800e0807dad0097a08096080823100e13480a6af825800fe02e654000a188c58002a080055d005c9480a40aedc400e4262184005895577c0296080aa5700aa98804c02988000d2080006b03f024803e24de20000408004cd008898806c08001330181808062081008d00170c8046080026b01fd10809e6b6a7402261921f8000632a36c001a08007bb0d0b38800c0a7e1000060800e3b003a04804c2e592400324e3508001c08033d306f5d0807e08022870381b481fa09d5a000ea044f740478081c42700105c8048,
  0xb67f0002c08000470443c8802e0800d8b07d21480983a181c016cb3bd040018080069d00d08c800c08001a302ed4c802008ae9fb00001c802a080067f0fc11880180b1b8170000088010274308000608000c701e6548030080b1d3008f9480682fd3f4028c080065300af5c800803e28400d80800727027ae4808805b10401820800049050aa0822608009250308f48018057234006e0360f800cc08002f505de50800a1144ec0090080019100e4e480428ec4b80018d1ca48000208010bb00970c800a0881e2900009080380800f290fde80819c05dd9800020801a3f0053a4806491b7a400180800425003984805008009354ea22c81363ff6c002ea1b608c003001b70c000a0800329013f08803c08008dd418680804e0804bdd01bbac8068497e3c036c0800d8502fa1c81ea08016c3000ac880082fe7080022080158f034a348048080ed5b0005c4801a080ca010041f080ee,
  0x11890000240801645001658801203281c002e01ff38001808017ff029b38802008054f7011fa8804608001f352b4448018080f25f00066c80240805a01005154805408ef74005a1000047c08bc880e4aeb220028a1b49fc028cd8f804016808027d101ab2c81e6ae8aa8005c051a6000600374e00048084cd93000230800c29ceb8001218a5c4000c080463d000d3c800a080169f0012788092276c2c0096029278002808001a52e65d88048081066d00052880f00812f01000348800c080031d0237c0800808af3f9000050803403dfc8001a080082364b9ec805408b277100001c80480b85c7b00000480720806b9f01127881c6085778500020480c008297bf00018c800e01c870000c0805ae500075880780ba568000c2a5410004208006b900235c80fc0b309c01ea08024cb01b8a081ca254cec00be023c7000380800af11fc720807e082ba8f000244803a,
  0x801b4f005cd88070030408002a0814545000c9c8062110440006608005ab06a90c800a08001370919e0808004eca00046083e6a10000b4816a0802e1f01118082c40846c310001b8805a08b84fb00001483b46a81cc00b408052eb000304802208019cf017a90803802f0c000240e60180010085ba5f000168800c04eb4000500800a7f404120801009af800072488fc40026080004f262730802808000ef08000f101d10100302d67e00048cb92b00018080428500042080ba2e1e2c003e77ec9002ec080022d01777880d208003011840d480fe0803a130019d88078027e18000a080125302d60c805646ec68006412de00002a0800139080028d029335001a0935980090578648006008018c10023a882b8a7c9a801ae080667300c504801808077ef007824802409cf0db00000c800608000e504b348804e20becc002c0804adb0007848010c37df40002080642100d6108018,
  0x37f1b8002a08066cd0002ac80b408000a3080030104a97d0066063840003223602400580800d0f03693c804e0801615023cd0802a0560dc00385f29240004080059f01ce9c801e080163d00580880060801549008e5c800208012bf001b08801607abec00742b083400401401e400140804031000e84801e080024b080044f01f301001e08008dd0329b480069be6a8000402ae1000300801b9d00771080201d929000be0802d070883bc806e0216b8004c071220001a03ca4c001028f794003005415c002c0806f0d0083848028081352b000114809208244f10007a08060080026900826085281ecd9003ac0804dc902c928804a7db9fc002e080028306a998800e080089b4f9dec8088080034701fac48038be3e94000a082c573000618804e08058df01d0f4800c09f894004e2b4dd8003208017f5000d3c8036a062080030080011b080458801608009ad2a609c801a,
  0x55f5000de03be4402000d6f6c027002f7dc00060305a801aa08024d70d654c803008110c300011c800a08008bf004f208042145e0c001e6bcd60004e4f9b54001208000430943e080122afbdc00361cf23000242b79280020999e1800706ce838002008104f9003488816808000b5030338809c080051b02c560816c07459806c817c9d8007c08045530009c08060080033d006900805a080109d00198c800c08190d30008f480060e041800180b1c48003212751c000601b63800420765ec00404cbf3c002c587054001602ac00003c080009710ae68800e0821d490000ac800401ce5400140801a7d00154c801c0811f87001734801801b4d4001808000890c52d480200dc514004e0800653321088801853ae7800d808003130def3880040801e6d002160806e080697101f03c823a0814e1b0002908724,
  0xaee5c00c0080119b001124823aaf9e50008a08041cb000f64801e90ede00078057e90000c08065a50146f88028083bf1d000048800208002dd008dd480280801d4b000aec801814df24007e08001516e4eb8800602295c003c08009051be7fc806cbfbc5c003202141800b474ef6000e8d3e4b0019e94abbc02ae023528005a02c86c0052171960002a0800059141cb4804a0800a670847e8800a01bc0c001e08003fd1f9188805a071ae400e00275cc001c080151731e8048032204fb801de080026509830481100801fff0b4cbc804e1bdde0017808006172ff7f0800e215fbc0036080080f0027688034080004308001376589810006026b7400668abc58002008035330056088078169558002e0805e0d0014dc80b60801223000d1080be08040870020f4818801d284001e2a3c2800040807f87008820801e062784002a,
  0x8006fd0d9d28801208018e5000a5c80180800de5373224800c08092bf00116480440801549002324805212d26001a060392005d6bf0804008802c04c00a8224064005c080345706449c80040eceec0054080010f024ccc80140801edd00c33480480805a5b006af4802a087ce8f000160800608102c00047d47ec000c04ba2c006011a594001e0800337004c68802c0800d01001420813608010af0442a4802c081f7410008cc80405105ac000632169000180802b3d0865e0800c08003cb2e3ff8800e08001370f5dec8022080166f014658804e0802a0100774c804e081bbf9001cb0802a080078d006b1c80320834eb5000118819c0801b59004140801a080037306856c80880800067080006b029c654012aa314801b00802d8900bd4881e017f088031401c4900024da6368002824c678000e0803833001f2480100e9cac001a0800db701c52880ee67e87c00240802f810166bc8020,
  0xad9a0019e0fec4c0048217a6400360800313004cc881809349f804800b434800180804bbf001c0880440800443456a10804ed168fc005abb5ee0001c0802441008c88801a600ca4006c0833953000494804c1b56c4001e0256f8000c080067901257080080bb5a0002892ffd0000208033cb01363c80540823dcd000e6c801c080103d0e8dc480aa899d0800ac08008513c4c80801a080175d07b50c80fa08002416f72788080053618007e2c032c006c080017508001cf026f4505ee02f468005e02f3ac00184941cc0048c9f8c4001208492fb000198803c05f2b000200803899044e3080580802d49001260805008000ef080013d0c2c010022080055700c93c80200860a400ee0800e59004020812e08026c3024fd4807208036af005de080100800d6926c94080264fb7f40064080055d01e72c80780c327c0074d22c8400709b18c4001e,
  0x811cc5001d2480de081fdb90007b880ca0800ae7511bb48012080018db59e00800c08117f7000408803c03699000180836c2f0000c0806608000a75e31ac805c08005fb002e3c805acfd918004e01ad74000a51bb9800c00810f1b004ab8808c0801f7b00a1c0800a79e68401700805fd5002ecc81680800455150a04846208021f5009418809c02380000421e1124004c0801de10203dc800c0805ae5002154804808001fd02a99c8054756d5c00140306dc0034080006182d0ac801808006d958746c80180805fbd00042c80660800065048828802c409a8001c8080031d0324b080040800199036f78809e027ebc0024a5d8340004243e4c00260802903008110802208357430001d480060801079073140802c1f6f28002213d874000e27a77800242917400028080540d01863080240806b230097c8804e08071cb01c1dc801208004a300acf88002091e04012a080017f010ef08018,
  0x21bb0003c0fff2800041395300012069ad40050a44d9c007809976c025608000c5043ad080142c41d8002a0547ac004c0e92d4007202c6b800562054b401920800265065c48812c0778d0000a44cc1c006608694eb0001b0805008001bb1de8b082fa080421f001834801c4738140006541db800480800a6f0116e8801e093944100003c80906e559c017624aa80007e0a2574002808002a1a2ca2c8036095b98d000018800608000b503c0fc8038080015b087104803a08001076ba5b880200800527041fc88004071f1000c608001a3012f9c80c6080166d0a11a8807a08000610a7e948042020500000408933fd0000a880206fe6f800c601cb1c006a0b39b800ec44848004d208020470337ec8002080097700b518803c08003d147ac20814205007c00b60805047012850805a081d05900019c800408004bd40305c8020,
  0x3765c002c080227f06176c80c45b04f40012080211302ec0880200813d2f001528807c0803b810049b0800c01a838012ea481440142080157d000fa880cc08021af094c2080c2082809300028c8078080467f0010dc802409043c00220800581365d60844a080067f0357b4806208074fb003c5880725ea2fc0006080b629003ab88024080238f000e3080400800977d7a3f0805ab451e4003801dd2c003608027ef03730080a608000d309fc6c80680810a8f004c648016080481301939880200801591029348804c03a4a0003204e9ac003494b9fc000208007e10025f08060166ff00036246cdc003008245dd00033480fa08024cd003930807202acb4001e0800b0303c7b0815877ad4002320aa60401e8038444003421bb140054080158f0349748026087650005a14c93c00840800355006ee4806408005f30287f4804e08002d704a910803e0adf2c0042,
  0x84768d0000848018080478701a31c802a08320db0003188018080959f00ab788108080068306cc188008080281b000668801c08972b500009080560804bf7001564802203252000020809ce900f0148034081f4ed00036c804e1f8ee80048080729b0024d8802a08106c700432c805486cc64002a0800709018948801413f7900028a0e9c0004e08025d900aa048054c6900c00246cb76c000c080071301910480c85c34c4025c080004f08004a3036f5501e60800727004d588020180868000cc4ce1000720813c010018a4804608003b37373408018080016131a7f0801202798400e06e8fb4016e5469b0003a080c2a70022bc804a110278001008062d5004b18805c180000b290590828208296770004dc80880e61e4000c0257c4002c046054006408003a1043ca48012bcce80000c3630480036080085d00299480360800b57463bf080060bd96c003208001a30b67e0815a,
  0x800b7b06ace480a2080031300c118803602422c008e2d3b1000ae082afb50001bc811c08036110004348130357d740188080082102341c8036495ee000100800095c2b680801a02aae40082a43418005008e8877000028801c6cd230002402d4980054080023326538081140800d4f0127f88062080e14f00016c80b407b8ec008a0814c1d00039880045e6c50009012627001d0080ba6100025080780800841324f20810e08009f70022b481f208033ad00172080cc21d8680028a1584800920800e8f014884800a10af400036028ac4005a0801c55000f6080300abb4000240838da700004880bac9b21400420800a39001680801803da70003808072b30065e0801c080013d00f468803c3037b000740863b1100026882100c2ab802a608005f3005834817a089af3700005881a4080044f071120801602e374000214d3b000480804f67001b208022,
  0x85575100003880c45d0b400050020aa00022413ba4004208015250229f8808c060440002255095c00142eb16c00ae25bf2800100803a87001128800c08016070012c08012080742d018b34800e3d17800078080009708000a7019f3100961a1794007e0800c0b005368801e08007c302350c80700800d8b00d494801408002f51568b482bc080f9310035ac80b4080052f0048e4819e085debd0001c8803802a4b800220800abd00638482ae04ecc8018408be30002a0809aff00f0b4801408011ab0b3894800c0f316c001c0801169007fbc803685a44800a4036130003c70a0c8003c080089b015c8080286ea21000fe07d3bc00640c0b94001408019b100586c815c6a62c401120802a8b003768810251194400f809e727f000014803608005fb0affe8804c080a8b500537080200212b0000a0804ab1021b648038080e0350005ec80883055a40260,
  0xb6b40002e080023b025c1480260802e33090d188058082cf35000348802c0801319002150802e08001cfd545e48008b45a94002e257b980056080033521139480040802d7100108c800e080089f063a28802e0807be90010bc806e0671c00078d0ee30002e08005c9002634805c1402040190634fa401981909ec040e0800f6701fe308128080247d00098080220840f730001148006080527300363080442ca3b80118130c9800d8150768000e1c3d840028d0ce3c00260801f4b000f508048080083f00f380808a08000df08007090131b5000c080262700f49480d008002811f05cc801e08026050cd75880780800427c91878800e0d0694004208080ad0010b8804e366cd400840910f3300001480460b81280008128fa80066082240900008c801208003b300f0e88016080015112aa3486bc08004cf006a3480280259ec003c080003b06eb74802c080a021000184805208135f50002d08044,
  0x8033a101165880d8080501b004c9881a00884ca700002880180802e390062c880043872400084080016100b92880849a0c50015c07870800320800685030304803408003590077f480b40203f400140808acb00c53c8012080003d080007146bb090054080065b2851108012083a7cf000224803a08001f700ead8806211673400cc08005174df6a4834e030f40000c01f79800180e7a4800a60800095080009d037dad005a081737100070880020a720c005808008ef00cc9c80120802c2301e060800c08000fb0a507880bc080378d00b7d0804810388000160800fef290ae481e808007f704e3048012318f2000040813b0b001f0880a80816a2d0001688012024894004208003a1003f608018080041b004e308306081007900096c808a0800bb9003cf081da034a7c0294080af57001134800e0800d213e8658800606321400185a4ea4004c08104450001ec801a7fb070002a08033c101166c801e08093110006808060,
  0x3b5b0000ec4fdfc0036080615b000628803c2b2250000a0cca2c001a08001fd0768c880220a91e5300000c805c11fc24001c37b0b4001a04d0c00012081cc49000704808214f598009608006496b181c80e474e08c00302e752c008c080892300dc1c812609ce20002408078850186f880ca0d8a2c001408119390010cc811a083291100036884c00806c5b001368816a1802a40018029624003a08059ed004050806c0250f8002c2c0000001e08032cb00d7cc801207bce0006c225f38005a0803517006e3c802208006f71eddd0807e05760c001208d3b13000030800c1c1538003e042994005808001e7203ba4809e0619700106080164f001194801402f7740004077cac0030080f88d0004a481fa080008b03a5a08106085599900003c82dc080b16500078c80140801ac9000a84802a080b40d000160803c0801a230129c88040,
  0x83383c00100e2b24003608029e90636c0800608002930070d4806ec173c800b2080092504b33c801a08005151eb3c08022080b44300bcf480302b6efc00844eb544004408003fb63f2a48034080259f0018fc803208012b3001b4080b20807dbd0004ec803008449bf000354803e075d00002a0800287006c04800602fae0001008015291a0e8080540803c65000a38803e08401590000dc8028082298d0000b48030080065500df44801e0a9710008408002b3080091d005a79002a0801cf901353c8030080039748e4b4842c080177b012a8c800e02e34000942f41f8002c081dbbb0013c08036093f3c700001c804808010c9065a04804e80f788000636d5ec00460647100012080154301260c80380800aab014ddc81c60800dab25575083d40822705000748804c2bebd00002184174008a1c803800647f077000060b33dc002408001b700f744804404a32400700804c21031ac480d2,
  0x2b29a0015603e4d400040197dc005a080316d0013c880b413a91000182e9020000608958c002408001390108cc8018093f42900000c802a31d0580096080006d061c7480b6082a95f00095080d2039574004603ae000012080146b0022ec801208001b73e69b880500800425004318803c08007450020608052c72dec015c080035f08ea0480d808019fd001a3481ee080076d17d57881ce0809c6700026c80a2080008b0913588210128158003008002a100fc98806a0800a5702085c80a808029d501fb548074,
]

theorem S0 : RSFrame.seg 52065477000000 52065477997652 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004511451400404455514554104555450411551554551454515510014055551511445514551555551151450515455511451551455455555555551451455555555454455555551555555455555555451455555555451451551555555451455455551555555551155455555511555455455455551555555555551551555455415555555555555551455551555555555555551555555555551555555555555551555551555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555551555455555555555555555555555555555555555555555555555455555555555555455555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065476991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52065477000000 52065478000000 52065477997652 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004511451400404455514554104555450411551554551454515510014055551511445514551555551151450515455511451551455455555555551451455555555454455555551555555455555555451455555555451451551555555451455455551555555551155455555511555455455455551555555555551551555455415555555555555551455551555555555555551555555555551555555555555551555551555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555551555455555555555555555555555555555555555555555555555455555555555555455555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065477 * 1000000 ≤ n → n < 52065478 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065477000000 52065476991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065477 <= b) (hhi : b < 52065478) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065477 52065478 RSData.cov b hb hlo hhi
