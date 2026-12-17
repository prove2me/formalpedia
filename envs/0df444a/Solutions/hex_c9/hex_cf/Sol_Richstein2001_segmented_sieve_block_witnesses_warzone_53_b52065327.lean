-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065327
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:10.431089+00:00
-- url     : https://prove2.me/submissions/74d0b434-3bf4-4371-9a08-3ff605b8ad98

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065327. Every even n in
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
  0x3a07f0020a04768c01600b70e400ae08001df08002b300a0e1002408db2800c80804297005f08809c054bf00018429b20000608004e105d19c8016194208006c03363000d23bb794007a08013df00290880dc08000830d9500802628d674003c08006b90b9fb480a20816b950005d88024097a0cd00001080de080d3b1000244800aa118a0002c880778009c14d7f0001e1afaf40048177fec0076080124105665880360814ee50001d4837487657403f6021cb8009c080bcf3006ce081ea02d50400184e765c00082dac940048084f75700007480640800679bbc35c803e60915800220802e9302b3748006c2c868005606e30c0046080399b00087080201b4e70000665758c001608006d30720d880261ebb5400162259c0000e16a80c0030080023303556c8024080327503f01c802e03e8e01614,
  0xd2e1c00060457c800140800bb723f7408070080067901662080300809805005100801808011a14a6310806602229c003008008a500716480621ff220007202a8440040080512500813c8156027e70011a030dec01f4080031d005554801c0801d090bf78480c6536250001a080caed0062a4800a01f968002623e1440096082a90005a032abc001e0804d410029c0800607eed400ca0811a250001e0800208163db000454802a0803bb90023d880580808fef003378818c080009d0800313050b81009c08001b7010e18801a080018511f134800c080187701ab0c8066cfddf0009608c26db00007c801e080064710c6b88036031c1c000c084a8b1000064807208014d506fca080287437f000560894cf7000104802a080075116e3d0800c083968000a0821d4b000144801423e85c00120844ec7000058801222ff24000c2aafcc006a398f58002a08001e70125348032,
  0x22ebb000164409dc0020080337f084d24803001e164010c08002b3080032b0080ad00f23220b800a808018d7000c5881ec04c1c000a6086654500015c802a7cf920004808c2c0f00003080800833a5700041080dc080065b065298840808001cd010cc8800c08003f10111f080380803841034e4080541b5a88001e26fc6c002805351400420800e210e9688808408000b308001fd04ed810038080d9450002b0807e0802627000d7c809a0879d03000060800c08003771dca188002081b9fd00010c80660802e25030808801c025a40006e08000e90e3c448006080153d0077188028d36f6801b8057e7800060b47dc00940800115020244815e08007eb00215884080803cdf004ec88006080a12f00134c80a0074c3400080826af10000a48046080091d02cbb0806638a1bc006e08000670755f880b808003e5004938806216fa2c001e488dc8000a0829a530002f4802008331c3000074824a0800b7b00e01080de,
  0xb5b58003608055b701fa14803c080033d009fdc801c08060e900c9fc803008724bd00003c808446ae2c000c0859177000054802c0800e9b41165c804007914c00d408122d50019c480a0080491900060c84465407c0028c080001f0b6b98801e0872d9d00003c80a2066d6800c00801ef7006558800e08305dd000094802894179c0056074890002808002f5592d408042174864000e08006f13330e08018039bb000340810751000168800e085af8500013c80220d1a48002c080094d006190806cce1a5800a808003ad05cc78801608003f100927c80c0080089b558c0c804408009e303fdf481da08000b30800257016241009a08006790b9634800605c700048e0e412401480800d1301035c8056092eed900003880963c0ac4001c082053900018c80500803b9f019d9c800ad49d30001e0806ef301b54c808a08077ef00dd40800c0800c61006858802a08b567300005480420f04b000320802069000bcc801e,
  0x8f17bf00001c801c085d3d70001a4806e0e6438005408004fd0110c0801c0b0a4800380805efd000cb8801608007552f4324804a1d8808008202c124004a08009eb0088c082f408002e702e62880540800949002630800c081b3830000c8808e0825f3d000264805035c804001e1b4be000640801367029f88800601fc14007a17bcb8010608036f701362c806e080413b004210833a0800b5102486481c40820593000adc800a08025b1002760802c08180a300024880040806c29009a808020081db09000140807008e0fb3000060802a25686c004a143b58010e080b41300148480340800f29533acc8014c7f6dc000c063314003a19e2400096080033500990c8266a18b5800a60212640104d9c024002a311de001720800301006a74815049959c0098a45a9c01ceb03cf0012002d370000c16c4f8009408269a10000f08002080bedb00089c8012,
  0x80044f308db08138080163d0010a080e4080049d00c6e881da0800f530066f480721eff4000a6080116f000d8c8026080281f001a9880287de4b8004e08001012ffa6c804e06b520002417eea8008a039204005c080261503fcf4801032ac6c0026080018509fe608016127dac000c0800de500336c804e0800a7f00294080480812211000270801a484d5c009a0800257107118806c08025810ed3f0805429860800b42d3d2002cc0802753000d4882460800a670b4374805a08007e14e3c68800c083a8490000b080ae0800f9526158c80cc139d9c02040801d9500172c8028180000d7c3e2480b404f20c014008a414f0000ac8004cfc4bc005002170c0010167c1c000e08137c5000338801608001a504fbfc806008011a702b6ec801808010c10a8a2c804208490fd000078801e085440100003c80540807759003c54802485c44c000e2a203002fe082202500099c81e00801877000a8c805c,
  0x81227100248c8042080169f00d598808a0801bef000cdc8004083884f0002f48020bd514c00940806c97007e6c802a01ecf0001262673c008005b3c40016087b2e30000c08038425e7000060800ffb04ff54803608008cb00fe18801e2179b4000c2739f402ca0896d21000110840608011ab2c42ac83120800f5b099fc0800c0801e4f001668802020ada80046020424001e051c60000e03adb4001808330af0003a480280803bc302bbcc804808001eb041694800e73ede800a0081257d003b58805405f79000a2119eec0024080148d0018248032081702d001180800a1081140008080330700070c8052080058f0039a8806295b36400160873abd000078803208228ef00026c80461fc2780122a5d55c01d8029f4c00300801271001a7c806e10326800640800301022ce0802a06f45c001a08014e3001148801e041b0c01f826a334004e,
  0x8005cb05c27c811e08007cf001d408018080720700039080080401000004080087100cac8809c05d0c001da080008b080050902283d03f0053db4016408001cf284dd4802a0801b47029db0802a0800c610015148016081a579000150805476639800022f9cd4000a0801565007e9080da081391300014c8006080479903d8708054080017500af4880400a04580026080815f00b05480047a7fcc001802b6bc000c0800e8706d34480500883c4004e080006d0800083026451004808000c70800293026981015c0802a6b000b08804863a498007c294cc000ea1093a4002015af04005208049d3012fa880623a43b4027a0e4690038408d0f730000488072080a229003e64805c18671c002a0801b830e0be8804e0803c2900c56c801e08005a7891200803a08002a52d5a6c803608004a3009ea08002048e740102608378002e20b224004a08020ff000998800615d33c00cc0800d130114bc800c,
  0x8003a11e41d0803c081237f001b78803c080008915f6c0805a0c3f840032265da800420800a490a2bb48024080005308001b1037eed0070083adc50000848006a2fc90001e6040d403206b4c8c000408003b34475348056074fc00006080062b014edc806003d4b400dc05a38400e4080e1cb00011481e00800f4d472734800c0808fb7000654801e08004ff005be080960e5f7400bc87469c01364637100140080244d004450801608026ef028f14804a081ac1d000d90803602c33c0006308f98001e019b44006ca29b14000c08023bf0109ac802e0806803008f70806c0201d800380801bbf01859880540805917000620800c05732800281a173800680801345003068806c9ddf9000a2080051b01367c80280801eef0081e48050048514001e302120002e08004a30279fc803c08009893ce2a4802c204de400ae080137b238c18818001cc18010e,
  0x8003a908005ab003d8d40c6524ad8015e10df84020e08003cbc88290800208001df03424c804e3c2e1000100800d03001ad0800602009400180800529002cf48050080013797e31c80c421f44400aa0825f930000c88078080240b000a78803427cc6001040801b3100d16881e0136aa8020a0801f67000844804230000020800137aeadf9407c07f038008a454f1400380824151000c1480340800ffb10908c80123551e80066080034700a5b4800c0802a4f000e6480020800aab003cd0805e0801a690049bc82000800af3495c6480de0eefb80010080b2bd000f48800221019c0070081cc5b0000cc8024080001d103e5480060e12400006039c240032080005320125080042c2878000808007cf003568803a04347c009e1f967804080a1068022808003d70296c8803a080097701539c803c093a4400362c47b000320805c0500a504802e39a71000261f31d4000a,
  0x800293dc0cd480a851f35407040d417c000a08001d37511a0801ed31b44004a0806b11001cf0802808016bd02a900801e3c37ec000c28f20c001a01af68001c6cfe4000a40eaa58001e24aed4006c02ec84001c08003fb6a83fc80020800565505708809a051f0c00b00802da10009c480a0081d94500030c80024173d0007e0650e40028080062f00258c8014080738d0003948106062070000c09631800d4080006122d75080041442e8007808004fd0c4e48800208007450a08ac80660288f8000a0832c89000054822434c63c00181f190c02700801525330efc821c08000b508001a507b3ed0072776d4000521cbd8c001a08046b1020af880281f0068004e2de64c001e0456c0003801a11000fa0802f5100086480b0080022d07d4c48040098545b00000c8024080bc99001f2c801e08c7dbd00007880022ebdac0070,
  0x5d26e000fc087248002e080044f01038c804a77e148004c08002873f0ba0812c0809395002478807e0f401401340809e2700694c815c05cef400340801b4f004e24800650071800f2081351d003674800a08115f9001680800c081075d001c38800c080550d00e250801e08020ed064b6c806e312968002420ff3000120f1c3c00403d0ecc00c0072e7c00120800dcd7caef8804801d11800ccbbba800096135ce400fe080051533c08880641f98f000069fd2fc00a446654c00c40800b8d00359480a406b96c013cb3b32c006867d624026ebc16d8001a080044f0800503007b35005e040f680006080009d03ad7c802a1dc7780092bdbeac008208001914dd510803e10dbdc003653a1a8008a9c433c00160807a80026085f8a90000d4801208004cd002eb8801cb49f0000320801c8101ae6c8088,
  0x1d7c6c04d003389c001808364ab00004480a60801051010d1080360804e9500cad4801e0800c31003bb880380804d27024068805a07169c00580c2f6400543329ac0120080739300021c80c0080227f0021cc801a15bb580040080db3b000108801a01d234000c0d4864000c0b24d40066080b735001318806422b2a0007408003d70086d8830608015d7156bbc81980800c5f0bffb480420801e6d000c3880be62f9ac012e080501d00046080a808b7b0000c0800c250ff20880049792f000120800e715fe98c802aaf6c3800301490b800065d6aa40068080df3700025c805a0ab4580082092827900000c8140a218140166080bd170001688080727fd800a008009f70aabc880660800dd362b25480261d6de00040080035507ed20801408016191bde08800a08148d5002fac801208000290924008036080164f02931c80fe0802d4d035d9881aa0800d3f00854c8132,
  0x80095506c638813e091684061803476c019e2442e000300fc08000180233500040056d900014080631d000388802ab238ec0054087b9f500002c802e0802a89016170800c08035dd001908800608022a3113ebc805a3514c8001808029ab000cd88012080723b002a6c80da080263b0069b0806a0220d400240801d990c795c807208028510765f0806008006bb863670800c08018fd05d5b8801e5e6b8400242859cc0018866f9402ae080019900dfd8800c08007b507f030861808007eb01694080221ab46400360930cc1000030802a0868bc001e0802da901e0008014081e3b50003e8800c092629300004080700800ffb017be0804a0800d136c8ef4803c08402c00103dd19c00369889f8003270447c000a081cfe50003f080380a3ae0003c09de9800100c2cb8003208008cb00bb94806406b54400c605ca900078080201b0082e0814a,
  0x23b9c8003c08019cf13c68080142ae518003067af68000c08c1e0008a080c3bf000fa48106080007108001eb189fc101b808016b526d4f081bc080715f009a78802285dc1c01da08001250fc5a080c808022850007f080160252e40038080013d08005b301eeed000408057c50178ec802615fce0003a0801e6d08954480321dc06801bc208c10014808000ad202c80804e080029308005290065f50054082813500009c802608068390002b08064bda938004e08037a3077e5c8008081c6750003ec803c081fe3d0001e480843f0f5c02ca03fb7803b208073c1007ddc80141c24c4001c080521501275c8024080410902c4cc803c0800083201a8c800602aaf8000837bf0800482396c80054416030001c08009d900283880081ebc9801180804633011aa8801225260c0042691890002608080a50003c480e80807c810179ac8054080017b62502c804a087f4ff0000f8804e082ebd900017c805a,
  0x2c63c001c28950c004201b318005a080f7550004a483b684cdd802bc080052903c330801861ea2000b41cc3f8002a08052ff0016bc800e045ea8001227d4bc000a0817dfd000270804e080051501ad9c805008014d525cb8c8046d1eae8002683341c01360948f0000e02aa64000a149b20002008005170033a08036080b11f000434804008204cb0002c480326add50005814fbe000300802f290009c0802c3861f800060802d3b0bd634803401f464003c08002f900cbac82be0800b11002280867a0a909c00660800481004540800a08010c901a8d4802a0e5c080008082c11f000638805808024d9002238800808015f70156b88006080013309b0fc80820c4ea8000e0802353002f24802a028898000408000a7196200803201cba4001008002f51369748018080891b000dec812c1823f4000e03107800520800043039864801e,
  0x804fd9000e388036080096b02aacc805894f86c00240800d2d374874803c2ecb84002c0800bdd123a3c806c60629c00480936a6500001c8006630940027612610400c0261d6c00580ae78c0038039a340022082e2c7000090806008000c1080011b0338d1004212d98c011c08000a301ffdc80cc0800623117afc800607a11000dc09746a100001880300811629000138803c08281f50000c08008080026500f410823e080292100089480500801a3f05ea44800a0800269c55980801809fc30001e0800a610092ac801a08862d5000020805a04eea402b008001eb08002e3020e8d02000800fef007e1c80360801aa7006e20800408000df0800175023809008a080028d0422348014083377b00085c808208005fb0aaa78800208027350026448010080c27b00039c80060800e354a02388012080e819000abc80300800f0b01b864806c080112d3bc24480f0080080500377481220d74e8001e08030a9001f2480360803f79000ec0802e01d58c0020,
  0xca00c0046080adf9001560827e9cc32c00a2080241703c4a08060080037700c02080100802717001c8080ba129d1401580821c0100007c80b80800449078eac832c08054fd00a83480280800065080006714e59d001e080684d014988800e0800d212a671c800a07bb58003647af0c002c0800c890096ec801c080048100774c8096020df0000208001d30732dc801274a29800400ea0a8001207c10400440800d7900e86c802a027a2800660826aeb0000d480be3f414001b80288b00148080467b002040802008018fd002d80800a994a6400560b8240007008000c102af6080480800a9f0081f080c608007d3043c5c804408003a90d8644808208002950eecc8800801d368009c080125f01141081cc01b58802e8c51d08003e26b5740030ad0edc0066092720001208155dd00195480880800161010e84812008047bf001cec80ba0b7df8002c091285b000020815c,
  0x3c58d400320800191058610801c0801c130013988066080b2010077c480300884367000024805008023c90ae85c80342ff9f4008608009eb006508801c08002e700f720813208016f70e070c803203b1980028080033b04a388802402e740005408c8fc9000048801e1aa53400360800d210290d080300800a210022b08062052d0c003408020ef02513480b4080098f368d3c80a80d4f7c05c00280b4001608003713bec80802036c1400010367c20006208000ef080017f089b1d00a2812068000c024a00006605d11c016e10c048003a080059fdbd2e480320b408000344ad468001e0802be70058d4800ed903c0001e08da3a100001c8028318024007e1a029800b408044090494d0801408051f50003e8800c08023b10dab908030acf67000280801a110079e08002080011b00efb480284f6b6c00c608011a1002d0080320410b40070080c4bb00342c80c8,
  0x2f58c005a0801511002208802408042f1000360801a651094004605e1a0006602e3440012080025f08007ed006db100fc080078b00efe8802604525400480800fa7001a84814a9ced58010e0800125ae407c80640b94cc01be30ffc80330bb0d3800600801669171ad8803c080160f001bd08082082ec5b0000b4803215fec8004009ef2800360be05c0006b397300036080029300a3148066080b76d001608802c0956f4700002080d808002810072b0801608006a300f48c8006260748005a0971dc007205ec200008139390000a0803b230059c480c6188f70008647a91c023ac376f005a00a4410000c7c8098004008082f1000c188024080091d1ff230803808002dd504e2080180904f00082086933d000054800608000830216608018029fd0001e0819b7d001bfc8018080065b01e9e48006066678000e080e4c0034,
  0x2c7d80308a90628019244fc4401f20801247000cd08418080683b000840800208007f70028b4802a0e768800340800acf07de80806cc683b8001e87252c001208008db0046c880080288b8000477e830001208205c300021c800c082bd1b00027c807a0817fad000700800a0805e8b01ef6c804e08000bf031350803e52cc64005a106960007231f774001008005bf004044803241a2d8009a08000a308000c505bd0500ec2562f4012601f5a0004605f30400540affec000808015f7001c3480163f7a10003c080018d0181f8800c0704a0002c80b19800a6080250701dab4815e2dc200006c0802d1d0012f8820a2272e4030c5ab6ec007208005db2d28488028081ac8002a08000bf01889480480842781000444800c083354100018c80305547fc0032295cb8014808056ad000e88800808000e9020a6880224048140024,
  0x62378002e080020901601480620800ae50241b8802e0379a4001408189b3001154801008007f7018a44807e01de98001e080040f003ffc82ba080883d00362881b408001f3435660800e129a84006608017f30010b8805202220c002a080013707b0008042080002508005570cb3f50002080500300e968800a3d479c005c080177b000f9481a2275478005c08002413fbbd08022106f140036080047f503a0080d2082e0a3000054801e05b3e00008080088321ceb0805444e2980010080390102929880321afcfc0112080017b0318c081f4c954e800060806b23000d84800c4c939c01380aac540256388ae8015605388c00c8080082300bcb48012080ada500a288802a719ce40028083bf1100015c800608002cf00ff78804816b7380008083249d00011880220803f790175ec8006c8ff28003c08001750230a0800208004c703c464801c08012b302286c802609fdd80088,
  0x2186400b0080144d2db50c833008002a1c178b480287a751c00180a12a0700000c80b008038e3000d1c800408024f5001a3480188fd18c006c0800f53004254802a03e118001e08015c105007c806c25e84c005a54baf0006808010f104e9e08060080006b059060804606e8d4003e080038b02c88880a608008c3001944809201b568001c0892395000090804209da04300000c80200800b0300c90480280800eed05beb4802608020ff001ab080600804031001df0813c11f418012c08008dd0dea8080540800565002dd8817a1be2440548094114002e69b6580032023b54003408b9443000054800c082053300018c802cc2600c001e081b92b00008080c408015f7000ee88008a15178006648c6d4001e080079d057860801c0803085001cc8800c08001079cbf1080120809af7003f24800c04452c00080801357003ecc80a00800e95002d6c814608001f308002cf017789002a080246b0011bc81b6,
  0x8001252aac3880840804be3029d908122080032906f55c80ba080402b00639880102ef0f800360800e2f1b663c800c08016b50eed0480300cdaac00240c6b34007e047c700044080c0b3002518809c3ef890018a080608500068481320855e770000a880a408088eb0035f0807808015050018e0802869cdb000740805f0900c63881fc2dab300030080d469004bf0800c080003b0800083091ba900500bac0800f61412bc0028086ad9300006c805c159a3c000a08001c9080029501851100840801f9d0013f8803e71e25c0030080015103a50482620800959080f88808a022074012e08006f70026d88066080044900d1e4804c092acc006e15632801d40801d870d13f08082080206900b8bc800202ce48003a8cc58c001a0ea52001a80800c5f020730800c860ad80086043c8400280804c0102415c801208079ff000498800209406c003608001670124e880960840e1d00028c8130,
  0x2ce00004c08000b305ff288050080013d02d9888076081d5270000e481560199b0075607c17c011a080099b036c9080180b3ee000142ce0780006a77524001e522970001e025f940012665630008808009771896c0809e0819727000bbc800c1ef31c00360e4280001808083ff0001d0800a79f58400261b7510000c116128001208013490033a48016081ca800b62105a40012059848004631917c011408008530315548002027ec0000c104bd8004e0422fc001cc5994c000c080041b503fac800208001610117f880426789c4018c8e5884006c0829bff0000ac824c0605cc04380805c6f00a744801608012c100df50801e0802f27000e1c800c0536dc000608036bb04d0d0801808000e30dc800800e085c24002208003d707cb6080320800fd906fa34805808002590beb54801457dd0c0046,
  0x13566000180800aa90550b080600802fa5002e5081ee08001330639ec800633e3d800400800a6f668bf8802c35b87000160801c5500eb2c828808046df033b34839e08516e30000988010302838001416483000c6080cfc5001afc801008004a31253dc805a08000a701e3f0803208143210000c4803c08058f1001d84801e1efa18000408003e5080043f00b43100261557340040080cdf1001944801208002690b28c08006080baa100966c803e080efc5004178808279836c0398081ba51000104809406fc6c02281fa694000c0801c99161f1c805057195400e21172d002d608092a100ef04803c080050b04e864800e080e7d7003170801e0361c400100882349000024800e0801ca300df18807262d92c0006039218001608027b3015f54800c0800bf5014a84800808011a1002b0c80480c3fac001208008bf003520801e022ccc00a0080539500128480440800a6744c37480ac0800d2b00120c80c2,
  0x80285b02ca74803a0b5e4800203b51c80120080036d0280a8800608cb7ad000074819e0808e7f00025083f4080a3510003488018a892b8003c0801aab003c60800e188ccc0064756924006002ed1c00900800445010b0c809c09966c001a033950005a08e2e1f000014803a04ea38001a080493d000554802e0819c2d00106880020c4aec001202d550003408006df6c241880669e6d840146080b8bd001a9080a008008338f8ef0804402ae38002808060e9028698813a80470400d009e3f402c00c5298100000483482853bc0046080ca69002ec880066b64e4008c181924001e0b975800480800cfb0018f8802e080b5670018548024080078d2c7a44804208214c90004b0802a08f60401700800ef905d124806c08003f10c8144809a0801433327270801e7cbd2c002a217da0006e57fb8c002e04ef48008c0e731000b8,
  0xc3de00030080007f0354008092da8c04008e08002dd85aac080a2080563f00d83c80e61d7430000a0809527005bec8002080569b003898802208077a700036c80240800347006534801ecf33900030c50eb0015208378f100008c810e080121d0028f08274080ec5100040880364b711c001208003a10b8128805c082cfe3000980801c0ae0d80012073b6c00240925bc001e08002230c5ca080240804a0300a1b880140800869011b708046080006d103d9480201762240060d4e034003c081cdad0002ec80dc080008b3a217480740765dc006a08000f10403f88126080fc400d80830d510003fc81d60818f2500145080ca1dfc34015e03c1c00024081ef8b0001d8802a0800161017084803008033a100818c804c080042716c85480a40803419007fac80160822b4f0003488224080177b26af50802e1b73ec0006760db800200834e470000988028080082134e318801e09d43bf00000c8008,
  0x8078250029b8801402a26000160317dc005c154d8c00c608005f3003670800a080eec100075c808a080620901213882fa0803653008b8c808c1346d4006a05ce08007408009e304670080122ffb6c000c0617d4002e1bcfd800984128f80294081a95100059083480802c93059f8080600344c00010080006d08000d3158761001a080179526265480400819237001a4c8006080013701b8a080960812fb300083480500a070c1000014801c0800f0700152480180800bcb649cbc80441241d4000a0800683039030801e11db04002a0800a811eb2808060080d93300054080180800a630443d080208487b000a09b2bf0001808003370fb3a0803808004fd0057b0806408155d7000e28815805f72803f608055f300275c80460f1980004e815934000c080008908000ad01a725002401b84c0056080384b0061e880360d54fc0264085348300008c8004503ab4001a08016071045788004,
  0x8013eb02ee78800c08014b1119df080060796a400324176a00052080006502f27480800801c9901ae0c80363dc3f0001e06ec74005a06cce000420800115080014b1c8cbd01ae8aaf80002a080261505c88c8026b9e360003c0a6468003614087c006408001e701143c801e09c583f0000188008031c18001e08005650d12548082035fe80026080015d0107ec80366319d0003002ec700040080464300063080120244a4003247fe88012c08015cd0bc650801e09c5d4006a100001123ef208006080b6db0009e480260800071025b88811e036d7401b206fad803f0081754900048881e40801d1b00c78080120800241080027701509d00140800d2b5ad5ec80420802a8b00bed0802208001d3008184801e080970d00ed90809201a2f400223923e8000808029d700273880285e4958003009e8980042388854001a0f3e3000220801f850e2f148042,
  0x80974900022c8060131a1c003aa3260000240806839000498806008033ad005da880540806b5f000db0801a0802b6f05000c80ae08005bf00e44081440809af3000238820408007cd09877083e45f1508031232765c005e0800f0d01504880083fe8d800120802f7d00d91c80041475c40018084acbf000054800c0576fc002a08003b30100b08002080076d010f94803a080079d024828806610adb4003008b464900009c800c0802ff50132fc8090080109d008cc480ea0806c5b01d400805008021f5007060802808001fd01c47080a80800097080058104e0c1001e2a2c0400840802dc5001df4807408aea40028081522d00024c802c01c8d400240806caf0029b480660ad278000c08000b507eac0801608007610386dc803035072400802b96fc009a0800955185d0081b6080332f009d74836c2cc04c005602b1f001a2081316f0002ac819808497830001a4800e08242e1000380801e080099b00d454802e,
  0x803e2901771880140812cf10002e0800408000e5202c98805a081e413000174801a08012410011b0804008001cd8e31d0805c0822380184080023300927080ba13eef400381a47b4038a0800ed100219883b4080015b080017512f95100ca24921c0036019b30001e0d8114001a0800eef006220800c08006fd0028e880460a4694001208003df1b73f8800e6d4f54000a080031300d69880720a2436b00000c8018065754006208028bb069370800c080856f00024880820800167076104803c0801499000bdc805c1fa8fc00be08000a301b0d8804e083b58500005480420235980002080044f088fcc800c080259700811484680800257013aec82bc0802acd06ee74817c0802ba9006f7c801c0c0354000e041368000c1526e0000a080021d1d619c803006d3a4003e080238f008e7080220794c400181020cc00209ad614006c0800463cb9bdc8088236a0c00142402b4003c,
  0x1c809c0044024d7c006c22fd440004080079f60759c8054080013d01203c80a4087c0e10000c480d00800e7d03404480801af9d4014e080640300036080d80b691000ce15adcc00a00246b4000ebf2948006609de51d00001480b80803a3100141c81c21f33380194c421900004080013901345880085cfe18004883c52800300800737005168800a080031d118a64803e0808d9b0119988094080049301761080121092cc0038073d2c004614ba10013202c6dc000207caf8004208020e710e22c80a02e87bc005c080576100f8d4831608079d500366085b808021a100c0f08014081f1ff0002c880220d494c000e05118800286aaad8002615b31400460d23c0004e0800a99001ddc80020335e000040805cbd000fa8804a08014bd003734800a080010108001390364b1001a08060cd00103c802808007376df74c80080ff7fc006a,
  0xc01f0031e0c047c00700801b05054f54805a0800b7b00a1a0816e512f7c000eb928f800120802c5900544c8040080642100ee148030080326f0153cc802608001df2bd158800c085900001605055c039e049e5801360863ac700003c8078080033d006cfc801433d1140018124aec00460f69d8001480df10000a08006530092ac806c5cef1400420804903010440807e080055d011514808608003730473088004080a22f004950800c20d018008008052c7001588826e3e7714011c080022d0380fc801e111a28000a26cc64003202def0001675f06c00120800a97093480803e282094005a0211100052087e6c7000054801a081439500012881e401dd900264da551800ec0801df50194b08304089e0a50000d8803c08002655719b0801a082328d00010c802413e0c4002e08cb5cd000078802c083ca7900026080ae05ba140088,
  0x873c4002e0c4e90001e027444037e080492b02a2588278085fb610000b8803c080008b04e0d080040738a800660802905018114801e08006b900bd60804e080fc0100063c80660c2e9800360802afb000aec809e08002ef9e479080120800529005654800a08000b304d5f880262116240018088d15700002c8060d374f400660a3ed0005a08003a100427c80b41f921c02da2427000020080125f005a40802e080085900207c80b66d053801020800287013bbc80180803c0d00991481a4086050b0001b48088094cad300000c802c100001d7c5a94803c082169100014c803a0828bc10000788032080952100de94800a11e5900008477da0000a0816df30000fc800c08000e9080033503f9e5003008039a7003834801e914e68021e601e7c0052080100f1f930881280804b0d0004b8803609db2c002809995a700000c80ba0228d8001808467b90003188030ab3df8005408004070d91408008,
  0x8008e9189fb4803008018550009b4800c08024df03e67c800e08016b505534080825b1c6403dad7975804f04e0f7800060800fd30030cc8018080041b01a7548036080133713c500800622cb24001a0458c0001c94582800440803daf03e80080160805d410022d4803ebc4ae8006c08010210dc580801210000c702ed24801608282190006f080920800bcb0667ac800a08016f9291438800611e4ac002608004cd0183a080dc0801a4d00faf88038080575f00ef0880480386a8011203981c003003f5f401349c5b9406de1439c00028578b5000025c0fe4007008021730d8d148014081991300142c801008013d5000ccc8018db8574004854f2dc00120800f5b0280e0801208044d700ad348044080bbed00070c807202f0b000120ef63c001c08054e90091d48018052a7c00440800d2b0055b480480821b7b00007c80761a0040010e080abc1001a7c823c,
  0x803a1f003a088024087d9c300003080c808000ef5f3360815008120d7000700803a03a29c000c0800905041664805a2df0c00042080273700cd8c803608004d5420cf0802c0844401000448802a06d54c000a0800db71f3bf08008086e000016080215b001be48030080828500020480500806607001f84806a14c40000320810933002e3c80240805c7501ff7c804615ed480062af81cc007e2869d804983da2e804140976525000010803602e9fc008e0801b7f006108801205ed34002c0802c2f050944800608006fb005fe0801608000c70273e4800c0813d9b0003e4801e0829a7100066080140814c110016e8801e34253c0070080094f1077fc805428d7540036080004f0800115405019000c28b1b00018080378d032e80809c3e146800063c1d4c0012080130d0e7df8805a01a0ac003c080136d07d6c4800e05489000300800b4704baf080a09aa970005a01abbc0054,
  0x28b53400320803f7d00a700800a0800a8b10443c80200800119483494801807c684003404ca04001204d5b000500801c450056b0804c137d4800780232c8003008006a100286880320806ac900d09c80240844ccf0000a4800a08002c501ee28801834b5580006080532300171c800c18450c00c20803ed7004f70810e08059bd005cb4818a0800065080037107c62101c808035a10194d08108331e0000cc080c5a7002ad8813e08061ff01674c811a080222b10fdb8807a1bf6dc00a608006fb047dd8802c0800e590ceda0806a081a8570000b4800e8e89d0000a0531fc001a08435c7000118800c0802d070298308012080a06100033480a20857c350000e880ac10e750003c080050900544880780802c590372d880082f74180030165b48003681698c00a8080a4ad000acc823a0800151014a98805a0ae9a402583502840226a0dc58007e0800f53204bc4801a02ced80058,
  0xc96c3800040800c6d040980806e080096b2fd23c8028080a5d900018c804a08001bb01dfc080249e2b58011808010fd3c5bc8801e08051c1000954840e1a8050003e05f6ec01d2080153d019410803c08000430537788012a5411c001a080db55000b0080f0036760004e081134001608005fb04c7b88026080107302d70c80240812121000404804219e7c000121309b4001e0803f4100cce08012077ac400a80802c390042c480422c59a800a80daaf8000c080042717bb80800a08010a501d73c80a808005c9066ec4802008019b5000f2c800410bf9c00140820c7100019c80221aa948003e03720400100a1bbc00540805a8500054c8012080011b021000801406c898006c08003b3061d0080360836cad0000448030b370d4007e40569800040bb290006c8fb0380096086ee2700003c80680ab97401d404541c062a0801d5d05f320817e,
  0x80137b000b5c803a080268308f580805c310888008888ebb800501f556800be080badd0001a481ee04414001de080038f0b076c80140dc28c002e0801763200280805c080048b080052f0098f904bcc987b0004e080193123486c802808080650015cc804e1435c800320800283008bcc8022081e76300012080141bb9d8003408516b3000090800e09fdfc002e0962c49000018802c0800c611c1b40804c08633970000d88008080dd6f00341880160844cb700009c8006080005908001a31dd1210086080022d1377dc80280802b3f01488c80300800727037764803005b02c003c389b2c0186bcebc00026080015b0f181c8276b9aaa801d80803fe90027d880f0080009501bcd8825a039934011804415400ec0803481002804802e0800269016ce0c02c0e000800244b214000223c9edc002a538068000e12eeb400040802ddf02912480180896a1f0000e48020cbedfc0006,
  0x876fd50000a8818817318800c4080006108000ef12f841007204812c003202bac800720800a7f09b4f4807007f92c000e245218009c02c92002e8c5485001a4237da800940815fa100192080f60422c4003e080ea710002a8801e0800ad900337c80040800cbb002a3c8018080348b006fb4805a081495d001230805027f610007e16b83c0240081a5790000dc8012052b50004c0800805c125e8804e0dc8e4004e07ff80001e080044308008cb003445004e0800065080031d049a29008613aee4019605ee300006022df4001208009350024c0802a0800065039b04801a6a2e08007007f578003208043930105948034028dc40036080732100f420807a0800c116c4454805e08062ad00fdb081fe087f74b0000e4800e1cf8f801b40410d001f4080026501355880180801039001a9880049ea5d0003008003e51fcc50808a060684002c5fe15c0048,
  0x4be3c02aa1539c0002a05a0cc00300862ebb0000b4802608013c3002ec0810608006072bbf24805c02e204010219142800549eb850005a08399dd000274803a0659e8002408000831c15e0802a0800449014d0c800c084e6400a8081741d000744800c08001fd02b0ec80d2092e3bd000018806243394c012a08146650001508002086193d00026c800c232cf4000a0202200024080d21f00364880681111b8003a080027742a554806270add0026204fcec027608005d1786d208074024448001008002950122288098085437d000058803c0404900204630ef80160042a68000c08073c1000390809209efb4000a08002f9042918801808001510487c88138c3e0b8000e0803335049e04806004f094001c0882c550000cc80080800bcb0f9c7c80f478eab400c2080521f004b58803c0800b9b005470802201ad6c0060080052901c98c80ea,
  0x80d9eb00153c80b42a6fb4003c08002bd192a148056084ee33000178807204fa2c008a07558000eacd8964001e08003cb00da5080280801f0112f1e0808c13691800540801ac901136080540801ad7019f4883180e91f802c408038b70007008034080e61d000918801ed55ae400300805e690025a4805008024d70063a4813e05a0a0008443dd38001c0804b130023a0800e0ea67c002e080e129000168800c080047f00d7108060080046900b370806e080008908000ad0570050004080089f00384c807e1769d000600a6cb0001808000613fa68080360800b65007fd48084059124001e0800f252091f0800e0822e170003bc8034048b34005a0e8e180090080807701447880300552480024438b700048084e1690003c08012080123120388c800e080033701e8008010047ca0001808000a30e3790802a084c979000054803c02553c00620a2c2001560802f0501eb3c8270,
  0x8d4bc010208002570800335023941003e02f39c0162080103d4ea18080dc090259b000018804a43bfc402c81c0d940096086d12f0000a88072bfd354000e081d3cf0011988012160454011801c2b400080259e4009a1eab60002006e0e00078230e90015041069000120807e29004004800a080076d007a88808608068ff0034b48030080fb17000c448054108e8c00e4080026b00dd6c802a733da8000a0803cdd00069c8012081ba25000090801208013c301755c808a08394750003d8800c08000bf08002230d8ae104680bb110037203ff0c00a20800905009708805c35f8d0003a08003df14e374806e080041b2a3a6080240c1198003c08006b900a520801e2c82dc009c080013d081ee480040f3d8c007e080c7a50001c88062793f54003a0800305072c908030080aa3b002790801a080fe4100046480240d046c000c02725c004e0828f430000a0808e,
  0x811179000a58806a080052f002c648006576708007e6448bc030209757fb000028805a2a44b4000408433db000084806008001f304bce4800c0813b61000aa48042094b37300003080c241b79c02ee33dcf00064089eb1b000018800c6eab70001808002ab019440805a41e374004a08032e903aca8802a6958e4000608003590350488004100004974e17080442c1598010202586401ba08200ef000090805c963578013608343d500039c80440803347000d54805802c2a4003c0800065080006d582a8d003e05f840006607a494001e082484b000ba8801008001850c36188018080253d002ec8802c080025100d4b08028553ec00056080a9df000194804602ce68014008003e500baf880f05696c801b407f44000189be8f0004e0a957e900000c809e0800c5f186f2880301601d800360803c010112548076080037107da00809e0d6cac002e079a8800d2,
  0x636f8013e0e384c02440800e710013a4842239d2800172080139f00c594800c30b7b4001410612c005208007ed0049c8802418dad000140801b23002fa880166310d4007e080027700c4208002563524000406d5cc0038082487d000104802a0a86d0000c08187af0004b8803c0a9b400076238c4400a803bde400c2035f000006059e0c009a0804393017c40807e080016f00bbbc805019aadc000c4b52340016361620006e0266a4004601e948047c080010702d080800a457b2400a808039ef0695648194142694009608d128001802f6180036097f52100001c80b26e3b38013a5b96b4019e08011a70153f88004d5663000120800191009d4480360800295005880809001a0a0000e080031d01060c802e0806d7b001b488018594c180008080041b4858788066080588d00e884805a,
  0xed9440022253ae80284080049d0688008010b845e0006808020330032b081480804c4b040380804808002c5655ad0801e058d94001208016eb002490800c0800dd500ad5880080402b800300ad1507000008808808000c50227e880e00454d800105d8aa8001a023dac006c0d915400180805ffb0006c48274136dac00840999a1700000c81d6080233506d940800c08016ed0070b8800a08007e10139748014080a2890002ec805e0d1c100386080094f011864800a08090310008708026080134f0053ec80d608005cb00fd68802a08051970007d481c8080207d00fec480b60673a8002402908000340808cad002aa8801808ab4d5000048806ca519b0001a080264b000ddc806008932770000bc804208017a5003278802806ee38000e0802531000694803c080823f000214802e0802327085638806e08013811cbe8480040802239003dd480080827d2d00036480600d5c340040025344012e,
  0x804c0700621c803c04ae4400601381d4004a0801cb50053608006a6a5040022080033d0061b08044087a4d3000068800a08001c9030984813208020b108c3d0805a8f637c0176080250102845080e805b92002720813f690019648034080010d080047f012c6d0002082f3000280801381017b8080f0080098f0adbe082941923a80032080246702adfc809008006cd0070c4800a08029e306c5a0800e084d5eb000074805a080021d008e70802a08066e30042ac80961f6cd000240806b5f0135388106080b56f004d7c80c008008db3a8ef48036080e3110021908014080028d03d318803c052070000a9e2374001ec08b20001a08002872e682c80720bbb0800420732a4001c36deb400140801499032a04804c05610c0078080d6c3000edc803e080058100f46080ae080392900a6e481800803c6b00637c822208074e70005c081c00801ec700b1c08006082437300015c800c27c75c00660f5bb00002,
  0x1c820009026b840008808010f127b490803008001615e14f08084080037101afe880300219480008080006b06e7f880781616d800361a2724059a080999b0081f8806442000000540a12f8000883cbd80022080045d75d2b4801a03abb000b2175794002c0df414001c08000ef08002ef01539d0066201f90009c080aca9000b5880420805f1100869480180800b3f0056ac8060080dc7b0006fc801208003ad6366c0809eb22334003403fa2c00120394680050080b54b000e38803c0800ae70082a0806ca23b38003c080bedb002930801e257f0c0028d8cbac0156080041953ca78829c080033704e0e0821c080083300a918809c0802b5502a1d082880800493003c20800a080038f0118bc8060080062b2c58cc8036835da0003008000618f95808008237cd000220837a6b0003cc802608036ad0004608058080016708006c500bd91000c194448002c080629500dcc0800a,
  0x8001b1080056500a801003e01e0340058080040707b68482884ff61402fa08548db000210803208001bb00923c8010021ef4000208006a3007378802a334b14007666e1a8002c080c311001e708040422970007a1fb2ec012012155c0136080004f202b908024081a0830000d880ce05b93c00b208024d9014418801a0816853000ecc801803330400060de8d8002808077e100838880da032c24011404c174000a3947b8002a040fec008002453c056808078bf000dec800605ddf8005c080080f005410801c0800bcf00433880480f8778001e080003506e0648098094664000c081cfe5001c6c80b2080071f002700800c6d3338003002d1f800660801b3b011154801a08006410e8648800c08009adb0a9d0804c0838aa7000048801e03972c003e01dba0001c0800ddb01291880fc0800373017250812c08007610080e880c2080009d080010d0b410d005a,
  0x80041b053cc0800a03138c001e080b61b0093f0803808180af000280800c7d6bd800d00800c91040308801401efa0009401e4f80038080085f010aa8804c0809e3b00f4b0808604051c0028080079f00276c803c080046343dcf4801208002ef03d9388006093a17900000c800e08005fb00c430801e08008dd00426480060800f5900ddc8806a0800af100bc048006080972b004038810205d05402e40ec1dc016c080094d00624c802608000ef018c688034082038100009081220810dff0006648064080071305d5f482ba09f79000280800161037500800e051ca4009614fab8002e08004e13712d4802008f18eb00001c807e0802e850025a0804808007eb0156d08018728e600040080006b108960803c0800b9b0062888020080763d000e3880348eefc000240802bfd08e15880c20a38ec000c2c06fc0028080a29b00389480721a62c8001801a2f800061d4c0c001a3d2ba8001c,
  0x81477900149880240802867006c20800a080e5cf000ec480960580200090ba6fc000ce111b7403ac01ea140158082a8db00007c814a080f863000ea88154086806b000060806c067e48001a2f193400060807759000358803a080220f0058a48078080021d0800511007d0500600772ec004ad67e9000580800101ab37e080441e2398003695057c00600800053da0d64800a8c5c380066794f64006608292010003008026080023b080059f0154b5000c08000f105fe54826211f478006c08013f3002d00824648e15401f4080031300555480300800dcd075094804808007b5018f8c806c059e340094080692f0002ac80020389c8004033a968000607b714001208032d1032778803e080064957425c807208079d5000688800a0854ccd00005480141a024c002804557c005408009230f1bb48014080035f01c0f4800a1da10800200802e5700458882b008548930000d8859c,
  0x8019c7001404801e080c7730066188036080022302df54801e42ec700056086e8c700005c819208000291ff54083000829f650004c0804c0800191019f08805408002573396008042080013907d52c80960800c2f004c50801203dca40002355ca8001e02c56c006a1000013080004f61ea69000c080254b007b0080020802669001f4c807c0b5ddc001403173c008208000d31131d880980958a80028080177b002148803608078e50030e48006520620007a084aacb0000d48066053c2000280a899000620804e4f0095fc80fa4268b800e40800b032adf50833258787c01a40808cc50043cc81d21e030000620901c4001c048abc00c208000f11fc28080301c4ce00046d72d04003008033830006cc805a0800f17026e80808408018a703ca38806c04236000320800a4900d804801c0805117019c74801a080028108002cf00caf1005808000e3015120800c3c58c8001a0523dc0036,
  0x805539005ba4807a120170000c0801c13042c68800601d074003408004a900498c80422e79a0001808003f50076b0808a0495fc003c048e7c003608002777b70f8801e0800fb30014048050057c14011e08001cd080059f01572100a208019b10032c4810e08000350771c0803e19f96c000408003b39f98948018080070902183480c8081df4d0008bc80100800805004c5c804a2e7b18000c337210001808204bb000080803c0804e1d02628880460844c77000054816a030cc8032a080817d0134d480580800acf0eaffc802c02271400880804b07000324801e08001df03f00080664356fc001e080085f006a6882ba11c764001e19d8e80006437264001c0b1fb40008125c14009405fff4000608b8c0004a080089f9a105480060ed6a000a6d5e724003008000f1080019100fc2500ceb88de800909b9eb801fe0802ea300474480105a42e40054,
  0x365e401ae0801b55060af8804e08001c1080045d02d23500060803b2d008ee0806843beb0001c0802a1d03d24880980555e8003c0d2070000a08011a700f1ec804e08013bb009240801e26ceec006e050cf800485d395802880820275001748822830c0880046c7977c009c046b9c006e08019150010e8800a03969c002a083807b0002d0800e2cd1f4002808001b10153548042080b435006cc080309d806000245704c8001206f24c009e0e11b8000c08001391570608010935e800038217250009c08a1d37000028842468b2300002096f0bb00001c801c043fbc000c37b78c005a08000e30800107012a09008a10e6cc00120ab6f0003208004b117dcec802a08043f102771880a80801e49025e98804868c7e8000ac9b27400360aaad8007408003470250d08486080e4f5000814805e0817e7f000468800c08030b9048e108006,
  0x1a4e4005608001b1032470806a082780f00009c8006080071f89b6b0813404b8c80028080096b00c708802408007e10ab150808004caf0008e0801c4f0023c480540800b29001a94804a0b6aa990000088070080236b009c48802c0de2c000ae03a964012a01f1d001165211bc02fe080008b034f68802608175eb00010c814208040f9004e7881f808184510003a880c804b2d800240804c0f01543080060800515014d5c803c08025bd0054c4802808002c5008a84804818b88c002608006f100b86080e4080013332d30880220937eb500000c802a07b540001a083475300053c802a51a8e8000a0802c0f0017f48002082b837000560803a08c027b0000848026080035bbcb060801c1f5408032c0803b1b02c2908372329c74003a0847f69000078800c08002770402608026581bb400580802921000d7480144c476400ca080010f00ddb8800225a1a400280800dab0110f4804408086210056cc8054,
  0x459bec00dcab43d4005a076278004408268ed0009a0802e0356dc004e08001c1145ff8804ebbaf94001835b8fc0012085da870002888024081c2a30003f0801a088cc1100004c821602ad9005680800e7d001200815c08040430064c880300801877189fa8807a090bb40012080235300bb70805208011e70311dc807a128a88001c08002b34fec0080680a0db650000108018080a11100a300801608028db0524f4800e0800be18ab408802408000830e9ed0801cb1fc1800360bc5ec002a021ee8001a01f1e40004080002b08000c12a1b3d0056080003d09d0d08048080ca4b000800801e3fece4006ac11df000aa12d5d4008e080008b080009d09ee8100503e53a005ee5670c4001819ae7c002e080132d000d08809208002830322c4809408270400980849a69000164801c6c845400440800d2d15b9a48034080b381008d84800c08230d50000848006431430002a,
  0x853aa300003883be031d94025808000c108004cd01e21d000827dd9c00240803379011a648042080028305bf40800401f4580092081268b00049c801c080289f00081c802c0801c4500108480281b174c00200288a400420805ca700e8308054080492b00a2e8803adb5afc01500800199055c8c805408029230014ac80c82cacbc00466e02b000aa1891940030080577d000f8c804804468400060800cbb00242080e8080be2700069080720225e4009001d49c00b6080003508003d71dede10078080a4c3000af081620892f4007e089ee07000050866609ef7400fc106634005204939800025b279c005e0800eef002d488038183db800289802c800120c441c001e080095f046308801a02bb2c001001a27400328de390002808007db08862080120852631000054804808032a70020ac805401fe54003608000c55bad78803c081c8bb0007208026,
  0x81a7f10001c0806c0803cdf022838804e18886400b4080570b0032b48012073cc0001602a24c00020200b000586de2a0008c2aacd8034008002dd01d5f8830008001f706c9a8804a0808bfd00daa480103c1e3c001e0800cfb4f2018800c080153d0e67c0801a6118ac003c1cc4bc002ab30ec0008a080399b000bd4805e080038b00acb0801e05757c00020800f670016108054080061706636881140803cf100c6e080240801639253e8880d0080446504b94880aa07dac40024080306700cc34807e080022d0087a0803c0801a930496d8801807a9f8002201f44c000c08067310065f4800802b66400f402b3bc00027551a000460816dc500018c803054ea24020001cb1c00462e67b8003008006a301d2c8802a08000e308000e909393d00360800a9700b8c881280d4248002410ba3000121afa94001608091c1001860803e081dc1b00013c810e,
  0x813b110019bc802c0801391001c64802a080095f08c488803c0801af30105e0802a08023b1098af4808e269af000060800a6305b0a48026642a8801260800eb712368c803408134ff0037d487e8080b9d100172c801608026cb03b178803c080edf70035708048d60b60001e082283b0002dc801a8ae4d0001e08014710b8fac80160808dd9011d788012080900d0094148056094568006c0afea00028c2271000960803577006d5c800231ed60001e8ea054003008016eb005d4480582e75d4007a0b72e0002808002f903c570801a50275c01148fce54003a08004a907ab80803c480318006208004450040248142679a4002c6080085d4c57e4813607ba08000c0804111001e30810e845b44012c08024af00fb648242080099b011c98801c080003b0f6180801808039ef03d0b080380c4220001208da46b00001c80060809a0f000710802e0800611008dcc802a08000bf038a008020,
  0xa5b9c00a00714b4000208015bb000b6880040800059080013d2793c1004e08007cf0088ec807a0802c77004af0806c08018eb0a122880e8080050901468880080f1358017a0818c9d0000dc82e808069f701246482ac27c35c00280801645137c64800e09621e50000108066080b1a9002654801c08639b900006c800c080079d0ecb14801e028368004ed93704008408000fb0800125022375016408005fb002ef4801e1423f0005208017c9002ff4800608051f7001bc0805a1e61ec0018080138b001a34801a06bbb80130080006504d65880aa080cc1d00083c800a01aca0002408001f708003df00c1c9001a0b587c00640805fcf0004a4800e0924800042080290502455c80940802ea3017b5c86ec08007db1b56a480100838ba50000b480320800fa703491880280552a80008076978005208017b909b154807208019db0254108018080003d18daa08090080395b0458408092145204001e347f2000189b44d00016,
  0xcc0c31000004801e5db5780006081469900020c8016080262905bfe0804a0c835400367f36a00034080002b080065b071e0900e008058270072988078080013d81e06880420804f09021994804601ef7800480800709083aa88230080015101c79880ee080101f00c95481b60802ff900d38080322e720c0310285bac0096080fe8f002790801401d3d8002e080025108002e7008f1d004a162608004c576120006e0800655006a34800caf3f0c000422611c009e0803a4b0047c8801c08018b315ad1080080676a0000a080154100f204804806edfc0084083034003e06e7e8009a9864b4015e080326f00116881f8080aa3900141883d00858b6b000048805c03854000340802fcf0810a8801e08006a110989c801408003370ac4b48046095783d00001880420800355008d6c800c08451c002c080534b019264800a0631200024080007f0306d8802a0801d530007d480f044c5ec00ec,
  0x7654403b4080052f003acc800c041bdc009a08007cf0078188054114330003c050868004413817000043ca8a8002408000a76c6f608018080015d266070807808088cf001d40805a0807fed008f4c80120270180006067a7c000c080353b00173480540806b410003248054b6dbdc00e001f36400963727a8001008014cb001c688032080526d0021c4801606e4d800800800ae500ea6880e8115788001e09692400206f196c001208013d900b4c880340800757d3fc80800604ea44005c080800b000424804e08000953dffa0817208032150007ec85e2c96a3800ae08031c700f1bc808666a750000c5130680076080cc4d0009548030da9454005009430400340a678db00000c8056d3c678000a080033701e15c8056119f98009408011270065d080200802573000770801e17c3a400ba086e45f0000a080220805fe300ed248044,
  0x412248001e08040910041f4804a0bf7b800060801f0f01d1f4804608005d5006240805601c4bc00660d98e80042080017f00dfb480a208006413b3800803408016bd0278b8804e080c17b0088a4816808012af09e19c804e0800d1f093690801808f9a00008068ab0005a4f8d64001e0819583000320803039aa000052091ecf100003c800e089fc0003c6ab24804de09fbdc01f408007c90098bc8186080018508002e300d319000a080002b080006d0662c500080800251ca3cb48010b9a0540086025fe800dc08004b1085350805408038990036188012021f0c000c03f954003e5e9a30002205798400240827a87000084802c0812b3b003f14805a0e63a8000c0212000076080013308001fd04c585005408d684300006c805c082a2c006c02b57c0058085ea9f0000b48002323b58003a0f0a8c0072080a7c9002190806e0804859000a9c810808278b900005c836c,
  0x61bee000340812a850000d8801808077f30002b8800c080132d00c7b0803006df50003c08020c507bb28800c22fec00104088cc7d000028812a0f06e4001819a4840032029fb0006008037f7017510802a08008bd013bdc8034080068500c87c8006080eb310010388074038f60003c080034700693880f408001013b2b00803208011831892ec807c08020a1009d8c8002080a76f0009a0832a01d33c02e80807c1b0014e480848ed17c0016083c39b0000a8803e02075c0004aba52400240937e3d00000c803008011ab01e6b4806c080010d08001a5046f8d005a080013d018150803602f07c00aa080b4c70099d0806a055dac003c0b1fe400020800d8100218080520800b3f7d843480560800a810615d08172080005908003c702a15d004e080017b243f908036080f1af001c448020339c64006c080009d1e4d0c810229f6f8012405d5a0025e0800d130cf89483ce0815a210004b8806a0802ba302a00c8006,
  0x8017c901aa7880143ed85000fc04d37801180803cbf03acc8802c01ffd00006080077903e8dc802a08058b500f9708034080015d0800607011989003c6a0230001e080038b6494dc80da465860003a23454c002c7992a4000a080dca9000a80801e08014710a03bc82a20800481008b0083c6bf4a1c00d095e5b400240aa8cc500000c80180800f4702553c80140801a3f08c144803a08008c3025bc0800e0813c91001e4c801c07679400740bebc4000c08000ad137aa4802aaa41e8001c080157f1c07a08054080eb810011e8801a0ab46400280800269080052700783d00780800c9101962c800808142c900032c8178b889b40044128f84003a05fe38004e883d7c00320802333000d58802808031270093d88066080012511010c80620800e0900479881ba080e675000384861a080f8810004c08070080138b01fb60802ca1f2a800160803ad500ea9c801409d4e4b00001480180800977004a6c8012,
  0x251ce80024052b000036322cd40006080037300b80881580b99a8002e01a2a4003c0800d1f04794c804e080013904dce8803c0303300050080046300f110800a08006df0050048020080028108002f50216f5004c080016702a3b481e0087c85f00003c81bc18ca740012155f580032080020b037f9c807808003f105d734800c10cfdc005808008bf002ba4808008002f90086ec807004b41400d23468d801e636ab54002008025970008d4808a188ea8002a08032f300071c802a0800e17005a20801208011d70014b480405b2ccc031205d4f800a811a2580014080067903cb2080240800b8d4732e88036047114005a080018501a5a88006039afc005a0ff278009c0801ef7028000802a080079f00352c8046080002b0a22a080b06e8c40009a16cd640048080d12f00063c808c08005291a524480300352c4003008021a10328ac807008005170f84848006,
  0x806a75007cb480662000007608290802252350c0090080069d04f08c804a86f9f80096080055d00929c801c23c88c0170080279501185482523883100100080010d0f42308006080430703360c809c08009fd0021848032080b0bf002ff88012080307d02c284802a0bfdb000666eca2c017e063108010403224000ee080279b02681480080672dc001608018b9004938803c08000e5080018d02b591000608006d9244a048032080a97f000bc080344829e800268f9c14004801b10c00962215f000b80800551017e2080380800065054d3082ac080029508002f900623901da01b61c002a266330002208009d906f654801e02889000181b2fa0002a08004251244f4804a12add8002408007f70a807080580803659007b00803608cc040138080085f00d4c4801447678c03300801b4f05bacc802a0344c8001020ee480048020238003e01ab4c006a,
  0x800133080017b0392ed0054a2d4e400e208069f700825080620801b250e983480e8082cc050000b480aa0805707000758800c85411000a815e3c000a208006490737d4819204e298015c1599a0033a080189b06ba84805c0e1dfc028cac4b8c001e08005b30365a0802a08000ad096c84801e089f539000090800e080501d010c6480340800f4f2b43dc801281e028005a08a5cd300008480140803347045c1c80160800cf70853e0808608003c704f23480cc07e64c0060081c39d00179c8022080166900c888808601b284006c0802a2f00ccec80ea08006f1002180801e6d1bb4000a080040f007f50810e080655f01aafc8222080011508001370159f100ae7d9d0c010e03cd38012206eac401b4166e6c001e080280d05b77080180800b1b04c140802623528c002e45c258003c0cb460004a0231bc002ad77748004008005ad0800617006bb9000203d8ec005e0347e8000e,
  0x80ac4f000214807e0807eeb003950801808000fb0800101016a010094080062f007f088036080366103666c806e1d179000187835e000480b3e70010c0800115080036d01da790050024e08022c080092b0d0140800e080650b001264804208007090106a080d64419e400660804369002148802602224c005e080205f0189608026080114500dbc48022739b3000541e09780060080023b0644e880b008991800b84d0da80056080580f020a44803a080041b081b888330797358001a14f6cc00362e51e8000a08001eb0298bc8008b80f94002805601c00140800bfb04e4cc80300802d61013664808298adc80050478808002a0e717c001e080032b0064b8804634842c003808061570004ac80b89577bc0014085e98700002c806601c5b800cc0a0150001008014bd031050806e082401900129480f60800c25023a28803006a32800160800af34e384c8050,
  0x2bce0006e0807ead0013048004080453100a95c800e080062b06aa60801008002dd010740805a0806521007644801808068c50166448032082de6b000188805808043cf00fbb8804808006410994c8800608024df000c0c809005ed4c004e0aec90007a0b8bf402a64a60f000cc0800cf7001fd881c018d7280030042b58000e638264002e080033701374080b4d53e2800265411bc0070080396b00198c802008181990008a4801c080048115b4cc824c090f840186080328d06d410800c0827aa9000168806257ada400060a5ed4500000880947de980003277c984001c0800d790b7c3c8050081fa8700008c80120d73e0003608002830b621c806401aa0c01209b7684002001a30c000a0b8938003c2741a000663dcc44005a080564b02082080620c16e790000048048080059f1f64fc802e09e7f00386082277b0000748012080008b08001513b6781002a,
  0x80018d08001c904ad01009008001e7011ca0808c08c3473000068802a062adc00540d7314002a080fee9001d38800a0801087004344801e0800b650dbc1881f2091d64002008069b501c8a4807608001c11c0fc880a48f099000b208000611fd0c48032082c8730002088046c907d4002008004e10071b481ea08000650236288024081a7f500012084c801a670003e7b374c0042080004f05ff508016034d340008080858700b3ec802208046a9022ef08008080d991000700800c0802e39057fb8802e0800161012354800e08001c90327108028085b06f0002a080740804409020af8804e50f11c001e1c87a0002808000e3012ab0802a090eac004a2c1ab80010080450501fd8880b662fb340052141cd8002408001fd298fb0802608092b9010384800c052814021006f9c4015087895c02762f50a0026a1f76d401b60800d3f07d6e0800408004d5744648802607252c0016,
  0xa96634043c025854000608001e7007758803e038e64001c4ad1740032038b10005a30a70c009a0ed228015c08014d500249082a00dbf3000aa08024bb000bbc800a08020e30876488012080016f01bb3480140800e2f0038a48054054cc4003008263cb0000ec802a0e5480003c1ed9b800240803bd7003d40803608098f900b6748012ce551000340861fe5000108802c0800b6f070310800603e58400280777b401d4080a43b00081c81560426c00086081dcb7000d9480fcc51ebc01ae080006b08001d302fb210020080460903a960800a080036d0800397007e25001a08004eb0092a8800c088b205000140802808004b11054508062cd109c001008032b301797c80621867e803f004f718000c223810002a08002a117fd14802e1465e0006c08003cb003a6880360801f390011ac803e0856e63000260801021b4c0006e0ac634009aa60fb00018,
  0x206394001408282eb0005a4801e034e88004808058c7002648806608015d7028904804e08029e30d46c0801e05e5ec001802d18402bc08007ed22242c828804c10403840801d23008bd4804e252fd800301b7608003e08001a3050c6c802a01ac78002e0828e2f000d74800e080017f00b600801e0807861005abc804208007450868c080462af9e40074693e5400423d6328002810f7e8001208018b903108c80020828337000370802a080133706b9b48012026f980040078b58000e0801ee317887c81320802329000778801c06366000ba08178f100009c846408011832b65d4807608003fb15d7b880020802d1d002194801002fbec0018a1772c003e0800463516028803a045bc4001442dba4006002fd5c000a18fca8003e1eb7d4007c080004f0830dc80380804c330009ec80120297b00072081484f0003148012080152b001bf8804e,
  0x800cb302dde8803c08000650800251035e3100161a837400060803901000948807e0801021000f5480ea080017b013cf8814420766004d43b0568001a234e24001c08231710001bc80c05e9f2c00ae08013ed04fb30810e292c440002087bc9500005080361c27ac003006d15c002a071210004e4c0e7400240809527000c4c802208010791099c8800801c6d80028082a3ef000168801808bbc09000018806808682a5000058805a039dac00840801c2d0b822c803c0d825c000a080015d050be0807a0c39dc001e081193f000cb08010080368f005c10817608063170167d48166080261500ca0881ac0200c000a001f3800014080134906f6388048082536300011882f2024534002c08009fd17626c802e38c8b0000651b184004e1946e800240808ce30027c0807408001c17b9968809008034f10031e88022088934d00014480980883633000104808208005771953c08012,
  0x8034810006e081c6080504500447c84f2080220f0438f0801812aec00018d2f090000208006a113872480126bd18800780801f67008f1880160646a400300c83c4000202fcd8003cd2ec9000a80802cef005c608036091813300001c80fc080005905336c809a08008cb002568803c922bf0005a0801471003564805c0649240070080183702481c80a208196e1001800802c0801a6b0bbc18800a08178e70000e48096080052f295188808608025ab019a0c8010086b5cf00017480ea081fe1300037881b80800da3108fe88006081023d00082c8306072ca003a82a1210006a080283d00096c800e0826063000220800408000e30588a8802608fd8a1000014803447556c00a8305c64007208230a700021080f0080580d030e7080146e24480054c53c00007e895ba4001c0801d3f0007d4801a08218990000f880181541a800880801997000f48802403d050006208113810002248012,
  0x2e16e400420806bef000238800408008516d5180800e0bfde8b00000480101c2cb4000c0807bb30022ec8032080910300ac5880120800371c56324808402885c000a0802ba501d718801208157a500057c8024081fe530000fc802603d9d0004208db01d00004480460816d2f0000c0801450b1780064082c843000150828e086424018c24ea540444087161d0001a48054082e92b0000fc805a0810b7d001bd880745a235000180800ab50024a0803c1620c800241032e0000c08023dd0434d8800c08001390147b0805808011d703a500800208010f3018e2c80a6408d5000d408035bf00053880167513ec00500747f4001cd839e40030080b0b10006cc805c087075d0000f4806408000e905b4ac8002080003b08001911d49e100e40859ec3000098808a02254c003608402190000388090080f4a90000f880100803b89000be880c201d80c00108851ec00320817249002290807e08010bb1bd0dc805a,
  0x337d800420806e3b001544807e08666590000288012080500300045480060800b6f06fd78801e0802acd00686c80600800209030afc80481f7af402040e46ac025c08008cb03038482600834e4d0000dc806c081742f000b9c800c778ae4001605aed0004e08002f50572c480c208069d3002390816c23533800421f680c0050d6a12c00420800277029090801608002b3560c0480024a7920002e0801093000f3c80324d80a0003a417b6400480806415000564801408277210001f480940801069040cec8042080dd17003288807e08094e70001a4801807e27c000e08009a3220c0080100344a0001474c4c800dc0800fa7002a0080680894aad000110802407e26800429540d401180804f3f01872c803c08003f10053ac84a60b2f700306b9325401c80d3f04003008005e70030f48010080183b23d2048024103efc00480c08ac0024088e2ad0000248014,
  0xf84c800423dde9c009a080051503d7a0801217bac400440800edb03d4448018080009509895c800a080069d00f090805a081c47d0002c4801e081af65001d40801a704e1c03121f410800ae026eb400040891a5d0000fc803c08454d30002048032084446b000178801c0800c2501ee10802a160074008406bb4400366a558800f02b0128028411ccc00150080dc6100346080ea08007bb8944c480280815b770006fc804e02a12000080c3c10000426a0d80044cf0bc0001808051970152f0806a08077e90005dc8078cde45c00120800829118638805a1bb97c035608006f1941ca88016080064d021dec801408187b7000a8480420a22b00004080080500a4e8805031c34801540800287009a2081203c11a001c2080062300467480783ba9e400bc0800611006cac809a0801c8d04a94080ae1c6914001e08007d30dc9f8803c0801e490031508014,
  0x23134001013199400201ecb84000a0800097080021d01842100aa08005a70037dc81800481b402d024c094039c0316c4000c0800e1d00cbfc80660800eed667f9080160800a9f00a824805a025650006025a0d00012080108700c1a4800e080082914a6708046100002f19b81c8014537d3c001e08017a527bb00808208001c100ea3c81280801dc50055948052081bcf5000e88800c0e39d001680c9420004e0800335130f74803c06dbb4002a080004303c67880840bbdd0015c0560280048080006d080007106a8a9004255d03400022b0ae0000c080163909ef7880240808dad004880800c080570b003f0880340f0300005008019c70041e080f0080366d021c8081660801bd9019af4801208000c7091f5080081b9e800072465b9c002e0af5c003c03fc0c0023c080bd35000de880903674f8002e087e37100003c804a089f21b00003880280801e6d0278888008,
  0x80220f005338801008039250481988078b0b9680144082a2f3000150804a1e796c00fc08f81ad00006482c8080004f06441c82b803b814000c0800059080017b02e20d003e080038b03595080245956e8003c67f4b0001808019b500a540804c0800139080014b06db1900aa2fdee400a09069e4003808005930af1848010330fcc00140804807012944804808014cb09276480c408015830b3d0c800c068de4003e0804f0900191082aa0801147009b1c804a080046909ffe8800a08011ef3d286480200803f3700062c80348a936c004408321a70002e4803607f07800720806ff7000c8c8016085bd8008c0313d004060852cd900003c810e08000ad1ed45880fc62f6d00074079e98004c50ecb000086e7640001e631cc4006608000a308002870187890004266cd000201d06f000640235c8002a08002090450e4801a080003507ba60802208009076b13b48038cdf81400cc,
  0x2205400180800f6b12499481780828981000144815819c49c002a0800d8b04edb8801c081106b0018c0806008b08000260651c40006085e44500021880400945a80020413fa8000608007c9004754803a3665b8002c44f0500006026654002e08000c7043de8802c618530006097385000100800107093030808699a79c00ea7b42d00066056284003604f978006056f8d800540801acf018c7080100803cc70087f08044084efb500009880480801d71027628849208018770163648124abb52c02962edb600150078500001203e194005a0efbb8002eb650d4004a02e4d80016080008b08000bf05508d0012080098500abd880380801c55049c58803c080215b13ca0080941f4c2800121a087400540807b1d0004bc801806b70c011a38ab580036bb32fc006241aab800100800ef94639688038,
  0x8015170033e4801853da7400140800fad000fbc801e089e00000a08044ab02b2fc802420247c011c09381a500001c80100770ac000c08000710470f480481403f4004e08000a70800133018ee90066100001f33d8548014080018d08003c70233e50034084f0cd00006c80b40800737009a8c80420800ae7013740802a08e073700002480b0080792b005edc83400651e400020806f7d00cfb880bea1864400a208014d50026b8802687208c0006020290000c0821cd1001298807024898800e60801ead0ad7ac8030089dcc30000dc8226080010f459c00800eda8b040004c6f834001451e1ec000c0a1d51f000014801825912c006a08069430009d8805a0801b470254f4803608003df006cd88042080011500cd1480fe0a28a80280081725b0005b8833c0804409007380801e081449d0024fc803208025bd0157a08034080a14100a1e880540913b9700003080067420a4000e08116dd0033f88004080fff1000ae08002,
  0xe0eb0012c080394d000648802a08cf8a100003c8048076b54006e080243d0c3968802a080285b00343480360eebb800280800425016ae8819a19016c02621f71f004a0080497304627080be03d6140012086a2c10000f0802a08000b319fefc803003a05c00200804eb5003cec800601f150007c0467e8003008002830241f8800808003470200c88060496468002e08016f702ae7c802603422000465e9efc000c030e94002ac4225800500821f19000068800630d084002a8821d8000a0801b9d118c44802008009adda426c800c8a53240006186f50016808000a708000e316b16105b209cc940072080e311000ef88058087131100016880e408006bb0cb9a080020800a61008ffc8082188c880078746b98000e0801ff3000efc806c082642f000374803a0800065072600817c066e18000a08840bf00003c800e080181302cc7880040801f51000e70801e,
  0x314a00000208130eb0023ec804634d790005008056830123d08090080335b000dd0800603fcac011808009eb002b44806201e89000648b8bb8001e01cdac003c080042d09521480560433a800160801c8d021f0c80ea02f80800ba0b4294013e56c38800c80804c8d008df8800a0800c950346448068085f9d7000044800c0802ee7013454805a08603b900008880400801d9f003528802a05328c006e0c26c800bed02bf4004a6d3a68022690f69c003602bda0000e08144770000d4804e01e3e8006c08007ed0053b08064080276d0107b8806808088cf00069881420800c3100b58c8332080d27f001010800a5be4bc002a08008f93fbc888080136a38000a1545fc00121774b000aa0800b152682d48016ab61b0003e08041ef00082c80b20800d8b0292b080d4080014b026f38802e07c86c0032022a3800120741c4000a,
  0x80023b0800287048355002008bb640034080011501731c8012080026516ef18805a08005090fbd9c800208334b1000220802e0800a57053acc800c4b86c4002603956000c0080683b0172a080280dfa7000c60802e3302d684803e080038b02d3e880ee08047fb04103480ba080161b30d6c884ce02f99401220804b6d0093e8802e1586dc000c0801a11000da480d20801ec1003000807402e7c8004808001991fba58803008b4ab700006880340279c0003e08033d3003f04802e0804ab1002e3880744800002a975f6c054146708000c08004270157c080364dff540012081df89000170806a080048155a4548014095a2ad00002c80a208008cbc474d0802a15e5cc00840bcba7d000004821c514d140256036450003008249850002d0807a03316401500800f533aa3bc801e080024b0800595010a01003408053830277688014080034708005ad005d7100cc080048101a4988010080013d05ff288054080634f006b70812601b27c0162,
  0x80280d000cd8800e342c4c008e08083290002d0800208024cd064204803408015b504fe24802408000fb0f4614801891be1c00600f9c54000c22586401200e7dec009601a0b800e6032e24000433cedc001401a2b4004e0800167924c10802e0800e710f7eb4806e080314b018fc884f80800125d120b88004080010d0dfc808062bfc15c002801f524005c7d6ccc011e0801003062778811a0831f390000fc800c10caf4003802024c005a0fe038001c924b100092080f60d0044a4803a081a70d000108800608001910e976c801a081ffff000088803608020b90052cc802e080022d1075b080560800a9f00175c8052288d200048080020901485080060483b400d408028df09909481ae08a6f1f0000c08110080047f0141a0829a080038f05272480a204b5a803c0238e280048019da800282ef3c8003008031c30283688038080078b004f28800a,
  0x80020b009180804208011a7137004800208008ad002a28800c08019b101bf20801008008832ab340800e28c75400541a1a6402f40b626400046539c400b61a522006427e193c004808000ef0800241027735000a621528004a6b3c24000a08000830800107639b71000e2179e400e8adc5a4001808138cd0036cc802005e844001609d2a8f000018803c080061f5ad9b080427abb540006522fc0006c0d8af800420acc38900000c80200c7934000a080019103b9708078080857b00ea6080620c466bd0000048016080023b0b44b0800c0a3e1800120800397330b9480302b1ff4003c022c74002a9c7db800120800bdd0b4a74801408013071e0e5480660802bbd0219d08046080015b1795bcc04a08004bd1dbc10809c0805539000938827006450800f408054a90092d0845208609d90001e481b6080130d14e000803c08002bd016868801008038570020e880540800d0f020640800c,
  0x90f2f4000e1f8bf8007c08019510018f0802a0800c7358aa0c80a44915ac006479aba400320800f4f006188803c2907b00018859fa000160821e930004ec800c08025f903ad4c8146081d7ad000470803c16b1180442095a41b00000c81c819677c02b2d47c600018080024b00cab08048b436600018086d8790000908062058024000a7a8e480092019f6c0004a99e840020081e0e9000ac480120807a6900a1c8801208000e308e5bc80460209b8000e0710bc0022080080f003588803e0e3bfc0058081590700033c80a401db1c00300802e6f00d00c80c63a661806d6080481d002c9480ba080003508000a3068fb9002c080d6310003a0800607cc94006a08057a1001680800c03b4780032080091d00b86c801c14283c0026080094f00268080343d8d0800080811291001078804001cc680006bf40e4006e08e1e00010,
  0x80013320e99c801c095a9c00180800d8500132c802408013c32ad794802a08007c30085e0806c0d522800f80829aad0001d880f408001b10205b0804408008e9014f788192080029504771c824a08000f1050d30800602a8ac0012080704f00a2c0801e49efb40038083dc0900023c802a08024f70076c0800a0b1abc000c01dd0c001e5de9e8009c080032b117120803e0802a13096e24805808019fd007f7480421a26500036080009d294864805409a98af00000c82f604d5d0005408010b130ad78800a08001fd08002f900e82d002c080157d003b8c800c080420500107c803608062650003b8809c11cba00036080015172c51480c4b9cea4000e08038e300413080d06e67f0003208cd1c001c080035521e6348126028008013ebb0cbc000c64db2c00d83154d400202668f4029401d42c00e808008db27120c801a081739b0015b8809a080bb0900129c8050080a6e7002bdc8010,
  0x8073e70012ac8096d7726001f80800c2f440ab080a80283a000164d666400180800bcf0415d480722dada0002a01b7d4002608036b9008f808010080444b000ae080560363c402e00206ac0348080003b4b4254800809f9140078080055d45557c806408035650007a4804a08001f7080028d025319003414d42000186d9470008408041ab01ccc8808627d58c01c6080016100a3b0812808b33bf0000808022db7e24002c0802f0b00c37480127c18c000164f935c00082c01640004080e45500507c80080805f09005e3c80e209734ef000018805c09d5d0038e0800a31031efc801e0d36080048080015b01b04880b6a18364006c0801ebb00c17c81fc083694004e080a12f003990805c27ff88002a08059e9002f9c800a08000e9050970800808022e1068b00802a080109d30a39c800a080332f002c288012080000d78a35c809e080112d019948807c0812cbf003e40806e,
  0x8020ff004cf48082355f20002c080037104f7f883b20801e3d00f564806808069df01880c800a26a00000780808e01000510804accb374011882947c028e081b031000090800c02d768000e081a02d000a84811a080089f0053488004644040004e01b81c001a4587d0000cb921480054035d70002e933834008c08004090137cc806c080079d003c4480480801af30009ec8130080064916f6bc833208bfd00030081806b000b90801c080026b010128801808d58c500001880c00377b80032281d1400643a69bc001a0804bdf00ea38803c0800bf50be730806408016e5004a88802c080305b003b908030081165f0001d082d00801aa7001c108058080017f075120803c0806305006018808408229c9000660801e08173110001bc81fe3418c80012084cffd0001a4808429523c002608002f91213d0801201e314001608000973ece20801e08000c708004fd01d4fd0050080118d01d024803c,
  0x80002f06c098801e08458a100008c810808003b3003de480b80801051006fe48132b74de8004e08e180500006c833e02ac700066080483d0020b480e2ade62000de08037a30017f48050167a7c002403a6e400100865f05000144800e0800ef9050fc080220801c7300456c80142e0b640088bdd05c00480806cfd0056048026035fc80016993b1c0026991f7000ea05c0b400a2080288100bed880d20801b731139a4831e08bebd7000058844a08b93cb000014800401afdc00120cf1f80006bb949400540fab0c003009387bb00003c804e0823167000558804a0801343007c7c802e34d71800660803cdf001284806222de58000a0812d73002e74802a0802c9f01fc2080360a9aac00260801625007658800a1cceb4001207aa30007213d64c00c207ac9800ca080013d12348c80260801231003e38802e080101f0e7a8c8030b6e5840044,
  0x4617c01c203f480049e0810ed9002ebc80020582400040848ac00042081859500069c80120801b3b0015a88002d7a29c001208299650004f080880801f39015c6083261293ac010001f464000208004fd025e50802808000e301a94080024a44dc001c083aa4b00009c8026081fdb9000938800c083029f0007a0801e13536400a208001cf059e6080240808e7f001b58800408002c56919b080260591ec01d808008f5046df484282261e4001004005c00060800b3f7f31b88048088e180012080276d023ba4801e31e8b80008cfc7a801d868cce801980753a8001a0809bc500023c80245ab914004e0911f2b000020800602fb6c003a0800ac100e760805c0a34b9300000880129b7bbc001c080001f0816b480320265480022d1d93c00260801f49005ff8803c080003504642080b208000c10688bc810208012232d02b8811008015412873c88078,
  0x861c570002108002082b28b000c9480720816541000358803a080063d02a7a4803802aaf4000c08017e10c6c8c8072d395980006080bef900024480040851e45000054800e71b388002eadbe6c001e0805261000600801808ab443000090801e429144001808000bf080018d089035002a080026b04c5f080421895ac002a080029514d1c8800608184c90010ec802c0814b5b00098c804c08001cd03c9b4823008047cb0024148414039bb40366080015b00b2d880460802e79006e7c800601f890003810706000280b75100018411c60000c0800fb3398e38802a6db15c0006b961d800061f9a7c006c080130d001b9c8002083429b000700805a36fd2400421bd4d8002a151fcc002a080da3f0008e080100801f7501590080147f0e68001c08011e702a0608066143ebc00203b72a4006a080c40004a08001eb0a324c800c080161b0fcefc805804422c0030,
  0x8000bf08001cd01df11002c080002f065c788010083b8cd000258806802b508016810611800be0804e5f0006e4809c080b813006504802c02b6f40046080013d0382e0800808002e7064b10807608006df0ab2ac80e00811d8300073c80780825dbd0000bc804061992c003c08064ab008c34802a0800df3026a48802c0801f0d131ab0820e029b4402600807e79003c0481740801459009164800408006f700312c805a0800269034b9080423a61640014080cc230001cc806c2a61ac006608111fd00064081fe1f034c008e080bb69001698801a0f211c0010156fcc0006080001f08003b9379e4900540406e0002439e0b8001e080013302da14800c44d2c4001e080004308000ad063b59002a08036cd00246c803c0a97c4000e1000013bf1fe0807e080015d050414800a082b7650001508260970f7001b63d2fd4028803a0b4032e08054e9000828804e96a104001401b1340016553c98009c,
  0x80110501e234802a0f9918004408006d30028c0819004692002723b465c0070080a4ff0056f4802003310401f008142b50011ac8162080177b1019e8806c0803055024720803c080038b258ac8802caebbd000360800aa9001cc48006080024b00b8b880540806a2b00f9508042c8de0c002ec90630000808001911682c0807c08066d1001968800802cd08003c081683b00014081540800455004b7880c80805003000cf880f4080097100eb2083ba0800d0105a18c804a0803b81000958801e08297d10000d480525c0fb8024804db18001008009eb001ae88044680000282c9b4c01c0bfdd80062082ed750002d4802208643ff0000c080d42c51a800940fedf0001a198314007e1094c0002209ca44007a0809c2f0021e8800a080f78700038480020632b0001ec35234007e1d7db8001e0802b33008b1c801608037c9005af0809003afb000e602d4ac006a,
  0xb992e000141a15f8000a8cb37400a4041b640118073d04028806cbac06c09290dc003608002e78b12508018033f0000060805a7f01a31c80321a05300040080125f0052b0800c08003010124f880320801087001a2c801c021bdc00502a5ffc001e08009f701c88080180800f07001030800608049df00a75c802808002870800751008f050036080014b010b78803806e228000a36de6c001a458db0000608009a3001dec80184d9fe400062cffd800d208000ef82a29480700800265006f84808a080058f0087f0850c076658000c2eccc00024670228004e3eea440018081002d000b5c81e608010b113b7a0801608000a745566480260800883383558816e05944c005e08005990592b080720d536c0024231dbc002c08019a90d0f4c8030756cdc0036080349d02588080040c5f88003cc6e7000018069390005a,
  0x81be69001c5c8020082a0bb000d64801c0809d61003e1c80182d41f400626a96e800101439e80036209a24006280847800b204f3ec0006063048006208003f500c914807008007790372cc801e08f783b00001880063cfc6c00360803f3b00dfb0805a080683f00a164801a0b9de8013608012c100dfd482960802fcf02165080120800305a6884483ea08001af008fc880c6080127d00141480160800281b8338080de1498d40012081d50d0004e080380800d558000b0801608000e908000fb025e55002c080020b08705c805a08063e9005df880d824b0a800040808b09000540808c0800e750357f8800a7b1dc40012080bd95007f50800608003710f6bc480180701c4000c08006f10208bc809e080003d0800083a1866100284e4050002a080057701b1bc801e0be680000608055d900056480146945ec001808006bb005b348094080022383196c80120837de90002d080481e2c40002a080469d01590c8006,
  0xa9a9ec00420720d0007c08007d301fc38809808039a100ee5880040800c83717060805a0893ac00fc02ce5c00e4142cd4002c6afa3c00240804339000ed4802a2e4938004008004450376988012114dbc000808018131b0b5c80280802ccb0596648026057b680090080792500351880121b2ccc00b2080005309c6c0814408076f10067688404058cf00018334180001c081bf8b0000a880300800f67001248802008016bd09830880c60725ec0036031cf0007e080319f0188bc813e08071870007b8822633654c000e392450006a75dc2c000c37b0cc00360800a7f006d98801801c2a8000237cfe400301635040022b0dc6000089a80d0004e1f1dbc00e80801d89001194814cc12efc02b8100d5c02d6080273500c6b0804026a0300002080290501106c80840801ca3005044802a0804d0f000350802e,
  0x8013ed03df34800620f3c800309ebca80064ce4e700006083cb83000204801203eac0003810927000ba08641400060531b0003c80a3b8026412cfb000dc5b51c800960819211001bcc800c08063410002f480380800101036614801808003cb0164d480060683a8002a0837bd700004c802a059e40004635778c005408010f10b703c84e80802d490031848226080046919cb9080600805b4b0006908014085224f0000c880122a653c001602b27800300bda98004a0800503008b3c801003d074000c08013d500120c801208013f9005d78803e73038400180803c3500590c802208011a719b348809c211440002c021a7800a60d2ccc001a0802ae3073d48800c0801a2f1d4fd080c608008e900adfc808a080063d03b05082fe08025cf009f6c82ac080008b0558e4800608483b500009080060800287945c3c800e08000ad014a588166080c8dd0002648104,
  0x801e0b002c28800e08009ef0028fc802a12036800b20800a4945a8cc814413ad5400440800dab062b4c8018082dbfb000344801e080bd6b000ff8809a0807cdb001ddc823c08251c300010480be115cb000440805c75000b3880285bd8680072080035508004eb00afed009813de4c005420cf0c0034026cdc015822ac8401080533ec019e8b2548006a08002e30bd6cc8098084004900017c805e08055e700bc588038080095585bda8808208b26ff00003c806c07cbfc002003e7ec001c080b07b00b6f4803208019a301453080fa0801079018bac804a08c76c700003881360a8abc031e080042508006d9006cc1000808008c300c190808408f7280004033960000601b42c0002080022d006eb0809cac70480016080b7a9000744851608021c101a28080080805e1300db10800c037a380012104a8c003c0804771000eec8016093ded9000030807a0806073000e54801e9d32e0001e,
  0x80206308f10481aa08043330251a8803a35bbfc017c02f98c0330418c5400040252fc0026109bb8004622cd4c005aa55f280012181a7c001e07879800c006c138006e08095bd00501480a008004fd216eac812e09dbe00010080006d68580080420806695000c54803008443ff000084800855cbac00d6081e1210002a080180868e3f0001b080900dbc3000424c10f40014421d840016080079f110b98804a0efa5c00549ca594000c026b4c012a11ed70003608cf3401ce7062a80056080188516f4a4801201bf98008408ad83900005080b40acb98000a08001f7892b3c804e90ff78007e0801d3f00bf4c81760808963002890814a08c470500002c803608002f5008c9080489f8ea0003a080486d00057c82460802405034fe08042080284909801c808608035d5030fd08010974190000e84eddc0046,
  0x8011d70825b08316080078d00597c80d2076c20027805ae9000b80805197000c0080200f62c0008462f1980064080017f0b39d0804e08001af03a764807208a63000a810a46000263d7df4001809c8a40012080006d08002b304d781007e4b2ac400160febc8000808004b1035f38808e60cda4002a080014b055d8880265fac1c00220868d610001c880ce027b3c003a0801607055c38809620b254049e0801d09024bd080180807fc30021608008027170004e0808b93000604809a100000b3912c0823a080026b00faec81805910fc01142ee624006e0e13f800180d24480004935d90000608009710093cc802c08127b70000d4800cd4d4340028082a935000054805408191b90002f480022e4348000c063f80001e5d77d4001e2d7448001e41d07c001208001af0113c8802a60a1d400960ac896f000008807e,
  0x80035f018584801204f0a8001c10392000080d53700060080006dd1d310801043f170000e84e4ac000a080ff85000a80802c080568d001828804209ca6400d2420500002e08003f134236c8152080da1d004a0083102ac8a00024024408000208001b7009ac480220822ac30012f080380803e2300f460803c27f7b80048080069d00306880ba08006ad00286c800a080ff2b00123083bc2173a8010c064740001a080782b00d49c80160800a490256208012052e9c001a09f7a8004601be4c00060801e2b00951081043f58b8003c2361d0006c1914b800a208007270858048156080259d043808801cb80fb0001412a4f800460803a63005d0c8030030aec0050080e747002b7c8004080052701cd948030080385f030ad4804e0819ecd0006a8809c04e600002c44060800180807be9003628805a080061f6c874480ac039024009e,
  0x85d86b000064800a457590003608de4bb00005480b408023ad12d38c801e0800dd3015000801e730704001a0d2af0000a0808acd006e64802601e8f000524b3a5c002c0526e400a0092076d000024801415f47c004610a340065008032ed01b760824602418400b4080083f047d1c807e0802bf90019708004170448001aa4c47c0018080028d0089ec80344aacb40030031a94000206d3e8001808fca6f000038800c080620901b0d080526b0dcc003808005d523cffc807208bfa800064fb55c00340800f3117523c8012080289f000a2080064f3f2c004a080002f08000b33d2401004661dff4003608031ff00427880300800a39003c788044080327b016220807c2f6bf8009608001e7080025900933d03ae08004490f1020813e0800a5700e3f4804208005f31defe082f408a4531000018802626999c005808137e1000294803c08005932898e4800210c9c000a2,
  0x9d0a44001897564c0024080033d0818bc803c08004b1004ccc8090033a1c021aa6d65800da0800d8d09e5ac825008037f3063ad4805a0802f8307a3d08012163e9c003e07523000160800ffb14d6fc807e080001f3baa3880fe080988100bffc82920806a3d01e2b88008080608500291880462307e40008238b5c001e08b0000016080061701a25c802605ad8800709bff2800320a198c004003414c00063ae738003e08024dd00090480120800095080023b05a93901020808e910060348028b83d7c0024080035507bef4805a08018d909f4f880da17e69c0438c6ac94002a0847c5f00007080460bac3c003c14fa24000e09b7b00022080021d2c24ac802408007610cc06c80924cc580000a0434c4002408001fd00713480901020e401801d0d240192046e60009e3ef3ec005a1bff50001e0800bb90026bc8048,
  0x349fa00048158210001c0800d8d0043688024349b900098087a01b0000a083820800035080003b09729d003e029360005e080065301a514827208023090305c0807c2ee738005008058b500e6f8803c0800eed2dbdd08006d927f4000a08005813d9410801ec7de2c0062080026908004c1006dd1002a0808243000fdc801c0800d6910de74809c03d04400ea01fa2800480f025800185750e800620d4a2c001e1232a8002e080335f03189c80ce65bc400010080003d05b0e0c04a08011470b91bc801e080294700a7f0804216c484001c4c671c002a08072d90003c0807a078d54008228dc58030c5940f00218080163300260081600800e091e5dc0802c750b38004e0819345002204803a08004d5005028800e080110b0444ec801c08052c900ab3c800c0800115080031300cbc5006082422c000e08e232b00001080041773a8001a09b5e2b00001c809ad328a00002,
  0x5163c001a54c57800345c4f90002c0f887800a6080009d7070c4803e0801bd1094df0802e3e51040104080092500faac836602d700000c160af800780baba8004601c23c000e02edf00058020460000808a2f00046080658d00e9ac8062080002b9a0f4080043d783800d87aef98003e08000ef8da6e480220801ec500eef880920e07a4008412b1d4006608f379f00001080940803e11000b28801e08003cb02f5ec800c080139301322480060812143000d98805408008e106c7e08050080eb0100010080ee0800fef0218ac8264ab5ba401ee5b5c8000b40801885000968800cd0610000d6080b983001f44801208083410057908074082728300024881180800ab50bb75880240acd100044088f3b700006880523fd1ac0012080102512708080140800593003cb8801c0809acf0001e0805a477e1c002c1f196c003a08006470141608140,
  0x89462800820459b4001e092358005c0800e9b001690804608009fda8fec480a80808ce90002dc801e089fb530000a8807a0392e4006c163fcc007626502000c63d6434003e0796a803160801327209964804808000c702109c8050027464001c080056526af84800234d680004c080033b064e48805a9a03140072069510003211c554003408140f300042c8038080191b0123f48018a6278400760807357000f48845c0803631054fc080486a7f70000208235bd0000948030082a45d00053c803c08ceb3700008c805a248060000c0806fa3000ef880522e35fc034808010793624cc810e0800ef9010d588006080136d006c84805c084085b0000f48030b0d25400a09ba7bc000277f45000160808441003b648092100001d080013d109a01003008006a30043a0803c0453380016080a3af00173480320751e800400810123000408835c08003771269e0803a,
  0x801733052f80805a21fd2c00360800455532620800608008290933b4803208002a108002e303da91001238155c001608047e1010fe080301ce84000d8081eafd0000908164033ab8001234c7bc004c530e14002407ad3c004e7e33d800682fb378001c06e460008408928fd0000d8801e08476f900024c8056920690016c01f548033005deb8003618477c000202198800544a5960002408005a70052e880102698c8005c719a40007040de2001fa080460100a1a48078050a8c00120800a6708e6a880160803f79006cfc8078080eeab0010a4800e12536000400800fe90490e081be0ee78401721c3bc000560800355004cf4804608000b3268068800808001c108004d500baf900188d0148002a13f6ac0012031f9000160803d0d00039c806c05835c008c0b891c00a21865b0028e247c840036,
  0x802285017920805e054fcc0024093df1500000c8014090ce7f00002c807233c8f0003c080289f000a588028080090708eb18801a198004007208000c7046070806c080006b08000fb07c809003c337520000a067d7c00480802905004f2c80387ae114006a01bb8800060800a7501979480440824fcb00007c84a2080f52100036080f6080145900506480208398e400060800e59016ec880040801d5d0da0a0800608169ff00104480740800bdd30becc80c61a6f200052080b6a5004f5c803c08082fd000594803808670df00008c82f208205ab000210804408004193e26b88006129514001e074a2000360829c9b0001b4801031604400480804b0b0006cc801208049d3000420805ca789d8002208100f1000bc4801808022f700309c80320c7870003408015c50126d8817008281e100065881080459b804260b527c0046083a20d0004e08074081841500011880c0043b68001019d328000c,
  0x8004a33977b0802408013f91862f880580801a3f065fe8801e080059305b14c805c73a10400280800c2f0241bc804a0800373080040f009a01007615b82c00120804d05000870803e058ef403dc080139d004efc80122486e8000e08001a500c6f48058a91d84002608306f700038080c008f20001060800a93002a84810a08a0c9f00002080de08281c3000104806c0800e2f0012448046080079d0039c080ec085f3d5000178809a08003f50113348024756b04002408000a30766ec8012171900003e0800d790a4dbc80580802c2f042d5c800208000e33018d08064080051119c788803e01a94400060804f2500178080160800af1057d8c800e080d84d00047880780a9798002202084401e24b53c003d80802653007f70801c0ade38045208020b1002aac801602e248003c08013ed0066308030019a10000608001bb01aeec803c081a64b0000cc8008080258d0017bc801008036d1025e8480240800ce500d1f4804a,
  0x8009c7004ef480ac08001850608c4801e0806fcd000a50805407fd5803380800a130349e882641116b0033c0800655003448802e0246cc00324ab0880040080139108410880420805e450153cc8008107e84009c080089b660794800408002a102e2b4802408155290001d4802c333644001203caa000941b3cd8000602070c001208004431d85788008080116f002cd880360e863c003a3387480042059e4400060800115018d388018041c2800aa029a340006035518002e085bdad00003c8008bc4a04001608005bf016da0810220e25400960800ae70018f0816e08001c1010d9480360800cf10cfd388132b414f40144080007102ef14828a14bc88005215b544006813b004006408000355959a482ba080e1290032388006093b6d700002c802a99bb28002a080348100dc9480a2d434400040082036b0000c0800e0819a4d0000bc802a,
  0xa044a0008208003371df0ac83ae0800871024900815e080224f01958c800c914884003a0254b800300800c6d1626d880860804e2b0003ec804e08010510a2170808e08003730099e4808408004a301670480140828ebb0001e4801e1be6d8005e08018350156b4805c0800c310038cc802208007eb015330809c0800c41008778800e080060d00259c801c0799d4001e08005150e5908808c08007b501dff0806c7d53e801b602dc7c04f80800bfb01faa480cc08000fb01321c80a0078fe4009208004250137e0805a06205c002a531328005808016af005898805408026cb0054008068080518f0139d0800a12c78c001808060850005ac80300800cf716b354804e4f31d0002a0809d1500ec7c8030080554f000aec807a080049d143228801c0800a49003090801e283eb40078092637d00002481220297e000a0080014b045d20803e08042b50432ec8018039c8c003aa6a1c0007a08ac1e100002c8054,
  0x8045490036f48628080448f00056481b80802c0902dbcc80f014f17c004608007b50042188008080325900af1880160800b9900a35c805a0822d09000078804e01a6dc0038080242900124c8054080055d0169ac803c03c164000a0805e130098888054126de0002a2e619400300800dd300255c805c3f46040024025c4c003a25a44800500801297002818807808023950030b880cc08024bb000850800a01d2d4003c061c2c01a408009f53fd254839008842b30000248114080013d2eb594802c080a39700016c80d0077eec004e09cea00044bfd898005408006a3010550803a2e791c002008000e9070a5c80120746a8000c5a31c000b48bc5e800fc080006553806080b8043d10005608002a1043f8480a60406c8002a0810d23002994801e3fb3280012080202906156c8014051554006c0841540018113a4400fa0800dc900612081a0,
  0x2ec700504d8e0a802e808006c501aeb8804c7098c0002471b3f8002a080023301ca64803c08d6fc001e0825ef50009f0803030921000145813f800280800647726ca8801269789c00180800167030f9c80da0a44700034081c97500013880843215a00038110d50004008018e50194d080180801e71004800800e080af270010fc801c080a5d9002e2c8020080380b003a04803c65ec0c000a95fb2000380a27f33000010800a08006cd03b2bc80f205ccd800360733dc01020801345001b38858c080110b032250805c080202700342882b00a678800a2ce898c003808036f70019648016080002b13dd48803e087ba0d000094801c080acab009a44801a0800463134e108010080788b009db0803c394a28000608010931326e4801e0819937001770805a50b89c003e131c0000600c41c0000661b6f4001808646eb0000948096054f6800ba,
  0x4fe040004912a2c003c080a85500992480200800c61231be4800a080016f0b7930800203295c002449dbdc000608016a900141880e40571d0002808080ff011100800608595c00066273d800801414d8039a08000ad2dd77c84ec0b5cbc007e028aa0001e080015d080018502b945000e0893a6d00003880220800c410091448068080028d02ed448016080385f033df8804a0806295004a6c804208000ad2cd0508030538fd000063b8d8400347fc52400144b9b3c0016080465d00da88803003847800140806ebf00fc80801e92014400280801f0f018f9c8036080085d0034c880740800b9b001ea080a808025bd10307080d80800a49015f2080a6080405d000b0480620800335025550800617028400120800191080025900a72100120958b8b000014803008017e1077bfc802ec66480002c0800bc32faa48802a08044650008d4800c08001e7007ccc801c0800db700641480020f358000a8,
  0x800151080018d01398900280800971004d8880241100d00018022fe0003c6bc0b8001808e758000c08208790005a0800c53bcc800440800107017840801c0807b9b0001f880380800f95088288800608009f502b73c801608024b510ce60805641ad6c002808004190248648066080095f25f878800c09318000020804e170002ec806c0813cc9002584808e0801d950008b8801208000fb0800161032c65008408016e1000a748054080033504f5fc801a080b39b00088080be35eefc006208003590377c0803a0814f5d0008ac80c2080122900620880cc080035f3267b080fcbf1d280016080136700ad6486b04a4bb4002209cd980018a1ef0800b4080092503e07080120800fa309252c80626513b8001e033f34005e08001cf6e289080480431a0001202eaac003e214f40004203ffac003401f71c0042081ad31000450802a080bd9b0039e4801206a4880072080009504cc148098,
  0x2ba18022202114c02be080035b215608822c08301002e808000d3027900802009179d70000408012d5689c0006080b74700b4d080346eb3380008044698000a16143c0018080017f079e54805c2b022c000a082b5ef00037880125c382c000808009ad0019b480c00800fad01355c80240808c3900fbbc8016080086914802080300800d03002b8080060803a15006ef480c8080015b080035502814500a0080047f00e7e481b61ad13800024c6d2c013c2444c4047c088ac77000044808803de8400ec08000c10758b480180434e40004027edc000204d260001652b6cc001402a34c001208018d70064288012086550f000164801e121a1800704479d8001e0a17fc003c080055d005154801818cd8c000eb01c98004810bff800d008000170bb278806808000bf080017f0add99007035aac8006c18bd30021804d200054c,
  0x3192b4004808057b50020c4801e08024dd053580800619bc24002a08008f500636082fc4703a8005e3047ac022a0800b6f010d188070074598004e01e1440032080096b003a188192080cb99007304801008008590ff12c808c0800cb50ae68c800a0831d8d0003488050c9c9f800a20806c5900050c821cbeeea40076080079f062ac080180f55b000060800443284934800846258400040219540024afe87c000c08027af0122dc805a0853f870000788018395e080012106e84000808016d30068248234080010700fe8480f40262ec01ce344fb8027e080202904f3c4801e0801e95000ef0803c382b68000434d490002a080021d00818480123b6c88000c037a40001a214684003a229e48009008a4daf000018801a8e32f4000a080014b01e3f08006080249b005de4808a0803d1f000e70802624f7fc001c0329040092,
  0x8021c700417c806e08021dd013b38801802aef800060801231134bfc8010038694001e08003c7004920801208255401100800137017d7c812a08000a701a4d880540a5420010e6502a403200807a930062ec810c08025e100fe4c82c608005d1085de080126e3794001e081b8830001008040080130739d38080c80463f000580805b870030c0805a1d022c0008081474f0000ec80160800161080048b01a8b1000e061a74007c100007161716c80b013d504006c080dc9f0006ac801c08001d308001e703672d000c26ab1c005a8e9b00009208024cd0013e4800408253f70000fc831408016d9001f0481c20802a9d002a5881b619e6d40078133c1c000c0814cf5000d84801c08009436122dc802c1268d4001e046c88006a08030ef01bdec806015ec64001e3a4928006c080254f03984080aa0801efd08747c801e080e3c50034f0803a3ff0fc004e43b8a00024146d180006,
  0x801c19019a4880420801d21001544800c08006df0b9c44807c92d12c000e9b9f08008201e1bc001a259430000a289a3400062622300044080022d782018802ec80d540096080023902a7e080620715c4003a3d90c800180829ac1000648806808042430008d8801808002a501be78801c08000712adc80805003e8a000ca5ab19c008c18826c0024b1590c002e0f01b000680394c00022073c7400b417a02400c801a9cc00c4513ce4009810ff5405fa3534c8001e098b8400466801f000a401a43800220800329035a3c800608069170050e8802c0eb520001008006fd230100807e02961c0012033c6000321f91d400421ead08001c044640002a08010b137b96c801401ac3c00be080017b08001bb02a8b90014042820002e2f871c00080263bc0010,
  0x800d2b002b8c800cd7c634008c08026ad0a95c4803c92aaf400282ad2e4004a0803b030036b8802208010e700171c80320813c5d000790802e05ea94001208406c9000150802a0800a310929c4809c08004932da8fc80320801c3d0019a0809608000df0bfb1c810e28e9980438b76ad8039608002810865348004080001d0b4da48066080711500e3b88036082b4410003b480b005cbc40028643f44001402fdd4001e3606b8000403cc600060080010709d020800e08084610012448028080017508001c107b835000c0802965018024801e0801ead032be0803c164298000204081400061189a80082320afc001e0801319185d48800c080002f080003d691a41001e08007bb9179f4802602522800660f454c0016050f400062080038b00850c82521a6ea803dc993120007e587d54009608004a90043c880426d997400380800f29009d1c800408000c7588e4c8062,
  0x96a880006302ee4002e0800c610017a0804408048a10008c8800c070480003c7e78f801780bede8035c128c200036075c2c0078080e46d00409483b4080ce2f001814801608006c500b9108044052ee8008e3b7fe4003008012d10067448006080008908000d30332a1001401f49800460803b2d0005048006063a20001825d9d00014370af800400800829005808802611842401ae08129c70010e080022e0b0400c608289cf000370812635370404142064ac000a080493d01aaa8800c0803ffd0004b0808a08072cd00123c800c08000590b0e14805407331400120818a430010388030080044f01ee8880a20259440014080ba7f001abc801c080028d060324805a08000b574acc0802a2dd40400240809b51000714805c08003e504d33c8018080051176b23c805e080001d080002f0900010090080076d1d4120810a027d54001e0e10b0000c086ee67000118803a,
  0x8134d7000afc80068dc4a0054a0802ba30c56dc80063b3280002a9a266c000836122c00540c3d7c00302895c4001c08000b33b025c80060823ced00021080244cd4480018b48178003c08001614f82a0800608006d90317f48086216d780088080020b0111488066080003b0a932c8030080259700bf7c801e080025705b770800c0802d49051708803208091ed0052ac801c034224003010aea4006001c56c0086115690007e1be00c01f008006a320d0b48090db099c000e93c208000c080096b003340805a0803ee100097480520804cfd007a888288080650b00601883860827dff0000a480061997c000c4080739f0002e880380f3548009408461f30001208084080061f005d48801802f3580006190bcc00148d61ac002a2a3260003a0800e9b092f048036c0900000360aeef40006019a58003807d1b80048,
  0x80045d0040a4805a080083300b820808a096dd4004e08011d709cab08020080008906ec30816804222000120b041c009a04f18800c006055800cc0801c45005a308014080084100b00880722b9964002802949c00020801e7108761080f414dee800982f50580018080016f02e2b884fc05c2b00086677fcc001c08000e3049b54801416dd74001208004d55689c0808a0865f2d000034800a35c778008401a13000a212e784000c080031d6683dc803008abf1f00009c804e080003d145a28802a1b162c00a2245ca0000808015b5064ed080480800061039280801c0806929000fd88008081ab810001b88016080003504b504801e08006fb00f0908078080a1b7003c60803e0b5b8c0012080026b07b4c080c00903789000040804e081c4dd0017bc80485f9dec0132080c4bb008570800a086184f00003c805a0800d8104c248805c9492d00094031e48012e,
  0x260a00012080018d0686c4801e27c000004e0800283006e64814a0801f49001d1084041a9d0800ba047e9c002408035b70033a4821680aa6000a8083bb49000110806608093010002ec8028082a4d90000548012080af6d0063f080080801d4b000dc0805a0214e40018080349100430c8012081276d000cb8816008000592e14788030080161b0152b880060800c0700315c80360800529054960803c0800fef035b98805a2c20bc0030a8951c00180808ad700039c8036080602300f2e88006082d0f70002c480cc08013c300582c802c08003c70371e4803a0800acf001608808a08007cf029db483e00800e9500157c803c08008f926c014803c0812943001234803608001a3052a48801e08122530010dc800a0803c17000fa880ce4a978c039c080da15000be480cc0800cfb0df06c8022084e4150001388006080dcdf00117c8024290a2400b0085a35300006480220801a51003ae08012b032ec0042080867d011f288014082090005e,
  0x576c40016080035f20f4188050081c8bb0007588078080201b0057f8805e5f4534001809e8b2d00000c802c08051c10114dc80660ce588001c080016700e04080020804d6b000c7480106f44c40026024c100010755af000080802bbd0435e0806032336000dc6b7918028208183b90015cc8126081fd030010f881041917b000c61bad6c00102f24f4006e0808f53005d6881e608009f50114948252026428000c4ba3c0002a0b1eb4003c09e66c002805db04000c081c0550008dc806201d458000a08d684005a080738d000900802009ee40000a06060c000e554c3000340cd3980032080205f00853480ee080214f01d0e8820008009ef8f67b8802a0800ce300c41c801c3af41c001e08000c1072420806e08000df2a1714801c08012310025148168080922f00e5d480d8049e9c000e591fd0006008001918631d08028,
  0x6ad228003611536c00120809a750002a88016a9f644000808004450326cc800a08000c1080010f0151f9005a04b4ec006e0800c910a8d188028082bebf000168808008187ab0005d8809c080014b039c80815a08000c708000e322734d01ee04fd90000408008a500c2b8801e02e79400200801c8d00e61480168dd5c000080ea1f00108080010d0274a0803608014bd08d35c807e08036f7000ea885c4130c90001c0800bb91a4fa88014080120d001ed08010020bb00012080ece700072c8080080283f020044802808030fd0934a480966fa3b0002c08b85c1000098801208041b7001384812a08079af010a4081b80804f850007d0800407ecd8000659aeac00541b422400360825bd3000228805c0a95b00022094d1c006c0c23dc001a06ef2000540d76a800dc0804fa9038c40841029926000465bfcbc001e0495a800b4080098f001a70805004e8f00006,
  0x80007110f6b08042334efc0066034bc00026080c51b0011ec801608004251541b88012455a84002046067c00840803aeb0026cc801006096c00020800d3d12cfc880520800b5d0048b483a4031fac03d20d4ea800240c5fe0013c0bbab8009208000e33b0b3c801208007cf009c208018080332f009c70801008001190242d080380800581005860800617a7b400700509940012080108734d37080300800463025410800e05d16c0016273ca801040801f9700626080100822cd900078080125cfde4001e08001cf2bd7608006080101f005c04800608051790020588030210498003c0800a93052830804a082a79100011c806a08013ff2db17880c208451ed00010c821403156c028e080808d00cc00805a03e5ec00a4080296501b67c80a808001150a72c48022080c37f00225080240817daf0009d8803c083af510000f0803008000c508001f70ae691003e081b2110009c480be08079a30025f88170,
  0x800665047dcc804e080058f09d338801e05ad44002a7270f800562d0064003cb70994008402e4fc00580872eff00012c81747fccd40558080010708001df06eb2d000e080285b003a78800a0806343000b94802c0801b051fb284801824f704005208006cd68fc5880080877def000088801608178df0021248056080035f0070d08078080008b08001cf1ccf01000a0f4ca4005a080031d080043f017e090090032448001e1f70f4016808001f706f8ac801e08058270032d0808c0800d2b025ad880a80801997010078802e403d34006e25d5300046aea56c00020800083080011502b2a1401c807b5800200800397004498801e0802db5009a2481de08001e7116d30855e037524001e045a08001402f7d0001c08002f901abf880624b5c24003c08000df01873c801808143d70000bc80340809fa30006fc8024025044009e080025900c380800c077218007c607bf0000e0802ae30c05ec8022,
  0x289cb400102b7d0c004401dd4c0016080051b080e80810208003a13f0324811c6e0b9c000c0805e0d027c94801008010a515525c803099bcac001a039218003a0e14d400b608000d308001df0ceaf900a0188988022221cfb4001204fad0002a51b97c00440801e4f00e8dc80422a57700012377e64000c33c6bc0040464e8c00369685f8001408001910800301028ac100b2080061f006c0c81b62466f00248080684d00f160815c080165501f01880520804735003c24801201b8a0000e04f64c00b20801835055020802408004096cae18800e0800be1005d2c801c6033e40030080283d0118448056080010d080017f03cd29001e080b03f005dec8036080094f0037708018131360008a0800a6102e43c807806f91400340800e9b001d6480c6080069d00aa2880c202828c016e0868405000028800a08019ed08325c8018086953f00018c801e058068005a,
  0x80017b1d97a080820da19c001e1487a000860aaaf4002205d210000c08008cb685f3880180801a87004ba8811c03a99000824ccf74000289c2b800120800565010024808403302c005294c18804ac48b1e000042cba58040e55628400020802795006a888010080296500568880180800269006a3880980811135000458800a0801da70051e48006080028d0133f8803e4e5384003008000b3a6f9b4801e041500001e023834006c91259c002e080013309bc70805a0800e3500219c801a01b6e8004e08001c1170efc8010080058f418614808c134efc0136092206300001880120808b9100afbc805002a2fc007002b08c001a0800dff0e6a5083d8023a2000600800269005d20805e048f0c004a2ca25000240804f81001208800608013d900283c800c724c54004c08000951518cc826c091a2c011208005510053d0803e,
  0x5db7b8001c0802635013e30803208002570135a4804c083a7b70000e480080803b1100047c800a25fb900012080067f019f148014080008b05f3d4800c6a817c004c67f02c007e080768b00dc0880321e427400360800c6d60ef088042080079f0649fc808208000615414a08186310d04001a44c1e0034008025f7007fe080140fe2a800120803dbb00652c800c0801fbb002eac802833abfc004e1891b0000802c2c000ba0ab08c01140232e40082080235302652080540820821000378815201b11c011408021f50239bc80660dbe2000700810769000300816a9956d4004e0811069000c708058064e600036088e24f000024801e080065b401c2880302e80480020080025f0150f88004080142f0065108020080010f0c0c10804e78a82c002e0a231800246710100206080560f01037c81d20800067080014b05aba1002c0800611024fe8810828a858006c,
  0x789d40156044948019603c7bc0120080ac2700048c80020806cfd0024b88004080047f0039f0800816b6e0002e08000df1bf17480140ba584000a080266500961880785e0de80002080699700588480160802fc301156880ec0810e71000e508018080121f00a8e0800c0800cbb1a28f8806a082835d00047480660833fbb0006a882f0085e980190080040f5a0eb8806e0a73540022021be8002c20fb9000780d0400000a7b28440012080041b27cc488014080be9f00622080840d8f3801ba08045ad00165c820c0803d75008d8c809c2ac6f4001c0801b4101e69c80ba080a5110001c8800c0800d8b0f663080620808ec700046480406bfa24000284ca18003a077d3c00500804b0b000e2c801edad1780024081dae90001308222080298700301c81bc0f722c008e0800fa103784880020808963011dc48058078d5c003007a33400900806553002f4c854e,
  0x830ce50000bc80465e73d0005a0800115086eec805608f8d0001e171bd4008804f26c0050ba6c640022080fc59001bc080605fe80000122dbe44012c258c3c01467bd048004008005cf0d0e788014081d3c3000490815a100134007408023c9000aac826208005658c283083ec080e88000446ee10001208006d373602c80680800e6b2d6a0c802408000a708000c701a145000408004c7004284804208000351d77988020cd2758000cd11d9000580800fa703c540806203bd440004080127d0088ec80380374ec0096082c1bb0001b88174081a0f300157081540804d290012188042080a10b000594806608000110f6888800e0801bd9004f7c8028562d1c002c0818edb0000bc80fc03e224004008014b7007c2c80ae08012231b67e081ec080139d011aa883020cf65c00162ad008006e0821097000c04802e080023b16fb60800e04f5ac000a033c90006e,
  0x811975000784800403729c00541a6a0c0192084159f000450810808032ed044dc080cc0275e8000c045bd004e016b5d001b0080162503f450800e08002ef8a4aa480106e5284004a081a6b3000a60801840c5100010023070011c258a18000a0800bf5086cc4801a0800de5001fd08006080354100419c801e0801a2f00189880120800b7ba76ddc804e0804c79002c38800c03aff0003cb73fc8002e0a9e4b900000c800e0800d2b09f7c08088080029300def0801a083a1d500007c813e0800137056300800a0869fc10000cc807e0f207000422d5d3c0026404920001c1cf548000e080029507343c80580976e3700000c810a020218025e0800d0300a45c800601fcc00012080c9cb000eb480840803d3f0003ac8298191d540128201a0c019008000c511e644801e849798002a08035e7081474802a0803aa9066a50806e0431bc001c29b5840050,
  0x800b9904c7c08016086fd2b000084801a04d96001da02c29c010608000890800101096f610006080068502934c80aa08099d700d0c0800c094658002408002f50800935005621001e080707900158c80220810f33001e6080442ecb38038e0800eb7010cd480ae08017d500426080bc55e2a800100821c95000cd8810808008bd1252688024080044f0588f0807808015370085808078087159700003080140800f670265588006155014002e080011b080017b00d20100300801837000ea0806806d550003008002d7070a30800a080189b127014833ea77e200034080fa9d000dc8801a05a3ec002a08014d50091f080040803455001008802c5cf2300088054a800056080047f796c4c805edc036800360804f670004148182084b5e9000088800a0800dc93536c4801a08045d900e1a0802a06fd640006080737f003e00806001aec0001e192c1c00281019ac000e598c18009008001391ade188016374f940014,
  0x68304000aa08132af00040c801e08319cd00017080820801a7d09bc04806008002875d06cc80060835cc500006080180200700014242ba80004080006509a980800c4993080026041c8c004e034580001c07a0b800fc0800ce5002fd0806eaa25bc001c0800d691a92148042080b4350001988032084e9bf0000ac80400d538401500800755007bb481bc0800a1f005a24823a42130801142bb8a0008608c45c00167cb7f8001404dbc0004e9be5a400540803605000fec801cbbcd1c026a0802a6d013410800c0803401000528802608162d10000c480180c553c002408000f101e4cc80ae0800f0d001c7880065232ec002e0f86d0000e0808233003814800a08016bd00e5e080380364f0003c3c6ef800180800b150503f88066380414000c3305840016080018502bc98800e08020ff00070c80660801c8b00221081540a7b980014,
  0x800347029694800e04b06800280841e73000198801e0269c400242641d4004e080018501a9e8801a080f1af0004848010080684d002904802a08000a7079140809c080033b0045a88018080028372d7e8805a0800329004aac806e080189b0009b8805806ea7800865185f400100802419000744801e080006d08000892c21d100980800277007480801c0802681007d28802008010c93581388084081bfb9000200807801d090005801c4a00020080089b01eca080220464f40078082cf750000fc804804bce4002c081be5300014c805e45fc4800421d22240026080b3f900b37880240256100022217be400960444c0002418a0f80074080011908e450807608a21af0000e4801209858000200800bfb00284080340800089105be88026080b1b9005d64802e023c1002f009fa100586099aa0b00000c8068024db400540aeacc001c080016700a08c800e0800dff7a9a88801c,
  0x86535f000134804601fbf0000204813c009008041e700ee3c800608030d100476080fa0819e7d0000e4802408005511da6b480320800115010900803a735f8400720808d0b0018a8808a0807f5b001554808a0800b3f0163808048080121d0e619080840802159029b3881d60803383020b94803a080006d031f38806c08ce15f000030801a1b62240010d871c4000c0801ddb0059ac814a082824f000510818e08000b531c2d482c402b5740054080408700820480100a17b40078080061f032acc802c0235e400520800af1001c38813a0800e95064cac800408018d7003954802407e74400480525e4003c0801655167394802c080033d0046cc807c082d2bd0003cc8050514bbc01f819b9a4003c0819dff00188c80100818c7d000354800c0aad84000e045320016e08007c317f08483660812ef5001fb8833c02c20000160802e390009248018addeac005a08005e70029d080680800529006ca08016,
  0xa01e4002e080704f0136c880260c0c44049c084c9270001ec8038b8ec1c006a047220017c0805d470007a883040433e0004210ad0c000e01e1c00058080aceb0040b0801e080081501de5c802c12e524001c062eec00f80800137526bc4800c071b3c001c08003f19b508c802a081012f001b90805608016d3011e8480a20818905001040800a08018f5001af4805c020dc400700800a8b008e14817a080fa0d0002a080f20800bb702a99480ae081fd3f00056080a00803481002a60800c06100800f8044e18000a0801e01003e7c80920492e0002408000710c32f8812608152a100046c800a08009ad1c91b8801a080317f004e348082230a0000020800c9532f73480ac080103f09636c80f80835a8b00004482b808a51030000348016089e167000078801808000f1080045502e1b90060107e0801ca080667d019574808208009f5003e70823c02c6780018869198001c080136700243080aa,
  0x1b606c007e08011391867808018083190f00063080260809af7001d3c8058083139d00021c800e3d329800640802fb301b93080ae0800c89001fec80427fcf50000e062134000c0829ebb0000dc805208006d9069e28801408fc5cf000010803c0802d07002038803408003f50066f08056072c2c0022080300d001bc0804e01edbc0164080a02100061480fc0823e2d000c448022080005306f7e080360c750c00966e5ab8007a08009a31af02c814e08003010367c8837430481000888ed70001dc0802add000d48803608002ab1e34b4801002664c000e080045d04e56080180800e1d001330805a080017508001d30144a5005208001cd0233e88012080017b08f25c806e0800469240c5880060801bd70be2c4803c080030500a624801c080219500b76c801e1612e000aa0803acd03bfe4808824ecf4004276eb8800f8080004908000e53b25590034080013d026b2080380816bfb002030800c02aa48001c10000170800089467ee1000e,
  0x6528f00006044544000615a87800240809805000a50808421073800140803029058940801c080052707d8988036c5160c0122080428300a9488064083d70f000150803c06b838006c0449400098907b10004c1372980318096b5d700001881dc08000df0d019082700801e2f090f50800ac16fd40044041dd40004080035b01611c806c08027c500207c80120e0790003e0b08cc008e0682c800445533f000100800407006b7080140801393089fc8802a0801a6b001e6480b20800af332d8108002093db4004008070910056c4805a08001eb08002ab01c5190012080089f0103bc800856b8640054080492b00ff2c800a08013df00b1488038080037300d868803c082fa0000c0800ec3018ab880300805da300237880c6ae4504007e0800eef1918a08814972d38002408259490005d0803808045bb017f8080120800823018854802e081fed1001200802a229b9c0018,
  0x40eab000420905c6500003c806210194805f21be69402d00344f4000208008bd0211c0800c591f38004008003f54875788038399d1800f40813b6d000b108018080a32b007b60801a0277ac0006081d5db000ca08024718d38002a08100510004e480160801c09037ab88038058958001c0930f0d00003080680a52e00006938fcc00601c1974001eb128e8001e0ec8fc000408016db001f748002082415100073080640805b1f002aa88030078be800d8080017547e8a8800e15497c002408011ab00364480b20800f070016b0806e0841e4065a71cde001c20803f8b00467c816e0800cc708e7c08004199ae8000626340c0008080029501bb24801e21922000a60b3d84002c01accc003a080008b5c2b78802a083f9eb0000548066080180700b4488018080026504e0d880020801a3500169480040803edb002c3480141e8384003a,
  0x8838800340ca020001a08140570033648024cd7cbc0006074608000a080043f0894cc802c02869c00a60802543007620807a0817c570000d480160800fb300bac08008080067f0091308012286c0c007c05cacc0044080116301661c807e0259700010021b7000a4051038008408050e3000aa0800a5e5204008cc1285c0028080027708003f500fc6d006c02a174004a0808dad00105880480a0f795000008856a09707e900001481d4080d55f001a14804008005ab0875ac801a02acf8002403f97000b408060cd0072f880dc092aed3000030804e08030a900075c80620331d0001208025e1006884800a01ec4800184781b800120802f090a10f480320801307033f4080220e49fc000e0800425006e208042093c040018080179b0260b480e20c2c8800181f9218002a083ff4003066117c00202f9504000a2480100090,
  0x1c0680176080889100146c801608006cd0268508006080de29000294802c01c59400062a698000407d040000680812373001ed0804208469f900005c800a087e5ad00004880600805ebb01876880620a2f74005e0800e5d02347880200e1f98000a083c62b00015c804220f580001e4747bc005a083de7f0000f080c6096c31b00000c80900801b8300186c819261374001e808d970008e08054a900f204808c1b951400d8080735b00607c8046080c773000780803207c13c00a20a140db000008824c0804d6b000dc08030080010f468fa080ba0606a40004a05e64000c08013eb197c4c8032080013308002dd010a1900723afa740006080394100651880288495b800360800d3f10355480600be6a40002389818002a083bb9f00029c804008006ad00705c821c08124750002ac802a01f51801b0080b8af001b78809c094c8005a0075b4000560bd4e40006,
  0x8f82c003608009d90045f0807e08011c307b0fc801820ba04001408003b901dbf4804682d2b000420801b9d00f744801e5e87b000501321d00022353664007408000431a854c806415327c003e0800a8501f520802a08c28b1000034800a08005150183d8806e0801541001c9c8060080042d350674812a08005ad1c8a08804202c1fc00ba08164050013b0814408023ad086598836c4740f0010e326784013e0800fe909a2a88050080090500cae880400803037000738801e17dd2c0056bd0e5000780aa260007ebbcc9c00780800209015fc480040800089082d64800e040f30000602900c002408071ad0008cc803c08005d106b5f4802e08018c700c5588032555eec0052d0392000e60c3f48d000004806401b65400da080026bdbd328810288b99401fe0816c39001208827a05afe4000c12d2e4003608000bf0350a0803e03de8c00ee,
  0x80050b1d9670800e08026350267ac8018083b00f0001b4804604af5800aa0879567000194801e347bd8003c0801ab9003c7080c642fcac00585df0240192054ab0008a080045d0053f4845c7ae1ac011c080031d00577c80521f0c98006e08003cb006cd4807031422c000208001250800293078059002e08032ad001c5c80a27c9a580002080201100482c800a0800409445bf080c8061060008aaf2b6c0030080686b00eac480120800c5f02c008802a0806bdb001a54808401d1ac0028080069d05ef8c8006080156726e110810808024df001140807a15013400a88b787c004c0b6afc001808001c94fb1bc8026b24dc800e8080d6af0003a883980801c73000a8883de082b1a50001b4802a08d4d8002e08001e708001fd04fefd004e02e9200032025a740084080075536f704800a08001512b16a0806c080026b037638802a08005ab0dd7848002032a7000101f7a30002a,
  0x81374b00090c80423446d000fc08016db00f948809c0800ffd4f2d2083ea0b1864003c0cfd140008080559701af3c8034081264100030c80980696ec00300218cc0022080a5e3000d68806208018e500529c806a0d6710006608532a90001a4800208043f1000f20801039f540005c0a6b08001e969e84001804f0f400b80805491022224803c086a8400720800a9301eb70801e1c334400320800283a84bb0801e08044830008b480120e5150019e06db9406901f450c00d03347ac004805723400126ee260005054cb0000a6080594b0027848006675d08004462f8600010a21b00000c080008b051888801e0840d8700003c8014bbc81c001e0801d7b02db18803a080055d008f64804206f0f000540626e8001e080042d96e2148048065004007a0801021000e488034080028706d680803808000e9080052f0120710040,
  0x1ac84400320a0fb0900000880540800e570076a080100802b3f0321008074085de63000158802e08c94c003e080032b63e9c081860629cc007e395ee800243241700040080283f002730813a806924017227a7580038060bc8000a08047cb0017f48038080499702c3fc801c80eb24001e11e2f000382d0bc0002a585c14003a0800653002e08802a056acc023a03b790015c08000896aa86882ac51906000420433bc001406554c012c056f0c00060800ec3017a10800659b334011208036d105d72081460800067080007112a5ad005e0d3e1800cc0ea180000e08116ad000ecc8006086abd100006880182048c8007608012410029f4808008037d5026cec801803ecbc002e0800c73228270802a078e4c0116020b100022081d2fd0000e480920b3841f000008801606057c000808004250143cc8006080474d002c808136,
  0xc67c68002408002e71f6a708008064ca0007608003b9932b1484f4080083f0042648330272b24005e0570900020080090508683080280802ff901fc20800c080384100d158808408007eb05c4c0809e08023450235f480060800a7f001b38800a08011810025ec803caed58400b003a9f4004e081f37b000290800ab0619c00480808c810001ec801208003772cf9b880321106ec003008004cd02f60c802a0800c6d8d61908058080013d00e6a0803208002cf00c81480540807efb003514804c0801f0d0706d4800e080c6cd00832080220802bcd006d1480481dae3400023f7d18000a1a997c008c0803f3d011edc8078080856300fd2480960802ea3000680804e5581c401c208044fb01cde0810609d852300000c81e22ef2100064080f6dd003be880e0080ca4b0007d8802a0816dc003408c3ea700009c809829d29c0376080024100a7d080020801273003434801608002a1061200807e0801229041eec806c,
  0x80098561b4c8842808074b101a768800a07ca7c019a09b882100001080de08082fd004984800c03e08400ee0804e8b0005a08002d6f4cc0046080041b0604b08122404f3c00480804327005324801008014710254f480300588fc00200800119018c7c8046080004903aa70801e0800a9321384c8008158884005a08019cf004c1080a20804d83000ab4803a,
]

theorem S0 : RSFrame.seg 52065327000000 52065327997240 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114414114414001105515544515145504104154510544515455144100405104540504455154115154540100445114404114550111514545104000515515415544115145405014144551554515555154515445115554114455145145455145545445115555115545555545545150555555105555545555555555155555555554114555515555555555545554555155555555545555155555455555555555555544545555555555155545555555554155555515555555555515555555555555555555555555555555555545545555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065326991808 0x0 D0 7517 = true := by decide +kernel

theorem F : RSFrame.finOK 52065327000000 52065328000000 52065327997240 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114414114414001105515544515145504104154510544515455144100405104540504455154115154540100445114404114550111514545104000515515415544115145405014144551554515555154515445115554114455145145455145545445115555115545555545545150555555105555545555555555155555555554114555515555555555545554555155555555545555155555455555555555555544545555555555155545555555554155555515555555555515555555555555555555555555555555555545545555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065327 * 1000000 ≤ n → n < 52065328 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065327000000 52065326991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065327 <= b) (hhi : b < 52065328) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065327 52065328 RSData.cov b hb hlo hhi
