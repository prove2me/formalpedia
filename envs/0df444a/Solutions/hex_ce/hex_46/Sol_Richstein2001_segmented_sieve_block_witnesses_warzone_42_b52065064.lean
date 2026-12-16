-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065064
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:08.942313+00:00
-- url     : https://prove2.me/submissions/218d1c0a-f6ba-4778-9276-cacedf32d45b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065064. Every even n in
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
  0x45b6800100800aedb05d88800e080636d0032ec80720800eb1005e188022154464006c0b0a54004a08012c1059228810e7d7ca4007608000ad028bf08020080654b000610802e08000fb08001670328d5008a081fc4f000120800e17e38400061b3128000602440c002e08002f5052710809002a2700042080004f201354827608006a12ef680800c2cf83804b2080939700439c8054157dd40016080094903921080e617465c003c084d15f00008c802802c8bc00080807c1900023c807c08013ed00108c8006424158003e0a344400460ff780004408000d3080016f0364a9000a0677c4000eba0bd8006c080103d0011308034353b98005618acc4000a08016f904c548800e08026cb00182c806c0315ec00040800f0d038754801e0800115144b10c01a0801813008a5c80720cd3180036402bcc00520800e270034f880660809f730006b48060080023b080078b008c1d15f2,
  0x1433cc00960805f3b01888080340806073004fc8800c080013d02910080260d526c001e0806c59004a4880120820975000104807c1609ec01440819e890015b480b00808df700293c803c0801981000f74802404b244012408388070005348408191ae4003808002230a08d48036028180006a3c030c000205ebb8006c5b0db000400e607000380800175029fe0801c0996480014080035f050a80808e02e554000808001a52c8f6480280a01cf700000c800c080b5bb001194802c5757940042aef0b0011a28a8c4003a0a76e8004e0d100400fe370a9000120f0b2c002808002a508002e700d5fd00787478f401d60896c003460800d81683ed48176080410900de3881720803c53000c9c804208177610007e0807e0800199080035b00b425001ab9ad7000a0080009d0a81b0800207de34007002dcfc000e0806b2300043080220800b51004fd48002,
  0x8039a102ec8c806c0802e9d000da4800c02991c001a094e9db00002882a008000e303ec9882b00800c616e449880e6080068306683c80549d8454001c82a88c00241704cc003603f6a8003e080124106eb64803a08016d90dc548803008018d1022308806213357400160800293720ee88020080008b5167e8807026df48031ad4c884006a08000430800083077701004a0c66841000004800c0911349000014807c087c18900005480380800e3b066b5c80281a7f84003c08000292c9e4480ea0800449003c3082f40f38b801e008006110029b8800208029a706b72c800a88479000440800653055348803ca15f90001808005290680e0801e36405400540801d89003c448022080283d06517880120802ed300119480e0b020f400060800a9f0030e8803c08187610005f080661d452401ae22a868018608009350042fc806008016450f7e3c801e0801aa70091e0803810000650769108006020c9c003c,
  0x8000a30379b08018080006103b8e080063ee284000c0800aa9002ed4808a080119b001338800c08001a3009c3080964808c4001e0801acf008b98800c0362d0005608000c102be448082080aa39005fa0803c0824a3d000ac8801426818000b40800b9305c0f8801c08015650022e0804a08011473f365c803c0841c7500012480760800aab28ad48806208856570000bc80724796c0049808019ab13517080de0800d3d00161c806c035a74001602e590003608002b359bf5c8068080010d08001bb0c38a5002a08011630472c080b2080451300039c801e029760000e08188cf00023c826a08e93c9000050809a22ee34000616c470001e0805d4002003143c002a0355a000880802f0b02f670808408003e50049f8809c42183000600804f250014d08014063c9800060298240058042834001a05fc4800460800071049164806c193734001208018fd003390806808057610003a0800a,
  0x8001cf007d40800c020ec8006c0c1ad000380800059adad60800a084a6ad0001ec80320800d2b33d8e8800a0800971002a548114080f3af00027c8056024e00003a080009708310c80ec080478300064c802e080d2bf000168805c70da2006d231dac4003408001750115bc805c080071f12deec801e1778e0003c08000b50c7d38800a0821f73000114801e081a147000888808a2bf6ec0030119b5c001e028e180024080138705aba0800e9ebe2c00720e33e000161ab4dc0056127168001608cc2e700008480620800347006068800c08008335dee00800a080064900993c8038080730d015bb4801822f29400a089b8fc003208073bd006088820a1b3fd40064095af3900002480aa02b5c8001008003b902686880320f74a4000c0ba8e3900000483d2080033b11b2c880a208509210002ec80760800067055cf8810408030b9041f00803a55a82c003e081167d0007d080a0,
  0x41ae4001808010b115ffb4800c080003d220ca4802a7977c0000608012530499ec800c080089b1652c4805c116a64001609c67f5000018803c08002570f7a40800e08007b500ad9c80040ad10c0084025dc401046620e4043839c61c00ea08032d101f16880ca08464770000b4800208004c71a2c308042080044f02a58c800a36ade800241337700006080008908002ef01ffa5000c53007c00120801271142968806225359400a6080021da3e258804a08012c100f11c819e0af35800301cfa98001208d3f1b00005c800a238350000c08046c9001d88808008010a302f07880100800dab0213d881aa1a0e14001208004a9016ce08014082792b0008c8805a03f68c00224209c001100840a002a60800d55002d4c802e077c2801a0065698009a0817d4900179480020800409030980800c0867c8000a080102b03f774805a08007eb00a9e0807a080008b0abbd48076,
  0x801f1b007878804e92af3c000e08021b50304c080f601ed4c00160800233043e1880020808fd5000e6c8016126c480018714b88005408001c9080039702af6100200806ff50008608064a32978005406d710004a01cd5c00823bf3280066045a2c002c0575d4001601eca80098088103100015881ae08001750672cc814c088392900007c825e07a91801540808a77007080800e096b0c001c2892e4010409542c00165316a8000619871400080803209004594802802d72c0036082987300012080240246780006102aec002c25d6b400067964d800181a9608046e080e13500011c83c623a1f0002e62a06c005a080902300084080240800b1b0313088084086de4100009080080800047b7fca0801e0800e750f2d1480ee08007cd710898800211dd8400120800dcd018be08022080b28100087c809602bdd0002a,
  0x80e0d50004b480580800fad00213c802608019b1000c08801c08076c3002ca080680806e33001d9080166da61c00060800c5f04dd78802608026150750ec80363281e0008e087e3d700011480e4857a2401160805411000730808a04162405ce20d060002408112ed004a88802a08044db039e1c801a1e19900004080ca8d0005e8805a424c2c009e0805a7f0003e880580800eef0132788018430f3800420800e71043b548036080038f0040088032080d483000314804808000c716157c80580807d630009cc8042080000d08007db155161003e775de400cc0832aa3000524803a080038b0442f8801e0819aef0005f4801e0ed360012e08000e9080026b012b5d0022080062304a1c08068084a221000170824c0802e6f000fc883cc2f4ac0014808033470123908002742cfc002408e974d00002c8004adac24003e026c20005e081654100143480140843c4900004480c481069c001e08008dd00a8d8804e0803eff0019448012,
  0x809557000c748016080295d003e5880d4229b700064080076102fa4880385956e8000c080051102b0c0808a08007d30085c480100907f2100002481f296b20802000807de90019488132056c0c01380803b210040e483c608004439ffce880ae09dacc0028081ade300018c80420e3748002408005170257d0801808011270260a0801436a0b8001009da880054022710000e0811f05000c7c803a0493e0000e05bc640022057cc0003e58c8d4001c080012500faec8006093780005401b4f800181c0b18005ac13d9400300800b930048e4801405fb040040080037193cb0480545c499c01ce0432d802de080b9f900019480042a86dc009808b0827000014846c085a22700015c803005b3ec00720dee58002c2b99c0005a02486c002a12c398001608006b9002994803803d024000608006df019610801e,
  0x8010910019208006081854d001fa4802a08006df00a080802608004a900bfa4803c080a5a700049c801c0800b3f02e0d480320806cc7009c20802a080298700382c80361b4be00024080625100c8c8811a63b96c001e0802c57005048819c08000ad0d563081a40803c5b01243886d208018a70d6c2c800c08009251bd734802616f120003011114000040524580066080028708003f1006655002c080026b007b4c800608024bb034ce8805a0e516c001e341ed8001c08003b996eca08002bbbfa400060efbf00052084172500008480600818ba10001ec8002086a853000028803608252f7000224804e08000950538a080160bd48c00560296f800760801d0900081c87400801349030cf48060046654001e14fd2000fa0838bf100047480260800a3d18df608052716c040012080029501bb2880320b080c00ca08016db024ae0802608027350010c4804c0800a63a9e7a48006080096b00c7b08018080824f001980800e,
  0x6c3e00016b4e0f4000608251ff0002e8801a08001a5024ca48004080021d010dac803c080035f0bbb3c800608041ef01a7d8801a0524540012b710d001900809a25002d30846e08026b3061164805608016131758e88048213ec80018080246b00123880120f77fc001c081249700012c80440800dff10fbc4800a080099b00cdb0801e08287590006b4802043c2f4000a0800a9f023be0808c080055103f598806608010c107ea248016c1b870003c08021410882188062075d84002a080011b080015b28c18100040805bf1000588800213f54c00365d39b8001808e1a0d000038805408015651dc69080428bea9c005a081fe4f000388800c080122902a620803c0800b890020a8809a08001a30b9b8c80c63ac4e801200a309802842ba4e00448080052f014550800e08065390005a4800a1435e0001e032934015c080002908002770fcad5003c0802527002c7c80069a38180014080217d0ce6008010,
  0x8583c001808008e106159c802627029000160800107173c1c8002085bd45000080800a39ae24000e0801f1b01d9b0800a080183b15f954800c037e9c00960eb848006c0801bd900432080201a3f6000220802d61001764802c3d0bd4000a080042d0556b080a408743170000e880a204dfa400c405a564001808000fb032d24807208000350ab558806e080178d20593480829f8718007408004ff006dc08130118620010855e69004680800017080033d0a050102300800503077420802abe7b7c00060800acf0b00c0802a080064102e234801e0806a69000af08034046cc8001417e220004608006f70a806c8062020cb0003c08007790e445880300803b2d000448801065c088003c080326f0344a080d24eb7fc004e6aaee000620805cc302c3e4804e01a9c000400815d4900054080420823a5b00009c8068080032943424c807e75e350000401dc880044,
  0x6efc0c003c080062f0c0964801813447400707c626c001e080003b38496080540801cf90031f8809c08007c9076d40803005df60001e0f0354000c08001a30103748012040bd8006e5a064c0048031f2401180801b2f0044ac81ee08000c52553108202080028308006bb008ab500360a6b0000300801ab100cc60809e08007f701b394820e08010690042788168d27d580026080dea700010c802e0801cb70632d08006080116f4885ec80c208001e74b13c080060bd039100000480223163b000740800c5b0027c8800408000e908001bb00f301008c22ed78005408007db08aa40804801de1000043196f80018080723b001bd8803216279c0030156ae4001e3a874800040800de704f050800e080a7fb0015dc806a0809749003a8080da083b3c90006d4802a08029a7017ca8809a8a7f5c006e06edb8008e0810aa5000a8c85900853c2f00025c82b80801d39002abc81440816f390000c48004,
  0x802aeb00074480a8080157d0015e48074c067ac001804817c0046080201114c520802a080194517d6e4809e02abb000240acc6cf000008816808b7a91000088806a0809f23006414802c56170c005e080052965df30809008002ab02a4b0852808018d702a5a080241fcf68000e054bec001e144040001e12533c0030080058f01d254800408001519f210c808caf22e40022080c5db0018c080e608243f500043481b0080023b0882d48096080028d118bb880224135bc003025e7ec004e2f4a68001208000530800059bae035002a080b91d003ed0807202ee240026080059303100081380809199000d10800a080014b4b2c3480140800265008aec80c4080b5df000e4c80ea4bc3a8046a05fac4001048d26c001e0dd928001807c878001e080021d08adbc801a08002a5022448808a3e1a04006a350f40002641a0c4003408802b7000024800e08044db0505108006,
  0x80220f01eec4802a08001a5015de08050119b40005208006550879fc804e08017a50027008128080a5df00031081060800679511e5481a6080058fce81d8866001c61800242aa5d000280800043080008b4fb0010048080acaf000150809c0bb098002a16f5e40026080ba07002858802a8cc51c00161af9e8000808000fb080025103f18900300800de7210388800c7ad37000220c67bc0056078460001e4377f4003a080a4ef0006f0800c10e7f8002c0800139080030101e081000408024cb001878806053f028000e13e664009a19d538016e0806785005afc803e02279000ac0801f9900eb68810ec4e96c00da030778001e0468d4001e08009a310dc9080a008006bb01dd3083140800a9701b3f8807e131b94016c089791b000054802c0800ce52b2c5c80a81551940046080001d080007122ce0100023cf3140052020178001808031910056e8801a54d5a40010,
  0x80602300075080a441c0d802346ed2e0006a09d7ac003608003fb0d4e208044023bb8008e08026c901530c80243db5ac000c082d6a70006cc80782f51ac000c08018710249fc8012080015108003b30327310048080042d14ee60808c041548003a0800305468bc4802c2848ac006008047ed0003348054271db4001c717684003e08f9e00024080004305a488807008063e9000d688024085675f000030805408001a308003370234a9000603c024000c0821e6f00012c80fc0ca80c008a08003c7006c48802c0801d69008f0081000806c83000f0083320827e410000a4836c0800a7b00162480ea0801a11026f3080100291f0001436f838006a082dddf000a148032081a593000370808a170dec003c08095bd000fa4802a080106903a1b080220801d1b04032c800608000970297c0806208011ef013d0c8004ae9294001e4c7028009c3d9800000c0443b8000208001070147f48058,
  0x803fe9004d50805e867bf40056080239500a558801e1faeac006059b6f400640802309002634800e080491901b8188006083c0dd000064801208e5d95000058802a023d5c000c080eb6100533c80527e29e8000e07d434000c08fe807000014806690d5e801ec02dfb00010080019903edf08098c715c00028080026b05b4d080380800c61321800807058f3e000a8022890002a08002816ba594805059f254000a020f58001408001373c65e082e802a310001c5ad8d800b6358eec009c0800a3d04955c828c080015b080044301095d000645f930006008000f10a5f30801a1ae6040058080c8e70001448018c946ec00fc01b63c003202a22000a8b4925000240800511203fd8804608001e70800397015445000c69558c004e09a200d00001880fc08001af165d50802a079b24005c0800d3d10a78c8018080349d00fbb482225861300280,
  0x978278002a5887ac00360800623002c6881080801b0506f6e8808e08004cf13248c808a0803e630003a8801a7c564c007e0813d050016a8801c0801d3f012120803808001e708002ef007ff100580804cfd001f80800c10822800240800409042ea08012d5401402402e9fa401be027b000490080044f845d60800c080095501e25880441535c0002a2b882400280f7f44000e0800373c6fc80801e08023d50008cc801008007ed0ed60c800208bb1a5000020801008009352b8000807a67280c002a0801d1b08b708802a0803f5900315480423a08e0001808053ab002b3080a00804d8d0015f0808a4ac04c0096413790001208a4a9d0000b4805a082388b0001688020cf215800a80770d801020aef7c00a0c24eac02d0390e6404c83d9fa4000208037d5026ad08040080282101b870803e8edce40028080269f0a1a54800c080016113a3dc8012080a5d9007e18802c,
  0x2ccc8007808369910002d8801808057d1000db880b20802a8900a1f4800808b3f9b00001c804208000d302d35080721b251c00cc05ce2402220802c6901ee508042080096b414ecc8054183bcc00ea08006d30e5c708198080000b8035408028080283100ab90801e080009709ea0c800c08043c702508c801a128668002e05a75c00420803ab7002e68804a080173300afc4801c0801795041afc803c05817c004e137298003c033bd0019a0800107194e84803c02e5a4003a0807a11001710808c080308501cc4880603f387800d2080808d00bf5c800a08000590b700080600800067080060704bb41006e0803edb00823c841e080022d00907880244b50a000360812037002f34804a080074f09b0e08028080009505f1308048080002b056400800c0298c8009c647f1000f2042b6c002a57be78002a08006cd2c2114819e708c38007c08000670800185092a31000c0840f4500037880500201c80018,
  0x80151701576080c0080368f00a4608012080152908279c8010961254002408003df007f44800e08234170004b881001251d8000808ace17000068801e2c78e4000c06d024000a080006b08003cb0cf30100200410c0002e080004304fb6c800204b820006408052270061f880480830580062ce889400a063cfcc00cc022d0400e40207fc0080025184001608006f703871882460801ac90064bc84e00801bc5001e548150080041922fd04802a7d06b8004a08001eb0090ac801c080011b080026905d63d000645daa0001a218e0c0006025b20002a12f3ec001c02c5ec00080cac3c002a080389902d23080300a18777000010807008066470002d080440805a0d0010d8802a517084000c44bdec004c08006650033e4809c01b7d400920801183018538804601b9cc0054095aa3500000c803808aafc001c52446c002a0800083073cf88008,
  0x202140008406e8c002e1408b00014051188002a080230300231480ee0804b1301e558806e252104015a0e3088009e08007eb05122c8316083cddf0000c08078a5c270003e080689f00a204801c08330c100069c8060080013701d64c8092025718006408012b308883080da0800eef061b7480d20805b190085888082080518f00114c80020c0890006aa39ddc0054080118300bf9480300803373003c24800803c104000409303010000248074291db4004608017b9013e48802c03f4f0001e745bdc022c3760a4002c0808cab00445480ba02ae9000a007adf000a2404c4c007e0800bfb5dbbb0801808279f50000c080080801271005f5080ae3336f400604499cc00660355b800700800d0f169d58803203b3fc000403435c00540800fa1000f848080285ba400ee01ab68025208002e3080031d00d01503c208161d7001b708018,
  0xa0ae38001808009357e130880300855cc3000048807e3524340090097f5df000024807408034bb0008a4802a08002f90094c080ca0801615011574819acb799801180800dc900247880b008cf71b0000688280080033b1b9498800c08001f301095080080800599086e40807808001e7057cd08010b96a30000806926000f60800c41092bc4800a08085d500d4a080980800dfd0b0b308064080008308001330c6b890020614e48000a7564a4004807ff8c005408007d31970c48056dad5f0001c04f578023c0808d01002ec08018086c50003c347de8006a098b1bf00000c81280800139080029502b96d00de080b40b008d9882da092b7400200800a67006f1c803a08016af040ef08024080009708003b3036af9001408004fd0bdd608010080b983001d40815808005ad318730802808001af615840802c08cb0e100003880ac08004e135d7b080861e8a94000431b81c006e0800d8d1cfea080100802fdd00318080200376400022,
  0x801d87020024802208192af002100801e79ca1c0042084fa1b0000c08006080130d031b3c804808006f16ad7248008238fac0076083af510000488042a9674c000e08c70d500003880520804b770007bc80142530dc0016712650001408001b10436d88034080d247000a80805415e8f800060800cfb00213c8008080021d0175f4800ab06a18009606b1b400c80814d730014cc82b205af580010080015d1d0928804808000b502e7e88008055a38002a080038b0bfc0c8054586fac002208012d1008d4880361745ac001a0a2d88002205e4940042d020600042080a1c300033c81400800679010d8c830cbc218c001208000c12001a0803a02135400681a9b6c004c0800eb72fd12c813408004c108006530049b500840b3e84002808005d1022c2c803c080035b01b51c801411e504004016941c00320ec440002808008ad022c5080126753240012,
  0x80010701f26c801808000e5128e74803c0800c612901b4801eab17a000080216b00016782d0c003e0204f80424080050b0231608008080052f01c850800608006a31d5d0c80dc080041b0ded44800c08030b9000834811a0e07c0000802cab0001e07475c0040087b9e3000024800e0db848000a0804dc901479c801a05a430001c1648c800920e76dc0424314ba4002acffdc80002080061102689c802a0801ec5000d40801c08000a34b460880060800fd326f61c801e0800517b382c0805c080191b065108803412bca0004e0800e170125348014080155f0163648028040164002c912ba400542e55ec000a080303b062f288006ad274c0072080c6b30001c8801a08044f9000d94805a09a424100002083480801e3d0058f0800a08001f70189cc80322190b8003653bc3c00ac08053410005dc802c08004bd03436c8094570ccc00c8bd839c0480,
  0x1c52cc008a0d3e2800220800ce33ef76c801e0800059072af8804a0805815010394803404a48400e6022c400004080cf79000eb8801e2de06400240806b4101dc7c8030080064100bb74802a08003fd267000800c01eb5800120801d7d024f548044add4c4002808013f3212de48054081052300195c801e0800aab1030f8803e27e4a4001802e4a40022067698001e080575f00a9a4806c031ac4001e0808fb3000bb8802c0800eef352b10802208003ad099b7c800603612000140800b990026d88042894d4c001c080158f18a5848020080f35b001cac8084080004746b104803409444c02fc70078c01606ab42c032c080997d002d04804606ff30004e0802d1f007a94804829256c00480b02ec007408001df0178f4801e035930001c080114500d128800615114c001a9a3dc8001208003a9003d24802236fa50003c0800fa7020e0880ba,
  0x20741c014a60d630010616359c0012080101f0060c0803075bca0000e14cc2c001017b59c003201fcc0001e08014b7005294804808dc53100004c800c02084c0022080b6d700037880fc39a9e0007808000c1074e50801e08037a900cbac80080800223084cbc80420d8fa0000a080032900867c801208b4ad5000018800808000175f13388054455410002808011ef001920806e11a8e4003a144e100368114f8001f80800b9b011c9081da03592c003a3e4c480036080001709b7848030080b3ed004e3c804e7d8200002a2fe9a4006e08001af1fd0508012084564d000154801e0800cb9037ff08034106f38001a1bac0c0078080283d0cbf24806a0800745003330803c080259d003e88801a080132d07509480340800b4700d92c800827446c008ac72488019208000ef03aafc800a08003c701b4e0831ecee374005c08111fb0001048408,
  0x8003970f39b0802802e7400060137a000012816f0c03660800265036ed0801a30b62c004c0800515080071f003e4d0014087f9f100003480541bf19c00ba080059f00ec00805405dc38000a04ac340002080021d080030100a641005490c628001e280acc000408026270c1824808664e0f8006608001b702a794804008648830000e4804a0800511027208802a7267dc00400216b4000e1c65e800061368c4003c081a02300064480460801bc50337c8803e03a264000c08053f500253c806a04a400001e8fa48c00140829b550002fc807808a7cd500007c804c0838cfb0001bc802c4834b400040801b2f00672c803e08384c50000f880540a2770005489bbe8000608c3cd700005c80ac0796bc003627b148002608eec9f00001c8030080015106b65c80a208003d1006cb8804c49ad30010e0806bbd000b648032080901700095082fa24357403cc,
  0x80010f923730806e17e25c000c38e34c0154085472100024c80aa080004f3c598080dc08007d3007278826c1ca710007c080059f00a218800c08315670005a0803e0502f4003a080f4a300663080201357d0001e407924007608008bf0abc48802608040bd02d73c802a085fcf500011880ac08000494f09508026080a28900094c80640816fa500030c80660f0b700012a8d89c001404469c006408041ef0003fc80aa0f2378003c0d241000820802e9300120c82886878dc00320a733800640e1ab0000c0800e9511a5588012068f1c00a21ea7d003ae082946b0000fc80961b319800080806713014848802a09aafc00300482ec00a008009f740f7f4806c08005110dd13c803e0805551003610801c486d38001808005f3002958803e02639c006c0622ac00880879fd9000024802c080112701276c804814a75400243f8b940012,
  0x5a4e800280806bdb007428802c08003a901dbd08004080c6eb0001388060036558002a080543501622480189552e40006081ec590001688030067d8800141259f00118761d000006080016f81515480247047840026082a6000180992bb7000010803408003374ab038804e084c72d00024c80440806c59019dd480120800eb9061780807074b620000c0800bcf035478803e0c90b77000004807608031670034e081fa08003df0cc97c80fc08001fd33cafc80fc0f7204050808403cf0001a48014676024000408028d9002ff48050cbce3c0058080da8d0012548006085b1390000608038776bf0003c49b09800220aa5740048080065b12663c8012039840001808003294d1d50804803ea0000869bc02c009c0c8cd6d0000048036080041900403080340800ce31b65e8800c080040f3cb9d084040390080034081f861000ea080320800905c2fe6c801208069a30015b88034,
  0x8413e1000208801808075d900e488800ac566f4002460f5f400121ca838000202fb84004608587bd000258800c080215f016a4080aa08bb04002808002a10079bc801a06df1800d6bb01f401f2b850d80002d4b0e4005a0931a000a60800cfb00315c812853a514005ebdb86800feb403a4002a0808077008d38803606c65c002a080146f0142a8802808083530008e880bc2807b0005a269c2c0024058364003a2c5800002601a644004e37c1d800b8019db800062c9fdc006e080018d027940800c08028070a2148803408292550006c0802008001c90364008010620ca000801a8ee002820801c130009748460115b8400080b2bbc0010082df6500018c800808041bf0054f480520800241025cf880260801d23001244801e08010390017508064082383f000be8800208052150005fc802806f4a4006e,
  0x802b2700280880563458cc0024080017b99ac3c805e0bc298006e0c6464001008192e5000564813838c7fc01aa08003c708004d5010e1901ce0800e8701926c804e080114717da20803808031a906d570805408238690000688082ae573c000c01e12c00680800b8923315c800601f310001e08008330b9fb4801ead91980004072390002c086b4800420cce2f900000481a8080ac3900294c82fc08046b1005aac821a063ee800e008371410001a8826835b5d800662f04fc0008a610bc00520827bb3000108801e0351cc000805f794003001a6ec000a0800209050448800614befc001a08009770079188028080157d0b2cc8807a08041cb0026bc80240807d4000401e53400ce080121f0048288100042f78017008439e1000428801e08003711095f48016040ad000d8021fc0036010bd8003d40dade8003606b30c002a,
  0x8226b70002588018086a96f000048800e0803ea1017254800402472c005a08002330093608006024ce4001808005db007a648006083ed7f0000d8802a0805b8700495c80547f38e4001a1b94780034236ac000020acc3400101bd9ec0036080082102673080381c19c000de3903c4001c08008232d369c809608001f31a2f2080120801ae3002afc8066082334b0011d080960c0abc03ae080427d0031c882a808001b1123bc880de08001c915012480120805dc7011f38804801cac8000411cee000141021480022080448300168c800c0801d3900f09c809c0cf2c4001e49798800540806c9b00024080784954b0004a0814441002dc4808e0d30e000c8080042d003a7080160802717000dec801408035ef069a1c80a20800a6f002f48825608004c7012504801e0815a1f000f30809802ff60001e083ea1d0005bc80460808e63000d38801a08002cf0061e4800c080160914ab8480e2,
  0x8002c505219c8078090216900004c806c08000fb9f91c480340801253002acc80081d671c013e080129703f08080ea03192400c60808369001ea08004080020b0a3b48801e4f09a4005408017a5003c6c80e60301480040080546d0033a880240800aa9008b2084e2240efc001e08003010051208006080c59f004bd48010080144d1adbdc8062080029506e8d080040800d8d075498800208099cb00253480040802f810005c480cc080337f001ee48048081eb150007ec807805e50c001233bca0033608b8b2f0000548018080067f01410c8002049340001e09d42c004608007c91a9f28800c080079d0290a0806231fde40036080062b03563080180802831011780804c0801525000cd8801408001f701e0408018080007f053a50806408002ef21c0a880180824b1d0006a8800808023f90016a8840808014cb000bf8861e4e214c002e019860002c03915800060834e410000bc802e0806d7f011760802001ffa0001c,
  0x56304005a0843e23000108802c08028df0b7640803408003f1134f88807e7b384c00181d474400141f820c00120806ff1002660800a080004712668482220b518801b00801e4d0d0f98806603adc40008b7864400540274f4001e080028d0158188082080093500c7448648081ce19000084802a08000470907808026084246f00019c8030080371b000eec800a080002508001cf28e9c1000e08006c5003e7480601bbc8c003a080031d0114f0803e0832f9f000514800c0c7dbab0000048024085254700025c80040800fe9003d8c800208113db0015c880103f3d3800906463f8004a544dfc002a01c2a000188621f000582c418000e6ac483c006c0848c05000104809a080bea9000588845c08001af01bd50800208005cb4fe3ec8060dbac3c0010080018d08001f700a8550006507300002a08043e70121a480bc0e9aac00a0ce034c000e0250b800362645d40018,
  0x8000e30109688006521c3400200800089518ac480285a594c000806c52400280f363c0072080026b00cd08804e08072e30101948206080094d07a9c0817803f990027c0800f594f4778800c08010b136a8c080080800d55001630802208005db0026dc800808193fd0020cc802a4c8f08000408028c1059e808042054e040008080c45500455c807802b1e400160801f97004230804e01ff8c000608a1e970000488020205cd8005408762b3000040802e08000df08000fb0149c540c801b29c022002226c00c802c6e4012c09886c001208029d7001168801008000b31301e8803e0800aab015eb480c62154a0005a08054e9000824805a09d2beb00000880c486ffd0014602eb9402640832953000074804c05a9e400187b19a40012198570001e08001eb00d854804e08034c9009d3880203cb248007c080098fabd3208096080283f0009b48038080179b0090c4801c,
  0x6503400840800287018894801808491f9000204805a0807d770002108006029b44001e080a673002c88811008012230014f880460800cfb005bbc801208000fb5386f88054080260f012e708050197f9002a40800b2d2ef518808a0801e0b157dac800606e8f8001808080a5001e488020056f680052081370b001d64809849b47c003608023450047f880220800265007e9c804e0808851001068801408026dd000cd0802808001510bc70080487542f0006208007c9173af481200800e875906cc80280a8bf40110067f84032843de8c002005a08c001608008150276c0803c08009ef04c4e88038080052990f7d880180f2ba80030080e6830002a880360806ac100113c803a0c84180002080063d15c5b480040dcc7400780a84a40048021ad4005a2133d80068326c1800285337a8008c08004cd0ab7d0818a11595c025402cef4001e084f2cb0000388058,
  0x80050900ef6c8048080146b0259f4814a02ffa8003ac9a77c005a2688f000e608008e915c7f4802208000830341408078084d63f000090805c08025b1003f08806a080922f000654801e24b2380258037488001408068e100faf08096080189b00094c800a0fb8b00054a0db9800245ae880002a080159709c8ac804e08130cf00267082a60800a39041d6c805459c2a400029be1a8005ad2d24c003610af380064331650005c0784d8004e080946d0001dc80060800bb7036f5080400800b8d001e3080d80801c2b0028e080e00800755002420800608e445b00003482da080011b022f20800e4b031400c00800101089cec802a088e700010080048109c870800c0326b8006c08003f502b56080ce90d18c024c0e02c4010e0801b6b012ef0808a080026510d7f48076080cdd3000d50809608066c500a6ec804a0823e670000b0801608000ad284d2480500d3bac0004,
  0x2b5e000060800b6503676c803008038d500de34802e083aa83000048803808002b31d90d8801204636c002e08050a100a18880242d22200026078554000a080021d08004bd00aec1024e02d3c4003a195a50001297ff8c001408c7d1500007480ac080013d032244809e08008bf5e5490800a080134500492c801a028d7800043cc000009c0c1758000807b4d800700901edf000018806e0bc84c005a66171800400800151080017f0108190090bdd2a800602328a80182130bf400227a5f2000060817ae900018c8008080006d080015102306d0058080e383003534804a08c240007c02eb1800b60800d2100975483cc053ca402b80206b40034080011b260afc800c0800eb7003384801207fe9000360821e9300048c802c0800c11915824804c27fe1c002408011450e048480264ee840006408006d915b778800e049edc003a08005290042188026,
  0x75b400006080060d158ba480180807a59000c0c80560800409008df88070080010f08001512028a900140801709006a908016080006d02283c80020800a9f772fa0802e081ac1d00099c8020191ee40010095c81b00000c80560800c890031a88036080969d00e53480100804bad00c3e4801a080078d091168801e080130d002a1c80b408042890465dc808408012fd2d5434809c419e6c009a080d17d000ae08008080386f03aed0800408028f70266b8806e2fd2b401500804609003df482f2c00d9800c80800cb5004108801c08007db2416e0801a080a22f0009348016080011b3bb1408090ac566000420801d23021f84801208015cd00352880680809d610090b881540809b8d00018081927f0be400242c649c002c08130690008bc8018028fc400d20434f80006080733d00c66481200837f7f000224801208033eb000a288004316fb000060cdd34000e04f688002e0800907a58d54808a0800c95249fd88066020d3c06b6,
  0x665fc800647a83e0001e08086b30016d4802408065a1024354801e08002b300a020801808e0500024905298007e080003511d474800e08015d70069d08040026010001460030800420521ec00065be8480016080008b01fb9c803e0832d000600807a23012a7080940800f4300448880900f29e8036609ed2a300000c80600800823001df48018068ebc03124b307802521a379c006608133d300022880260800b574ec95c803408013d900384c80323f2080001211f32c003c770cbc00426b8f6000280800373032250804a3cbe5400101225a400140db4240072099965b00001080120800125042fa4801601ad00002606967c003c5829ec0094080135d000c84800c08002b30065048036ae0630001a0801b9103f494809a24631800f0080814300391882b8080013d8a38888002080008338b934874a9fe8c00040,
  0x1de4400083bd4540004080f0bb00383480b008006fda3f4bc8082080110b02f9b88054080009707c80080260801541004174802a08081df0003a0801c0800eed0080b88254080370700088081540b4648002c086a5670000808070081064500036082d00800b3f00630081bc0825ea70000a8800208013bb07655c800c0466e4002a08005f300ec78801e04585400b408350a5000364801008082f100218480020800b65aea3f080163f0aa4003c1674540078333b040018080079f007ac4802a081d143000bb8803008009350048488078025c0800748c6b0000180800a970a367080240804eaf013ac88030081792d0001e8802a091d33b00002c8030080a21300540482dc06253c07203f40ac0006084883f0002b080100800a7f0ee4d0802008000e309a430800a080269b0c245480120801a05001f6880020803e770008ec80700db624003608019db0068e8800603dd7c001e0921c000240801bd7008b388008,
  0x8008ef3797f48008083ded30004348042305b280096db2b34001205ea98001009cbb5300001880500806da50013e88138080018d1ad7b8824c0804f6703bc2081b00801da501d380823408122350008088004080018d080033500c931004808002f9629580801e08005d50ebf1480123989a0000c064668006651b0dc0096225a50014c0838b1900045880d60800a3100a22480c20801ad7006238804608004eb032ebc803008002811ff55480c008003cb2f2f8c80440803afd04cf04800c080430f001f6c805a080d715003ba8803a02f094004490e1ac00160823b850001e080aa08000612204fc8478081ab8b0018fc806807598c000402154c004e0293880026025e1400ba08016750181a880063de4c400ac08007b512db24818c0334a401080864c2d0001d480121b325800260cb6ce5000004801e08009c714d590801e08007cd19388c8072081aa4d000c1080a20b62340006043e40008e,
  0xfd570001c080151f01cd58803e0806943002ecc808a0a0ae8300000880104770a8003608043cf00081c80420823b7b0001f8800608375e5000474800808000650c348480423c545800400b9fe8000609eeedb00000c800608202af0003c0802650c7140028035454002a0807075002c10801e081fd6900021c80780803899000a1480903539f400800803191001294804608f6ae700001884a4193e3001680800b7b002b2080086fcbf000461e267c007e0801183037bd8804a0802aeb0181f480400982b8100000c8002171fd0012cdbc1480060080156502d488804e0826087000074802801a9c4000e08021950033d08010032a90005c09b5280090080b01b002ea8802e0801c81004344803008002ab00638480420807ef1013248803208017b905d02c801e08001a30109e8805a2a83ec002208348ef0000c080b00800b57185320801e0c047c700000480240800eed1119bc8012080020b00a0488016,
  0x8000951c612080820804e9b00051c801a0807b5500965880ba041714002e08957d300007880481eefe8000c02f7300038082c78f0005008016206544001e24049800da080002b0fa06481420801ec50976e08456084851d0002648114032b74001a0a75cc5000008804008030e5000c4880380801b310014188036080d84d00037480ae0800a85252220803c080093500a7c8800c09e7cd90000108082080647500689480b0a6d704005a08701050000c8801e03299c0022b2a9e80006435d8c0008082d4e1000074803c080078b916744802a1786300004040158002608615b300013480420802b69052388801857c0c800060543a400d2080130d31f5f8807e080758b001534805a0804505004708818408001bb1f19a0806c0809efb00acf8806210096c001679f248000c045fc0001a0804177001f9c824008002ab112d8c83a80800b8d38f9b481d402a8bc005405ffec004e,
  0x4a94bc004608126ef0027d8806e0806f9d00035c803c4cac5c00400221ac00900803fdd0049a4830e0801b05017d68818608b48403f0744844004c08001010bffdc8006038568000e080403f00059c804008000f1018d748018581db400505f1d94000c080748d000344800408afb4002a37624800a80806cfd0004988056afc69c003a21c408001e02de9400264112c0001c08a4b7500004880020804f630150f48136819318019a0808ec700062c820808006b9038ff4801e0802531083dd885de0266b4000abd61c8000609cdbc000ea6bf20002a08003d11f00ac8042080625f0008988012082bcc100019c802476e64c00040800db7001b24800669e2c800540800d01061aa0800e080035900cf5c802a2498f0003a081b5570003e480303d64f40084080011b425fac808008022ed006b448048282df4006c01c3f40066,
  0x325d4004408003f5007eac800a02923800600d5618002c0800e6b637ca081d80811fff00033080300c1ef0006602480400240801cc901faf4836e033620016e01cdbc01da08038dd0071b080dc0849933000378800e080022350cc2c800a0484380002080119b008d7480360800e8f006c8880880800aab006be8807808007791ad168801a0599d40022179c4000620f956c006a72b598002c42845000160802cef0054fc801808b00a100006c802408000f1069bdc8006150ae00008080025100ee3080220367ec00120802a970551b8803e6db214003408452030004a483f05c80d404bc0e59a40008024bb4000a08032cf001ed8805609431c000a080526d008178802cd37c3000663a9ba400600800971c578e4804e0808285000ae8800408004550054008030342060002a0804ee9005e8c8006039cc000387de5d00006,
  0x8007570021dc801208002870b3df8806c8cb5a00064041178007e080006b0800101031675001a0803ea1008e5880043a182000b00801b370d1d8080c0050b0001b005ace00324080035b0060288004426630000c0807bf1000b58803602436c00062a4d40002408004fd007a5880020806f65006d04802a08b5c5b0000208054d9c618002a0dd464001608005ab00400880240800ed103bf70800cba51a800800801ead00884880f408000b596c09080c008000610ddf7081209c255001b808003ad066c808052060bc400ec30f73c002a080166d03f1d083f00228d0001c02e968001e0808bd900dadc804ab97ad800d8080002f0694b8805a0bb4a6d00000480161006f800265312ec000408000c102bcbc8008080269b0089bc803a0809af300042080200804ffd000be080ee5d303c000208037c9008fc080b808006a13bc910807e08079d5000ec48066100010d07af88811a,
  0x8021b5001d8c8012080259307e388800403300000321612040028080039700c414805008009c7101ce4805a1f63d800d01c31880380082afb3000608806a0800199010254807e080ff7f0015188002080014b01522480700c503400c21390a0003c080392f000658800a0800313008c7c80740800cf703dd84801208005d5004bf883fa08006470535d4801e6b7768004a0803001086f44801c021654006612d1400104080be930017a8801c08020e3009480802646ba7c001e0b0ba80028080003b1043e88072032664003805ce040016089cfb5000018802608000ad080013d01bb0d019e080a40f00196082f216fa040074080061103383c804605b5a801446708c000360870c6100002480240f2a8400027d9fd800820800b1105f334809e14ae78019c08005fb00c210804e080539f00036c80240444540044080020956fcec807e0803f37041158802208001eb075f9c8104,
  0xaeb000070080068501b060824e0800da30032fc80b401f01c00880804325000774800e0842deb0002b0800c19e5c80010365cb8008c08000c10362e0808203069c003682f2900036080092b004584809803279400b20a01d001620801bf7000aa4834408029750696d4800c09167c001e03e3f0003c019a78000408001a30c5730800694b27c004408001370e132c802865b8cc016e080055d003ab080180586e000601138e00330299a00000ea8268c0024233d7c006c022cac00066add68005a080064906365c80060802a1d004178801e080451300080c80900800a9333cf748064209cc4005008006fb011a4c807608012b312f8588008123b08003c080016170ea40801e06a16c0028082adc016852865401eea62cb8014e0803df300131480720827db1000288801412b660000647eb1c0054,
  0x8026690006608006080017b00a4c48030081fac50003e4802a0804b0d028e6080140803fdd011008806c08173a7000160808208008f500699c80181006d4008a0212280014080064906b21080660b8c4c00e20801d7116fb60802a0800de70021848008034994002e0800581016ce080ba283c1400540800e71002ebc800808008691852c481780802a6d00069c800e080119b003e18801e0cc3cfd000004824a27e988004204755c00742c86fc01620800167160808c25e08005fb0af06480301b478c000a148ed8000cb785e0009608008bd0060cc808c0804717000c94805e958560000e081095b00065c803401e7bc01b00801517156474800208001a5011b7880180801237160da880100800bb9008b98808a080264b048cfc80120800065080025710b7b1008408cb3800f2080035508003d701bca50100089521500003c806669c3a8005a9bd9fc000c0f444c004408fc58100002c8010b0850c0002,
  0x809c65000c188216080007f080025f1b159d003e08a140003010a260001e0507ac000608082f1000d888006080042703919480060800e4b0019008064080193308b4e8804e081db25000a2c800e0800a93001880801e080934300019c801e0803a870045088070124fc8000801cb0800060804a5d0008e48034034314001e03c618004e1cc98c027853d91407147f84cc000a20ece00026080006b05927c80465f50c800480830409000a3880020800bb700182c80060e70b8001808040b7005098801c16d7c0004457b138000c080143b000ce0801c080160f01df8880aa02d5b4000a080003d055c8080300829a37000060803c035fb8001a0808da700038c801835234c007c080144501224c80120800cc70304f8802a0270cc00420821ab7000270801e645894001e111ac8003c0801357020ca0818208061b500032c85ee080e0e3002980805a6158ec0016,
  0xbd5bf8000834fd780058839388012e0673f400640801d09002b5c804a0a0930003c02396800fa08877c00320800481005ec080120801091001f9480e205f9e8006e080121f08d6d4803c0806a4b002cbc800a0803235016a70800e080100f09a3dc8190040b5401d6080110b075d48814808ac46b000078802c0805a3b0003a081620803aeb056f9c80fc531fc40022080741b007020808a080095f0e7984809e0edcb000a20800191066f5c8010080006d9acbfc80361aca00002a2ac93c00b40805f9900048c8120080345701697480265eb9880048075cc800ba0871d9b00005c800a08109b7001da080b4092e080048085b39d0002588050080089b01ce58805808013af37bd6884bc080065b5afd2080081d99b000340803209004b788020080059f0033988030100002bc7fbc8809a08a246f0000e48030080067f083094801a080109d003800800c081070b003638806403a3e0015c,
  0x80285d021cc0807e080146b05e3bc801e024a68006e020a440018080098f00536c805e0d464000246dc938001e16e774004e0801e07006a2081d6c68d8c01241cb9b4019a13e6b803ca29d1d400380989a400120801a5101e290803c080201d000ef880360732f400b208019a300421880a80ceef8003c0854b3f0000c0803c08091f9002c2880180df848003807e788005408018e5007180803a110bd40014084b841000064801208001eb00c5c0800a10680c0002085606f0002f88030082c6b7000128808e080585d000474806671d120000601ba5c045c0800b1113a154800e08025cf00e080802a088b1c001203f8980042040ad4004c083e78f00003c82fc083460d000344810008fcdc01e0081fe4f0000b480200fff34003c0800557013e64809c0456940004080161302d41480120800f6b108498802601bb740022,
  0x812f91000cb88024188cc000243e31c8003a04cee40138141da401aa08000f1079a40803208004e101749481600801cf300224480620800a3d0301d880120d517c00f6bd98380252094c1bf0000348046022368002c221a4000c60801ead001f7c80821c22d0012e08019c70262ac800a8d084000064993a4001410f2f4000c08019cf00260c803a080095f301f80802408006551617488092ab31b400c67c664800280f487800383d97c8006a07425c017420d2f402241617dc003406c1440014080089f0c4064804c080103906ecf480020802d4d02e0b880365e014401662315a0030e0826dd90001fc824c2e4b3c000a1471c800320b3c8c0024090ab4002eab6510005a095b28b00000c80320a7b81900000880100800049080015b8ee1f900125a4e9c006808012af00af24804808043af005f6c800a,
  0x80d77b00013c80be080011900f648806e02f3cc002a8199580084473540010c0db49801f2080ca37004b0c803c0827e9b00053480060803161054b4080180222f0002008059ed02f9908018080033501142081260306dc001609fee8034210a6ac00c808019a3000c6482c404205c002e08013490063f080320800097051404802e085a10002c0247b800100801241041bc88056080c46f00161c801c2d7af4004a029f00002e080109101620c80023e93600058546930001a080a7930031948018023efc01cc098b97b00000c80aa084d1d10000e080060805a1700a7b4802e082718d00016880a8080097708c298800e0800061080007104339d00424d649800422b7c54004e080153d046148806608024bb0324ac800a6972180032080664d00f3dc8028080161526e194803808031c70081c48036836258003a026de400669fb86800a408004bd01c5d08054,
  0x800ac106ece4804675abc0012008003771152008002a8a37c006c05abb4001082cb24001e0a6f3800545a30600032042074006067232c0006080062b3222b080b2241f8c00b608002d7182ea083600803833026e60838a08045bb00033480180863bab00002c803609cdf0008e1145f4006c0800305599d6c802408009ad04953c8008297d4c0006047758002ab5ac84001202ca200004080161b0161b880b603098c0018cb8174007803f4cc00160800097025da080a8080174121e6d080740803a6d000bd8808808016eb0055c880360fb6dc003c08004c103ab6c801808022730044f4801477a35c00700802359122424804e029520003c0804d8d000498808c080055d1c4590822c06f04801143bae700054080074f3a0f088036080577d000f24801e080011b38d6c08050080e3c90001a080460cd86c000e029e480042,
  0x811ce900030c8018098603100000c805a04f518002c449cc0000a08008db0980dc80140803ae5006044800ac53d900048045ba0001808015490016b0809c08334ed0008e8804e080da230057fc805006d2ec006a0809d27004458804a90a99c002808002a5093bf4801acfa6f0001e0c101c002e0800b3f3f4c38800c080c5410070e080060556bc0032080020b00c5508070080041b039d50803c08021af001e78800c08000b508000bf0153c1013401ad380028080022d666c7880480f20b800f01bccd8002a0801a69006eac8626333478001e08122d50003bc800608f72d7000010802802d060001a082378300008c80dc080a7b1000a14803e0ab3f8001e0800337a3c3b4807e04a3c000cc0800d2b0c25a88006ab2d5c001018786c0012080037105bc6880060802063034f14800e01db70002808001f70167a0800c085f1d70000488038082c3090000c88076080782b00159c8110,
  0x2db34003c084e9400740806b0f011104821c86a9bc002e05068800c61615a4000208007eb0eb9a880a80aaaf800340cf000001e0266dc00080800b3f06a0c4806a01c9e0005a080f9fd0003cc802a0800ddb007698808a0e29bc00540818d8b0007ec80029e03c800100ac0f80048080c7f900037880a80800fb5001ab88036080014b08001fd01d97d007e08000e33f7230806c08004c718cee8805a021bdc002c5a1ce4034e186310005e08093ef000c9c80420807603000b10804808000592455e08014080059900f66880402b14a800240284100012080dde9000d14800c0601440018080417b01530c801808020b90efbbc801448238400700800bc31fac3480320800815046f288276080257302074c832408338f900007481aa02eea0001c081f943000198801e08020510667d4805006b2f4001e08026c90006108036085a6c00647cc7dc0030,
  0x266a400e208001f300bda88014080069d004720803408001a307a238817608c2eeb00002c80e20602e807100802653000a88800a08148c30007d480200800125a55384801609a698001e0b571c008a08023c901fe7880025366e4001e17e168000c0800de50070c08004098e6f50000188018088681b00004880300800095034f08801411620000120804553000b448052080a24d00a668802c4b002000ae08022b700397c8054080101f0015ec802801ec3c00d20815d45000318804408077ad00e920802808003a106ff908048532980000247edb40036080139f002b90800c080d27f00057880840800d3d4ba7f0802e071934000e0800c7748fa78803008043e1004df88028080361100241881bc081fc09000090802608000c7456b1480a04eb5bc006217cf0001f20801d7d0009d4800415c1d4002408001df08c814807a140cf8005a186adc016208002e30697a0828808001513446b0800a,
  0x3bfcc0076491a0000984715f0011e080026b0f5d0c80c00800f4750e9bc8156051bb802ca0b65d40294080074b0049a480067d7ea0006808001a5607e1080060800be9002bc4804608009fd00c1c8801202e14c000289f4d000721a498c0018080c4a500548c80766584700050085b89b000050804e082c9ad0002ec800408009e302cc4c805008008f900217c801c0801f39000f3c800208010f30043f0806408111290001f8802008001bb085e68827606f50c038a080002b08000490be3e900a8020e88002e08032d100953481280825fd900107c8016019ec0001a0309dc00220800161080038b00abd90038410a08014a0803f3d0016cc806a08001b7177630800e1237540004024984006c14b73400a80376bc0066080021d0dbdf880669ac80c00440843e670000dc804608001253ee8d88020b82178002e732cb400240255840038080240b00094c800c,
  0x889ba500007880140800e574d6a20800402a348002c7e24400088080062f0145b0802408011151eca08803e025ce400120c50f8005e08011fb0c68c4803206f81800580ea46800244f6110002c081b3d9000218805a073aec001e0805707001bc880c420106000380802d4906047080c6057cf4001208035dd00adc080a2081a8e10001348030c354c400520ee66800420804f6d0005948038080023301399480d0080366d0005c4800c01e144037a08000473e86a8813c0349e004c4045cb8001c080009780ec208002080364d0033048016080016f0240f0800808001c98882e0802a080ac370003dc80100800161083244800c0d9fbc008008028510015bc80a6036b88001a080863f0040c480281386fc003c04c6bc002c080080f04d72c8040bd7b0c000e428c78002e080491f011034800e080040933682080b414198800120800aab0134848054,
  0x3ed6800420800455004aec802a12b5c000422249a403360804b2500037081080480400046081b8a70003cc801808aa467000054803c7a082c009673e1200014087583f0001288040080070901828880d82dd758007408082150012e0802408008f90199d880160a991cb00000c801215a158002c082494f0006708022a1a534000e08008ad003eb08048083adab00004080720800cc700426480d875b2cc01a208953b90000488308080095f009758817e02ea7c003c080152b001c5c804808001a5008874805c0801d5307ede4808885f05c020c0956ae10000348024a591dc001c08dab2d000024802008006f104d47c800a080028d080038f005821003c080158f00b478800208008c303452c800c2c94140006022100001608000c5040c8c809608002dd08003ad00544900ba08000a3026c7c80c84f30840034c4ff2c000c0cfa5c003207c1c0058c08327dd000318800607aff4002a,
  0x8001d300e64c82ae08034af0522e08064080393d000d3880380dc168004601da9c000204eff800240219b0001008000c57098308042080164f01a874806e09d3f0005a0a0c6c0016082487b000090803e13dffc00e4080d5fb000124800a0805c29000a3880421f7d6c00542a503400060800107010b608032080b6a5002414814408037df00055c81fc0801acf020db4815897585c011e0800e950031b080ae086771100006c836e08003a9042188804c187380000c084d3510002588018080bd61005ad8800e0801381002374800c0370dc0028080166f072f9c804a08046010021e08024080001f0e3fa8801c080abf5002ca080380ee690001c08147190001f88132080018d092814802a08000b520ae40803c0801733276258800c093150003e08056150002a4801808033250070cc814a080605f00043081960ff594014a08016191ec0f0800e08012730041d4805ed6da4800021992bc001e,
  0x80fccd004ea8807a06a8ec0048ac89f400461b4a88005008000ad08acf8801008078250008588002043f6c004008001d301bb1c8006082d2470005288080085a38002a01dd4400300800d0f329c8481620800f6700c8c0801c94e2880018bd4b18004eacfb24002a092c88005a0817fcb000b34801e0800175038e38802607422401cea2fd10026a078ac4029a0897b800ac0801c2b0078f08018080065bbf730080440804c550013a8811408001a33113b0802e081143d00018c80302b9fa4002a080689f0006c0802c0800f0b07d7b8801e080590300028480524e5d1800140ea1a0000c080f02f0001d88010583458002408002ab08005d100c1e1001e0800f6b0476dc8042080033596096080660802bcd01ad84803c031e3c0006080094f5ffa908020080008b0c431084a80800517003cc0804e083cc2300003c806808006830095548040080529301db448054037fbc00d8,
  0x5d7110002608017b920a28480282bea2c001408432c00100800f2900b06480180857d150000fc80980800cfb09103481a80d79f40090089356f00006c8030080137b00288c8012030a08000c080001713bd20800e0800f47003e3c80600666d402fa0b629002d00803edb0089908192080215f058754801c08023f3000864800c21d1ac00427f15980068080c5ef000308804c0801c330d6fb080441e4708000a032274000e08006c53c3038803408001a337fad0802c74b38800540210b000340d6f680054082bef10002a080360a8e43f00000c805a1b1080003008410b10001e08012561c6c007208017cb0d9938802a1de02c00c2080189d03d94082f4080125f06c21881720800233013c74803009f9e4007e080345708cc8880060803cbf000bdc8060080013300e934811a080221b01ef18819808000ef0800167013f390044dae7e0000c0973203000028803c08004270142d0801c,
  0x8204d9000138801e0800e9505f79c80064ae140002a08000c508002bd0302dd03d201f45803ba081421900033c8008080092303244c800c0807bfd0004948016411a800014796df80060a0e5d8004608001673ea24c8002080c763000c3880b208003f5006aa481520f0800007c47908800020803af300d01c8064097e24005436fe04002c1c8afc0034096bdc006208005ad198dd0804608001eb00e1e4801a05a89000100800ce5002f108032080d60f00065c801008003b316f22480200bcca4003a080002b20ce988122072ac402522be95000e49bbfd804e06f79a8004611349c002c081736b0000c48076080253d0019f880120344f400084737ec0048080f3190006a4805a0800679002e4080720803a8705011c802e0801445347100800c60f318006e0800139080026b0395fd000a058308000608122350010ec803c082aab5000624802a08010f30049208018,
  0x2164800780816d170000d8803208034f1013dcc801c1543a4002a080036d00d398803202f3ec001208003d708003df00734100640808281000ee8801e310674000c02ec14002401a07c006e08000b56a0180801c261108003ebcbde400c61c43c0008407311801fe0271b4013e08010fd0b83c082580801a890058f082a00800a6f572290804002edd00008080bb6d002fc0801c85d1a800300896a1f00001880020801697079fcc801c08001c908007bb00b0dd003638cd00001e0800059080019903596500d203cde0003c080682d00e388804408005f30650e0805408015250234c8800aa44ccc006008002390dbb64805a08001cd08003590460510108080da0f0007e080e4092148005608011e702431c802408104290001dc808a2935f0002e0802c2f00276c80ba080064d2c96408026ca219c004206ad300028198720005c0801a7d000b18801c0801145079710800c082ed5d0007f88048,
  0x8009f71793e8801e0841ce700027c8014080b729001f6c80ba7e3280007e1dfe3400460808891000708807205a48c001e7ceaf800125770d4003008058f900030c800216ed9000645943a8010a3bf55400ae08023ad0126088666061e7c00d608011d103c1208024083839f00007880540800337008eb08012080136d052d4c8066081ffcf0006c0801e70a52c00420800059118500800c0801c130011b880120800aed001a04805c08003a107d6e4803a080032b005f28800e080205100ee1c802e083fef90001e080485e45b0002609163230000148040219c840006080028d05bba8800e08005b308a5ec801805239400a0081000f0006fc803eaa2670001801ac80004208007cd0863bc801616dd300012080091d0160bc801208001bb5a4d288084080012519578080960800e1d4699d48050039cec020a08f7961000020834608007570192e483ec080bc6f000c5c8004080701f00a5848006,
  0x80028331183080040807ed30002b8802008168530021088010080092b0075a880180806ee900a27880a80483180066080c9b500225c8008100ed4021408114010000e481580f3b5c020209f630002608007131dfe84805a08000bf06473080340806c830007c8800c0804e1d000630802608174eb000d5480340801feb0008048012080440b015a38802644d644000a08000ef018a38801426ed5000c017c530000c12eb880076081b42b0002c48026080010f043d00805a45040c005e14b23001be18b26c0004080a63d00072c84f42f890400a29d4de0005808018d9000b70803c495168001437b5f000a208006070810ac8064090a14004e0808b57004ae880a8080024100df98801808001af00d99880600813fbd002c8880320800709a1145480049618fc000808016e5001594800a080071300562880060801525000bac801e080004708003cb034411002a0800d0300dd7c800208ac2070000988010,
  0x529d400249db87c002a08003ad2eb9c082d06cb160011607446402b608002ab03217880a4080f035001c4082520801ca501798c801e60c26000300800509160d00807c0800ec36e09b88038080074b7a4248802a27d514000a894e10009c3d0fc800020800125015374805215981000240fa608003204a5fc004228eaa0001071ac00007a03d73c004c08026cb000cfc800c08057a1013c2c80c2080077901cce8810e080a04f00023c81de0803aa9008d0080983178f0007c268c380096084e2ef0000e481be0ee6d001c8080052f01cde0800c3329c8003a0801e9503771c801e086679f00016880180800851a28f588036080856d00429c80a409f104007081102c0026041dc80016083f0350000fc8072078a68001e0800e3504e054802a0801bf706be68808c0800371080052700ded1013e01981401f80802d430253548172099cc00038,
  0x2882ac0044849d9c001c0805e570007d48212080230902dbf0803608197830001ac810008027730491dc80b4080096b005994812204e4d803de35329401560cba7000403920d00036080108500105c8006080050300cf4880326a94d4002823fc34000e01d408002a0800b8d001d24803c08037a90006a48016128610005a08030d70004d4800608002bd317430800e08039cd0059148064081f7d7000444801217fef8002a0800b2d002484815c080010f0b7bc4c0320802ff900593881f80802f830010a8864e080010f0113848028d250c4004a08002bd037a388012070bd40052080107b0015c080020801a350008e480b2080044500de1880200c4ac8002e080157f022bb4808004e5b40004d908cc001a0807de9015700804608001c1080043f00c87d00060803b11012a38802408106390041a0803cbed3b8002cd3e07000880210c00044081a5330013788022080010f067914800c,
  0x8014cb1138a8800c14a280004e08024bb1159c4804008008ef001cec80e4080016104ad6c819a08013572826988028323ef80050b4ab68007c0802f4b02c58085460801ea100267c807877b7f4004401cb8c000a080a49b00d5a880a808006fd009588800808f62770000388006080127d0e633c8076080085d8cbdd0806208005c900481c804e08076f10008f0801851f980004e09529c9000014801e0800a21001d38801c0816b770009f08180082e4170000908008084a7410000a0801608254e90000cc821208030ef000b508052080009d0a401c8044080094f709274801c087a8c0002333aa8001c080097101e2d08062087a940066080079d013ba080a2330dfc014806ad4c00e608547430001408298091e9000b008002a125de108070080883d0006f0808a080035b080044f00e575000e0875b3500002080180cfcd0000c1bd988000a0cd62c00300806b05000d8c805a0800b11047070807405b5c8003a,
  0x8017c9084030806c0c72480060080862f001c388044095d4b30000108030a21ed000160827a6d00072c81380800cbb0dc20c81be208d4803400808329003828806c02d960020a5a9b4c0050080035f035e4c80d01909ec003e22d4d0002408283df0002d88036128f4400240801aab15faac80820801b7f095bb0801e3c0c8400600808ab300219c80082ae3e400240804f090005e4805a0840f2d00035880063e2a6c00060be690003c2a6cc802aa080486b0025a4801a050170004c080279b010ed880500804787000748800a080326f0036b48030080015b080029500d65d008408018ad01e59481d602113001c00803841008c1080ce08003011d63248192023a50006408086b30043f880080800d81004c48800c08674b90000a0801608015490040bc801e07f30800de0815dff00032480d83964bc001808000e508001910147cd000e080312109e600809009ac9c3000020800a09030c001a,
  0x622d8000c080015b21368080281356f0005008016eb011210802808001b700a140800808016151b4930809a08000e5080023b054a450008086d1bf000064802271f118003c07e990002c0800a6303561880340800e4b57d9b0801e2b0aac0020080ab9d005f2c800a08001c10800329008e21000cac06f80108080b9dd000468807e08494f500008480361e66f0002a0800b1101d0c4802a080a0db000978802405a720002a080017f009c548080024ac400600803b5f0015d480f60e9660019808002cfd5a8b0815a0801e1700471c80cc041c0400b6080380500278880b20800e570672cc82120800185080031d01bbb1008450fca8008a0a939c00600d994c00220854cc10000308036343fbc000801df74008a08f4400016026cdc002a08006bb00eac08042025f5c0054043344002a09e7c00012401ebc00022395b8000a35a51c004e0689b8006c,
  0x8ce08005002b808012a0806b0f00936c8002937ff00016adde34000601abf8003004d4a8005c08002c5476300804e24270401e005667401a80800095037b84845e0829807000a2880160805e27011de480080802fa5000fdc806c08056e70072d48082080003504f68080500801b591311208042080682d0118f480043b37cc0042a86090003008057a901cbf08078080067f024480802a08018eb0abfb480da08201800884125d8005c08018ad05569080280801a110673e0801206243c003e0803325028dc08052080312705fa8480202d6fec0010080001f0ae81c804a08116a50004b880600802a0100534880ae08249c10001ac809a06f3a8000e08115e700227c807806e9a403fc4b903404021bb350002209ad4c009c0802eeb0879e48066080009d3047888014bdf560000401bc48002656678c005801a5a400140800fad00a8ac804e,
  0x7930800540800ef90d419080260806fe9000e24804e0d33580018080060d05ec4880ba01eb14008201ff20007434ce8800a8023ff802f45f84c0046c0809cbb000168801201fe0c00184f1814002415060c000c06c534000c08017f300c1bc804208090b90005888066552e04000e074930002819416000c60630b400420952591000030800208079d900238c803cda76a4004e21f208007208034af017c84801e0847dfd000088801c08004437252e0801e080b70d000b04808a040410007e0837b2b0001ec8026081662b0028888102080075101ea3c80a20a040000ba0238f402b8080130d031d84818a08039cd000c7880a408033d3000bc080ca077db400380804c2d0009ec800c0813ddd001cc480122c038000300803fcd0003e0801090ae00000e0801a9300190480821c7ca000320827f590003148016081c987000ff08084,
  0x46cd9800be080586f003954803808005ab4a6804816e080032b9291a081aa1623bc02e80800b23047a9481a409b546500001c8046274cf8003608013eb01d004801e080033b005e80802a080429100ea9c80303e985c002a082d9d9000078800808004490dce58803c01993000100810dcb0001b08026114ba400a84dae540040080124101a9ac804e9d552800620762dc003608032b70140d8801c9136500074080151f0040e8807c0800f5b0cf6f080061c84d4012208ff80007007b2a0038c0801079076808812c02e69002340354e8001c0809e8100069080800805fa1000bb0800a021f3c0048080009d08002f501c9bd001887678c00120803d2102533880300800cbb0055c8800c08001c9013260804408063b3004ee8805e0a8a1400620800fa302c8888046080c7a500014480140802bf9000d64805233da40001e27264c00180e3dcc000c08071f5001c5c8012,
  0x80020b290b988216080008302b0ec808c08027a70005bc808a0d4e90003a0800595002c1c801a8855a800040800a7500d68080b008000a308001012ee2610010080003d05a000800c5b1298004408009050019a080160fe06400320800065080008b066e51007e9a01a40028080356f01733480140800ec30032cc800c15a2d4001e08009f50d2de8805a0268f400667940d800a603c68400240801ec10b1b94810a080769f0006e0807608044ab000aec823c084006d00015480a80802f110917b4823a2a7ec8027c0a66c0019e0948440034080289701a43c80360329d0003c08008c3cc52388006024dec001208000f1574758801e0809da90001bc80020803445000c58800c2298d00034080021d0113b8809c0800025099cf0802c0800355011668801c080103f01bd808062092237100001480820854ca1000258800c08148af0008a0800c0809631000c1880ba08024cb008e448104080cfd10024a481060800b1502af00808c,
  0x800a992ba340800c080027700a818800808064010179a8800a0807bd300f7bc804a0811225000130806c0759e8001c08030bf000d2080125d7d94001a030c080010347088001e355944005c3afa3c003a081103b000780802c084d58000a08265cd00044480300802acd00539481047520d400640800cf105499c810419ee2c04720801afb0009d880e603a4e4012a080bc8f001d58805a06cce4002c0816c4f0008cc80a00801a35004914803008002590bc73c806c0801f8500a59c80380f4354004e081f421000338800c0802501039610803604990c001024df1400b00800d2b0296e4801e0f485800641cd7c0001e0319d4000e08fd9a500005880961bcf8c01620800c9500164880543b7410012c0800d21001318830403c810002422bbb8004e824c340054bbd3c4001e069be8002408002cf29a2a08066081276d00290480c6,
  0x977e2c002408012b303f6fc806022d85c00240800b150226148084080076d02abdc8006c6e628003e4a13d400ac320fc4001208006d96d4bb0802c0803d1b00b0c8807808109330024288012080c655000b3c804c080a079002c6480026e9a88001c32b2300018080c827000a80800608048a100033c80600a847fd00000c80063f31f8005a081534d00317480720804cf10044108068100840002a080060799424c800a0809fdf0081d8800c086836b0000c080267722ac003a08000f1351c00803c0816d8000c0800239b35bf0801e08079ab00774c8066082942b000288809208089510006d4800a479a9000360803dcf000fcc80a2058f80000605be3c025a17d7400150098220d00002085b0080127d261e40804e0702b40008082e2850000648072080008908000958a4151005e90f2c4009208010690092b0802e0803d7b04769480121281f00002212e4c0040395ab40006,
  0x16a8c801ac076b8001aa080e423000f44807c0800f0d00678c801e080035f00bb98802a080243d0ba414800e08013071d06088012a420fc00280b3cac002a0804a390024c080361b1b0c000c1a717401f40433dc000a08004eb13ac4080a20809fa300815480560801da700829081ec177c5801184ceac8000c1a6af0003c3bb9c8006e02edfc005808005290085d4806c01aed40018080c5ef0003b4804827daac005a02aea000ce0803ae100c45480820288c0006269358c000a1548d8000c0800185080027701ae510020804d300106080012501251c8032503320001c4808e8004403eda0004097f9e00030059d000060080069d066840804205880c001e11ad80008027c28000c0080024b0973008132b2f4e40022038958040a08113950006ac800a0800bcf01155080180800043228000805a,
  0x803071006ec8801c080022304f26080140801d990017a8805a0229f40018a4bc640046080062f057d38809804e5f800220801271001df480b06aa18c001c0801b05032b14842e8d7960003a0803637001464800c09c7bc001a0800d130237e080520802c5903a7648044035dbc000a4c2720004a05d5a4002e08001c901c7708038080004f08002410b7a4102a68ebca4003c080365900050c802eb369a00038628490007e08030d104aaec809a2fbe00006e07a4bc00d8080085901552c80c06b4634004c0236dc002a5548f800e4080235900fe408020987100001c08001fd2b9a288018080e3270001c8802a08d401b00002480ae08000c508004bd0150790108080175d1fb678809c87a7a000660430bc001408070e5000adc801e466270003c0800bc3007aa880160800251080038f00e43d008003e60c00580802b4f01b2f48018080035b08004d500b76d0050080044f00d364803a,
  0x3a7ac0006eade09c003c02a3a4002a05ae480030115028002a08001331af864801c0222b4008008007730413fc802aa514f800100cbda8002002dc5800043cdef0005039ee1000280800e090f4500812008029d5056640836c0800b6506a6388246083012500083481bc05c5a4012c08055a90130bc8026080071f13c840802409c1b80028da1438000e08008c301a254800a0808df7001c3880140fa130004e02cac4002a066fa00084080187f001d08807e8aaf3400ae080c55f004400801e22eca4001c082e46b00024c8074080005908006790406550054080217304055c808e08047e102cb208030084f32d000180822e080a2bb00029481760802b3d0024c880580800c91017c888008080427300156880be08006df00837c804a41ee28000a0e05d4012811ce340046a0b108032a080794b00021c804a0a3310001e08008bf012404807e,
  0xbe71c0044081794b00010c801808001f7007fdc807e57e468007002bae800140801e6d00244080a0239880008a080010f1cd244803e08002a50c26f0840e0803cdd00211c819c08001cf06570c814c080ea2f0001e48060080cbe90014d48106080071f0a57f88026080524501c48c801008044bf00069c801e4819b0001409e678000608002f91751ec803a033258000c08045af0040b0800c15c7f8005a08021410f6a8c80601b1adc0050080091d2f785c80540806aa300fe5c80340801f7b0242f4804a08046a9001f0080240800167042a48801e080630d00172c8004080094d080b2c80d408014990239748022080f65b0001088006080007108003b3098f95008c084904014212f960008c0801877103e2881f01cfe7801861bd494002a08001510109c880ae080acbd000a5c80c80802a97000a6c82e261d228004e080064748998c803c080045502713c8034181fa40026b612f0008208002a10064148066,
  0x800ec308816c803a08122e70003308060021270001a655964006c03bb8400e20806971000ea0801a24d204008208000490e29c882a6080031354c86483720505c800180532f8007208003b908f0f4805008125db00055c8006a15868004e08006f1024b74803030e1d40022c157f8000e08001070184c48046080acf9000270803e0810ca90020e4818008000a703632c805a08016e50815e0802401a06800220a18d4005002b30c000608020e315ace8804008024af001938809c08004cd04137080b60196c4062e082c23d0001f8804228521c0030080dded00036c801e63be6800a2100000b67f5fcc0320800fd9054e2080940800419042528802c0800043241960801608001190a938c80aa0806a8d0003e081a80800565009270801a08004491f6c6c80181b917c000a0b2ed8001adb1cc4000a11e350003680697c007408046c700424480be0800d1f280b008042,
  0xf08a0002008092870031a0802409f9e8001c0800c5f196620807e5793cc01b815af9400045e3af4000e190310005a35f884001c3c01a4033c096badb00000c80020800ffd3844d8800a080023b144ccc804a08002830286c080401524c0003c08007eb0075d8801a182444004215c070000c6ba4e80012080009765354c805209b610016e0801b59000a2c810a080004309b6c08012cf0d04001008b150f00008480780802f2704281c80480813f6d00021c809e08005bfbe8940804c0834f73000048826a69aa4c00ec1099ac002a0801999023bb880660fe2c4019208109d5003968822e0215740082080004f045c48806e080addb0069f4803a0800ceb0237a8800c03b73000060800925001e9c80560803091030a288036255fec00640800115d689b480325072e000644c39f8003808012bf06423880580805723005fe881c804b8280002,
  0x8010af000d988018080c20500a1e880260800c910032bc801e08054c501e9208034080028d0fad588062689e04000a081581d000f608014d39298011a080955d008d348088082c98100030c8066080229f00c978800c080dd570066f080720399b400740a7d4c00100801159004d948036080548f01126880300daa1800385c06a80042b4b56c004e080341b059cf8815a027c84006805dcac02c455510400cc0800fb501b9bc81da0353f000cc0b311e9000008803a0800071030a5c808a08020ed0105f08018c1ae2000c81cae1000300801feb014050800a4cbef4001e08003553872a0802c0885580088193818002c080e61d001b208058080c5d70004508060086a903000030810a080125f001834803a08047a503484880a2080305b0024e48092999940002a0801ec7000eb4807609df80013808004250107d082ea4a4c5c0024096b24001008000b30463d4811a,
  0x412c20009ea93ae4001e08000c5025198801615ea0c00120805fd500ade8806c080015b02a480800606d7ac001e082de450001988038057968000c06d1b0001c0227b800020824d6900014c803a080510b019500804a0803b390006348022159c78001e0800a3d03b64c80680802ab90122bc803473dc9400187995fc000c02e0a4001e080872f0002d08044080a91b002a38805208023ad01908c86868532e80034086520d000090800202e06c002208002410c9138805408007b500342080086178d0004608001e70b97e4800208000530854008060081ecb30001c0805a0533bc00226c9fd8007e82c2e400240bb8fc0062080019101dfc0803c0e0278005a05ae0c00820853f7d0000308038080485b00832080280801025008970803616410c004e9a9ae8003e0812ab700378480820800e7d70d2c88350094688017208422b300003c8276,
  0x7c6e100048084e1e5000100800a043854000c0887de10000fc80380800edb001784803a0800e753abcf080380443800028080016701afd0803808000ad01e14081440805d950012888010080061f010068800c145e00007e9c3c0c00240803c5301fdac807831f64400b4080064d07df94837a08005db01a4b0804c0805707002d7880021c2374015a080038f04e42082c60800067080008b9767b5002e08006f100295880060801051465a148036080009d083dc08008080b9e70037d0802456e0a8004c080629b0053d080080800e570064c0800c080175d0542c8805e1723a40038080002f08000bf050af5002e132360001e08fd2c100003c8062080031d0b07e080043bd708006c08060bf00294080782000003b4a5f0c00e080903100047c8012080026500c7d0802a1361fc005a0819be900143880780800fe9000f98827c0800c3117b06082e2523b64034208049190036e880520dd94c0030061fa4000c0805a3b00654c804e,
  0x801f1b0289d48008ba4c6c0036080189b151fd88006092585d000014803602bd3000180854f590000408054081b5ef000128806003c1e80090030cb800c40801de100237081e6080277f00afec809e73b6e8000c082bde9000710804c08002410394688002315dfc0042080b11f0058308052080006508000717f5f6d000e0809c9d00103080300298d00082020c7c00026c85880012080036d01ceec803a08069bb0002d080b4063c18005c089b300082080039726c034808c16aca400820800e2711e4d080440816cbb000fc8802808000c14981f8801e0803b710454d4803c0834dbd00029481040806bdb0002bc81bc080250704fd8c81a803ed0c019a08009590ea6e080520819a6f00030c80c008001cd370b0c801208007cd85a7788072880d340008081326700216480660801ad5004d488036080e0270078a481c278ad0801b408002ab547800801808000d308002330ad01100060d05e4000817ce0c0012,
  0x804ce70024dc83780e3c2402ac080103d0013e480400457bc0006c66cd80014080169f006100802e08002ef01a5a4802608008ad2b7f488010058488004423d550007001e390002c0800d8500405880700831a9b0000788012082cd1300008480f0081e1ab001794809604c2a80036080524b0032c480200801e13006fc48036080069d05d7d0800c08031090467088052270354004e02e42800aa08038ff0601e483b80803f0d0007a480320800f4701291080882a75c0002c09c00801b0085f5fd000058807631ecfc01460808a23008e9080ae8710240048153314007608008a50f3078801a02ddf40052080089f042ae0801215d3ec005c2741ec000485563c00ce08004c10380e08064080123728f8488008080fe4d001a3880160815d630003fc802a080067f023e688006080e74900447c815621b1f0011a08001fd00a2cc854c08005d1011a3c805004b9640040,
  0x80064102ff78804608067270002c4802464803c002405538c000e0e8010008208004a3035ae480240823e2100048c8006b466a8000e4bd1d400421ba28800582a7938001e029cf40024081d297000b1c8008080363b010274804c0aea8c00540abeb5f00000c802422490400060801c330011a08006080ed1100297c80360801fbb00175880183aee58000c0803a670010e080020826009000124800a047208004408010c91b580081540884221000078800c32b440004208185810007d48024035c94004208002510071708050080042502aad0810c08016d900a9f8802a0805aa10004ec802608005098fc8b8804051cd3800140b387000660332e4003c0800e87031ea48028080787900069c80120802a8900a00880e6080328d01669c809403f3cc00129d22a00018080073703e4f080140455a800c4080022d16b540800e225b440166022308012e,
  0x9cdb8015008001610f7568801ea74074001008072b3013c4480060e556000320805b1f000bcc809a08a3b9b000018809c08016ed05d750802a18636c004e029d60000c0800b89024cd88008081270d00188880d607a51405902bbc3400220800823020898806e08004c70a05ac806c081c1ef0002448040080094f13dafc80ea0e99a000d403b768001c0800d4f0408c08068b633f0001e160f7c001c028bcc004e080276b01b660806608031b10076d4803e08f0d8003a082a703000744806e0802c39002918802a19132c003408033a10070ec800835345c0060080b683001124803c086b993000164803455ca1c00541fa334000608003fd538068802602419c001842dba40042083cead00009880180817fb3000328801c08005cb0dc140805c032e18006c3d36f0012404285800f809071801f80804be3004168858890a9e80048,
  0x80474d02095c80900806b4100cf5c802e08000c7316218801e02985c00120430380002059584005408004a90786d480281ea92c001e0809cd9007f208014055808007e0fb084026a02a638035a388a74015426b7f4000e494390008808004074ffce08002081833d00013c801c080010f170ebc800c0346a4004e0804a4500195080180801e49001ec08006070a9400486c80c401ca0800cb502503080783125e000be087f06900003c800202d8e0000a0800c77006a7480500804fa50056d4801208005a72391c88018176578000a0813dc5000114809615cf7800800307e800dc0800a9f0d6f2080623c2d14048c0acde401c008004191b744c800602ba880006061434003c080161b00ae3c804a02e820000a1d77ec0050035d64002203c198000c0216300014080015b08003cb03d649003008fd5800f0,
  0x8000473fb5e080148df878007e08000d3080022301ba950184551f1c008408ee24300003c81d60800047080028115ce810076023f9400200836e5f0003ac8078080153701a39c80be0801d3904a44881b608006d9043c2c804a5bc718002a47524400300aa57c001e18cef8000a180001d07b66c80d808001250d689c80540fb73c005002a2540060080144d02c174804804fa7400280802329023c1c811a529d28025a031f0c03581a4834002c0801f0d0016b480120801837088e38806c080020b006fe0803c08057770173188058080155f0eac4880141a4d10000a3dae2c000ed04ba000760806e7b01136480020811237001fd0800c04af9800b80800053080009d0796c9000e08020b90080a480b20343c8000c080010d19e2d08168080014b13a700805008002a10904a0802a0800a6f001724805a04c138005408002a51a48b080fa51743400320ae14bf000008800a0a84ec0128,
  0x1bebd401dc080c8270003ec807e0818b150000a080b40800125a1042880ee08f6e1d00005480143f33a4000a08004a920d66080180803e2f004230801a0803383009cac8034cf984c0032080150521fbb080180377c0003a0809e3b0001ec8032044498001c081a0a7000a50803c27cf1802c60800a8b0251d480e40ac2ac00221fd220006208193030001f48066082ed003f01973f000120800d0f0c40ac802e0880b3900015080365b1484000208018850ebb4080220800101080013301e5c5002408259d9000834801241b2f0001a04cc54001013dae4000e456ce000281977f00026089ed710000ec81240802cb300d92c81f426a7fc004c0804de100030c803e08000bf018dc080100801a51005ca0802409c8e8001208012df0c936c803008003df00407480120811f0b00015080360f3d4402240801b73190b04800c0803841005e848016599b680068086ff7d00008880c4,
  0x87212500008c802a1475c0000a0800853005db48030024edc003c9fef34005a5186a0001408000e3080014b1482c9003a031dc40018025b9c0044097edc000a0bab5800260812ec5000a24802a080074500ea88800c08003fd0e0080802404e268001003532800060802a970134ac80cc23e3d4002c4f7b6400340800223006c84803c080115f25c1dc83420800101015c1880260a10e4008a6564b8012c35480002aa081824d000ffc80ec08275c0010080409100f8f4801409de9400580272dc009c0801069225fcc801408005cf014f5c809a080826f003378800808044650375c8806c0801433071960801008017c90009c080083a75d0000a082920f0002c4803e080094f0132a080c608018670014748058907734009609ce28006e0315ec003a498dc800560198c4003a08000c10f6a98823a0ee08c011a08177a70026a08126,
  0x3f28380032081034f00013480100461f4005c7ccf4c003c464b94002808000fb0c4e0c806021d08c008c080016108001b100b1ed00420803199002f98819e37c0ac016808015d700847c80487e20fc068a08120800302f6288001c0edf3000540800115395e08801408019c70fe4e0806c0939e83000038800a093775900000c804258f9b000246a0488004208001510157d48002366ce0003a080005308005f3041515001888620c000620c0100002080159b0528c48010271c5c000c0804783001284800c08132cb00042c801208001df008fe8800c079b6000422c7ce4003805d3c4000a0851280030080fabd001cf8804258631400060800eb902ebd880363bbf5c01040802f4d07eb9c800607515800600802ccf000578810c080085101287080ea080153d2c7ccc834e8449e000380c31d004ec7559480010080016f1c9ff88032,
  0x999d80078080205f106b78828e080071f00938481bc5d80940032081f2a1000a70801e070354002809ad7c002608002f5013df8808a08085eb00025c80f003787c03c6080336b001178800474d0f000020b47e400280805c4d0003fc805a080018503ff48800c0800059080033b1903b100a841442000800803cf7005920802a0805461006acc8004080085f003f9c800608693190000788008766e6800180801e6d056468802a0ba05c00a809070c0516080130d239428800483ca600006ae27e400444420e4003a183af8002a57255c000208000b3074b40805e08082810149ac822a080065b004d9081d834020000420801a2104b38480120812b8700439880f2080037100440c808e05a4f800320802c9301afb480285b1e8c000208010930093e0806008075fb00f8208022080107b01439480540802e030007a480b602ea6800280800043080032b0daef90012080004f08000610f6d2d007e,
  0x80009708000f10857f5003804bc1c012a0805cbf016ae880421e629400120800047061200806608000fb10ef9c804203f930003e0800dfd0644bc800a037020001e0808551006aec80327cd980000c0b1a18003c0800ceb1448b080063edfdc001208018c701d8c080180802afb0005908066082b10500005c800a08bc1f700009080544424280014d9db60003c2298e8007208719110000d4801e10b638009408000f14d4360801e48f0e4004a2f023001660805da9014fac84c21df10001ee0800c0704ee0c8064034614004a06972800180801115035a88800c04c880013e08020c301e70c803408008510477e480301dc9ac001e0800119c9c00080300800095080009d03dc21002c030e38003c3459d00024080020b1201d8807808045e3000b68804e179534004c08007eb0037ec80ecd99874003408397090001148014080676f003ca4804208453f50000388010,
  0x28b5401860802f4d05287882840829e210001a0803a06c57c002a08431800620800977017194801c2c408400f80805689004804807e03cd90001c08064c1009bb88008d0fc28001e0801b2f001cac802207d298003008001e78efdb880380804717004ca8800a3fcdbc0068036f14004c167a3c009c08007db00878480140c51ec00b207b4980074103eb00270080206500a79082e6081cd2d0010bc82c05a1b340016080152900a57880721359b400380802f1100759480480820ec30000f4806a0810c4b0028e0807e1a3bec0026647db8000a1f05b4002a080055d009d5080560803bc30021d48016043c08004413a650004e047cbc0024d559fc001008006f102466c801e5dfb100020c379d000eea18ca400c00c45b4029a08016131abec0800e08051230046f484e017e9f40064509a240018,
  0x800c890179e480128e1d50000a03075c004a0800bb938a1e8808808018b3005358802008020b9044cc88036087c27300007c800a17041800ba0800eed050a3c805006d63c00660800eb70018e8801008001331c2d38803e4d24fc00120801e4d0013e880220823e99000954800808abcdf00008c808e0d2a6800c849a0180084080161b0011b0804cb31ca8002c08015170024a08244080e93300094880aa0801b4701d08481a203a8c0004e080003b189b4c812e08000a308eb8882b85b86980088080e63f0003a8802407620000680800335004df0807808003550182c0807c080296507afb880ae08017e9003f24803229ba7800100da148000201c6240004086040900006c800e5a97c0013808008c3005f50801e01dd940334080307100dfd480260808bd5002de080160800e5701fd4c805a692d000086752234000a4043a000120837141000204804808035bd003d14809c,
  0x466d8002446d3b0000408000d3080010f02bc39001e0a5e0cb00000c801e5f8350005a085a53b0001448078131fc40042bc1078001208029e90057b48006080107900a458801e02415c002c080130d00182c82a4d3e4bc025a08000bf0800593014439400c2cf810000c0800c73123cc880460800e6b0b93f4801808131cb000aa48020080038f3363148022091878000608025f90059c48032080085d1c13f880a818a92800340801a050973b0803208244f70000dc805420c8840058080319f01452c807a032380006a0800f5b3dfbe4802608002e300d1208090080022d03f7408006081f1dd0000748070282e04001803c72c004a084e300016080110b4bdaac8026084294f000268800a03fdd4002008001bb0203b4808a02b09004c60267b4001872cccc0012080087115b19080660800ae71cb15c804a080115914a6108136080152b001074816208000a304224080f008091330003608026,
  0x9037c003c0800cf7016b1480c6019f78009a41c604003208aa747000070802e0809355000fb480020800ad91eb350806c0822a090000c8801e025d3c00ee0800ceb3302a0823a0800c830043ec802a1dd378009e08086a70035bc804806bc74042c08008a500c8fc80180fe5b40006080009508001eb26fde90010080059f038b98803608082f100555c802c08002a101743480a0086d5490000e480261e6518004e31895c00167da3c0000c03c828004e0805b0f000d5c802c0f28540030218f2400a6b0716801ee246e5c02740801ead021da4800c080025105ab94801e08004cf00bb50803207f93400a6080010d035940800244186c0066292db000109c68d000180fb82000060801163011754806e0800eed56a66880b822255800a8019c0803b009ec4250000088004053af0000c080025f775e4880261fa8ac00422fcd980018,
  0x81558900059480300800151015e4c80240fad4c001e216000002a0803e0f0026ac815c08005b319f0ec80020800821007b7080580eae40001815beb000560807663000ddc8018066574002e0800ae70045488048301f38039202791c000a080d82f000ed0800608005a701b1d480440cb9cc00a0080b6ed0072fc826608000fb02ef3080580802e7f0012c0804e080809500258c803e0dab88006408005f302706081f2080058f00b6c480380801ba70b0ef4801e080279b002c50805e85e714000e3744c800160aa000500000c802604fc00000a08003b9005c0481f20806bbd0007088032083e1af0002bc80180810ec5001bd4801008010e70323ac80aa0800a1f0cda00805a080045d032384800a08000a3080010102c8f9004a0e00b4014e0804dd7001de882400800373004ff881620bd324000e0814059000548803ca9ae10001c08000c59000d88014080037702891080300800d2d046f10803608018b302134c803c,
  0x801e2b00d14080d808002a50b9bb080140800c310c0128800a0e1ef4000e0e11480010080016708001750eaac9008a026b2c003c95898c00261c4440003c080277300f98880460802a65008e4480180800b1101284c801a0a42b8002808010f3125b3883c80b4b7801ec38ca2000ea11d4cc001004680c000c08004fd08a9b48030080006b08000ad032d8500185cfb8c0090094ba1100000c800c079824000e09b81000280809073000ea080fe09172c005a28ffd000520a6a7c000c08003cb061f2c8032080047f1290b08030055e100058080b31d00138080360800a390044f4809602ee18000c08003df092d30801402a9080028080caed000d38801e080227300b5148080b46d7c0046080332b003150805a23ebcc004e5346c002c0080050b017740837853e51000603c9250010e11e1840006080023900e54880100800119135a388072,
  0x31ba14002a080b683002778804208002d75fa2ac80740bc03c004e0643400034242028001408030df07315080a80800641aaba60801609e6b3900000c8032169f30008a72c254002a085370b000098801208010690cb644800c02b43c001e08003f1003b3080100800c83015270805419504802cc080015b018a108130080700f005490817a66623402ea01feb8000c3f8bd00018081075d0000e08058080c349003690801e0803fdd008d3c8008081a4970003d4800c5dbd04001ed2f650002802e800000202959c0054080769f001ef480101f8aa4001208008f932fc70801a081d933000be48016683fd00054080a0d90058f8803609d617100000c80320800fa3000f08802407d57000240806b9500179883b4060740015008000ef4d3de0800408688f10000488066c44244001408002a5017ee4807c01cefc000e0800e2f0021b083d80234e00010,
  0x466dc0004008006cd193ec080661a2fd4006c08004eb0079bc800c0800281352bcc803608011e705437880625eef9400841d8f4c0196080098f0fdb60804a0f6bcc001c080245f04599c80120808fe10019508012a1e52400208a64ac0102079be803b8060f180170a39c480118be939800140809a61001460802a8200b4001c0472a4005c080127d019424801e080015107f76080400d64a00018080146b02ef50802a067674003c08004a300e7cc80301e3fcc007a0800529cdda70802a0816a1b0012a480460454b0004459f218005e08004bd08006550063fd001a055988000c21e5a0001008046010080408024d967b8003887dd180036080006d08002ab0c93a500ba080dcdf0021e8805408000ad08006fb02c3010010094b600066080139f01203c867a44f2a0001e080113908dacc803a0800f5331dc7080020807685000244800a080013902ef68801e,
  0x8b4ec02a00c989c01a4457504003a08003fb15f8a08006030a7400060800985a5f168800c080d103000e70804207db740018080247906771c801a08007b501d0788016081517f000a1480361d3910001e4be214001e08001b108001c10e5cf900265c9534006608010f3001960800a0800371607dc480a808b4640006080062f06bf10803c080a76b007668802008030a901c0e880400810cff002e0880681624180018080a4c300024880a801ad3800844f9760012c0255e8021a080cee70005dc802a08002871932c080ba41e0a400060800d2d02f04084dc08024af0b307880785b1cc80064a54c50001e1555ec000c08011ef20dec4801e0801c13000b408066080ea6d0002dc8006d3fa58002c169210001208042cb00f334805e080a9070074d0803c0d22e80014188830003cb41a980018084791d000098805a02df7c002e0800377075498808c,
  0x80d96f0006448022229500000c0814615000288800e08065f3005314800a312618002c08027170025a080120b3614005e4117800006080b2690022ec802006766c0048080043fb96d94802208000432903a0801e06dee40024086e14000e3a90400048bd781000940800647016278809c080201d001530807408000e30100b88492080004393934c80c0080099b0043648094080715900954c800cce98bc000608009ad007848802a080c893003bc4802c08001d30d0f3c811e08016af0917d082ac081d23f000f48801208ae6400025c4fb0001c08000b30e9988800c6c8c4000964b03e40024080013d033cfc800e1c94300030cf91f0002a024ae4003a08058a30020e8801208002391bbb7480260800cf10026d8805a6dcc040042179ba0001808fcac7000010802202c9640026080082725e5e080ca08afcc004815378c00da62535804b6,
  0x31cb0006e4f19540094100004767c8fc836e0809ba70001f08060021d30001c08007d300dfc8805a0a81c8100000c8012089b20002a0800a75187ca480080ff974002a08014bd005108806aab7fa4010421718400a2080146b0300e88058a941a80002080011b0800259035535000442e34c00ba0800061080013d8ccc89001e0802ce1022074802a1ce858002a08001cfd3ed8c837a0874dd7000040822208074b100e9fc81740849be50002b480280800943490e3c80120811d3b0001e0805c043d38001e0804be3003f4c802808005950075cc80de284220001e08001bb2c7f84801208010fd002040805c47d42800040c5280008c0b04e65000008802408010a30174e0802ea28b2c002a080078d068eb080f0080060d00c330806205639c01cc08003b30f83f4831a08001510178008064080f20900058881260801a8700aa048258080580f00093c8032408278009c03586000400823f150002a0806e,
  0x7a1d48005a2accd400f6080006709be888174080004308002a50c5241009408001b11216c8800c0801c99011a00807a09328ff00001c8090080025900e95480420804c21000ce8805e04c0bc003e085908f00005080a80809ba100916080100800301821ac0800e080011b039ca4805e080074f006858808a4cb06c003008b3740122080154900d970804c080028dc69d688176088e937000044816e134ab0004008015c500255081c808012b3001140801a0886fb70000648064084126f00012c8008080014b586a2c804c080bb4f0005048050083e6e10001b480721af2d8001008007510ed018800608001394dd7bc8032068588005860ee6800a408f753d000010807808004b10fbf2081540801b4f109428808a080085105715c803c0800bcf00f654820a08106af0001c8805c080cb35000160804cdb2658003c341d9001a60831667000164801210000178c7760803c240608001cd5b6100066080003d095664800e081c1db000188801c,
  0xa44558006e08058c700643480103570b4003008161fb0001bc800c08017e90071ac803e075248000c720bb000a008002ef5be750803c080307103db4880080229b800ca0882b5f00011480120802c350b9a308170080169f00e83080300a81300016080004308000496816cd001410138c002a7d0338006a08cd23100002481760dd94800e408029470017c0807008007090096608026085271100008c800a46b9000096084e6a300003c826c0800c253a0e4482e20835cef000298802212fb94000c43f9d400960800abd7de5908008080021d008ea0801c427bd8003e0801b41001c6c804204796800161115340002a2f90800101609c8000c0800a63032a008086080151f003a2480be08000891400b8805a0810f75002424802459a6b40018080131900291c80120800ef93e1ee8808a08002bd03b04c8224b7dc1c000a08005512602f8807e0800c9d007cbc834e0e9160002c,
  0x80349d04ef00800e042f7400220800bcf00dda0802404009800680e59a8005a080ecf30038b480dc08026ad00ae3c818e080020b01ae008004080067900a5d88050d26898000a080e819003054808c1ed3940168084c585000304806a080001d08000890a3639006e0fef74028c081247500020481f20801567037b9080080802c390054e0800a080002b077ff4800e080bde30001f080340d99c8003c08036f700a83080620552dc00700801f0f01b66c80ae03ed90018608003a125c584825857c294003e08003c7cc64d8807212aeac005a08029a70043c0809091e160000c5968e8001e0804cf3014ec48004080052700606c802657ef98000a0800d8b0073a48032281080003008011d10a50a0805461ad38004c0803acd001fe0832c319348003a03f264004a3b1e80009c080004f08002f5167f39009408010a50e17e082b42535c8001234aefc00160840bb50000788018,
  0x80f911000fa0802a3f56a40006080044f004b808018081d143000e908076080043f08004c1003f0d004408122710007ac80181000035403a14804c0800335005a248084019c4400680801dd7009694801c08000ef0770ac82be01eee803240a83c000180816f6f00021080300804d0f01725081582d68000024080201d00494880545427d0007c0803c9702752880b4076cb00050081890500011080608e2a7000420802c8100c8b480285146a400e60e9cf0001602b5cc007402d52c001014d4ec0026080009701a9b080e205e2e40042c808f8006e03d114003c080276b003bd480300800425084c44805208000c70800233017971042008005950071708396617514004208004250374a080ce01bc74003c08473cf00008c80040805873000bdc805a0620100008337c400024080017b080035902dcc90004a4cd3000442ae428005808000a3080037301bdf900560817ad30018ac8046,
  0x10231800aa080050b08005d100402500ee08060df0004f8801822b9480002727114001008000c5032fdc802008d678300007c803408000a30347dc800892e394001205e6780004080011b039450803008000d3018e1080502ad2b0003c0f6f9803b4080b49d000b90800adb3fe4001e081da6d0018608078a2d9b0001e0812faf0001a4821e06bc0800a20801edd001c6c808a08cd3a300002080a201a3fc01800d1e6c00163c20d0004e087edc00185a2754003008001994c8204803226782000041467d800c6080386f06158480081ac5fc004608000b309de9080660809985002b148048080013301d55c8018080099b0362c48138080214102be6c8086a69b38011409010000ac039df803e0080032b005af88006080f01f0013c4808a08005d5593a9880700802803096d98801802d558000e17e18c0028080630d000264802c080064d011054808a,
  0x96a548003c08c06bf000060803201afe4001e209bc0000c0800a93005848806408004cf021660803608001990ac0748054c0b84400fc08424f300003c818e0800ef900680881900802441029da881743f4e9002b24a0fc4009003399c003208070a50008f8800408000ad2175c0801a0804b850003948012a77e78004e1dcc5c002a4fda68006c0c0ee0002a0a5b7400ca07a20800261b7f34001c19f9ec000c08008db0044c48032081aaf10000e8800a042abc002608006fd29eb68804008147d10009488056028474000408001d304ee64801e08000c50b758880d20806d270009cc8044137a8c017e0ab9c000300801c8d023ca080261e4a9c0048080155f04e484804e051838008a040304032e022c3801e83bb7a8014208043c003e080786100ea28801008a100b00007880625eeba400dc0800c8906cabc802a,
  0x12c80c0012080033b030d0080422df4ac005a08074b7011938802208008bf4ca91c812208ac547000040802204836c0024bc5bb400240800653017c4c804408270c10000a4802e08031ff0717188132346d4c004a35e33001ec16fe6804a45bcb500072080e6bd0014bc80e40ad00c00340bf6ac008c080893900103c8016083442f0001f8801401aab000040803d91000eb880661548840014a5bc84001c20cea4000c4ffefc000e08041210044d8810c3f40b0003c9b5a880066019c7400261454200064352ea8000c1e930000ae081487900084c8122080534b0002e080de0902a15000014864e049288001e0bb23db0000048012080bdeb0002c880580801d3f059718807808024cd0026e880080205d800240525700022047364000c08017410983dc801e10b738003608010c9040bfc8012080010f059b3880d8,
  0x61b3000480d1640001e14bd7c0036080b4b50009188020080763f0002a8803008023f30009e8800c2d1360009008023ad001dc0803653d9ac013c05370c03b69783500040080224b0475b080560bea5c003a08009e3015390810e09754a100000c804201abb000d4080004f06c098802a080147505668c804208557e300031080480801367028fa081980801645001d9080160800cb5694a4c804abe9a5001840af3f80044080007f0c4ea0801c0800dfd003b58801408070510004408024513598004c08008db1d9ca0802029516000b21c4db400620800de513e99883c4080096b00f03080020f8144011808004c700a68c8024080391d04e8f4830c08001cf088b6c80085bf12c004208097eb0017f8805e08001390282548024080002f6aca648018080350907c92c814a08000e981d98080840810da7000258801e087fdef0000b4805408017b922092c801a48eae000180800a3d0031908006,
  0x5b78c8001802815800140801ead1668b08096cf29a4002208000950800139017c41005a0802519000bac800c080033d1cf6d480960804f1900928880500825367000a58813e080006b02159c81d20845f4d000048825a0800d030731cc80120800dd30036d080520801fff026034802c0819457000734807834a00c0028394614001208001910154b0801208018df024054800802a8a400420800cc720e2b8834c080269f002a00804208000ef0fdfec805608008dd01009080de087cc4001e5ded88003a080001d1b51fc8096101d780014021d9000580803e0f0092a0803625ac0400b00813b1d0004ac84c608000e9080012501ed99006c07d31000480800065029d60803e3ffca4000c03010c000a0800313008a78800e0800b8900151c80220bcd480032080ea5f0004b480305fc7c4004608000a3080014b45f3a901ac0a99d0000c08042dd000898805408060bf000710803a070284007e0800cf1002f4081f8,
  0x1a7e800b8080fad900031881d4080008b63735080f03e2cb001a628b7e4001808000c10179548064080010100dc2c804a08002f900a2e8808a080055d080058f00616d00d0080285d01341c82187ef574011e01ab08003e865d8c00101a0c9400960802cef058ad080060804789000c9c8008083df4007e08062a5000428804c248b200032639574006c08071ef001c9c801c14ad5c012c04cfa4007a1169e0005808018f50b37908050080f21b001090801c08bb745000048813a08069e301390480b407d31405e60804a570077708102080040902e91480140800bcf14ddcc801e08001390b1f08802844c988000c08002772b4e20808c08023ef001e9880340800f430139e0804a1be1dc0010080144d057294802c05fa7c00669bd548001606bff400140805aa101ac24805a027ac000640800b47001cf880300d8888000e029894007e039800007c,
  0x80023917fefc805a03cce001fc08002f501cdb880660876f5d000024800808001c908cec480ca024b28000c08027b30eec208014066158005408012970010f0806a1f806c003608002ab025b90803c03316800b608098b90073dc800c01ae1c00340f276c001a08008c300da4882d00800fd9066b98806c08011c5419e40809a08016e111ccac8060080055d080064d00372d00020801c81005cf8803c0953300048080076130ff40843e0509a4002ab8fd3000120360bc00160801df900ea60801208007f70063848096080040f01935080247fc8780012080052f0d68cc804e3a37e800b401da60032a0805f11002f94812c080107b32f0dc80080800c610a76b48004080b11d007b3c801e19cb60008c01b718003408005d5004b60801a08366470002bc807231d1b800b469c160000a0801aad00329480560806c190006e0805a65156c0076025980001451f8c80048,
  0x8002e30fecf4800e08248ff0002688004080352d02a6008056080383300607480222be630001a0800b110128ec803a0ceda8005c0a48171000010808808001a508001b706a0e10036080122939b3dc80361c3b18003808015bb042c6880240805c7d02d370800c0800bcf19e548816808002690542d880de387cbc0028072c0c00e6023ab001bc02f3d8006480f2b00018080007f0544e0802608049ab00367480be110238024808002a108003f5015849010c080004f03c270800c222f48002c08001f301e7008022080032b080046900a41d001a08008ef002a98800c0849a6500023080a001b3f0003c0807be9000d98802a09bc50900000c8114096132d000024800695d150006e08210df0004dc8094b339ac000208093010007d8809008013191bbb78801608000e908004b102252503b6080006508def0800408001f3027258806e08439670001ac80280379a400420b1468005c080064d02ff0081cc08009f500a4588080023848002a,
  0x800d0f01557c8018080599f007644805008078a1001e74800a084b9490000488006080653900191480080800089034c6c8016080013706e370803c07ec48000e0807ead014624804208003df077b78812404875001e60800b992b27a4801a08007ed00b6b08072035e34002a0803daf00cc8880280825da70008e88306082becd00008483d208079a30163088014bfe6f000160833f370000fc800e08000b3d112388036080374f0318f4802426d3f4002a080049d68dee080a20801345192e7480520800fef0063788072080358d0241d4800c0802f810710ac802c08006b90d91a4805e0f763800060f1c8c000e08001332a87408018080052f00f610800c08095bd00cdb880720a244c024a075c00001208000950840cc800c080127904b54c801e080034711c328802c080676f000c7081080ccb20004c080017f61d62880c0083ffb500025880de080094f00f7148080083c28300006480160802f4d001aa080140812125000218825808043e1001e688292,
  0x8000bf04dc4080c20b82ba700000480a6080007107d6708182a00ef4008a082782f0002c8803a080405d00198c802c27430c00f4080232f0019d4808494dff4012043b5f4008c080b90300207482d60817b0f00017880a04a5db800180800805ab56e880022fcc5400040800a7b00ac74801e0995a001ca0800313086b4c80a8080045d97474480160328500002080c019000494801002fae4001e26ddb0002c06b8b8002408001330310108022080443f052c44806801c7cc002416e67c0054080127d002d4480ae080b633001910803405b098008a080a321000864803808002d700af0c80a20802beb00064080460800035080004977a025002a082d2e7000a2080140814b4b000ae8828008007cf130758809c0801597031f808036022adc001208002239caef080aab1074c00e4d4721401ce01c228033c080da59006140800c0f575800160802b5500141c801e080195b06e7c08012,
  0x9ea3bc0006075f58005808009590089b880c02d6f180036c67e6c04a44e879c018c1858ec000c116cdc000203fb80000a098e5c0032033898002408003df118c40802e08035ef00129c80260800119010418803008122d5001838801871f6f8000a08007790a715480b0b312bc000a080031d011d00802c08005d5131b888024080033db64fe080640808ecf00b478802008016f905a2688168091c6bf00003880300805219001658835a1c021c04b608334d300014880f0080134900e888804241b61c001608008ef7b8e38801e3611c4006c0801f67002bd4800854baf400a2077330001c05a0a80054080c7fd0019b08084080943f009f188012030954001a3d933000222ed424001e091aa45000030802a5962a400240800a756d91c480360804c8d000c18802408000df2bc500806805d85000240800089204428805e0801ec70011048036,
  0x23e998000eb264cc004c13994400180804541000c848044080e7670005fc8030080120d1389a4804e8b6a30004c02092800240800029080007f1d0f1100de2a9c3c00c801c56401c80800bb90272d4802a08003fd28e100812a74bac4000c08000970800463048abd00203eb8dc002808020a100b4848024914acc001e08000c5a7b6808002080dd2300710c80b201b948000c88a4000012080164f0988ec81e261f28803d26f9ecc000a08000e9080015b014d61000e08004e10035b4800a08ccb99000030800645ad04007208019db003e408024080099b03baa880020846e2f00008c808a033ce0000c0801ddb03a6d8801699359400de08003133f8be080604fede0001808023c5026910804e1cc7dc001e0872ecb000048800c08002ef2a960080060806439001734802c13bae400c6080665b0051d080dc6e866800123d8e34009808032cb0043dc81a208000f12bd7c0800e,
  0x80103d0014e8810408005a7007e70802e0800ae50f7c8c803208005d1004a508030080e753000470800c1dc698003aa2f8ac001e1b5088004e08045f704ccd4811c615104032e9e9d1804b20802ff90008d4800c0534c40028080116342c30c8014cdda8c00a601d238001408004e108007c30038310018080e2c1001d20802e105a140048087fb4000c19845c003c41deac000c080033d0654e480c208045110097d8800a0800d79018bac800e38d6f8002404703000345dff4800e6080024b21ca3c80d6576c3000d808015650eda80800c8998f8005607d92c0036021a30003c080f0ad0003b8807e08008db015f34805e057ae0007808051a700363080aa0bb48400be080448f0229e081b608003a91795bc827e0800407026d3880de0800c61008b24802208006474eda58803245659c006c0879b0700002c81684c9f9c000a01d5680030,
  0x8009f5006aa4814c36307c00b208005c9140460815c7dbed800d4719080003c08013d50203c880404b72480008698ff8008e0801bf707b45c81229195b802bc0805671018960805008002a1030b008022080045501eb64809804c7d400161250a000140275f800580800be90b29f880961096a400aa08001c1022d088052080c12b000324801408000e902ab8c803408105d90004d4803801cf8400480800815031c2480de08007cd0063288072093efc000a081ba1500036080b0080de3b000740805a1324ac0018080139f000f948088080151f0092c4803c080300d023184813e09e179b00001880560800281005e84805e0800071086c70801e1002b4067408005150032fc809a028548001e080266f02e74c8024d92b0400120803bff00081080b01042900004531af800140805ced0048e08078292310000a0808ac10004d48008a266c4000c081bd31001ad4802e,
  0x801d4b0a9bc0800c080098faabd88800e08012b5010a8c801e03d25000240812653001a68804603deb4002a0815113001b18804ebf2854006c10abec00b408006a1060bac831849f49400c06d902c0588022cbc00500802b6d01811c8006080157d0c8fe0800a1af1b4008a3e44f80038023738000408001d3c6c5408008081e03b0009108028080241907f9e080020570f4001e0abe20000ac90e7c001208005ad012408804492f020000662002c006074714c004e0801d350009f8803408002874906b080140801b7f000b1880164451dc002604ed90003c8ec6280066082f9e700085480a2020de8016e0698d401cc080055d03c5dc80e07a159c000a080004f08006df0421e1001418a7d800069f5074005a1ab8c80018100ef800361e354400be08063c1006a208018800cd0000c08002934789f8807e,
  0x81cfbd0001c480040801f490016a480260800eed2a438881186ef2f800fc86af3000d408004cf01f94880360804bdd001064802e080009708003a1046e01016e0842779000294804408005ab0028cc80540805e570007c4801003bf04000c1c5f0c00802e0214001029a78c0132080473900061880e0048b7803a00800313019d8880260802ce901903c806437eaec005c5c155401b0219b2c00820800277008928803608ed1c0006074490001ad0613c003c0f634c003002f11c001e070888002e160704000e08965000a0081b7c70000908018080007102f5e083aa080020b01df748004080e97b0007ec80060803347000708800e080a8970001e4811201a868010408018a7002ab08028b506e0030208348d100004c802e080d6af000900811c10278800cc4c933000a8249aa0000a08097a5000ec4806c0213fc002008019b50340e4803a,
  0x66b680030927e080036023c240004672264007270eff0001408c828001207f06c0016080247d017a7880620800a21003e448034445194025e0801ec5000db08020041c30000c0806f2f0028b88016d0eaa4001816f53c005c01b79c001802a6c400220800af1001fb080985253a0002a08763bb0000bc803402f55c0062080273500ad60800c38ead8000a08013f901ef248012080028d0161d08044034a0801a8c44ad801da080ac61004464806e0809ab7000238808e53c9c400b608041e7000520803a080032b49fd7c803001bb9400146ea934002a0804f9101621080ea03216400541cbb2404d40258440010049d04001407a7ec00460800133038388802cc66d40003c080120d00d5088006019c940016080030100ec7080140803091001268803cacceb000280445e0001a,
  0x14522800580566280012080c20500012c805a08000b501a6d0803208beb9b0000148028c2c6940018080420700ab9c8006080040f4c6bc0800808012290058d080340a129800180286f8001a080161313144c82620800d2d0032a0804e083a8f100036c80500891e8b000074800c0800007a6e49c80b20861e23000108801e080c047002304804a0872e4700015882ee08952c300007480a808004a3004b648214080010d0194ac80780ab764700000c80021196f0000a6b0f64019e272a00001e29cba4001406deec000c080142f010e64800a0d9170001e08002870125ac8014080037700c9f48016080001f1b68a0807426c3d8002a0858f4003637f0d800240800727023b90804e07cdec024408010a528320c800608004432f31c0800e083935300010c802a08007cd0403d08040080073700219080180802b4f0190208174080004956f74880f80e3978026433c70000a0117240023c,
  0x802d1d0009ac80c408020510012cc80060206b80042080048100792c801e0802c5900bb08800c080e611003d8080020811ef3003fc4802e03b2e0000ec9e8cc000a08297590001508054048a3800ba0edb1c001e08012230010f88114080360502d690811c10dcd804a40805b2b0002f080160800cbb050fac801e0c0678001a01c00c00fa080061106306080140801069002558812408000b30a329080c00800e5d009210802c4c4d6800460800283058014811c026d8c0024080010108003f10147f50082801d680002080732b00b82480b408004a902b3cc803a08004070bb36880669f27fc00c222b638032420f8300004082ba450004988030039af8002a0b19b400120800e35010770800e080ae6b00813480580800d4f024b04805a082daf9000570804e08000c10742d48012080013740479080360801a4d01deec802408528fb0000e4807a08018ad00a618818001b51800f0080091d0414f88258,
  0xaf20c05de08003e50800841003a0100900803bad054fa080160806db70006548018084017100024c800608049550324d8803c080003b1c200080da0820dd1000274801038000035100e4818c739f74005c088484002a080384100b43880460377dc005a0800df30fc9a8801e2d207c002c08042dd000f3480180f9464006631cd680054080035b02e210800a224f64002a0802f4504774880080804291018a4880c00467a80124081b69700021080740800d87022ca8844e0a439400ae1e5010002408004a3014898801e080002b065694801208010af004db88050285998003c17ffb00024979af80022080ef4d00045c807e08013191452d8805608006790120ac800c120f1c01f2327f8000a802e87001380800fa115d240806601c72c006a0800347004c2080208719a00052115194008c080215b00988481180843e0100018c801e080009701db388080080b8550088188066,
  0x80e8eb00204c803c0801ff30010bc805a054960005c0801733141a18808a0c7f8f900000480221633b0001e6bb73400420804e530076b0801a0c31e40058088147b00009c800804a59c004e111400000a08001eb00c32480540800da3005574801e0800bdd014b088008201d18004008008f9050868803c08026f502d600801203c6fc004809c4d8b00000c80120800ae520c418801406ad00004e0800773013b14801814147c00240800a3945e00c82623d9b18033c39e430000e08001eb009f7c809603c3380012b0179c00041d415c001802241c001829d8ac01c80801499003a74804a080f18d002338808408008210800853001b71005a080088360292c8112080a00d00229880140e43b00036080092301dffc801e080729b006ff8801c045e70000c080071300fb2880a20f70d4001e0269b8004a08010c9089b1c80060b71e80096118dec0058,
  0x9470830000348030080c7f90063648006be59d0007001bb7000c6b5be64003608dc80b000018801eaf62b4002a3c8dd80018080006b1e3f1880020802851014dd4801c2d6354011a0e9a480018086dddb0000a8800e04900400100800fbb5237ac8072059b6800aa19b13c037e1dd9e8012042c598041e59d984010e0800ed5038610802606a094002a11c630001e08024410b15fc802408ebac002808090e9000fb4802a05320800060806a4b017d6c8036080022320439080bc02cfd8004e579a2400340802b6d0042cc8062080edbb0006508004080005304a8688030080025f006018800c0805213004e3080fc080040900e0b8811408007d32a52b0802608b059d0000948006026ba8005801acb8004e08000bf02c9ac80141bf36401200802c2f0c1dfc83ba0800e8704fcd0826414108800820291cc00b0063ac4001c,
  0x823fd1000764819e106c90001c0801ebb0054d8802a02748c004246b060001805a450000c0adc88001e1dea9400620803079001d78806435bad0001e08004cd08c19c8060bc3eec000e08167b30005688042080316d003e74807008011fb04d6ac80546132b4002608002ab0ba3a0813e0804d8300643c805202064000143e1578023208007db00af5c825408008273e24fc8022053298005603aafc00480806d25000784800c08002b33d55fc803a91818000440801fe7097b0880700c4578003e0806dc10004ac802e080009501af40805a09147f100003c80a201ced800261b0ea40016684c300002080bd61000e44803c2c8e1c006c193484006008013af06e764808208005e70071588048081cc1b000438830e0b0d04002401c60c032208001cf06978080e028cf4000b40812d5500122880120800a49006a0c801c080046307a63480e0,
  0x2722ec0002086895100014080ee08003ad0396b4801e09ded6f0000188060027528003208034370005a4804e0ad6bb1000008805a6d051400e406e6540082160e1800ea223e6c0032b4f6500004ce67480074063140030c0803a6300042881fe0829a97000c34825208008f9006b9880ba3092540046701e98001802fc58002419f8f0001208070c300132c8042080036d0285a8803c4dc9d0000608000830d80fc80b40800511316644800608012710384f0806e8d340c00700801da5000954801a04f7000010026760002c0691780016197cc40054085bb40006026a48002608006df00202c8016080ade70002d080140800611003fe8800c11c210003c0801e0b12e3a88016046e0c005a080094316a658801a08006a35016bc83fc08031d505ff1480b8541efc0012b7a3f8005c0800049080013709052102040805aa900197881b6,
  0x800a9f00434080049253680042080021d01d454807408001e7c64cc4803a19c758002c0f8780005a08019cf007a5c8006080092b004ac0801621645c004a080100f03a30080040800a9316dce88042ca2ec4003c0c24b400800b767c014248c7080134080298705cb10831608001670189b4819a08002599d7d1081f20c66740046080009d080010104ca4100960816315000dd480780801bd718798c800e6143a800100802b33052ff8804e149634003c1e1f4400023ecfb0000a141cfc000e0800a49037ea0805885e570000202058400102372c400320800097048f08802a4185a4000c081a759000314801c08207d10002648002080b5730001c0803008012970027e080a23e7d84010008da2c024608029c3009210842cbbc7b8001805bbd800d2cf8484000807096c001c0c1b9c004406c904000c0805e450008d4801c,
  0x20ff8006406d560008c01ffb800360fd934018a1000335007128c018080206300e658802602b5d40048172714006013285400e808059990074f4813e081eb39000bd080180802c39023f4085a808002c509551080280427200050080a8a900028080300228e00016080015100cc2480300809995000da480320800b5d00cd708004080bc3b0001f880d432d680013c080107b035fe8801808c75d10000188006080a6e7001fa4800808001bb080074b00ee65004008025930278f480380800115080025f01f7e5006696be000048049fd000a2030724007208574af0000988046232a64000c08096c10001a4808c080457d001e1480ea0804705046fd8815408001fd630ed082185398a0003a05ff1c00060801d63000f6080680800c890018d0805e043f14057e63b03800340800a7f0dc23080320325b4000a212118008608008a5001cc48030080393d00e8b4805808001f7a36434800e,
  0x800083080023b0216c1003c0802dd3005b388036080187f0028748006080026b00a2908038090623100002080f4080202903565880c863a048034e08089c30124dc815c4ed6ac001c080022305dc3c80146baf940016212598001e0800a8b97d81480080800029080002f883895005208019990eab5880242a93f0021c08041e7024a08803e0800dcd5305ac801619e03000020dce7c00180be5f4004803370c000a01e61800086f5d980028b72928007270d9f4003e06db38001ccbd420007408008bd321d788196083d69700024c804412482c01240451d4050a080084101444880e40329a0004408058d300129880300800517049e6880166d6dac000e0800347004750804241701c00341326b4003e1d306800304abe58020e0803119013ecc803c4af2d4006e080047f009f0880060800be112465480061278200016096f5dd00000c8026,
  0x83050500029880240800977006ef08112080085900368486b4081157f000b7c802001c294003a021570000e5322ac004208044c900203080125beb840006036040001008004ff0041a0801204bad40014080101f00112480180803f910011148006084047d00005880720822f870000c4800a0801b3100ed608024044f58001a08000590800241044fa5002406697c0048087e8c007808014d50748b4803434cfd4003208012fd002650807e0802add00268480726402b001ea080010106c66c808a2200f800c6382e6c01521924480106080110b00164480320813f2b0000c8802a0809a8b00444480d208080ff004a308150c368f00180080057700c4d0801617067c0050b8adac000a08119ad000ed08026118f04000a0801253001710800801d9c0000a02ad8c000803625c009a0801fff03b6e8803808005d52b63e8800a734e14003c0801951006f3c8096,
  0x971a730000148072080100311b0f0800a0806251000ccc80146091dc003c14800400224fad48001a0abb2c0012081d51b000b20821c02fd5800160a3cd4003c04790400121c89600044080191b0011a8801e0801253026cb4800a08000c508001e7048fa9002008001df093ea88064080028d009a80800c45f70800ae06e66400ae0800e7500327082ea08006534a94ac80700805e13000474804a0806ff700c308808a0be57ad00000480d005bf2c004a08062e9008c20800a1261ec0026b9aac00028089a40b000030807e0814f530007ec80660800f4f053e0880180801ff30d3e4880303a5ac8000802e56800300495c8008e81ba3c0002081219f000878802a0800b3f016754800a0800cf10dc0e0809008001670303008014080cac3002528802203d34400b478857400fc080041900fc9c81a0082766b0002e4802296dad000720d344c00144dec540006,
  0x13e8900070811e3000060a2247f00000c800c0808db50004ec801801c83c0074080a5a900a6cc8096080023b6f245880300800fad22488880280802f7d0054a8848c08020ab00e820801a08009590544b4804c0803127000b9480b4a8972c008a0cb14800b0080022d00dfd8802e0800377043e6c801e0517e00090080009746e4808020100001f8bde40803a08013910971c4801e05c7300002087c6d500017c805408004c707cc3c804608153e50004f8800e08014210031dc800c080009704e4e480b808026650133d48126080f52100019880420800dc904fddc804eab70680044080035b14924080360ddc24002408320c0012082ace50001888006080334102ad24800620495000360800db714809c8004059e2c001403d594007e0de0c8001c080017b080019910e301005c64326801448a8e4001ec01ad88029e08001334ba0148026032020001608001eb097fa4804e0ffd080002,
  0x455200013e0800b9302e8f4804c14d744004208009d9154368800e8286f400167cf920012c0800d130028c8800c0800089028c50801e08000ef692c64804208016d923cbb08144498b28006601aa9c003602d39000020af30c001e01fa90003c08000b30ef0388094062d30000208002515e50ec802801f02c0002081a8f7000338804603d1ac000808074b7000c94803a08ab58003608036ad006b4c800208003d701e3f880e20805c770010a480780808785000564802c11cf14006c080087101e02c846617c6e80446080056500dc84802a02fb280010080058f014988804a080085103017c800608063c10022888016082457500045c803c08032b70068ac803c0800d8b009a5c8008080909b00e81c803a073b48002c081489f000430803a063894000c084114004808019810107048026171f98001003ce28001e034d1c0036080160729d3008008,
  0x67575c003c0801c4b044c7c800e5fd91000c4123ac8002408010690135608002080299b002bf4800cd34054000419d9f4004a0954c8008498d6a0009a0800097031824809208000c705504880780800c9d0417b8803c08008590539e08004031668005608005d5336514805a253418005453df5000520815aab00012c80200801e3d00223c808e08005b301c050801e08002a108007e100827500ceabfab802bc08000e30800175104dc100c604ea2c02f0037e74002a08001c1b5a200803c0ab2a8002808164ad0000a8801a2ee5a4001609c4c80020106f1800463783fc0030d3c8cc001826c2ec0008080024118c1dc811e9d7610002014069000be46599c001e06a518000c08006410071a0801e0801f010037bc808a0363300032562bc400de01bb50010608bdc4001405312c0018082de450009f485a6,
  0x89fdf7000040804c0800cc703679880200ab838003c119f9000ae0c78ec005ec8b398000c08000bf18984080320811fc9001f7c804e050a40001808fa489000010802404f708001e0836d3300069480221008180008d4ea18009a03e31c00720802b3f0007e0809807d23003540391a801180806b0500046880f2148a6c02b808178cd00062c80a003d8240176082a755000088801c0800ef903cea0805a0367140008080085f11ea2c800429b1f400260800295006508801c024bd0001e079194000e0a9ca8003a0804d9b01d67c80740803d7b011834805e289fe0005008062d5000680805a168434004c052c8c00840876b4d00003c807a0800257010358813219787c01921cb0b002140e21b800bc0811de5000b90807c0b8bd8001e0293f4001208030d100337880aa08021d7008f3c829e06a9080192,
  0x6b274c0042080bae30001c8805a0c09e4000e0805ea5002168801009bd18004208a1e570000b480a20776d000320807295006f348058082763b00029480127354f8005c08008050b176080ae080628d012a1c80c4485b5c075c080060d0ae2c4800e08006557b7f48800408023ef000a20806001f9e0001e65538c003e08008ad5ade08805a08befd9000014808202c3d0005a0214bc002c0802a1301a0d4801c080c62300044480200e6ef4004e39e21000243aaf3800220800ce500b67c80020800e75227b00803a8a6ec4003208019b50015e8801601cadc00500800137081dcc80360801387001910801e0801bc516e23c805e080276b000918801e0802a2f037614805c080028304e28481e008013490019fc84cc080e8c023c051c1c00be3fa3c80012d76c94002608000e9080017f06cdb9000408044fb0027c08018080083f02127080243b2b48004208003f100ae248002,
  0x175ce400420b4ac0002e08301070000cc800e7fea880046080534b0004a4801e080007f12a5008014080252710e598802a08ff6f100001480820800067037c80800c3acc3800320800517016334808a03d130008e28983c005a0800c3101bd2086140877839000038817203d38c026408001b106c00c800208003a91c36b880523e231400a40803983001024800c438adc0004826efc0014080077905cfec8004c798b4000217c848002211dc54000ea72c5800ca0d3734003e58019800640800071080013703f8d10024100006134ebb8812e0800871001a2c81560800c1100c38083482b39d001b0080370300c3d08094d55a78002a322b3c012c08043c7001d6480260807e710030b0808204c61400260800aab0017208012823aa40024a0df8c000a08001b70379e08054080015b43a088802a080100f010eb480300802b9705ccf4802420e9ec0018,
  0x44ee8007009581fd000018801237401c0020080279b005b248046100003b438318801882a388000c0801f99000870805010000256acd9080040656b8003009427cf000018818221465400c40300b40102080064702a078803c1914c000204362800024089dc9d000028803c0800371c59a4080400806dcf002ac080720806aa30020f4854c08001a500b01c80740410b4001804dc54007202a2a8003641b78c0066081b74b0012d0805a36474400120800191080043f00a409005a99b6ec000a0416d000200bf4b0002e0801e2f006f54804e08114eb0028088020080085908dce88070080245f0024a8807a08004d501c594803a08001bb00e9d08080a64870001c051f48007ec893340030080035500a02c805c25c564021011c0a404420800a7f044c40822e0fb964001801a55c005008063ef000464809008587330002ec80068e01080012,
  0x8007e1b8e018800608030cb0385d4800e08f166f00001081620802e7f001d5c81c812e91400b4080151f0113fc806413134c000625aac00038080016700b630800408971800120804e1900141c804406af7c000c08021f101ff1c800a08001992ff3708042281a2402180800a49c6b38c801c081486300165c80840800e1700336c804e039f600042080732b00105c806608003c7023550801e07f8b40002080074f0f68f08052083f71b00020480385aca1c0012081013b003a28804003574800260980adf0000148166497580025a081f2e5000a648064080017504077c8230080276b00ad0c80721856c000280806b0f0017d080087156a000160998e8700000c800e03c4580010080c953000558807e0805cbd004704803e06da8002ee08011a500712480d20800d8d00a70080280823dfd000090806213a2f400b825b30c000e0486a00040080b8130017a08074029ca80108,
  0x8198670005dc8044080032b023e84803c0801633019184808408019490021ac80be8f7d980062204e9c001e4fe748002408009c70052f0807e0e059c003452ceb40006c5f700007443e6e8006a75051c00f012834c0230381cec007608001251bdb48801a0847a170001fc81840801bc5000864826c080062f13ec04800a10b750003210685c005808003fb03f2648012573798001810000139235f8803e08058a9025a2c8010080102b00369c80504216ac003c240cd4008e0344e8008c08000c508001cd0139a1002a0394c40088081fb5f0000b480c608002e3180db08006070374005601ac98006602bcac002e08014212eda9080e008012b31f20d0805208001cd080020b00dcbd00060801a3f15d5608008ab3cd000060828dc01980800ce300398c83dc0802b6f08954480140803feb0009748078081fca300085c80161000f800d80800b47575f888078,
  0x2c210802f80800745055938806208013370027f480240800bf505392c80401aa68400204c17ec000c08007eb009c1480340805f35000f248018080357d00411c80360803821000480801a025fac007c0801c7306beec804232607000b00806d0f00abb08076080092b0570cc814a1fa9d003e40815967000678803c5416b000200357500030080616f001a50800c0d0ef8004008013f300b958804a029fd4000c02722c00660ec50002bc080152501e97880c008118ed0015a880066a82040026080069d81aeb08028080def5003c60804a0804fbb01f5bc805a0831567000098803007a00800362ac8ec005e031b3000d4080199707acd880300800209010bc88054080428302cda0801c080307900061880681020b8019e6f8a04032e036540000c064f380068080177b001f58802e0805d5b00039c801428c054000a08001190876c0803c35aee80006,
  0x80095f034b20803c0803899030bd880366ce86c002208028d9018be8808408000ef08000fb01a1310012080dea700039c802008001cf493054801c076344003608059ed003888812e08089fb000b74819e020ab000ea025eec00760800199062bb0804e0806d2500063c8084630f9c002a1f03c8001a09995c0222031b20014e6c5334011c08014b7103ae4802a08006c501c3d881da08475ff00014c804808000b308000bfa7c6b50016080001f08001f70edc49003e087e3df00007c8076080125f03f4208048080055101eed080120800e1d0d188c8024026cc4000608037070014e8807e080023b0261248048176fac00f60460e0007e02d4d4001a0808c8f004b5080285c6520000208093730068fc80820801231370e78803803599800fc08001fd26f75082dc0810c4f000128804e08005c94bcddc828014a29400960800119080017b00d111000ec4600c001c0b4324003804add4000a1f2d380020,
  0x41515c00060805435002d70806008036e9073e10800a080023901bfe480b40e202c006e147e6803240831c5d0001d08162080bc9900025c81860c8a80001008008dd041e2080440808a23000538806c08000252c2900803608009490784f48144080701f000bec803408001670aaab480140800955006fa480160800cf100ce7080a80800f0d02ee00800e0827283000cf4801208636890001c08058080016100a050800c0aea68003c080092f00318080de0801c4500507c800e0806dc3005ab8801808032350032f880ac080187d002e20800808006a1011510803a30d3ec00a80801b7309fc6c804208738bf0001988024080024b0f4380800c0435d801980900d8018606b6340026080944f000220828608148af00059480180802629073494805a0821f53000630803279752400fc0801e010c529c80185b8dfc005e07f5480104080366104aa2080c404081800bc2b9ae0006a080e789000144806608002f901a4008050,
  0x803bff02a2b884380805e2b00580880ae17a3240246100001712480080260880bdf00004480160da59800300890113000048801a043aec00285877fc00380800f6b01f8ec8072080047f10c370801c08190510000a8807a1b5164000a08009a31edb30806e080263f002c8c800602edd800180b850800360803ed7002eac8078c25c0c002a080bf71006bf8804e080051117d0d48078,
]

theorem S0 : RSFrame.seg 52065064000000 52065064997680 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004414400104110500114004114100004414414014410114514404104514504514014514100514514400514514104500414014510104500514110414504114404114510110114114514510104504410514514104514004504504500504514414410514514514514514554554555514555554114515154555555555555554514555555555555555545555515555515555515555155555555555555554515555555555555555555554555155555555555555555555555555555555555555555555555555555155555555515155555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065063991808 0x0 D0 7666 = true := by decide +kernel

theorem F : RSFrame.finOK 52065064000000 52065065000000 52065064997680 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004414400104110500114004114100004414414014410114514404104514504514014514100514514400514514104500414014510104500514110414504114404114510110114114514510104504410514514104514004504504500504514414410514514514514514554554555514555554114515154555555555555554514555555555555555545555515555515555515555155555555555555554515555555555555555555554555155555555555555555555555555555555555555555555555555555155555555515155555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065064 * 1000000 ≤ n → n < 52065065 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065064000000 52065063991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065064 <= b) (hhi : b < 52065065) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065064 52065065 RSData.cov b hb hlo hhi
