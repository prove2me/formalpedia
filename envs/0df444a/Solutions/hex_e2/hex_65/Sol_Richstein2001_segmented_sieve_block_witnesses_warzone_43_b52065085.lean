-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065085
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:15.460713+00:00
-- url     : https://prove2.me/submissions/3c63bda1-a611-41b4-b09b-866c8c349c2b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065085. Every even n in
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
  0x706038000c0800d1f150360802008005fb7c9a6081720803d430003cc81860245d002420844f1500008c801c51d71c001a088f0ab000040802e08157c1000dd480260a6c227000008802e085d2bd00018c800e08009fd461c6080e8042bd0002008000df08002090471110064b92cf80050746e780048377908001208c264008e1255f8002408002bd055b908050036dd001e0080cb53000af080220800209046ee485780407b401fe0800e5d14980080040812db7001398802a0800fd303d0a4800c08004cf10b3cc8006193080000603090c000e32b558002208008f906e61c809808020770035bc801208077c5015bc0801c0800095056388805c08778bb00007080761832c4003c08009770e25cc800e18b6f0001c037db80014080188f0494b0802e08003970853bc801408087bb00752c80106a1fc4008c0e024c002208007c3476a9080bac4fbb40054080187f27d50c962e,
  0x71bd1c0012024f78003603e91c0048080094d005a2480080803bc300185c8006080e7d7001550803c0801c4f033e4881d8080011520dbb881a602d344001c08003cb00a08c8030087f0730000248006107898000e0561ac000c0ca094002a1ac2d0011e01a40c00ae080011901e6a88048080a4ad00829880740802ea3003980801c080101f012f18805411f0a0001a0813d8d0022dc819602bec0002c03c1a802c80807e6b0018d8800e08068e1005fe480d608008e90495f0805c08003d116bbd8801808089c30002c8800a08167f90002648038930f9400fc11f384006a082d5290001f880ce102f640058084566500039c8002080099b59e808805e0801a21024e9480560804fd90025a0803c08007511b5a8882022288040018080215b05e0bc804e0800029336be8806241c32c008e0880a91000078820049142800100800209007fc8808c090e78d00004080461515b4001e,
  0xc4c52c000a080279b0eb26082782b9bb000182a3a40002e080079f00660c801204f8c00006025104001804371c0012069960002c0800989004208810008000d301dcb8828e0838e9900027c81fe02511001d008edb000ea39c4c4000a44287800566a6a240006080008908004e101a41100060ea1b4003601985800b837a6e80002083792b00008c8096084949f0001b8807266d61c00f4080042d1f122c8072044e980062081301900015480180800397810dfc8042027bf00004080adf900028880721db194007e06a908003202516c0006049c780028085df490000788020056788020e0800bfb03450c824829281402e6080a6bb0045f0801208aec01000054803806c544007e0801bef01b200803c08005cf106e38806a080d0130008ac80780885ebf00003c80860807b9b0002d88012cf9fbc002a0275c0006a,
  0x4904100024b63cb8002a08e421d00003c80200203ec00c4080098500492c8068080883d00bd9480163054f000f80260e000c4080625f00c76880cc08022210b90408008080094f02779081f6165ce4018c3bcab40308160994008204a568007850b1b8004208006d3329c04803c3ddd6c000e080667d00331080240803d2d054bc8801e080f38b0002bc805208000b5080022d0364f9003208074e1008a4480240841dd70000c4805208001af6970f8806808004ff01586880881801c8011c096b0001780964b00044080a651000268802e115434002c05fbac009a1daea000060885fe50000cc802a0800d857b2dc08084084e493000138801408045bb006010850808000fb038400806c080159704aa78805c08001fd008e30803020de50000a024b34004a02535800a6080746b00d0ec805408007c9012204800208071d10017b08046081543f000234808a08001eb08004a9017191006e,
  0x1a5d4001a080015b0749f8809c0802531014960826a01f714004008002e70585e48012080817d0029b8801eb88e04003208080ab00b6a88328233c880014caed90002e6185ac000e03b9780052080006d0800287146d25000e5d0ab800460807c730109d4804e0807c4900201080080800199080022301d7e1005e0842aeb000114800802e474003a1942e0001e08005e70abf548284080405d02677481c0080012501043480660802bf30006f0802c5c84f8002e080008308000b305ae6500560608b00022080091d0085748026081020004808143e1002110800a05e71c000608001071806f080440803bff0037d880640800089080035b064ce100aa0801697001ad4818c08004c707507480a0080062b38e7f481b20801c8d007d3081060802a890245f4802018113c00960800527035c08804e080d4b100850c800cb43f1c00240835aaf0001c4801e0800de5007d20800a08011ab0026dc803c083ed9d0002f4800c0801b7f000c6c8066,
  0x8c8f8f00007c804010d0f4002a27915000f00335100008081f5cd000ee08088021ab0009c080b567000138808a080a3ff000f5480f208022a3002ae0807608002d73bcb74800c08003a903e6648374080090501af8c80a088e63c011a080dd1700348080020800ab502575480820b0f8800200a2a28000608000ad065edc804808e6c400b40842a4001608002ef19bbb8811c0383f00004080486b00e7788006316044002c01bc04001008001f71f3b6c807a110f3000d60af9bc071c08005fb008a9480060824a3d0000a0800c491d88001c08050710024908008080007f01fc00800c08231470000c8801c6b8ad0002a08151270000b4800e0801b4f0023c080f40801bd912d5d8814c2293400028080002f1ed11080260852cb10000ac801695cbf800269282dc000a080c64100028880188a2ef80134080264b04f100801208005ab054f7c800a052638001e,
  0x82c225000054804204f4b800ce0853f0900006482b6080048b716340800ebbbe8c0022080030100c1e0810208055a9000a8c80780804ea1005e74822805859c00b40976ee700000c802a89c9a0000696245400d4080dd9b0011ec80100800a5701014c8234089b2450000248038ac95dc0022193a1000200800f25008b308030344ed0002408004cf0047d88018080d49300456880460800a49005acc80080801e49000e74801e08021e906568080540f97e80012080759d0022fc82aa0800265439620800614814c0068393784002208006c529ae40805c0801a890210e880225dcedc0038080012501555480282ed754032c681bbc02684cfc2c003e08000fbac1de0802a0806367004d5c806c0801d7b00085c813e5d1be8002e1104b400320800fa300311880960a852c00cc081784b0001dc805e0da6e8000808004b124092880b808005e73b79488036080c3ef0085148014,
  0x800061037218806c201ae000aa0f74d4000c083e39f0001dc80720801e25013c30803408005ad19327880368a90840008024e9c000c08018ad05c11c803a08004490077a08044023ed8006408000fb080015b2575b1008a080d18100075c80420802eb100067880080807361001588804687f6b40032081963900168880485a9b38005808016db002208801a080ab05001e7c807e08118bb0000e8801c07fef000260800bdd01d164801e0801c5501bf08802a08011d1001724803c0f4e8c002a1d766800300816ebf000cb88076b18ab4019208003ad080045d014239046a23380c02dc3bebf40012414bf8001e136d44004c05b1640054c887c4005603b1e0002e080de7d002c34801a0410f00012a8e47400060816439000160802808005c9086d908032081b037000a0c80405adf74005a12acf800500801cf30ffc988010d4b0c800240356100012,
  0x802ea3096f188012088d5b700006c8006156b28002a0804a6b023424800208011ef333070802a0838cb90001dc80580bcba4000209a108000a01bedc001e3039d800080999b8004811db38000a8a8b14003c1fd8ec00a40800b5d0a6e7480e80800af1007d648048080080f03c9cc804409df6c000a080002b080003d53a22900480802051001c68813474cb1006700886c6f000030810e08041b700399c800c20f5bc005408018b904f4dc802c30ba04001e08016f9000d0080060d5184004e0c4258000c0810d930002c080180729100016656544004e08040f9016308800e3a8ed4002e08005cf4c8690810409f0f5d000008800408055390032408020020480000608000e9080010d3a8be500660cc3b800660803b1b042c1480ee08015bb009900803c091861500001880260802acd09a8bc8070080d25900050484446b7c2404a621ee4800120802285085cfc8016,
  0xb132c001e0800065080017f059a59002a0812479002ac4801070ef54004a3b077000540800d2b001cb88034080067f01e3c0803c08001f317a4f880862568c4009a07669801dc09bab000640810a2d0002288680080c3bf0006c88054080f6dd001420803a08016550230dc805008010931e544c805a08029a702c858801c0808f3f0004e080180800fb5001b9080502871b0001e08004bd08365c801608004d57425d8808a08018eb0024fc804416d03c00e80801e3d0877d4802408133bb0002348006073b780042080032900b3c4800c0800463758124802608000710fdc0080180c67900088080004f0371408044083bd8000a0805c0b0015fc88d802d844004c08040250067bc801e0801e2b005520805008001bb0800347022901003c055d38000a774114003609e6b9f000018800608013d518d1048050080042d00365c800c381a1c003a31d430000e0800b2930681480300847d17000154800a10000170800059267b414054,
  0x8037f7000618802c3bda60004e0803871005354801c0800d2108c334804e080cdf7002370800e0801fb500200c80b2081f6b5000a50800808060df002b60800a029724001e080548f003810801a08008bf16111c80600800137080016100efed003a45766800d29b697c002a0800805158f10803e080657101d1c4800c0892f5700005c8010080094d0097a4809867a1bc0030049354000a080062f217848800c080008b08001376951010048082726f0008d0804e0800d3f0d2f6c800c0da7e401020802a2501030880440813115000b90816008007730eb65081c808030a301cda0803c08016b5020ec885dc0556b0003e02a044006618b3d800120800a21a777cc800c86e334000c474ecc0006080038b01bc88800c0802753002050800608000fb254e04801618472800c2080811900113c80be10d5f8003008014cb002748802008000f101d6d880362a97cc0048080046991ac6c80400800851004494801e085c58d0000608026,
  0x80074b11bfec803208082df00081880840241a000cc0352480010080045d11ffb880120cd32c003e0ca808005a4b87bc004208000957d429080ca080026594994480da0800dd530c758855c08008210040508026994d14004807216c0010080214f01ee7c806808001eb08004270293e5000a080023319b6f08026056b94004808068ed007e1c801008007cf0129b4802a0763e000180800445016fb080e60803a5106481c806c041a1c00120806c2b0015b8800c0800eb92cac1080120802a6500152c80ae080013d08001750f92310012037e1c000a08016d9000be8803208024cd03f244803c08b010700005c80160827f110007b080060802ab907f7c48002bd368000164330bc00684e3a6c00361e35680016080030501b00c80300826b3f000414802a0c865800bc080007108004cd0205c10028131670003e269f0c00d20d6070031e377084024c08001af08005fb0100f5007808001a528ccc4800a,
  0x8001cd5162f4808a80928000060e38d4001a0952c0000a080632f00464480800801d3900daa480c608001fd0aea6080f00481c001daa8e384001c460824006c266d6c004e1af2e0001a0828a09000074807c01eb1c00d208001afa59ed0801805e320000c0805d3d0196c8800608021b50248c4802611c99000280803d03000a20801415969800520800773001f2c800e0b2ec8009a08054910002f48164043f540058080281b028e6c805a0f1c3800240d84b0004a0231dc00d00fe13c02940800ed50e5ca483742028ac0042080d23b000208800408028db004140802c080253d001ef88048080108700f028801602e9d40066019da0002c080a55b0036288052080040f005d0c801408000bf0800565012b9d001c086d0c1000024803e2b25780034029160001e08004a300381c80380869ec007e08005c9310dc880540802291009df08022,
  0x2a71c006608010bb1c6630816e0c5b84019004d364000e080134f19d888802808948530000488072080919d000e1c8018080446f00a68c80500800e750317b48184935094013420622400a203976000a00695a0000c0817e310000a880505219d8006a08001df3f324c801e0ca1b800e0080112d007ac880160245c4005408000f1080051b0323950014243b7400787e0a64002e08002e38ccb5081340308f800f6318e7401c81319b40102082157d00119880104e84480042d9f4c4003c0807e7100024c800662d180003007272000680f397003d0049e90003c080279d041928804208029a7024714800608018f50326b88068080d279000148802e08077d500756c80180800065126b1c80446e014c00580800101dc1e8c800c16d7fc00080d6cf40012128df8009a0a52dc0002a3a45004005f94f0007e,
  0x93613f0000288052019944000202e70000400801073061680800e08231b50002ec804610e318003802d80800240800b1100a8e080a6298e0c002a0800923069480808c03dfd8000619fd3c012c132c7c040008017f51c29cc80ec0809c2f00a59480340800623002724803208009430452e08012023af400540801a171756cc801608112370020e88162080085f028914805c0802c2f000f6481742fbb2c000c0800dff4ad1cc80120ef938001c2328f0002a08a3c0900006c80240ec30400ba080356f00918080d80800107096e10811008003fb02117080ee102264006c04bbdc007e19d4000152112bac00a0b1f6e4002008225eb0002b4801808012b90216348142080044900511881b8080008b08002770354f9004e08080db0006dc800a034578006e08031b106e48c80540fe19400e2080001708001d31434c1002412cfd8001e65febc000843873c0078,
  0x8003fd07d074801608011470903f080360805deb000c84800c01f194001208015c5010848804a3e731400ac080539f02dcb4806c1dbaf4013e08171f50001688372080a79500084c81b808039bf04f9cc800c01e5e4002e0801af311bd40800e65b34c004c0800d3d00bacc806e0800a7f02deb0805408d2c2f000058809408011690356a080388d41f000a208001f3242ffc80580b4e04005a080103f0049c881143cc5a000780800b47002d30809e0800647004c6c810c081314d000fb4808c20740c008208003cb06c84080d40a623800a8087ffbb000028802808001751dcb08806c08013670062a0802c08005fb0030c880060803bd7001924800c88a2840028080005308002c50df7dd00a897faac017c02de5c03a8379dec00be8496c000323be3e400224a6718001408012bf000bf080c42c9e680036080045d016f2c80fc080003d50baf4801e08000fb08f688801808003050fa9c88038,
  0x7136800f008001d3026908836a20f04c00720801f5115fd5080360731ac00601eff8401b80b2b1c003c080800b0001c4806a08046d500f0d880ec1c88b000584b6d20001806ee5000920802c5700cb6c805277ef98008c0800ceb016a3080480800d3d111680801065f76000360806139000b1c800c0810f0d000234800804873400480806dc10009d4807c080e4310001d48158080166909709c817a0b996001c00bd36000720813c9900291c8012080085f046de88002ab577400ac080187700c114809e08025d901058080a85e2b300424080230b00070880121848e40024082a1e50000fc803c11cbec0014d8310c0004bc79cc000c0780b40062a3fe98000c0800d211bbde08048080bafd000170801608027b90f1f148054055074008cc34e2c006a02d090009e0e0224015c0803dc9008444801e0800065080009784616100a2,
  0x320d34003008002770cfe5c801e01a3c800281b4c08000c3abba00048080045d124f50803c08004073db3a885640809bdd0001b081500801777002730827c08040df00187880362bdebc00062751c000320800071080017f07897d005a384e7800240800d8d001ea08022080018500e5148068ae623c005a080026942a088802a0a240ff000014801c0812e2700105c801409b3b400181721b4002a0800463523ee080224c815c003808000ef014404804c01c5fc008c080529d00044c8084029e7c00c6080fd190001b881480800be100b5f880a47042f00168b8144000e805a3f000d2080502902181c8014021904000408000e922f2fc809004b23400b602aef00010be45b0006c0802a6b00e148801e0800a39c91bb4800e09814000a0080481d0040808008080110b5200d0801c0ada18007a080ebb100071c80180f86a400760800c9d0032e88080,
  0x9c40000701442a0005a08170e9000a74811a08000c102f9e880120804d81005b44816e08d138001a085a00d00025c8006661d680096442fdc0012080094325242881c2080928d001094802e0287280086a8764c0144201dc400700815bfb0001ec800e091108017e090b16900003c828445ba5c001c080031d282edc802a081be1b0001c8803608005fb13f29c80020801ac90c9068803c02d140003608002c0006081f4ad000b18803a080115900333c80360805aa900c168805a2ed3ac00320809e950001d0801c080010f1c5a98841408e41002f608006ad006f94800c080ec4d0042ac80420800455008f48801e07df14003608004450f784080600800ef9063b00803a01f854000e0849285000310803003a250001215727c00041205c400060800713005508803c080ea7d0008a080321bc83c0046116f1000360800b4703e42480f8080031d02902c8078,
  0x800cf704b76c8040081e76d0000cc802c0801ad50512ec801609b0a000b6080008b080078d01db05010c0800049080006d09e28d003208001079c7a4880300800c5f004978800a32a69c001a080d099000350803a0803ec30013a480302c3454005a0800a1f00f528801e08006d3523dac800e02bb7000065398b400b80762cc00320800067034330836a08064f1000bdc81bc08ee3c00c608021c10a4268802a0800e9b01e9b4802a08126ad000630800e0807a5700298c8052080164f0b2a708002455cfc0030080511700f44c8072204d4800a808116f30005f882b004bac8007a08073e700089c804282e820002806c1500056976eec00240758b4003c226564000a08003b900f2d0801e08015110469ec806609bd7800140800dab001160808208000433fb46c80aa120b6800de6fdf6404a208334850000788032024fa40094080025f28287c8020497e9c000c08068d70002d48012,
  0x82f425000740803c0825caf000448800c2fc11000420812acd0036ec80a8089bbd50000ec81e60198d0003c0801511008e28808219758c004a270700000c0800283024428801c08001191908308048080010f3274e0806808926bd0000b0800408013eb0d4e988036ab0e4c00380bd37c01360805761031e0080180831e410007508012092bbc006608000430800115831ba100f86cc910019c1715b80576081c34300021c802a256158009205267c003c0800b8d00bf84800c03505c00160bb2a80020254d680018081417d00015880227815fc007e174798000e068bac004e080e25b0019f08066087ca400060cd928002808004251f3b18805a080067900393c80145e1fbc003c080026901ca2480700802fc300a17c80180801337006b0481b60800481a16bf881400804645029d98853e08053e9008c94803c5562e4008008008ef001c64800c080047f0084648024,
  0x1f7db8017208024d90c34ec8002186dd00132080015b16857480f0403f3c00160800029080008b105ae100661547ac00308a2dfc003e0802bcd091288808e1e3d4400601b7704000e6034400010223620002c0802ac501ecc8804e02c2ac005a0802f5704da9880ac0810bb300432080960809d3d00bc1c807ea12ae801ee08000e9080023b02a57503a008ffc4011408083b900141c8020041dd4001e67239800b20719640020080258d04261c800c08016ed0181c4800a6395b8003e083f8e9000464801c57b22c003c081cbcd0000e4810408069b3003af480101669140002080443b00433080a8080013708001f30677c100640801537010d28803208009e30020b480220801bf700f7b08014155b78004e0803a13008aac8004095021500000c804e0337f80044080772d00352080661d579c002a580f4000f40800653004de883cc3b04c001ce2a753c0032,
  0x80568f012c5480480800043067d64807808004c7af4dfc804a01980801f8080316d006fe881360800cbb0072fc808c0b4b9c00b20805bd5000f0080e408023ef008c5882300851c8b0001a8802408a7b7300007080040802dc5004548806008003c700ad5880740806cfd00032080a008088a5003de0803e0f172c00d068559c00eab1dcb0000645d8b4000c0589140026ce1940000c08001eb018a488030b117c8000a4172c4006e080c59f0011f88016066804038a1f18f8005008012710398f880d206f0ac002a08004190cd0008012a2badc005a080b1f500092881c60a1a0c01c40806140040028704004a30b30000c6c9b3140028080cc230008348002d3a7a000580804c010177f0801408011ab08b088806608fe4c00460b82f0001e0800f250091bc80c606a8d8002a022b0c00a8081eb23000a14806ec8c2d80078,
  0x8021d7022fd8805e02df840008164bc400460800f29013590811408003df1352588360175e7800244f71c000140803bd1008a8880362e5254001e0802db50004f080420cc5bc0036080006b08000f10aa981002a09604c00040801a930008dc807408c9fe900004c80cc082fd2b0002b4837608061cd0003a880320800e4b0017748004156414000e85dcf0002e081aec90009e480241bac2c002c08000f108001f304dfa50028080c8dd0001d480f01c5c6c010a082b6f9000070804208006cd02e66c80f40802c57012a2c804e1b952800140805e2b0007c0800c19b3c8001e080085f00335c801008001e70281f4804890e1fc007e08089b30141c08078b540d0019408059f30287988154080003d08000e5336601000208156d7000ff480ae0811953001ee080b8080011b017f108092081d02f000694802208059d1010398807a080aa57005e54804c08004250362f4800e08014bd00d06081da029f84002e01c7700012,
  0x93441f00000c803208062ad0207d08028080055d008c40801a0ce18c00220804813009018805a080045d02550c800e082738000c08117370027e0807661956c002a0800959005b20804e0801d63045e7c801ea8ae480006031764013a091888003a0803cf10012fc84ce2d08e8013e579d4400780816fc7000c248006080072700c3c0804a025924001e334df0001608011c31f467c803208043ed001ea080580801231001fb080560970c4009608005e7026b78807206a1a4004003c08401e894145c00ac08003d121842480aa080708701d488800a080340101ec3c801a0ad4500006169994001e080b7f50027c881680a2998003c08002951d40e08064074448000608721c003e080232709c47080a20258f400120df6b800b2080204d07272c83664846f80138080022d1223b8800608026ad000b34800208000df01920880220237840056,
  0x8e62c004208000d3010c9880120800287059e2c804805427c00d208608b30000f080723a5324001829d84c0096080fd0d001ad0805002dc7000540800ae508ab6880fa08004690a1db482280808f65006d5c83060a42f803662a0edc007408008dd00f23c800a378330000e06e5ac00108c64e40024080004708002ef09405d000e2a7e5000240800061168b188022080071f01389c806808314a100098c800c080326f001004805208002a50ed1c8805640666400160801b2f1717e080720813f0d000324803c08128d700183c800e0800371031b08800c0801db7023690803c080009708000ad01f019001660b6f4005608001af01ff00803648e54c002ad3b4c000540808a77000e188078080a5d9002c78808808034af0011e8808009d83db000008836c080e4530007c0848cae591800f00808c990037b880460803bb7003d8c800277637800100802573026e08800c46080000021989640004,
  0x8001075f716880429e5e0c00720800c07034020801a02ccfc01720bac1800420804dc9000ec4800c080c383002f4c800802a74c004e0802ba901ef408136080033d2ffde48192080f791005cd0802c08043f9008df88042034e7c005a0f1d600034080bd9b0032e8815282823c036401db7400421b5298001808000fb1438f88018205278007e526c7400380802eeb001a14801808001eb1cee2480cc085ff150001b48024080c8ed0011d4803608098bf008800807e29d214004c0800a310039fc813a0ae4dd300000880180dabe80024299380007c080208901ccf8801e23c6f4014c05ec3c00e2080031d0cd5f080020800d8b24441481e6022c600144080195b0a9d98807608006d9d73e448062081889f0002c880ea08007f79e6ad48028081dda700069c801e08001cf0133c8803e8423240042082b393000208800c08035e701dd50808a0800a81019244801e1730e0009a,
  0x804c2d00b558805a08009f5003cac8036080406d01a6488034037dd000c608004eb00ae8480f608109db000b5880a4376a5005207dba10041601fff40012081787900074080280801e0701f410800208d18c70000148012080c5a70001288018081180d000608802e0ec154000c080325d02088c8008029834000c89982400160b5050001a08024d90b540c800403db2400241c923c008408013ed00567c800e4677b800220801877048bc4800e0257c8001008027ef01cc0880de4f04ac000c0805aa10050f4812e716b480018080835700dc4881a4582800079601bf6c00bc080144d037abc8024080033b0054348018084bb470000ac801608000f1028668802c08001250ad8a08012080015d08007e101021500280842ef300009c80082c7f7c00160801931007b308060080014b0f9f9080020806703000424801608018070135c0801e080672700c0fc80428f0400002c0c5ed80010,
  0x80741b01620c80ec06695c00a6022a1000680801de106ed4080b2024b4c00020803afd000b98802e0808b5701011c800e6b222000b806af50010e0810a0f00240c80e64594d800100800cb503a7b88038080031d080067900570900520800c5b097ca480607aac8400e02e6e8c002a6a1f00001e0804c7f000374805e16bf7800200804b31000b18802a395e4c00e4080013905d4e4801c0782c405ba080025901a800801e057c64000a080033b00873080120805fe700048c8014082515d0000ac80460811a25000e2880660801d9f166e8480300800dfd0093cc802a122a4800304b3fa8001a145e14002208007bb123d80802658753c002a08021f5002f20803c03b408006a08002333e8a048042080048b093270804e08009050041f48056029fa800040800f4f0f444080d8080087107c8f080060804cf101394480600335040012303120002a0802239018a7480da,
  0xe88cc0002080349d035060801208071d10006bc801e33d900009c0801145001b388018122d2800660800eb10399c480400804d8d0010bc803e080299b050f5080ae06194c0046080058101a98880140837bd7000040801008007452ede2080260802197045d4c840216547000460ab69c004209d4400020066a00000a0800c7301b3cc80120800e5d0b470880140800dfd1548208028028b90027e080432703e3cc80f0080138b1521048022081d65d00009080021b1f3c00c608005297e2c20801c560ec8001e08007510147e4807808031b1004f7480cc0801c81021bac8006080020b1bdc08803c08002a5080037100ae61000e87f69400b208860890000608002080025f080028d04f15d002e080006d086c4080140728a8003a03d6740024037cec00b082f1cc002201fa580012081e347000e94800608016db0115c8801a08002bd014644800a0d9a40004e13f1ac02a6080046900d8188012,
  0x11f75800160806da500fbc4800608000b302058080080801697000c1080c4080100f411408812c0cf87000c60800a49566afc808442aa4c0026082ff65000070802aa94c2c000a101fb8002c2798b000d2080125f04034c801e0868705000070801808037ab060e2080764865ac05ca08006f700afe0801201ec6c00440802335001d4480160c59b8006c08009051247d0806e7eb3bc00aea884e800b208008590ae81c806e037f780036027b54003a08000fb080023900f1390008080059303f9f8801c0814b870009f080ec04619800040801ad501221080500b5b5000101bb91000080800fad0076a0800c91b77800b40801633006b20812a03b7b40636492ea000480800a630021308044080489700a1a881cc02ccd00030080099b002a30800e080003b8ac6bc80100351240062019c100004080004fab9eb8807e161484003e08000b308001a3030a710016,
  0x31cd04001408050c9011284809c972dcc0066080025702eaf8815a1ff47c0068341684004e080002f08000c1a6fb09001c080015b0199808060080044934cd40808c1ef5d8006006f8d801d808001f700fd3880300800ec30019c8803607f824001431975400c457e0f400080800c0717984c826e08039a70004b0833e0800f2500ac6c80520800823d7e7d0807a0c4c24001c0e1a5c00120800851027f60806e0803079002d8c809a08003fb153270806208204910006dc80a808e66230000148028361f14004a09d47800b80805a5b0009788050078ba800040800259017c408066125d6c00e4080268f00429c80e408099ad001fa4801408091bd0064b4806619e8f00064086067f000138812e11f2cc001208028bd0138988010068ec8000201d024003408001670d2594865c0809f4300035c8028820e9c006e08018a702a2d8805e18c96c00380537dc002a,
  0x11193000d40802c770054c8801c080006768ca908134084535f00027881ae06d9ec00844557cc00260803fbf03efc8800c080082902b0c0803604c394013e02817802a005aae800420818695000154801c080183700f68480660832c7d0000f080300475b0000c0560b800180802f0501f6688054080084100da408032052b8c0010c706a400362a2610000e0aefac0030020684000a08000c51a9dc0804e08003ad04b78c80500801ec1007f2481800749a4001608117310004c880420ae63c000e1890580058094e18f000018808c18941002640a9988022e98dac4025e085c300036080085107990c801008001a5070d1c800c0800511013434802c01d33c002487b144004080e3a4001208018d1000be8804e0d01c4004e0833edd00009080660801a4d163f8c804e08009f502a2b88018c4ce780012288cb40018,
  0x568a4001206dec0001808001a335d39080083b530001f608003cb1b4efc81dc08376ed00015480b20802c35087b588006081b4150001448018050544002c0828440010c37f14003608b4847000018800c5c43c0007202cfac00ba023bc8000608174e500074480022e1f7800600a1e1800fa30adac00424aaea0007e5fb7ac000c08838c00080807a690018c4800c08031390070f48034085ec0f00006c8054d8da9400c20c9d90031e080074b007864813e08009a908cf1883cc080018502170080ca77819400060801aad0058e0801408301810000b88016083ec1d00030c801808000652cb89c802c08000bf1a918c8016080184d00bbf8800e044cbc00100802f8104dbd48012081b97f0000d8805606fa640076080090701caa0802008001d37312a080c47a9fb8001808227410007c8805a06498c0024b023a4003c080005914696480d2,
  0x80049d0083e880de16b4d4001a0800d2b0719f8801e9c17ec00704a99c400120800269080062b00d639000e081462900358c807c0802c8700b4cc802a080134f000d2080121156a4000e0807a590057208010080496300084080cc41cfe8000c080b81900141080060800c6d00ab548018080f0bf0043ec8054080ffd900039c80360812b570011408048080094388adf0801a5a1fcc0214cba27c015e15531800c6080036d13db3482440800a81001914801255242000b608002d70641a4803c08beabf00008c835439ae4400109e9a8400203b7ff400480801b41017d4c802a08007c30044308018339fe0001008011d1008f40801e0800c11005d3c800808032cf005e64804608000df0aa178800608033b9056b14806001db2c0072080aa830005b880246e95500096095cad300000c8012c6bb200014558bf800303467c803480800acf00ff28803c1d3cb00012599cd40004,
  0xd4c4e40024080377506645c8020081c6db0011e4801e080b1b9000140800a113d0c003c08000a70323ac8050080060d25664c8016080050b0350b880840800d030f08a0809c182ec80116098cfc02160c4ed000a8163f000028080326b006bd0802a3ff50400ba061c08003e080d44b00323c80280802f290014dc80663888f00030102ed001b020d57002a80800dd304b2c0803a08002cf035d54801412d9dc0016080187d0022c880200813171000368800a01fd9400d23a48800038080399500b9f0802a37286c00840800be9041aec802808124ab00221480ec08068bd017444801c6ce5ec00c20801cc90dab90803418fa0800126afee400260803aeb0020f8800a080338300111c80680807859004f3c824008029d70a300c813e0802717000b7880887de638009e08c50cf00002c826456db24012608002f50072f8800601d7c4000408a85650000248036,
  0x8019a9013c6c803a0757b0002c85cbe800540800e21033230804808006fd006a40801c33df68005a083fac02a008015b5000fb4808a0cca80007e080329f0046ec8026080276d0064e8800601c664005408015910028ac80100804a89001404856005e3ac0024d8375400120805df1001948809c13c70000241e25a8002808001cf01c278802aa3f1640012080049358845080d40800a21001d68801c080429d004290800827d600001e0354340040085139b00018c801a0800161025910801620a684000201a320001e0832a3100031c802808278b300024c825a0216a001b40801f390245b88008080254f0007e8801602dec4005008004250cf81480540251cc04a4080103900255481560212c0000608000970b8d6c80223e9cd0004a08c177b000074804c039b1c003c080044350532c8074080413500826480160817aef000888800c0802149143fa0804e,
  0x22abf8000e01bbb4000c0800779064ba4806462fbec002008002590800265025da5004e03cd7000181017a000060800107080052900f7e5003410000ad06c54c80920673e802e67c194c005c3e5bec00b45d1bd402b00810903000474808003b96c002e08006d90c6ea080a408001bb0116088048c6cc0800b25a99b40156080462700d728806808026830009e8801c1125f0002a08013190082d4804ad50e78001e0c6d6ed000004800a101fe80032210c940070080017508073c801208128cf000630803203231400221b5688000203905c04d443ff6c02141dfcdc0026b3c0180082080011901a70c808c0928c5f00001480820b3178000e080a5df009404804018f6e400181bc93c006c9038640020080103f3c497c80d8770d64002e24efb8000816a4380064645ea0001e0800067040a048050,
  0x3fd3c8001e080374900299480620a6bbe3000008805a08003cb008d5c80d20c8030000a025794011402901c00666f0a68008402eaa0005a040ee402940a193401f208002e781a92080a408020b1153bf882f808000b5033b88809c080050b066d5080020826b7500031c804208009552c2ee880280802807030768803208027770066f480069e9d88002204c9440060b865e4001a0804a6b0122f0801e08001330c8834800c080010f0367648042025c58000a4b0da4000e0803eef00083880781023f8001201de0c008a08008f50d09c0800c1b82a8000c0883bed0000b080ba20a07400283c572400360804339001620801a07d324000a4c26a8008616eafc001e591d10006607a48c0040114a1400c208b2d4b00008080120800577370604801c0800ef90060e4804a080062300d6308028bfc640000866f6700004,
  0x85cda700016880c87b5b8800ac0804ffd02f8e0801208002ef765264805a019de8001e2d3b4c000e0f74b0002208001c900ab6c8020084b38500008c801c080051100525c802a080046310a9a080360807991003c848086918c68012c08033470192b0808416820800343000003638e2080300800823151bc0801208011a51ac184801808064750008948044080038f0c38fc8028080bf6b0068c480182438c4003008bfbb500006c801408001910230d48088082f92f00020480c8150d5400be0480c002d20de5bc03d80dce140144d78894001010653c0006080033708086880a833b1d8000604bedc006c08000c7080017f110bbd005638de68000401a430001473b808003a9ef46c003c080064d012d2c80020eeb580006080041b18431c80220800a1f005ad88062080b04b0011bc802a081278b00397080940807b5f002b9880120808bf700158480020827cd3000c80807c,
  0x843115000264800c0801ef7007bfc808608006fb6b9b0080060820831000dfc805831e39c008c0800025080023b1bb895006650afa001cc0800f070064c880e40cc30001042973c8025c080085d033e40843e3915cc00320802a9706eae0800c080051b267668804e08003b300632c808e0801c8d00fa50801e087655f0001a4800e08024d705990880120a6dfc00780c2d6400060dd708001008035990004f8800e25e5ec000a08025cd020d4880360aca7c00444b54ec001e0800fa1019e88803a0800b6501350c815819bb7401ba08000b503cc0081521ff9c4003c0860ab700025c800a062910000c0fb05800b0080bcd5002378813808032b3009d88800c08024f701b97080220801afb0546fc803608016eb0029a08006080f9310050ac801808007c90d059c804e2c0718002008485330000f880a81f952803fc12afc0000408005bf0b4288801a08006cd003fac8028080b15b0004748096,
  0x22854c0026080637701f310801e0808225001acc80282b6d1c004e3c14e8002408000b3080022d022c81006008005db0099c081e2081b1cd0015ac83b80805761000e04801a45675800120c89d070000048006710ff8002808002b30b044880060802e1f000ce480200800443032c9c80520a64e80006080023b14c904803c08001af08005ad010825011629783800b808001f700f4c8810e081f849000fcc803e131e70002e08002e3080059900a8fd01880801aab00127c821a020850000e02044c0024080102115499c801c08d424b0000548002077dd0003669ff2c005833e70c00240800d69009b7c803608031c301ea2080060a2504001a080077300c320806008069a30051e080580596d0024608040eb03d3ec817617d418020e276834001408238190012ac800c0800427010684800a080018d00ea48807a18c2e4003c080d1bd00032c801002a684000c0cd434003e04a1380022,
  0x805b970005548012098668001e0b9434000a0288d80008080026900921880b4080309100f640800c063428006c0c7b50001684974400080803145013ed48070d7424c006008092bf00741c80542d888c015e08002cf01f1908258080142f0088a0849809a7cef000010803c81a028000c26dfe0007008194690000c0801a08023c90009d48046143a00006803c350001e02f7f40010080083f00f36c807e08029e300484880240800eb7003b1080300800be9030990802a0800ceb004f74804408006fd010724806a024a8000240d40580078081c01900034880120802d490012e4800c0803277003a5c802a0971c5b0000188024372c30005c080010d14dc2880540b40d0027c0629f8003a20c01c00ae081aeab0011e8801a024c4c00401c5bac00480802335001efc800608000670424c880540800d4f0175b080320b695c003a08016932dbd78801e,
  0x80308501103880100800065112d588008440c080022080adf900780c81ce0807e0100136882c49cc090011408023b109f2588020036da80040902c28001a08003f51439bc802a03b00000602e24400084340508002a081bd930002fc80120913c0005a0800377043f6c806628394000d20a2494001204805800dc080eae50003c0814a080bbc900371481027325880090087cb530000d8803e0819df30006ec802e080018d08001df029a91009604176c0008080319100100c8036557d3800600d431800880616c8001e080004f0800161139615000e080017508002bd015621002a02bda4005e0806439000330806808003d1060f808024080ea710056f880ba1b22f40022080017f06408082580801a9308b2f083ec08b5b8001e0807bef00316c8052100000b5a52f8c072080070937865480380800209089c24806c131944000c01a324003a08000593613e0800c0800a7509d3c8800e,
  0x1debe800160801faf00396c802c080f071000254803a01c56000480800557026eb0801806be200024080497300af08806202035c00f00800a670109fc81de080085d005208849a02186c003c01ae7c008208db5bd000018807a5bba940102080c1ff00029080220808867001ca48026080015bbbe2c08048707350001e166a2c0006028a1800880800cbb05cce8800e39fbb400360f98f0009435c7a800080801c8b03f5a880888f01180036080047f2aa50c802a0806343002418803608011a7005964810e08001b700bc408042080076d23abf480661adff0017c08009f7cc48088286080013346b714832a08c6e8013208257630002ac800e08099ad00443880180800e9503e618802802a4c8001408001390120b0803a084e35300003c806e080f6eb000be080120800065023fec80060800de5001250805a080672700ad14800a3692e8003604a51400021127680018,
  0x8090c5000824807c46724403fe08006d9007be8807c1433a00026037624009ccd15340010080b4f700948c804201bbe8000c08000650245a08050080013d57c080800608cac7b00004c802e068598004a5ba7c4003c08168890023cc80660238c0004808065e30013f0800a080063d013cd4801e08006fb033060802a08001e722ac1c808a0801b410e6ce880440800a57012f708004218ef8002c08001190719b0804608013870e39c4807e08000b508004270176e900c833dd6801f208000ad121eec84cc09f7a4007a08b840f00006880160801a4d0014ac801a08258310000c88022080479900183c805405b65c004808007e100ea2480080e659c000a08000e304402880841ba080007208120b3000aec80449981c40028080001d080033b0bbe9d001a0804be9006bb080220800b47003744800209c6f3100000880be080048b00e2bc801208004c7012fa8804408dfe0000a0815d4500146480d4026d5c0006,
  0xa8cea0003c2e9998005c0a81d0001008120d70004b080365aca74002471affc00200800067039ca4802a080012506cb188040080036d02737880420800e4b0050ac8024081a3f50001a4802a0801d5302a348801e02c034003c7a0fdc0096080269b02e308800208304130002a480726c3b60015409cb5f300001881460800dbd0d891c81960a4100000c5dade8059c306af00040080011901e6f0813e4604c4001208000833a8e108006a6da0c000608000d30800107064c090020080a649002068800c08004192610e0800a473f9400320a4828006008005d5003ea8800408000a701e2a0806808008590212908084080119b0d05988036083d9a300004c80eac2fb480016085233100030c809e187f600048019eb0001e38ae3c00040800a49006c6c800808440510000bc809408016db021d2c802a0d5300009260215c00063539b000be0528e40104,
  0x813dc00a63d25d001140a2be801f20abd5c00025fdca0003c080017b058598808408024af0008608060080cd3d0003e080ac08002f50b29f8828402dd4001da1ed6dc005208044db0011588002087c3400304c76ec004601c368005c0800a1f00b74080241b9e1800666c6254004618c720001405d818003a380000381f1d4c00e0804997015538801666108c004e080125f057ea080062fac3c003608007bb027d68802408003970befe080180800e09328e90817c01ec3801c808298f70000988492080017f05d42482520388a000700eaa8000240800527b1a5a880180800ffd02f208801e39b604000e0800a49011dd0804038bb30002a841554001e0dabe00024080266f00c3788030189d08000608015411388348008087fd53000074802a639428001e0805b1f0092e4801c372ad4000c08ad44004e,
  0x800029080013d05700100600f5dc00072080010d06b69481be0800133080026904b4610028023af0002a10000590783cc800203c298005e03795c000e03742000121441b4003608075d10005b0830c085e28002408de6fd000050805a080092f02ed9c8004a9cefc007e8301a801520aefa402ee080044f013888802e028aac001e0800097053a60c024080048ba5fbb8802a0af7dc000808011390a24cc80460315d800980807e2b0058a881b6188abc00160848b990002a0802024bfe00028085f9ed000030801e08023c900744c80b00802d65060554802a10d9e0003a08089f50001a480120802abb0077e8800c08008270e673080503330b0002808000e3bf658081ca0832a0b00055480a008002570463bc800e0800907007b50819c0800d81002e0881040d1ff000580800455ce2da08096630684004e0224e800cc33204000304b696000200d43600072,
  0x4e2bc00120803f79026c80802a080259f001b3480060800097021f208012140dec000a080079d0084d8801e081b8030000fc80020584a8001c0dd55000b4080276d04e37880aa025c3c003c24cbe400240810c69000914801e1bf7a80010080038f005028803608145df0012248042080017f0295688066815bbc027ed74e2002a601cab400a20a8f70016c428aa8022a07af24003402817c000c08c3dcd000024805a05dd5000440800277019bb8806408061c90203a0800e080701f01d834800a080005908000a7030511004408010e70025e8801005e758004a080789500202c8016129ac800aa08012df07e40c810c080118d064344800c0830c110000548026080046904041882b20291ac01aa9cd580000a9aba2c00a208005cb2aa3c8803e1a35f4002e080346307dbb080c0080003b1f9050804a136bd40100080195b02088c80bc01ef7c00e2,
  0x8004c10ccae0801a1a757400580239340006026af0016e0ed6b4006c0800607004f2c8332097754d000028843053f5680038690568001e08087170089a480540802cb7026d74802e0800241080035f02c4790036080d6310016a4800c080006708001330a938d004a0801e3d06fc50802e80b41c0032dbb11000040804b0b001788806e01b004001e443ed00010136890003631d7e400980800397010acc804e0595780072c9a19c001202035000520603e4003c761c34002608003fb004da880540803eb9000b60802e08000ad0800779021ad500780dec240054080032904e81c808611c3e000c4081f7690016c883de4805c404d4084798900003c806801a5c4002e35473800500a26e800280f2b98005c0819a0000a0801fd300545480122a460800140541000058080bbf900015080062afb640036102b58001a,
  0x10df2802d60800ffb0010ec82c60805047001150803c04e7e80034080006110c110800205fd1c0034059a84001e0fa458001408001af013c0080100800d8b5c74208018080010782d9708074020fa800120808285001d5c80180889e87000034804c0800e2f0ce64c803e029720002a085d5f900012480160806b5901b360805a2d2664000e5c6bd0055e670f7c003c32c5b4001c0800067121a4c8008882004014e61f12800481464d80006080c4cf0043bc803c07b8f4000c080042533977480082726e400960603b000340800a3d2f6e688012026304013e0800ed500a698803e080010d0a7c2481860b6300003c087f0f10000288036080020bdb361c8010080006508001e7045bdd000c0b238c007a080028d00b21080040800515175b48800c08001cd4ba7d0801808003fb00972080b0080e1ef000140804e76fb14005208000e508001b7012c01002c01a2780004,
  0x1e5050007808003a908005a7009101005460de88000a084bc290002f4805441b0bc003e080269b001720805208002b32cb65c815e121b40011808048f7003f3081100801ce1101410807602289c000c080062318c264801a0800cbb00cb488040080905300094880180925981000018821c0800119080035b02c4f101ee03904c00a6080027711eff8805a08068bd01c34480320e2eb001b008008db0144b080e408012d1070a48803c08000df053330800c265958002802fc8800120204fc0072080008b4f860080daa31a7400ae80a0100054595a6800d208038d70012dc804608002b320ede8802008000491f0e28801608002413cf9cc802a0999f37000018804e03c9b40044b0b06c00dc0800c830d094480301fb2f4010e06c600031a30740c001008004e101a10c8048b7ae6c00081001a1700096480220804d41001698801203611400140856c400300802a650cefbc809a,
  0x97134000c080052f0123b4805008003971cb5848046080dfc3002208800608022e100380480120b1d08006002f8f8008c0812a5b0036d08210081069f004f30833a0e33f4000ec3c560001e0802c0903380c80660803b9f0043b880ba082f8fd00010481740801a2f001d3c807002dad4003601cdd0001808000490800101114601007808000b30e6a90805c0835257000818805a1aa24401027f2b200016055f5c00300808bbb009054803002d0b4001ebddb480050080013d05ff788018116d5800040337e0002c081d7f70001a8802a08a402300002c801c0353c40102080099b3221e88078080076d0a336881bc220ef004a62f21ec001c080022d01004480020802597003f28803a08057a9002e74801e083f5d1000228801a02359c006a08000c50338d08008049300006a04b7d4000e0800c11007150808e0a25fc700000c80600808bd90004ec80c00821d510001148062,
  0x896ec003c184bd4003cb8505c0016080195b08e380804a08001b700f23c83d008d443d00006c800824bcb4000a0800709008f28807e08059b300069c807a08005bfd496088162080007f065044c1da31e8c001e008001cf08001e703af01000a0806cf50006e480180874b1900009c80320397280006359f74001608003b33e5da0802c08221bd0000888024381f80013084c1200032067c5400a0082307b0001bc806c5f43cc000c4b8d3c00784c31f400780800f4f0037bc80d80cb91c002a0886dd3000048804808025270d3848839e0819b91000104804e064240000a778524001827080400241546bc003c080001708000b59de955002c082e3ed00007480a60802f7d000b28814608005cb69bc14827065d784002408007e10369a4802e080010f0f8a4880120802ff908769c800c0c56ac00361e9a200012874c8c00600cfdec008c0a33640004,
  0x80038b00b12080160806949000aec808cc99b0c005a46dcd800ba09c2d51000014803413431c010204f1280482081447f00010c8010321a2c005408013f30032948014088e033000094801008032f3000474800e03b3480028065d1800da28d314000c080035f93538480186a7f74009a0800dff32ca788074569110008434f32800585ae0e8007a7c8bd400946f9e64000e7d408002260800647033dd482dc097483b00000c801e08004ff019d4080180d58d0010408018eb00239880222bacf400500804d65028b64800c08036d1001174804e7432d00028ad6b200038080290301cc7081ba08093b5000474829c080035505afbc800c151e7c00160807dbd0123c0801a11a2a4000405ecec0020373abc001e077a58009a080026b54d4948006c32448001abb5b8400a25adfd0002a541c240030,
  0x8154930012a4803a0801e07003fc080080814e5d0034908006044b84007e01c95800180899ab500003880600800a97011dc8802a04f1fc00300d7b7c00ae9b1538006c08008290500b080120818013000974803c67d2ac000408014990602c4801e0800c73017850809608027ef000cb48072086dd3b000060802408024a1002928807e08138a70037148008080394d004c24812c087aa950000a4824008008510043b48012afdf5000300275b0000408008e13c172880061f4eec006e080e585000140802a080028d00df1c80dc080453102316c8048057c840038080609d00399480040802b69001d1c8042080085f00a2a8800c08123650001508584080abf1000158809a1d86140006a35a68000608001fd01f554807a0ce45800420804d0f0011b4800a0806c9700099080480803d9100276080b6080059300388c80060801c73001048809a194214009e0801613008a9880d608066cd022b8481140800acf11c5ec8002,
  0x8063ef0086d8801603237c007808280d300006c80480803ba5001a4c801a080060d00c6e880520d3ee4003202ae3000160cc684003208004a90039e081a203fdec00bc16a2c403060a0b28029a080843b0003d480760859f6b00004880a208006790570e4809e031fa800068aeaac00040362940018070f5c001208003979073b0802a728d84008a1a58d800020800ef90074b4802a0804bb3000850807e08011050134fc805208002a5080040f007a7100b60800bf5006ba4810208002ab01ba00802a76b28c00c60814add000a60801608008290071dc801801fe0c00a208000a7614b80801e073a64013808069d301581c82ea0800fd9000e0080c40801d99002e988012082ccc9000114800c08002dd0113c4801a69f3e800040800be105040080380c6110001e080146f003584800c080c547005ffc8088ae6edc03cc080136703f8f4804a0800185038600801c0807d530032b8828a,
  0x80266f0102b8800403024004101e79a0020a08000610800101413ccd000a496ab80012081444f00024c80061318f800420801069001254804e08558cb000048806c08005ab00357080f20b830e9000004805808001c94469ac809e07390000ca0800985011904805008058d5023b54800408013572b2cfc804a4b3eb0000c093c6870000288064080032900555080e4080d2590012d8800c08008f5015810804e08011f504845c8068065ec40088080078d293454801e08015250cf168800e08000fb011234802e444240001408339ad0002788034080808d00339082b40803c6b011728851c08103990001908034396618000248800c0028085b3d9000054806e019bf8003a08001f71aed94800c08006173401c48006026520008c08031670049e8807263b4d4001208006ad107240800a51fc54005c08dea1f00001c804608000ef02eb78804285faac004a673a500022099ef400180800d0300360c8062,
  0x2940dc003a27469803720803fd30005dc802a5d91800080082a15500028080e808018c70081f084560332c400060835cad000048800608000590657b480180b8e6c000608007552b3a1080780800cb50015c080387a4d10000c0b7cb8002e080b22d00771c80022f6228001201c36c005a0802c0f001600805a03fcec001808005cb03f1dc8066835930003008016cf1bcaf0800a080009502cf6480084d95f401ae30ea3002e80818b9f00012080320c8b6c000608002f5112330803009bfb4b0000108022035e1400383a5c940006089125b0000d080363de464002e0809cbf0006d88008080d5b50004a880120801f51003d04800a01e000001e08001394487348110067f9c006c07f454001814e90401da0d6b880010d4f1d80072081509b001d34807a080044371c9b0806c0800cb967fec88142081b5c30000b4800c1edc5c001a,
  0x80035b0111d0848008215990010d0800408011a500a728800c080046301e0f0800c081e8590002e8803c0a9f20000c0805d6d0210d88026081170500032c802801d81400f208004e11569f8829a0800c5b0018c480220fb3d0014608057b5000c44804005a804006802269c001608003cb00589880900800cf133fa388032c6b7c40022080434f0009c0801a08033410083d480105ce2fc0036113e80001a081e61100008c802807fcec00200800e2f0043dc8064081e007000da48024082ad4900033c80020809557002cd88030080f42b0001d881000800ddb035bc880240808f6500b40081e2064c54010c08012c103168c857608003e50479b880242fcfd000060800ce5006144804a152d1000720802d710005448042221c98007862154800303f1dd800d8080aa810001e8800c080074b04cdb0802808004e135868080020808861000c7c800a0385c8001e33941400140d5acc006c,
  0x28a8700270080006108005570251b1002e080c6cb00102c80a4025d9c00ba284d0800dc080064d09e520801808036e3013cb080180809539005d0080b408008158e3d888054082027f0001b080140827b590002c880700805c4b002748802c080f38b000170801608042e3003e94804a080130d0776b081725fdfcc00720800581613d28805608003fd080044f0129c500041dca84005008006b900c7e4806015616c0352080c8e7002b50829c080db23007088806a080062302124c80683fb2dc003c080025f107ce4801008001338c2fec80ce08000890290c0804607f9d4001a16d780003c031f88006408000f108001f301374100260808b21000a048082080001f072db080020f0f140034080160700d7948060700be4002003279400364d9f0800c6080161500cbec80a209efc800b20deeac0026038c48019e08214d30000bc80240800175080028701acfd001c02ac0c002408163750003e48014087baf1000034804e,
  0x9ec275000008801c080751f0015f0807a086db5300005c8010080187704c2fc815c220d3403720800097080017b04f741004808073df0003f08020080062f005bf080240803611005758806401e5a00134a7c7c800b41d25d0007206d37c0058cda42400540ebaac0024080024b008f34803208001df00db3880360213940030080363b00065c80660a6fd0000601f2ac0052080d15d00282080d8080106900135083a40801051015478829e03e274016208004450057788036080037700699c80020800b11002a088054080d65d0043f0802e13167c003e08000f1054ae8801608a4c7100002480b008034f1003fd48048080d96f00073480ee081600000808dcc0f00007080223eec8c004408032cb00d034800a0804799011a30808008051df0013f08010080183b151830801a95702c001201b818002e0800737003dec80140800fa3009094801c01fefc00960800e6b0eac30801a080e28700023c8336,
  0x167df0000c08015430469388008aa0ab800280800b4701f5d88006119c040054080606b024c9c802a08001af5e6d708032476bfc007c099054001a06d600005a0de544016c3127bc0026657758003a080018d01494c802c09c16400240835d9d00008c8034080157d01493480120b57e800c021a8d8001e098316900000c80020810015004ef8802e16c9d4005008191e1001e14867603d2600024080ac2700160880120800aa9019dc4800c0800e5904a394808008fd9400281ca48401a60800119a08ac08012c8ca8c00780db0bc00d8285a1c00b876be940014082757d00054480220898135000060800805d9d00036450fa40018334ff40040080088300695480140800a7f00153480280802f4500168c80980813b6100019480180f3c4400220800469005fe8800608009c70267fc802402e17c00440800bf500401c802a,
  0x8e7cdf000020800c08023f9008fd8801c0845aed000390801a61b27400040800a8100561c80c63531a800ae080cc43001b24801a0800f0700ff28802a8e44d4002403c2240028088092d000024800e0804d510009d08016046d940032550a200150080020901f540803a01d724007a0cb098001c080a85f000a20805608623401e40806079000ef484b2546e3800160cef34003e61b3a0001e0e894c005a032b3000065a68240084080bb9d000ae48016080353300057080424d3334002a805398002467e090002a0809e53000ec48102080085f004548800e080359b01f13c806a549a380054081a30f00222080120800d4f08e7c48026080011b0137f0800408006f100e8988008a5efd801180802c3903df6880f20812fc00ee081d1c10008e8814c0af49005880800059097b40800a01f77c00322f8ec800aed184d4002e,
  0x8004eb009e64800e080507700c21880a00810ab9005718801a08279e5000dc481203124240012080015102ee5080a0c7fdd0004e3083dc00020802665016df0807c032928015202615c01ba238aa000bc081bd01000c68804612f66c00084364e4001608008bf0053a080442424f8011802cad8000801f8b80042084400f000034844a663880003a080035900a26c805408035710036cc801a08003df045650805a033cac001608261eb000270803208183cd0004cc802e08006fb00e55080a44f6b9800160800b930627fc801a0821193000488800476b1e0003c0807d7700094880ec0a19500078080157d1aa0e0803a036b1c009c080135d0046ec801a080008902d6408058032df00014080329f008be880ac080112d1c5390818e08a0d9500005c80ac063114000245bf18069c12cce00058080ddcf000150805608268870000a4801e08008db0ca1a88054,
  0x605a0c0048c3909c00080814017000c64802ed851480038af5c0800300809bcb0001d880042260e0000808018eb0036b0802a72a444001e0803085004780802e0800a7b6a572c80060800233be08d880248ee27000444f5c2800160801541168b7c803208029870627c880a24cfc9c012a08222910001e080fe049b44064e22d6f801ce080b40b002c9c801c0802ba501ee1c802c025264001008004811c53e4802a08008f907b408801404c7c000040800e210014b8801409f8161000010803a1dfff40026023f50008e08002ef071cf4801a080161300ce8080469051e400847fe6e4003c0388ec002a08009ef0059a080260854e4005801ed44017c0c85e3f000004823e1939b0004411802800700a735801021f1f940026038048008e144bdc004808067c00ba0fcc1800b60b76ec00f4,
  0x9129c00ec08001eb0800209024fc50036081d387000218803a080128f1091f480080818bef000b9c80160801fbb0034f880360802b970034a48014081edbd00016480120810fd9000ee08060020660002a080048b00772480360832600010080215900c6c0808a080ab5b00921c80240800061080009504caad001e1f2fa80026080597500532c80d2083eb3f00023880240a170bd000010813608024af000e04815e08016f700572885b6033d74004401e9dc000c0800e2178957480540800dc70053e480100800d8b46d82c80540cf9fc01280811381001ff4806408015cd023064804a08022bd08a0e08004370f980014081d66f0001d0802208057a1001ee4803208014450fce488016135bac000e3c8300000a08005930b0db4803e0800751006d108054080468d013778803c1292f00022080074b00a89c80560801fd3021860801c1a488806060801e3d00114c839608000530800119b3c0710008658f600018080023b08002570313110036080e0d70006dc8028,
  0x591ed80028080006d0612d8801e0800ad900459c80080c7e8c0066182ef0002a0801b550a4eb48082080059f015b288020080368b001468801805f4080048075b48001c42a74004aa0801693000aa483c03fa46400020800cfb141458802ebce5e40050082dc190001cc800c9956cc004814deb40060080be27008c8c803008037f7015ecc80184e2024001e028b8800602e770800240800e5d011570801c466a58002608007270ffd84800c1e5bac001c02b1c400aa08006f1047a68802808000df069258802a01fb3c004e08c3e8003c9878d0006e080096b1bc074805a08026530283c08016080008908c364801e080098f0ede88800887048801bc080016708006f700a031007e0800bcf031d6c85c8080059916ee6481bcbb1d9c005408009fd44d264804a042b9000160aff5c00060800a1f0703c88008086ba8000a376c140054,
  0x22afa4000a08009250284a0806001c3e00020080b33f000620803015c980002a082028100031480f62b6340001e0c146e5000004805249aca0035651ebe400d60815ed10001c8800c0402900018081f2050000c080123db72c00dadaa9f800460749dc01ee0cba80036008000830800161045d410004297588000c062d600008080026b08003b30097f10046080013d03e1cc80200805e4500400480245786a4001e081546d00014080224bb84400240800083a1a1bc800c080d537003aa4801e080279d0e4f6080207434e0000a0802717004f2c80500801e9502bea480ba080006508002092c99f9000a08005cb020f1c805408007cd066624804402618c01de0846beb00007883ce0807e910073cc801c0815145000a4480c0093d3ed00000c8054108264008c0849fcd00004c80041fe27c0066022350000612e3dc006c10965c00020c41a8004808004251c10c88030,
  0x847d910000448252bd33d000b2080058f029bbc81e00816c0f0005dc802a0801ba701eb28801402ce90001202092c00ae04e4f0002e0edf6c0012080036d00a950801e024dd4009003459c002408011d7147b1c8036080405d002280814a0804fd90011dc82467994a0014408148f30006d8800c03624000800b1ec0004009bc4000f205563400a8080023b0c03bc801238e02800540296c000180802861000cb0805e1538ac01149ed3540032085f1800906a3ce800420e09140006080777100f9e8800a5c901c00620800f4300df40808801be7001be5f696c001809efcc000c080464500d7b480460800fad07c1a0804801b63002600800a13004d30807c080af75002da880240824f2f0000f08048038940006008000656abc0082fc94862800a2080082901ad9480ee0579480060ba4ab8001a,
  0x5c85c003283a2500028080013d65dfc0803c05ec9800381389b8002a093a64000c085f0990001fc804c0801247037d34815819a8dc0136080018d0705788060723eb8002a0800d555cb824801e08005d1311d1881ca4b4f9c013eb281e8002e9f61ec024208000970217b88012357a3c00526c9a500002080671f000e2c801c0808cc50076bc803e01bf38001008674dd00007880624ac1d4002aa68c40000c08049e1001d68817e080163d003d5c835c04792c000608002f957794880520b69340048300000395af54806e080150500419880cc08003471a9e408028152310000c0803a5100fca88018080d42f0056888030184158008c080059501dd10800c08a4e130000388178080044f03022880d4080014b34e580800c08014750105e8818608027d100230c806c2c2e04001c130e0c003c52bcb400020c0370002808006791135808056,
  0x874e8d000020804808455bd00011082f8aa7ea00012080468d00ed3c800c026b140024a4d42c0032082d683000118800a0809af300038480020383e00006131cb400700a7f9400180833cc70000fc803c08004ff003a4480260800c5f0032c0806008031c30008808024080135d0161f8815a08004810be3d480360802acd053cb8802c340c400036080080f00f0bc803a33a4a0021226f78c037808001f70270f481080a04d401860800be90552508082704634000820957c002208ac48001408146b70031f0809409a5480032654a4c0028080004f080018d04c8cd008408a206d000024802408036bb006cfc801e057918002001c0880016080103907ec9c80300e850c0006081d7bf000330801808001151d5d40805a08061c90013d48012080b1b3000168802608005d5002b4c802a02b4f8008e10e1bc001408fa3e5000044802808026b304658480d208000971521f081ce,
  0x800557bad6d480ba080d04b0005e8800eaf86dc0180296adc014a080046303b7c8808a2271bc001e080035f03b678800a083e5ed00003c844c31432c01420959887000018803808224bd0000688054562420006c17d60800f06fe39800040800407013aa0804e080051100771c801e01c218002408003fb3dbf00802c08003e50a4818802e29f03400180cea3c003c080e375003294804407c72c001c86f1fc006608098f5000bb8805a5d2f6400e042c9740004080019137be7c8056083a9690004f080403ad910007e0813a6b000bc48012080b0e90009308060080075500e430801a0808bd50018048022080033b04f93880380a5d17100000880100ac5a80108080684500040883b6081e3130001dc8042054628003008076db005008801620439c003c0973ec0030080064700ce9480067521d800240d3ef000360800a9371e80c802408000e504ff74803e,
  0x80acbd001d10802a050634009c0698f401e208264000300b33e0008e08001010d2924813407520c064008015910407ac800c08001eb022f74802c089061f00002c802838739c00120d90980044080010d016990803608066010007c48018080065b46dd4c80240b64bc00720bb4c800223d949400486592ec005a08108cd000420801808009c709eb508090079350000808063e900604080de0800083067054801e08017c90009688064026280003c5d3d68004e048b340018573c2400380698fc003c084cb7300008c814208001bb08003370107d1003c080092511a5e8855808000c1077268820a0281c4006208073570061d080225ac53400080d437400302f18cc0022080327501bc78804237b39c000208035510079308006080004f0e0e6c804c081762f0022bc8006080f23b0001e080680800a8b0bdc108012080198100ec2480842016940004,
  0x8345a10003f0802c0806f8f001828801644505c000e041650014a0802aeb02bf6c806a080026b0a4da8800e0827473000074801c0852540032247130003c08038e100167883520a650c300000c801408007131d5ea48066673be002920822159000174805c080008904238c802e0808ac100241880208e8658001c08009ef00ad7080326dc9dc001608000bf6fa6208030080007f0ac80080781f581000cc0801c2709c4f8801e4e221401260800097017d30803608f9739000054815208046d301d06080360803611008bac8004080094f07f05c800e0a10f0009c080e37700029880425a2f54013210000ef07b2f0828822906001ae75654c004a080c8b7000df08106080e875000ad4809c7e96cc00080dad94013042db0c001a08098150001a8808e0804783009aec803003974400380804819011f74803c095a5c001203be4000160800a75001d3480126b73900030,
  0x80082101e1c8802c080062b028fd0803a0800329004a4c802c1fecac0096221a8800961f67cc000408005b3148794803e080808f0001b880540877bb10000808078080089b01ea70802257d83c002a0800a995042b88036080035b04404c80560802f6f000aa080280802a8b002a308030080059f002e50803805114000ee0802d1f007cbc82a8079f0c0262080010702a2d0807e0370d4002402b3ec00380800043153b8c800a08002830070f88090080c9eb004938827c23e0b000200814ef70002f08070080210d0453f0812815d8800030022360002a547504001208512ad000038800a09a74c00f208005ab0115d0800c03cfb8001e973d54002e08100c300090083de0800cb3091bfc80660803ed702b72880c208036e9000b8c8162080046911c81080062df1840022080da290008a080de3b426400c60801bc5012648806808030c700b4f8800a0801087059ebc8008639494009a,
  0x808a1900377c8040160794016a08124870002508088084120043208008ef004c5c821c08000fb0c468c8030067ddc00241c7cdc002c2ec24c0046028f0800080282080072074444004e0262a80030029e2800180800e6b017578801008021d7005898801408000c7b9e330800ab8a31c0020080166f000ebc80066bfa500004027528004425832000c60802b6d01d444807805e2bc030c0816f2d00089c8042039fe801b4080009d046e6080dac66b4403ac081ec5f0006e4800c08002d701dc7c800c9e05ec00021def6000760824499000e7c802418a014001a0ae428003a021654005a12f090000c080076100865880360800b6f003b64801a0800b650019d8801e0809e8100c6bc800408014b700456c80d40800709010dec801c0802dc503822c803e48cd5801a402b25000f4417df8026694e50c000a,
  0x135480005c025aa801860d83ec00fa16c128004a08380c0004080da77001b5480540dd4fc001441dacc004202fa88005e15a56c0024080016f00d4ac80b00849bad00010c81720800b931067d082e29c41ac00060802fcf0165c0802c9192e800a8080018d3c01b88018143f6800580800acf0040f880920809c2300022c804608032cf014b98803209aa36d00001c802861bb04004a15ac400024080022d0800313006a2900161f971c003285766800a008019990036d8837813cd2800ea7ac874000c08006850e7bdc8050098250f00001c80900ebbdc002408242cb0005a480545a394c016e852f40002e080006b08000e3022efd003e081e7ed000308804ebd7694003034c2ec0018080421f00091c8084168a04011201fc50000e0286240082080062f1c623080240334980002080597b0126ec8016080008308001c10db109001a,
  0x8f2640052225c60003c08066cd002748803808003f5107f088028080144500c678800c08001e774de7080ae2a44ac0044080083f031d2c8244d20ffc009e0801a23000e38801e080011901c28c801c080103905523c809c08062ad006bc4801ad6cb080054080e81900016080124589ec007044466c003208019a900114880880802ee7027df8802a076af400f008069bb006e1c802a084f13f00006081b801c4900018080018508002dd015701407202e82c036402178c03680808ba90002d480120801ca5013420801603cbc4000230faf0002e080ca8d0061bc802a079980006608016932672c48012080002f08000354bc391001a08000c5420a248048080add500058c8052031b18003c04a0d000660801511004e9c81a00841e7b00010480d0d4b52400060755e8005a08a139900006c801a0800fb50398f0802a08002cf5ce514804808017d5079a6c804e080007f0ce8d080160800281005c4c8072,
  0x3b79b400267cffd000960800ceb011614802408c77c0076081cf010012f08098080336708f80080280808951000450801a0d40e400cc02418400100800985480d14806608043f1051b288020080cde7000188802e080011b00fdd4822a0801387137f9883a008008711c41a8808a67398c0014081f0d5000244800a0e599800543caa70009c0cb1d8006214be2c022012777c001a080004705f1a0802a080007f080023308b7cd005e032430000e01d534001e20b948005a0840a2300046480103119340012080083306d200802008040f9009f4080068bfe34001c080044f021edc801802ad440062080040702267880161553dc004e08000a335a8408032397d44001e019fa0000a080152b02295c807a14c228004c080074f0bb980809808000f13edaf080460800c1108c85c80260800a7f00393880345e17300446080010702089c804c080f04f0038048014,
  0x10e900000808004cf00911080341b0d980036080df87001b84806e180940000c0800c730f2558805201d94c005c2d9c7400128a6c9800ee08001371160ac802006edf40052080011908001af03e3b900bc080033b080045501447100a6564f24002a60d650005c027e0800940800191ca959080aa08002ab59ff7480fa080074500a1b883ec0801525004f30803a59a42c00120a0398004e080080f0029ac806808016e52aac1c802845ff540026080434f001810806c0803923005068802e080013308005d10190a50050037cc4002e08000e304ec00800282cd5c029202b638003608009c7a453ec802c0392fc006a08000fb080016f023941006c04dd18003e0815fd9000b14803a2c827800564e7cac00a608001398cb980806223b76c04de08004494b630080748101a8003008005d10d5508801c08000672398808066100004f03efac80380804a39027d548022080009d79d4008012,
  0x814b8700042880e2080d16b00201c81e80805419034384801803094c001c0206ac011c2fd7b400ea080016700a7c0801eabb5c40028096090f00000c803c0800fd30021cc800208001eb010dd880460804dcf000744805008001afcc464c823402f1f400580801c4b04c974801247b170004e0be2840324080047f01223480960800199d422c0802a0ec66400183e804400420805b1f00dd58805608037a300e52480340c5b2c00ba080003d0dbc3080180818629002100809c08066c50008b8808602021c00120804c0100c5a88208070d2800320b935c0004036cfc000e0800e5900400080100b9220002c08016b5003de880360895fc00520810d2d0022988008027b9800780801f970008388012081173b0008d480183ba94400b824ef94000c08007e13e036480540800869030e04804a080337f038c60802403c518026a08003fd0649fc81a208008bf0bd6008180,
  0x8002dd1b249c8038080166d00b374801c0d9704006808005db0083e4801e08006fb00daf8800a037c74002a080440b0013808096080059901032c8038042be4014a0802309000f5080d60903fc0026080163d0e0188805871ee18000c080035f049ef0802604784c0028080063d00477c80180289bc00060647580068040fa800100c91f8003c0800dd300357080c8081019f0008c080280800e4b0017708020080023b03053080420802ed30092d482c201c7e8039608002ab01875c80f0080113905a4bc803801fdcc00660407e0002a1d0d34001c6f066c0014080202900107c801808010c902f98c802ed66e60007808006d905b1d080cc080019991ab3880cc2ce680003c0c8ad8002c0803a2701d630800c03e5d80096069afc00960806ebf006bc0807e08016af0483dc8142080c55f001ec080e408001dfa97dd880203970a800f04579b80048,
  0x6629200342180874001c080055d002a54808005f474000c0800071080048b03ffdd00c484159c008c3c094402be0801393027970814e0acd1c000e08016970342f8803401b5d000120806fe3003abc804208001cf202b18805001c718000a02d114001208010f339dbf08038080094300a160806a08003e508a68480140547ac007c083b32f000084808408006b90021848374080062f029bac802202eed8006008013f9078e2880324f532c004008273a9000d4480aa083c7010002c080040842f2f000558802a15378c0072031680003e298f4c002208007094baec08428080275f06715080be228bdc001e036138005c080006115e000803603238c003c7aff9c001c08055d90004bc804408007c34fe494801e0801a69008b6080720801f9d001574807e08039dd000dc0830008002ef0859c080ba0804ffd006544804c14ffdc008408060f5011cdc8030054eac0018,
  0x7667d80016080303b09987c804a080565d000d588004030d200036034b2400e40800c9d3ae8dc803c01f644001209c9900096080f30b00018c8006022968001801f818000c0dcd70002602018c000c080041b008354805405b46c0088849d74002c082c023000b24803a080095f2d646880080800f250830188012080f7510045f4806a0808bd90082e0810e02dc0c01da11f910011a09a524044a0b23f800600fc9a8013e0ab03c0044099f49900001480300800dcd0a9094801e08121cd002ed8802e0800a5700177c8074080187f17ed8c8052080042501f3808056076d44001e0802777000bd8800c080127d014c80800c503ff800840800a7f1b3760803008017ff109d0080060bcb61500000480160800ce3008a48807a08000a703a774802e0f40f800061b56c4008a0806f4d00ece8803c08011270674a0800808002d7015b3080120beabc0066,
  0x802fd1011a64801084984c00720802add05f088808c103d2000044efe8801f43268f0002a69966400ae08018b3001e4080ae0808e73001bd4814e080251900091881a0056638003608003f503b53c80840325cc000a08024b504cf80801408027e300602880d008002410800355032b090002a18c34002413e214004008150e30012b4801267aa7801100811905004a68814403fe6000e8080003505ca30800c08006790071b880560dffdc004209f0837000008801c041f70008a0803c290332ac8012039348001a2467fc002e6d369800300f2a1800e00f68f800640800e8f2005e0801408116e7000158800a0803541000cfc80200838963000574813208009770058c086845a8978002222bb94002a3f4860000e082c13d000a7c80162f45b800180aea08001a0801511003854803a3cb880000c08000b3080025f01f609006c2435700014,
  0x803a7901626880a8b1d8e8009a5957ac001801b36c011008001b70f24f48028080384b0003fc800208001bb011e0080460807441001044806e081541f001ee8821c080214f0417e083cc080013302c24880ae043e8c00700801e4f02a4a4801e08000c7034710804e080008908001b12d2b1500c80802c23004acc8082094260006e1e92d4005a086415f000110800a10faac004808a963100003c80505ac6d40022033bb80030080009707cd8880080840b010004d8804eb5651400520800a390eb758801e08002c500db2480a209289bd000018802608003d100df0c802808000bf0800167196fa500c6054f90002a08032a7000564808a0800c0b6ff708806e080e4af004f6481ba2caee8014c0802ee7026d2081ba03eed4016e080004f080005303813101a408008db0507a880bc12c590000c08000f108ddd8804e08070cf0022b48004080090701380c803e04a048001c080033b0355e0806e01978400160564d8006e,
  0x5391803780800c412c751880a80a2e9b3000008808231c14c000e0517a8001c0be050001408003fd041d9880280800d21381288802c080240b0007a0813c08024bb01a928821209415a50000148022080013308001a3192841001423f108002e08000c5080030501e565007a0800425004b3880100874017000048801e080b4b50004d48006081889f000360801a0801ad700085c810c0800f170493ec803c08005cb03a0748272b7b048004e0802659006ed48034044544007208017f500105080840345a8015e8b7054020a070f1800060801271004aa4808808020b90020ac800e080180712a9c080700800a610050a0803c0872d91000168806e37abf4005e7e1110002c080080500611880164b69b400500804453008a348034c11d84004803cf54002c197504000c0800737024af48016080003b08001f7051eb900fc0831e290007208008427fd0003429986800360800a8b27f69c803c0808441002844800e,
  0x8011c503ad348002080422f00366880125862ac00820669c000ba0438540068080fd0f002bb480ee08018df2644e080208e32e000a250d79c0108027f6400b40285bc003c08025190694b480480f8d7c00c60814c630000b080fc0806593013a3880160377040066080955d000f6080ec0804459019e88800a05be3c002067309400ca039720001208001a501e984801e68c580007e0802ec304c404816a257bf002260801d5d0025bc80ae0805e1b0080888054045de0026c081b4af0002c8801008002ef33c16880ba0803e6500ec04800e0802807032c48803c65d02000180269b00036080065500277c80665640b8000a7eba0c003808018fd004114800c3eddb400524ff2a80092760e44000408001070800557024f6d003c080bb91002d2480180a729a700000c80364618f8000c2cc6a0004e161b5c012e080058f0086788030,
  0x23714400240800647003ce480900800a970016ec800c03af5c00200c6ba19000004801c0800443680c7c801808006fd4857b480180850c5700009c801e0800047078588806e0d066400222df37800020ba4165000004817a0800ed502723080c608000b3110d8c818608000e301d8a880d0308028000c5528a000a808000e50d3b9080060813cb5002fac80060812e87000258803208024cb001bbc804008016750299c48062080015d02df70802e0802ec10025ec800c1b5b5c005c0802441005f5480ee92b69800680805da90055d8825e21f05c003408025310020348012080036d00519081e808031270007608022c0b514003084d44c009803ef3c0042201f38005e0800259082cec8030c115ec004827071400e4155e8c012c119bbc000e01f5a00130080a3a5007a40804a035c24002e05c9d00324080032b08005510062b90044080b26d00370080ae080016708003a900a87d001c,
  0x8047dd00ffe882040802b97006b508010080153700bcd0800e11c6e4025208008a505f390840e01df9c017a0d21c0004208005cf00523c803c053d44000a0800371023a90801e080113900141c80600800557003264803208013490039d0804606794400180802263009d2c807265d210000c080079f1e5d48802c080469d00cdc0803a4f1dcc00240800f7f00644480ec0c067c014a0618e8010c080022d02af00800c793e780014229dc000f408001eb00d6c8800e0584fc001c08001e7014b2c80020821295000080806a56373c0212b378f800fc080013d393eb080c0803b90005201fd64000608001250718e080080800199009170804c5a2628003c0800d0f8142c08018871890001886b560001405aaa803ea082743100014c825205d740001607362c00320800815080085d001c71005e080a74d000c9c80420803f0d0609f080300800b6f058350805a,
  0x8653e900007080a00800c0b00435080f6026bd4002c0802965071eb4801c01e384040a08102130001c084a408008e10108b8809c0800e710388c0801e06e42c002e08005cb004fc8801a083258100035c801c03477c00140802a6d00290c8040313194002a28b6c00054090a377000018802a080127d05efec80180402b400060442c800144d42200058086d90001808024c5090300802a080ed400b008027af00085c8090080349d008d94802407720400fa08003d711f2b0802a081a8f70005c480020b81a8010ccc1080024205ddf403345c2e84016810cc1400d2080b07b000d208014150e78003c08543b3000280802a0807c670030648016080010d00db00800608018c1001374800e080060d266fc880b80800fa700c858802c0801723007e70803c08013d9013018800a20a654000608000fb2f4fa8800e4bfbd4002e08000830800347052e0100328d3b840072,
  0x80cdbb001f9c804c0800067028bcc8158a95d04008a080564b0005f88030080ab0b0003e8804e8f32b4005a01f49801061800007080006577c07d008420166c002006c1dc00100801fa500495c800208000a708000d3064061001008009351d3ac0803c0813ddb001cc880f20e0c5400640800ac10116ac808c0f1bbc01600804243007914800c0800bc300147c8062080586d002018801e08003a10063dc805a03e9f8003c080173305cb00824408cc7eb0000188080080018d0098f8803a0815ad9003054800c04d724004452c30c001007b12c010a08013eb3190708018a0d600018a0bedf4030e083a48900023080580fcba0000e8b67cc002a080015129eab0800a0565140006080019901a130803c08000df470fb8804e048024003e20000054cea008018081834d0001708028189780003814ff5000480b5a8000342002c800241b1a70001408000c1229a98800c,
  0x2f114001eb61fe000060733dc0036080018d07850885340800d8d06448080580427b0002a0b45ac000e0806dc100aea08042080003d07571c82a6036a70004c168108008408000b53480f0805008051470007d08064397c680012063d140018080066500a704806c15dbb40012082a1990000a88014082c8c30000b080040448c8002408008050027c080180800097080035503d471000c264d680036cd4ff400cc08002e70053f480389aff7c00340800b15002c4c802c08002bd02af64801c08440e10001d4801ecbac3000b4043668000808000c7080029511d7a900342c56b0001a01a18c00cc658cb400160800fb3004b18801808000530864a8804804de6801980801ad500916880a208002090249b48288b21f7c01ce0796f8011a0a0d7f100000c8026037118001e6fb47c007809b430d00001480a80807f43000314804c08111730002c48050,
  0x2a7318005801ff68000c0800c07016e00805a0801b470018cc8206080036d0878c0805a160954000a08005e7878fe8806e9c8a4c01600525240038081bd7b000224800412bafc00440805dd70061e480900808995012e1480880806a3700675c80260885a0000a82f554008c0807e3500fe8c800a08043cf0034e0801e080d5c7006c54809608002dd11b2188066080004f0b6724802c08137b9000b6c80280ada6c00920800ce50172a0827006ac4005b20803b9b000acc800a115cf8002a96f81c00240804ded00038480140801a350204f480701c8ce40012079e0000260a961c002e7822f8006008000891f38a8800c0800481030a8080aa0800e270b09a4803a15ad88003c080010186de4080320804291010aa480c608018fd0d7ab080400801e2b009c30803008000c7022a1080780800e2f203280800c83fb3800665540dc001e08002cf466ce0802c08001990c9cc88036,
  0x4d1920047a08002e3017614801208006790041d8802804d688008c08103c30042208006085a30b0000348036080023300f818801c866370003c02bf98000c0406e0001a402a64000a0800f53004158800208026b300215c805a08005775ad6608030080005902b000801e080028105ac2c805a9694f000280197400002085ffc50000dc808212c1680020084281700003883a20801871000ae48124052c8c009c0321cc00120802ba9000810806608215f500083480bc080ea4d00336480be086a83700015080b6369aac01ae0804f0900133880a4080092b00ebc0801c2638680044080134f00c8008034080b087000b288006080a3db000b1c8032080862f0002d8803c08014450472108010080025f099ab0804e49e024001a08006df102ec0802208022db00e49c801e08005ab0027c080500800283080049301a661002a0848ded00031c80a6096f0000662a855c016402050c015655d5c000fc,
  0x35953c03062b793000700800d0360b250807808082610045c0800814b2500046080064112ffb48002080006b26fd208030ae5a4000de080141b01990c804004989c005a080060700c69082f407e0d800cc054db000b006b3b0008a08197870000a4800a9d7778001e08000e953cd9c80260802681009ec0808401a848000c0800d85200320802e080a4cb0007448116080169f18ad18800a0810e5300135c8020080d1ff0033a48022068d0000680801549003b50800c080067f002cd881480801025002298810a0805aa900532c81fc0800dc91ecb4c817405efa403000805c75000864811408043f90162e4802c0801051037e5c8006080425b00164880040805c510006008062080be8b00303480340800683011c3480121d8ad000020802263008704801e045b3000580801583293c40808c63e13800280264a8007a14a094001201a54000c61562cc001643be580134,
  0x8023f9000c988070028a280008080033b0142b88048080023300a2f880f098d988001608432cb0000e480421ab3f80014080a105008b0080040800b3f32f47880480800edb2c4d08803608167d70004bc804a0801541000aa8802808002c5092b9880480801f1b0e131880540800071046020801a08579430000a480540f1ce40040080bc2300015c826c02ad9c00c40804a41000684847a0800047078030803c1ba8d800a4080040f0295f080820800dab0041ac800608001df04c1a0802cad0878009c088b1d500007080100211b0001208036bb011a0c802a08001c100aed880080800355060358800a04c3d400060824a25000948801a080010d011774800ac02c400020080151702b180804608000431536248062132a9000c0081ad5f0002908006030ca4000a0805ca700ac5080d2081b4e700086480680b2e4c00880801669198e7c801e0800eb700231080020818c9b000ba4802a397fb800d0b4aed8009e,
  0x801e2b00089880280520f80018024228003c47871000720805e75018d7480420829ed50003a8804e082b94500009c8008080770500116c801808000891514e4805e0804067012450801ec11dfc001a0803e7700374080ba08176ad0002bc82dc08009250142348052081b62300117080320806409002eac804c0f3804000808064f1000614806a0800fa71b8fd080320800dfd001d2c81da037cd800d244c0cc02c202d4500072b15a3c000614ec20004204923c0062134858007c08009f72497e0800642cf54001808005810059f480060804ecd01fcc8801e08052e501413c801408008bd57c3d4807008002656b67b4805c0801b41007fdc800c08015290523948010808d4c00544ebdb400ae1fa0a00074080684b010d0880dc080269f0a7b8080361caff4009887f104023a08c113b00005081ec080013908001c90e5eb9024c08020a10023008064087942f0000788012081ac990018cc806e,
  0x800115066c00829a05295c00383231ec003a0803b5f0088f8807a369d0400362877e8005804cd28001e0214ec0008080125f005d5c80a0080010701d9ac80de5178f0019808001fd02472080900dbb4000bc503af800581aca48000215c86c001c08008bd21f00c802c0804bbf00bd5c8012b07fe00024820ad80006080033504f6e48120081108700023c80b20599e801c4091a671000020807e543e6c00609861d400fa080608501cf50826048fe30002a0c95e4001c080220f00221480060805fc5000a088014136a900042080129700b494806408016e116c794800e0280e800283960d8005a029ea400060204d8004a07971400241f703c0022081e4f9000b5880502bf01800e2080028d02a78c820c22b9bc00cc08139130022e48042026d8004aa080029301624480fa50d5280008,
  0x1be5f8000605dcfc000e171d600006080062b0294748054082c96f0002d48052080ee4f000168804e0802b330005ac80aa08063c5000e9880c4081321f00039083d474c88800220800cbb1eaf2c800c08000d3017a8480200805afb005bc48010082231500035480200a0d9b3000014800c0804c7f004724c04268f270039a08004a959928c805a0802f410abb5880cc08113390048908036080202706870c800e1cd0a80012080002b08002832eaedd003c0800b1100a1cc80949f01a4002a080034717ba10800e0800d5509005c801e08062d7001a78801c28fc20003c282888004408173d50000a0803c03234800300800335006988811e0802fdb000bdc815e0811f05001c108262080006d037224801a0e3828001852be68001c0585f000440800065080011518fc69000a6b84c4002c04eb6c00242e9244002a33f56000ba08ab32500001c80041952ac002a08004552dced0806c137988027c,
  0x8032ad0037b080720800f6b0382ec8104c883ac008440cc84005805a33c004a07e1e8002808d0eb5000018800208007d3015eec8130138dbc0024b1e04c0018080058f07f7ac801808002650470ac8120274e6c0080080028102044c8006ad72f0003a0800599003a8c803257db38006622138c017808003b300aadc806e08000a7c8ce40805e080004f0473048062081d98d00034080dc0801bc50589c882d00800a75077a78835a080243d013ac4803c08000b5036b64800864a91400700800455552a44809804a294005a03d288004e08088ed0002e4802a082665d000bc880240800c2500385080540808465001418800a0801e4f0e9e2c800805495c00660800527033d48801c080090740db2080025c5e94001247beb800ac080008908c5e0800808003df006590800c0398080028343878009e6f395c001e0801d0901c250801801e94000180800de7045df08064,
  0x9237c001aa0cac0001c742c080114080019969312080b61a5f7c00b20800059080013d6819910060080016701e6f0805653965c000a0809737009330802c08083e7000ce880041844700048080041b063ba08050a502800028080626502625080120b553c00600840d950000cc80080800cbb0036a4803001c96c002a08001f70d4018802808003a104e618801a38825c01da08140110020b084de08209b70002ac820c96d03c002a0800a6f002348800408000b508000e5258ba100240800623061e78806e09692c003a020da8001208003b9276bf480c00800fa72934e480980800a7b26c3cc80760800e35031fc880260801c090565f480360719f0002808013af05bd408024080004703df6880da7795dc001008000b51013ac80a44b01ac001008690bb0000248038078064015c28f894003408002dd080051b00774d005a07bb88013a029f84041a0804973000e9080600894ccf0000508040,
  0x80019101459880321112a4000608017f3007b68801e0800df30a9ad4807c0800577009f54837208049630456f0814008003d70801b082d0080128f0048d080540800287080035500f59900780800455b5d78880180cdaf8002e04a034002c0802fab0024ec80160808771002148802a8ed0f400660804ed1000c78803c4370d000140869b53000058800408021a10a7040806608039eb003a5c80300800b6f001524803e0b61980004081e41b0002108078080020900b520804a1c792c00340800257228c9c805a083b74d0002d080a4080d39300173883b47e8fc0032a02350c01fe040430003a0862e3700012c807a735718001e1b170c001006c24c000c192bac00180345cc001a080006508000d3034c110004080044f0092588018022728002a08014cb2394fc808c0800925693674801c06d17c00020801f9900a69080040823ac500010880740809df1001360800a080008b08000970233ad002a04d8080042,
  0x359a000cc08003fb540b588008080002f418b38800a3088ec0008218fec002408011a100302c801e080083f00229080361be804003c02dde4001e56ebd00036080051100ce5c804618ed48002010b0c80076085370d0001ec802009f274007c080099b284d3c8048accbb4002006734c005861cfec00aa05ff00006408007610c0fa88020058798002a4f83a40072084b3f5000040805a0803d2d01040c806a3272b8001408007570345b080242b8748001205bc4c004276b6200006080871d0003348054028d3c007e019ff00012028aec0016081a5930005a08014080042d0058e881cc02b7a003cc095020900001880080800b23002878807c1d73c0000e06a78c002406f82c001247f638000a0c9ef400080cd51401860639e80022080024b0a8d5c803051eb8c0006,
  0xd609c006c3728a40004080065b465fcc809c08003131f977c802a111a98002602931400e225abc800c2080a62500a6fc8010af87ec0062080da23000470800608334330002a480be080042d007ed8801e0800449050c04802a08001a30190c880780800e21004b78801408497990000a08028042450000892c24000827eb87400de18000030800007a00001004488e4e800a2187d9c0172244050011a316c2c016a08044a50008c881f20800dfd04d554821008538e10000dc80400a8dfdb00000c80720800089080025702af61003208a084100009480180801edd05ecfc80100803d6f041a0c807a08127c900057880222cb6ec001808cc0890000248032098ce0008e265fd40002086bdbb0001c0802808001000aa100009702e114805805922c016810073400b608016090a8af0800602129c002e08318dd0004088086088813900007c8028080028307b3fc805408000c5080036d0a01dd06d2,
  0x2565c005c058a74008a7dc4680016080020b07e65480d80802f11001a4c8072093f9c70000188228022ae8001208143470013d480aa3bc140001ed24b040084c1cbc400720801b05054508801808006530510e880060f482c0024482edc004e08035410070b880d00806c97003b888078080079d110e68805a080048b02eb6c80264987b8000404ce60005c0800239a5fd58805408006071ccc0080783a2e9002be0809931007ea48154080011b0b11d48002038a580010080663100c588803c0826ccb000090822a01ef1c00160801da500291082b2084cceb0001bc80143255c4001844dcdc003c36139c004015cc5400140833e7100011c802e3ad9e8015e0417c400160803f670013b080121469340068088cec300005c800ace8de80030080083f007788806202ae6c00480800133017d2c801cdbf53400fc1ad20400c8,
  0xa6501c05bec2d7b800060af4140022082af6b000108809c08000df583ce080240801079499ae8808a080184d041004801a0808189000530800a08016f90775bc801a08029e3001be8801c224a3000080800af100488080720aaac40010080392f001d4c8002080033d01faa8808e080475d00507c803208050930017d8803c01cd800040080748d014d008006081949f0001ec804e01ffc8005a0800517020154802a614430003008f9c9d000030815e0802fed024e7481980329240144c72404031e04edc0017a387f340004499df4001e080006752e408811c3b7b9000040800859355d28802a0800b29618d44801416cf54002e04b6900066085bb40006080016f0a0ff8801a50c3d4003a080f69b000450805a080bc1d003d4480ba08000830445388002099220f000014805463c76c0042085134f0001188004080096b0068d080565bd18c004608000c516bb8883a2,
  0x800313007a94802c0298f40024173914000adb0858002a092a76300002480660f42a800560acf94003c08becd30000148034080067900735c80382bafa400460247b0003c0820c09000558800602430c002c08038c5018bd48036085f50d000158800c0800b990076f0807e13d224005808033670064bc80e0a1e2f4018c1653bc071e08072cd0002d0804a5b469c001e2a2620002403923800160801f7b0431f4801e53109000200b40b000040801df50015d88002080019902cfec802808003010747fc802a085afad0000c0801e080485b001224801e08003fd027a98803e16011400300800943002714800c08037a3005944805e0814cff000768803c08004250115e0803c08010f30974e88036c15a440092c3d6e8003408016d900555080d44dcde80012035aac0016080860900e3b8800608007db19f6bc803e01b0d000162b197c0230,
  0x807baf0017708008080cb710002c080be0835cfb0002c4801a08206fb000290802807ee4000500804859027e60806408033eb084ee881fa36caf405080803e2f00b5d480b00800511004cfc804c080131902d654802c08020ab0026448028080687100456c801e0801d5d0146e880d85cd0780050080016708001eb0bb8c9004e079e4400060800061042280802273fd7c001453747c0048080042d0075bc803408004eb080052f0030b5002008038b7003914808811079c001e08000f108001fd0523510032080173300844480660800bb90015a080160800f6b006c6c809040e54c007aa7332000a0080b659003a2081380801b410db690801a021b84002417ef3c002402ed7400820800c5f00c73880c6080963b0059f48510081698d002214801a05a3e8001e6020fc00220e860800c2080b46500091c800a0801393053a308014080922f00116880d6080083303ef4c801a08010c104c9a88162080f4bd0006d4801003231c000c,
  0xc6303700000480820800c250133c8802a08003372f718c801808002cf4d8efc8008080035501ec7c804804bf5c000a080040700d14080cc08004491bdbd8803e0903e8b00001480de02791001cc097410d000018809e08b2f4041808012bf020a0c818814ff3c003408007bb034ca4801208010a316959080183f1aa000060823f9900065480081ff27400040800dab00f1d480200800a210352fc801e080015b027a00802e05bd4c001e080cb35008778805408419d7000240805a636a74001437e1cc00540809d550082fc80fc080981500017c80ee3337080066ca74fc000e080008b177980803c0823cd700056885b299b6a401c008260f300030c803e5b1bd8000603a42c002a0688a80028080467f001ab8803c08003d7027d8080840829a910007688102085fa890000b4801e080006708005110838390014cf4c700012080521f000ecc80282a2ba4002c080028d00674c8034080571302de948006,
  0x2e27804a0027a4801ea028cd4003208008bf006890809003be10007633f234002a08003cb0060f0803c08044db00f8b8801e080068303507c806e08001a30f0920801208001eb03aa8480182ebf7c00960809151006aa0800a60285c003608052c70106e080500801307000c40807e080599900326c80466ac038002c089ebcd000020800a0800c770afd7c810e08000c101aaf0815808054370008008276cae73c011a047c60002848e61000180800a9908652080327e605c00040810279000174802611834802ec08002e3061c5082b40800f0d0093588028080b989006e28802a08000bf03216c80120800e870027608048084f3ed0001b0801a281d8c002206c6480066080296904701c802c0d3934002a08b46ad0000a08036cb91a4004c08004e1007c74810496b9b40102080442903c01080529a9f5c006208003a10099c8805e080186705f99480320800655080069d0023490006,
  0x80064d67c9ec80140801ac9001144804e0800f43012d70803408010510a97b8802008001eb15057880ca04289400ba08d5400302095f63d000014813e08001b707c1c08022094e00700000c80442194040082080006b030cf08048088b8d30000608044080b107005ac8824c08029230418408244ccd098003e6f6904000c0babb65000004802401ec74001008003f102b37480322cfa580004022e90007e1945bc00305183ac00022240b0007c12118800140800463008fb081000347d00026080d71500580483700800a9300c1ec803c095fbe100000c805a08096fb003dc8804e080006b080034703519d00e6080448f000cd0805e0801e2f002994806e2612f80028080025f005ec880382a2858003a4805dc00240985ce900000c800e084fff30003a081420800251080035900c59500020812157000ce8803a081ab8d002094800e0803383000868801e43a7bc004608004fd237f0080560801e9500754481c6,
  0x85755f0002488022080005904eb94800c08000df08002f901b24d00480800ce5010a948060085e56100014480182f9c040354d7cc34004201a40000aa0804b2500526c813003fe4c013408d0e5900007c83540803a4b000ac480120829b80106080041b2cf8a48006100000d3219008008082635f00065080180377c0005204c17c000e02cc000024bf3408000408011150032d0801a080569b0018d4804c08000c70157d480085d0dc4005235511000849b9508001a08000950291c480160800025093eb8801808969ef00001881b20800827012a5480fa063540002c01e51802a40c3a20025e9469ec02a20d61600004092279d000018801208063e9000a14805a147e40000234d77c002a105ae800060804639037e4c803a73f728000202455400180da3740022080006108001fd0470d1002a0800a3100873c803604daf0007406cfe8000a,
  0x80a5e3000458825608159ad0004ec800e08000ad074f3080100800ce3009c908090080279b0a7b508030080035f0cc9908084080006d026118800e0283f4000a86ddf800d40802bf306cd90821409d521100001881380f0918014a07b1bc00a8080059f02a98480380800e350110748066063ad8001c03966000320801f91005abc80060800b930a74b080461042d4004408060bb024974803a0811a23000bb880360800b15001d04802c32bc940034080159100dd7c804816f4dc002008029d5007d0c808a2748e8004e0cfc4c0040081bbd700048c80260814b01003850801c0803d7b02fe68826a0800dc708454c839808072f501353484122a72900026080146f1a7ac480a20800ac10b3d80804008000613e7000803619614c0020080041926c26c800a3d5540000e1f4a7c000a080151f00363080061f9f14003e080c623000a18800a0804f090309cc8014062d64005808001bb043044804a,
  0x80025101a250809e200d4c003a1cfd40000e0261dc001015e064003e081773b000718804e2fcccc021c9e99a400540429a400ee08001cf133b3080440487d8004008003fd6690a8803c0e9a9000f63621e400180fa2cc004a08010a31c9700807012462000308340c0002c1b93e80078165bd804ce093fc1b00002c80060bc590000408016db001ae8800608010c101c5548084059c7c000c028fd4001e08135cd0016e0801e0800d1f191514805a08000470695d08014080003b0444c880601f46a8001625379400a81b138c00060802a6d023400800e0800fad46d12c801008077ad000a4480060806187000258802a180ce4004208045c7008b20803e02e6e4000a020c10005408002e3153e8880d21b9c9c003608003df123168805408000a308000b50815d1001a02674c0108c9fe4400a21d99c800a8,
  0x82088d000144801a143a80006a0801d870de6b4809e9e18b0008a082746f000064827497643403865851d8039a080013308001bb0537cd00560a38acb0000088010080222109fc788006080007f08005a705d085002c60698c00369601e8002e02109c001e08000c102b80080242b5f48001208032d100101480200800259005f3c80221ae650002608033250204dc801608000e501c968809c0813f990001e08026080038f0391cc801005b1340038080215b012e6c8012082376b0003a0802a0816ed7001a54801608001c90149a0806e09529c002a09133001360801bd700630c80e6da156801a257746401680806db70047ac803c14075400aa08000a7080011b086d99001006ce88002436da700018ba5a00004a0801877178dbc80640808be1002e5c80089178dc005a65f4a0000c027b08006c0803373004510806608004694d3abc80ee08003970e9958813a022a440172,
  0x801145001074802a1df53800020839d4500063480120800b4717b6a0801cab5e380014084f3b1000100820e0d28c403ec0802a89005d7481380800cb533fa7c807013116c002608004cf3d44b0800c080074b02cdc88010080103d0140b880742952d000d60800aab00858c806822befc002e8f4618003e0cdb7c000a080127301042880140611c000be080077300c1d480480c7af4007a080a05b0010c080107d1360008a03930c001e0802e19015a5080d2bface4002403bb740026443098003c0378e000e404df0800fc08092e7000220842a080c317005f048014080042dca322c805252314001d0c67ae00256061cd4004481ec14003608002ab012c80800443cd28001e01fb84002a8e8708004e08001f3052be480140806e8100329c8052080006108688080020814c230013e4802a03b338002e9d407c000c,
  0x80049300a438862e194f340188027874006a01bdc8003e0806c670030c4805a372718000608001afbc8a8480040809e2700138c802a0898fff00006080b4080161900f1c880320a8c4c00820802b97003150800e5f11f4000a79aa60001a050734001035198400029063b80028190518004808002830091088030368bc8003c080c9bf00219080300800025798ab080ead33a1c005608023a700253080280800053083d60806203c6dc002808000954f7c1c8006080c59b00090080aa177314009608095b900038080c4081491700034881b21439ec047403de3400180beaa4006a0802f750010f8808608156770007dc808e194880002a080024bc4c25480380840b25000074800c08018a71821bc800a08001c12c52908036080096b00c0fc803203e5c000960672ac00b2026970007404f47800b808052e500082880480800209106ab88036,
  0x8039dd005220800c1fe5b8004a0803af30014bc823a0800853085540807008aa20002c0829cf5000448816e08006a3020d6480460eaba000c054df200026084ac3f000064800408bdd6300005480125cb3c8000c0805873001830806e0801ea100b29c805808045ef00069c8032080a6b5006a6082880801ad7006e50815c08b297500003880180817c630003f8802e08000c108002a104cf7500060f84c00012081654003c1000017d54ee480428bbc60011a080021d03b75480de0453f000660d6a7c0018080161500150c805a136b0000c008002e3012480804a09262401261307600078080045d0acff08142447834004a080008b08000bf15bd39000a043df400120c9f600048257c10001808030b9003ba0800608285df00009c8014081ccb1000224800a1d32c8003808013f300b06880180ff0880088cd59d8010408061b5001360804e036df4002e080003504f6088038,
  0x818f610000c0804a08013df1e526480046c6abc0014049e64003a02cad800480800ce300e3e88074114dd001f8609b6000c604c23400de0804e670288c880820f612c002a0800aed7cef0080300800ac1003ae0804408004a9026098809a082cc5700009c830808b762b00001481841d85fc01740801b9d002274804408083a70001c4806007c1bc006a1c24380062080ab110053a4801808045a300086c8052080058113c2308030083bd730000908044080040903f458806c0800f47000ef08022083086900050480840885c9f000024819a053a50009c097a1800ac080a187000c6081ac08002cf00d77880ca0803d75002dfc80a2080017f12c7b0838421c1f800060804627014604808008010bb00598c80160357f0002608004ff1689048060083d1230006748030029494001608001b1132828806808001c990c09880340803857000960802c0f704800be080033523241c80aa080007f080015b135fb9010c,
  0x82ec8b0002d88054080016f334180803a080002b358e3c80c80812aaf00247c806c08001c908005c90095fd009c0803fdd000f1c801803cd540010080cb87003594803608000351e09f0809808195a300028081de0380c4015e0800869009aa8802208001fd01c2cc82d04a27c4002a280ad000320801655001ed4800608711d90000a080400807c49000ae080c2025484005e08001af01b660819208000e901155c812c051204004a05527000060809ebd00023c80ba129850004e080075504a7448010aa4654003208059890070108012080044312e8e480c608007eb0bbe40805a127294001e08056f3008a70803408009fd2f284880d210fcbc01388cee6c0038089566300006480840ca9b4b00000481740809b77001ffc823e0803445003df881740819c1b0020d0801408000e5a7c4e8800c16b1f000881000007080003dd9c5c1001408009a3002608800a02cc1c00ea08031ff00a650806022c89000c808019790661a08010,
  0x5e333c055c0828efd000174806e5c2de000120800665245aa4800a083cabd0003488062054d3c000c1ea474005a0c3848002805d04800080a4f6800060800ad900a094802e146c7000140823d9b00039880580746b8000205e7a40094b73d2c001a03f1b801f82815280096080321d00363480c0080023911fef4800a64bc48000c1759b00012113eec0036082d2f50006c0801e08003ad0b02ec81501ff28400c808ce6b1000064808a2de540015a0800c31056fdc820402835c00fc926664003e02b5d0007c044748001414fd500018080121d2584c080480ae7f0001c08d4e25000018800c355aa000322ddf540024080063d033ff4812418e39401ac750ecc0012025450000a134e2c0074080016719177c8028080047f0be854801408122d50002a4808802d6cc0062,
  0x80001d080009794a57100e85cf28000420e5eb40024d981d4007208004810b4e7080240803e2f03a6f8809e800654004c0823b0f00032481c4080f107000b2c805411a32c000a0801b2500b250803608f3ab5000024806e080035f010e6880881377a800380802f0900b338811208007cd003474819e08008ad4c9ea8802c379630003a05a03c001820949c012c08076b70004d4801808002ef0314c4806603b0880008080fa9700018880d8080503f03aa18802e0801acf0ec8748002a30ec800820800851003b348038081bcf500163c81b0081ded3001acc80fa08002f50132908158080cae5002a2080900800713073040802408052c9000bc8804c06efa0009608015c5137ff4802008a179100007c813e01fb58001c0800529003b4082b208003c700c504807e23a060002c08cef41000058802e664d940008080cea5000df4800a0800fd3146058800607c0bc001a080049d1598a880b80803ec30519d880f2,
  0x800025103efc803e7ee918007e0bbb4c00521e5c580044080010f080030503a181001e08012bf0016ac820e02635802ae01a054004608001a346adc0802008579df000200804608004fd2b36a4809808005150800607005a05004c08004450d10c480263f0e20002e08018b90b44bc8146a7ab48010208108af000e44801008008590915cc8056cd54d800f4041c4000b008009d9003160801c08017a5000d68807808034af000c78800e08005db2a72bc801e01c360000c0809c2f000268804c0800b03098a30800c0800a930335e8805c080a5d300056080d00800dbd00264080240800a8b001a2881a450067002fcc6ce08006482cb30003802450000046348a8003e0803c6500e15c806c080321502189c84e482ddb4000e08001c90800503016f41000c08002a12870f8805a10c4e4000a08000a74a51a0800c0805cd100e74880420800d8701e234803c55c4dc0014082e501000434800c02ba5c001e,
  0x2c8c6800140800b6f2260708010ad2e900014bf09180018b6ce28002809296a3000018801a08075fb00a70c801c080416b00188480080dacb4007051672c007a08044bf0035a88058117dc8000608015bb020e74800211d988005e08006ad2ea814806208ff917000038812a3e27f400861c34d8050808001af05a0a8801e08077d5000c24810a0801733025d488006080345500824c802e08010af0019508050080018d01e190802a1adb740060080030163fea4800a13ea68001402b3000016080006503672c8050080128f005ec4814805bb54004a025150006c0802be703347880286ddb98003053f5c800420851c8b0001bc80440800061097114804608000430965d0802614977c00229e98200056084d19b0002e481304e6da40210309d2c010a21a7e0001e0802e2500ea8c8024080277300641c80180801505001514808208020e303ca0880a2,
  0x5c7840014208dcc00760e4b88037a01f70c007608037ab001cc8801e3b331c001408023a7002d04809022c82c001008463b7000084805c197c9c0016080028385ed20801254e82c000e08f120003a080e53700156c801a0804a4100c6c88010080034739214880620803a5b0073c48030080362300c544808e08000b5042138801e08039a7000aec80120549480488167858000c0a0070005208068ed013f44803c080438b000354802608006c50023388060c1d1c8001008008bd085ff8803608004c701439480f20884fcd0000c8802a08033f100712c804e246f0800040ab9c0000e778b74002a081ccd9000f508130084c03f00003080300800dab0358b0801e0802ba900a164806208042970041f0808410e958006c080e6b70001908034053ad8004208039b302f19c8092080d5490003e0806402a768051214fb24010608005d500a42880e60cc4baf0000048022,
  0xf3e10001e094edbd00000c806c080059f01c4c4801e1291e000420804fff0003cc8002080a6e70004d880040f1f50001808003b93f5a60800653c2ec0042080002b080002f0b33d10062080088302275c8022039498000c0801ec701f2908180887a9001829d7a4400cc04b0a401b00b543c014a080003d080008b09c0e1000a080fe05003cb48018525aec0042380a1800500801bd907edd88036364ec4009a0818c710000a881e2080289f00139c803408140dd00015c805c1f271c00300c10be70000048042080033d0499f080c40fe6580024080274d01fe00802009e6c0002e23633400660800d87671538801e1ce954003c1ddabc002a085e109000090808408068b1004368805603794c01a22926f80248090ea8000c4e8a50001c089c28f0000d8802443875000320803ff1005b9c80040801da50072e4807e0805227000af880180801dc517d5e8801e,
  0x3e265000de336e3400bc5854e40078caa134000c163ccc002808025ab072a8c80060804207024cd88018080048b55dad8800c154ad0000e0805dad000efc80ac0800b9b8b04ac8008080016100ce5c80ae1cf0d002a60815af3000f1480043ccbf40036043e3000b009a73000220857dab00017480902cf61c003c0800a9900261c802408137c500266481f452f87c00fca1f41400ee01c170001e0800aed2d410480480805f5d016a9481da08000e30119d0800608030bf0372e4807201e420001469ab88001e04b5a40006080060d946c90800408d85a100004880e408034ff001ce08020080052f0036a0801e0b3e54005a076db002ee12b91402ec01aa6c006008006cd02bf14800edbbf60006c0800fb300174880700800fe90505f880244d532000c245922c006008021c101c51c82dc038a2c000c088f27b000094808e,
  0x800a67092fb0802842daa0005c09284800306d5a78006c08135b30016d080820ec1e403ea08017b9001b78851614268c001403f5540004035ea400420800097080013915f55900060975540026080028d00ede080163692dc0020376304002a1f88e000104f1280008008050d500ab80800c0800f53000ed8800c080276d07bcb0801608010af00131480600b186400180800f950046bc80249aeffc0032081e209000e3880180b57a75000008802438fd1000162c7954005c77edb4004c082cc210003fc80080c29d87000004803c04142c0018d48b5c00060800d8700679080060d3b14007821952400060fc14800b4080c7a50047e0852208027af00091481da01f508000c08005ab0a7ad0808e04cb24004e03ff48003649fa040086080002b05eb20801050f7000012080035509543c80aa4e51e8001c,
  0xb9074401120800f4d0bd7b0800808002870070a0c04c0801d23051e5880380d8a78003008018130009988012084e23500006480d608000612a0d38824001f24802780800a3d75a4d8826e8ec2b400960abd500086080328d0012a48034037dac00788bce3c00027275980012080137b02704c807613b138000c08009430800959001c21002cc3da3800400800dc7013b48805c08009350036b080122a05740042a24ee800460802b8d000f6c80440800bdd229024802801a19c015008029a70238bc836c0806965010e24849208007ebd63ae8809209793c0034080008b08000ad029485001a080058f0a5628803608037df002144800a0800d8d002688802a708eac00444a9f6c003a08000fb08001cf093829000e7f2a840076083f7000080800611069a00800408bb49b00001880140cd270001c080016100fc4880b608004cf003f948072080561701640880966d5d0c001e087a0590000208018,
  0x80013d080017f06318d0048085b1b3000144802408014d5002e44802c24b474000c0322b4002808023c90007a4801208180d7000138801e0337a400260800c1101252080ea08053450002d480240800de5074194803a08001fd4eabf0807421f7480012082c75b000a9c808208004cd842dc0802402dc18000ecdca14004808000ef0e8f9c803c08038dd00331c804c08033b90016bc800e02f660000a08001376fc6fc805aa1548802a8080079f298838801804f4c806580801f97156678800c08005110435908056032b7c00040801a69008ff4806292dd18000a3738b400027151000010080188f0018608014893848001e080770300e9848030080033d29f5fc80840919165000014802209505b100003080800807973001970802e6751bc0024554bd4001849b42c000e0846a510000e0800c08108230007e88010100002508000ef0b3719006c01dcd000062a195c00180358740020,
  0x8004c100b4788188080087106c4b8838e080010718c45c803e4b5bf000400ef73000e00391f0002e086efd100002480180252e4001408001fd2f6be4802a080c3d300024880280810c4f001b4880ce0807597015914805809e5a4900000c80782617ec000c0874740054080282100081c807208003e5480138803e1348040022080013d356e088030080008901e8288002080161b0505c480421216f00018080d99f0032e080e4080103f0954f8808a39c7cc0636088204300002881ce0aa20c000a0a02d8001e0d0f2c000c0800fd902e2248008ae796c001c0802527008d548018c91dac00129b8248002008a0e11000038808208041b7000fcc800e08008bf022b9880ae038584000608002e701e7708034080004f080007f0403f9003e67fa3c009c0803341000e8481680c47240046080d2fb0003a8803611ee24007e0802113002b5080de081e445001824823c0803e87000a5483dc,
  0x10018c026802ef2c004a1f42b8000621af34005869cb6400360ec010004432e44800f408034370053a0806837b6b0002208000e508005db0101c5000c5d006c0030080539f000d448032082701900007080280800d03002fa0806008000ad080041b0797a1005c1b51980034080004f15dc80803c179ce8017408005a7a0cb608060080121d0abea0801e080138b005604803c031434005c20e094001e06b458001e081405700021480ba2b85a80178205f3800f8082cc8d00027881420804f8101383c81eea373f800ba35b91c0168080ebfd000b5c80ee451728001a08a2d4f00001c802e01cd28001a08003710063748118c610ec000c036b1c003c0a6b9c004209efa000480808e9100087080080802e6f000b00801608000c508001f70c7f75001e0802717022128803207c1b4000c6a2a1c0142021be8001a20f2c40226,
  0x64b2d40052080046909b3a080920825fb100023c800a0800a4900de48801a0ec494005e080017f08004cf014cb90036080016100c30c8156c7a3a00498bf06d0000e0818f9d00023c801c0801073014cac8002085b2d30000888060080be7f0004d880c00800e4b0a8b988006081ba8700072480040803f0d0020648012283f200014025c88009a08123370022bc800808085a3005f0c806008027c5002d4c800631736802ee0801763000be4804e0800313080050900fdf1003c0800277627158802e080214100c5dc800c29589c001e080085f0899b88012080101f16c0bc800e458e58001c075210009808e36ab00002080d20802c350099c480780809917006944833608004558c25e0810208010a50049b4802e08001b7014f408018080033702c850800609967db00000c8006155868003008002e3d15578800c08005cfba4080804260abe400120ffd08001e0801105009684802a59c0b800780802a2f0043f88062029e1c027c,
  0x53abc00dc28ce0c0002080836500070080280800a75035970803c3150a8004208053ef01f02c80020803347014890810c08c6b80026080b819002cfc80280359c4000e1bcb200016080368f02b614804e68f5c8000208149a500032c81da0368e000460abce4001e20a16803860a132400160dab20013808016f7063a50806204534c0010180dd40018080417b00204c822ea6518001fe2d5fdc00209fc424002e0806ebd0005e8804808007c302a198803208ef0d700001480c60e7e68005408e9663000040802a0802bcd006cf480283f24fc000e08163f900020080180811c5d00335080a80f39800018080138b000df0801e977bb4012ca1e6640136080947b004c5081e808000490e3180802a081e0070002cc801c08005a7018bac80120800265018330803e080010101040c800ad87a40002608107c300017c805a08003fd049fc0801e,
  0x810c03000c04806c04f28c002a080127d031cf0801e0800df306f91c805a080a65d0002e080603052a000a80d7210001801f1e0008a183b8400300840c1f0000ac8052080263f0008e8803c02517000180811200008086ba6b0000d08066080c119000364806009db5c00a803b1a40066082ee71000208804e0907e090000348004bc994c002a0808ddf0018f080680800bb72f10a0828208101ff0027c4808e0804ea10096c0806c080089f31f8a8806208630c00be08809f5000048803208006d35b6a9c80646fa71c0020028c9401f205ae68001815122800c40800abd0fe760804201d09400960800b51014130800808652df0000e080c01030a0001c3c6ee8005c509270008a69cebc001e08000b51005a0800a080099b1a5d3480c608071cb007800801e080153702b3a4800208003290c4340806004a900000c080e6c5000d4884bc09264a3000010805a,
  0x33f4f00022080e80700360c801e0803d33000cf08012b026a400aa2c61c80016080493701749c80909dcd4c003cc2d54c0050c0499400c40801fa5000bdc8026083f743000080807008000c108000e9014ee103e6080364d0014fc8118528f24017408010e7004194803005435400120807c3700ceb880140a78f0003cb6505800820800a49337e6c80260818edb0000e880240803a27062600800a0800059039da4801408008539a56d480cc0800a670cae5c823e1073d00138230ac0000e0807d0300027480404e34440020072fbc00048395ec000e08003f564dcc0801208065a100033481065051d003a20804cf100999c800c2f9eec004a080006d04ade0804801c610003608006d90288ec80902ff01400ea0800043088790801e080b495000374801c080156b001284805408070ff0031a4801808000c708001850be9a500141f4354000c022114004e0fab580006,
  0x19af84000c080006d0d1344807024ce7c00381f193c004c080110b1a243480724b0f3000901605900080090a64100005081d4080af270005a880b83855d8004208b89c0020080043f0b3024800a0832f2f0001e0802a086f28d000144801208006bb4486f88084281ca0008a08001bb01523480200801ad7196fdc8030080158300e9fc804601da6000e008006b9005ba0800a08065c50005f4801e0800067080028d054b110050080006b2ca230801c080002b0800043a9a4a9009c0800e8726a3c0802a0592a4006c0a029c000282c7b00052150204018e01973003cc029788015628273c008804b65400d41bb4dc0198af4b64003a080013d010230800c080010f08001670111490086083143f0000ec802e080a37300e5b0800c1578d800480802e3f008928801a081a7ad000a3c8004080155f03854480181a7bdc000c08004090ea72c80800800e1d00172c801e0801319021128800c,
  0x8013bb000e1c8092080045d00bda08024080013735967880a0081744f00010881aa0803ba70673a4802a080087100da10803e081f9b100109480605fa5b400e4081b11f000c4c8006020ce0001e0804ac300032c803c030f2c00f6080aa81003200802208007eb00287480321e5318005a08000e902754480d8080038b2a1994804e0bbbf8005407885001ae0804e3d00039c80c8080df01006344801008000e504aafc80540270cc0026085cc090000508208080001d2d32a0801808011a10cb5b080380800b2d0acd00801c6a6998002008005cb0ad81881260800cb90090dc840e072260004e08015f7086c54800a0211b000840e9478003808003710285988060080385f0049b8807611d9e4002a0811a550001c88006080e1ef000f3c808a046ba8001e3c492c000e061180025e080095fa1e574800a0d7310003e01a8c400464c8a3800c008407800420cd70400c8,
  0x4be14005a0800139011e8880409281b8001410af200160080b82d0007e08114080017f3a9f0881b80800493011c3880a20801ebb0432bc801608002cf007ed8800e10dc5c001683cd90000c764868004e08002777664348018080588d004f14801a08111d3002af8801c019b00005603290c00641257840086081c1450006808078c15fb001cc0b5c3800186b4dc8006ec02584003c0a7e9400603d36540204085bcbd00022c8294bb6754009c0807415019ce480040802bf901d1fc8006678a68003208148c300175c829e08001d31e48a880b4080020b0800301039d51004464817800220819edf0003e4801e0568c8003003f048003e080138700162480881677b4012208012cd1c0468800608003730076b48028080040f65072481082294f4005c04f72c001c1763ac00243671c4001e0d97b80078080021d012fa88012,
  0x8022a30013c880260810e4d00158c8034cf6d5c00685cb0e4002408002dd00e2ac811808011fb0085a480320c2d38009c0819ad50000a08052081980b00036c82c603c670000c08003a100fea88060097108001e08009a304315c810c0509dc00540800de704e47480060364b0000c08b1e03000078800c08001b10a3c208008254d100048bffec0007e0804c8d000acc835e154cf80230080dda1001f1880120c8e7c00100806b5f00797480321feb000022086964000e0449e00058080038f08003f1013a110026054b5c009a21c7b0017a0812701003f0c80c209bf21700000881200805077014b28805a08011e7003b6c804c0804e53002d54803c08003b91b174c8024345114004459483c00d008016f70d9a9480120e6d6000600802479024060801aafadac00a208001c12caf68822e02114c016008000b30800137081d8d00f6093060002006c7a00012,
  0x429588008c0355d00226b6214c00cc10236c005a0800af30032588156194de4000808149270022fc8054597ac4003c052a0c00121924b800362eeafc000608421910000a080360c4f63b000004802e12f9a800140804c73001e5080f002acb000306ee7f000180800455021c80809c1499c8000c228cb000340847c80002089372b00001c802208026f505388080245f9988006e342a7c024002cac4006620f3b0001608002d71034dc8014150704006c08006df3f10f4804c0c95640050caa59c0106080006b09e160809e08011c503c374816c0804b1300341480029330f8003017df0800107be838000e02c1c4004c0800a93230fac802414673c0062a4e76800120209a4002808005c906d9d4812c090fc9700003c83c010d5ec008a0821a630001988090080a37b000fd88048,
  0x1deec000663eef80002080052705c3cc802808028c100261c800c036a5c00ba02ce98005008003050177c8801e080023902af44801ed04620000a0800ac100aa6480729fa488001a08021d7000c4481180802ff902e914805020b3f4030c0803f3d000c1c80960803d3700b860810c0802e25000888802a08010c91fef3c802c08000c12de8fc821608017a52316b082ca01f1a400420801e6d0008f8800a6f4fd4002408002bd00600c80721692180066c5ac9c000e08079d5002390801008001b108001f300ed31000830b780000a08004e106e754802a0800fe90082c8801806e658002408148010001e080080800a491ea31080462e33ec0042080160f001080800608005652470d4807208019db1ecdb080a4066cc801964d04b400ec0801b2f019c1c800c0d931c00e20c868800560800e750066ec80220800fef00373881326b7a2c00a8080317300a6ec808008027a7004ed4805e,
  0xdb72ec000a01e9f0009608052190047648182113da00262080015d0e13248072d4878802340e69d0006008046b100147080f0089dc7f00009080248667d8003c08013c30102f08026080040f0c130c8012080009d0800175022c410016080064900a434801a080db6b0002e08010080098f084540802cb7f058002a08012cd041cbc8036c65d98001c0804dd7000450800208018b9214a9c801c08000b5080011b0572dd001adba78000a28fbf9c001c07fadc018811c524008211a2100002122b4c001608001a503a740800808001b108001cd03cad100125ca97c0018b823a40006abf8b00138c179200012081d9f500008c87d2080164500de788062d968040036080e4eb0029d8803a3f4e6c00060f8b68003e0800a9300f53c80580815faf00027c801a0801a05050f38806c4718300016085d20300018c800621b178003ec9f454000c08044c900052480a0,
  0x801ead040944801e0802fcf000a68806c05cbe0007e08024050079ec816a0626b002b6062cac00080831f8700005c80c67e68c8000c9dc4f000660801181002c2c80940868f4b0001148032080055d004888801c035160012609dc8c006e034078024a080186700bff480d40804b0d00a03480d2080089b00335880161281fc00060b9fa0002c0801c19001b3880880826ccf0009d8801e0290f400360803d1f0129f0804423d4e8001608142a900066c800e08005ab5c7e8080220dfaf40002046268003c08032cb00cec080641057f802720e4ee403c008027c100aba480fcb557cc00585c72040044047dac0006080a76b000158804c0533400072082ada300084c804e08000ef4c52408066080078bc7485c809c080065b00b0f480480805e85000c2480602500ec001403af64001008009eb1121ac80140f5ffc0082081909f0002e8804a,
  0x80636700aeec8318109a0c01ec0a34a40082425ad8004e08052270006fc805a080169f019458801a1e981400640802a8b03f42c8048080013d08003770167c5003c026304009e0800e170d07488082030114005a08007c30d4070800208003ad0409ac804e08003fd05b570802408006f10098788058080015b08004ff019729000c08000e9059b80803219ed24000a3538c80024080055d1f4640802a700524001a0800e750017a8807c06834000560801675007f04804008012af00ad048006192b88005414ac60007402090800fc08001f3080040700ed8103960806415001274836612cb780070caa6e8002a0932dc001a080166f172f6080225a29c400249e0964002401b5c4001e08006230a713080180800cbb0517e0806e4521a4009a1424d0007a080097702a874804c08091bd00030c807a106ab000280801471049e0080208ba6c0001e6548ec0028,
  0x3f96580006080895700e9d480840801c55017c6c80a80226dc016008000ad0178ec83c2084f1e90000e0803c0252f80030080043f021b68802e050d2400ae080254f02cd9080067acf7c010405b09c00064e81b0006a03285c008a080545300e5c880980802f110020a88136081abe500111c803009f507900000c803e019c30003408000c121e8f88038027fb8002a08002652fe07c800c085990500020c81428f91a807260800097055374804e7e0d2000060804b59005a248014088609300002c8072080962f005828800a0c6b64007e036f78000e0857b9f00002c80240800af301820c80425819900042b91004003a08006fb002bc8803c03666000c008096cb000960800e0cfd6c002208004633d788080140800b990409b880242b20100010081f6eb00087080300803eef0613b0808685357400f64b7e5801ce0800f0b00ce2c80220805999015e88801a,
  0x8134ff000244800a080098f02bcc8802a087deff00002480840801a110033b4800e08006fd04ba30801008001b7150e70807e080247d000ec4807a33aca0002e03f63c00360d3b7801501381080068364838000c04f9f000580800025080094d061321006c17d978003608ccd2700005480e408002ef029eec82e2080a10500b1308134027cc800dc0801c99001470800208435e5000064801e08005b305a5f080220725ac000e08033cb000830800608e3a3d00003482ec086f0670000e480020f2de8001803f608001853d008001004cd2802c6470b5400420567c800d6094fec001408004930139f48010b9417401980800f4700fa2c80120800233132bd080c80801e95002bc08084611c680076084b00100038480e6081c20b000280807c3a447800861dc7a4005e0800599005f4080a208346c90000548114073dac002a08040eb000900803e0801a4d010154801e,
  0x8d402000800f99200058627b1000ce08000d3010f4c804c16ba5c004e0804bad0038a080960800a63067104800e0802b5500c9f880c6080587b02f4048210080390100047c8220080037705d59481829a08c80016254e1400140807a050021ac800408038d7004a648072080da0900763880320e8c9400342c2f2c004e194640002008c000001ca1e96800500800ac10077f8804608157670001d4807e08034af0061e081520c0d9c00fa080b1730085c88114136b6000d82ee9f0000819d8a0006c080008b095948804008005510feb98809c08808a30000f08008080076d070280800c080049d003638800a8d9ce4002c08043eb00b08c80b20820a9500013880ba348bc4008604004803cc68fa8000ba24b24c0270080bd0d00032c816853fb3c001004f344000c06bde4006c731e14005008017a500c1fc8066080028d00a8a08012,
  0x8079ff0155ac804e086d6f9000030816e080591700246c801a080801500dd20803a082de45000984800608003cb04faa0803e61da1400580276cc000e081658000c0d9c40005409a658038e37446c0092080de4d000f08800a51797400ea0c417001fe0807e9d0001d4800c0800e7d00738c806e08012b907dc80800499fe8800500993880006362f54001808004c7016b7c808a028eb8000c01cc10005a07c5ac006c01d32400341a9094000e037f6000220800281b81e4480f608002e70656708018296a0000620802a9700231480282749bc0098080055700496c80421b1198016e0805617000e8c820808af93f0000248144080229f02874c803e04da58000408009a906c9c08068272e700024ae632801aada1fec00ae03a37801c808001bb08001cf02244900700803bcb012bb8808a080075116ce0c801e0e83c8000c,
  0x8004cf0914f480180a31a6100000c8008080040f00efec8046082bbd9000078802603d4a4000c082d01f0001cc805208011c500b25080420edb04003608075a1007b00804249529401f4080009508005ab01cded033a08017090115e0802608027e305668c80a06abb94004408005fb460fb4801e080055714b090800a080008b0bb56c80360801d871b1cb0c03208041770020d4827a083ddf30004c880909a0428001408006d9006650801601debc000e06f938005e9cf11400fc080e09500066c80740846b4700008c8022080035f0f0be8803272466c005e0801337001ff880a201c76400aa08214cf000cd0806626248400760800de7094548800e081828300140c801005373c0098d3cd24003a01b648018e08098e300031480c4084211b00008480420f6db000a4080468b016d9880120813d8d003d6c81e6086a627000068803603aeec002e08016d900b5b080849c2688015e08eced90000148040,
  0x6572a4004208001190746a8805801c788000c0800251094b60808a02298c01e20800751019e3880de3f338c001c0f173400500801dc505f1f4805808002230d34f4808c08000e3021ac4809a08e5c3f000048804408000a30455b0804e73cf3c002e90e298001208052a500360c82780b2ec4009a01f71000185c6040003c0802e570264d8800c084b71b0002108068126520007208016450012748028784e6c00c008001cd08002e7015655000608002f900ae60803c042f18008a08003fb63906c81440849855000144836e3d9cd0002808001f3080022300db6100200800125080017b06326100e208013df00647480180800295a4be8480084302740012578a98004002c1d8001e080008902a62480080ad87c00280801c550469ec801e0802f51009060802c14cf180096083c88300004484601eb454000802b59400420801d7b0b7f688018080166d0058a8805a04d9e40010,
  0x804e0b000ec4817c0801c3d00418c8054083b0030000ac80120debf0003008002cf0389f080cc0801d35000838804cc31e0000d205175c01a60800301007d9081d461ed880016080906d0079bc801e16d100001a080dac30002848004080462700306c800c0846a3f0004d480262d682002bc080134f00637880200934e8001803ee280006,
]

theorem S0 : RSFrame.seg 52065085000000 52065085997614 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110005105001150415545104505155145144155155155554145505555145545145555045144145545145155145441545551045111555145555515144545105555555155555544551555105151545555505154555545155155155155544555455155554105555445155155145555555105555545515155155551545555545155551544515155154555545145554155154545115155155555145555455155555105555545145555545555155145555545555555155555145555555145545145155555555555555555555555555555555555555555555555555555555555555155545555555555555155555555555555555555555515555555555555555555555554555555555555555555555555555555555555515555555545555515555155545555515155555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065084991808 0x0 D0 7566 = true := by decide +kernel

theorem F : RSFrame.finOK 52065085000000 52065086000000 52065085997614 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110005105001150415545104505155145144155155155554145505555145545145555045144145545145155145441545551045111555145555515144545105555555155555544551555105151545555505154555545155155155155544555455155554105555445155155145555555105555545515155155551545555545155551544515155154555545145554155154545115155155555145555455155555105555545145555545555155145555545555555155555145555555145545145155555555555555555555555555555555555555555555555555555555555555155545555555555555155555555555555555555555515555555555555555555555554555555555555555555555555555555555555515555555545555515555155545555515155555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065085 * 1000000 ≤ n → n < 52065086 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065085000000 52065084991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065085 <= b) (hhi : b < 52065086) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065085 52065086 RSData.cov b hb hlo hhi
