-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999986
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:21.800481+00:00
-- url     : https://prove2.me/submissions/6973b71e-0434-45f5-835a-d60eef084e58

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999986. Every even n in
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
  0x842a670000ec800a08002e30081908018083fa27000480802002fbc00004040a280014080bbc900029080300683900010080103d422eb08092c3592c002e080001f0906f0800c08670b50001f880c6080356f013bb480480800595003ce48044080337f02fa1c801608001e701ce18801201b60c000c36e6f40078080e8e100015c800c09707d3000024802c2674dc003623a6a0009408c3d6300007882700802f0500361882e20bd1bc038a080008353acc0800c08000590cab488018042558012608007eb003aa48014603b6c00640826033000e1c80423afa28005608030fd0106e4801608007090052e0800674be3c000208049df0059b08012281f6c000a5c6538001a9dfc0c003c08111df00109c803c0800f6708f5e4803008349c90000ec801e08002ab02ad58801c157b6000200800a630732e080a8081c50b000370802a03ee1c0030080010f080025102abfd005a08065930004d89618,
  0x149cf4004e02172000140a0a98000c02aee0007002cf40009eb3b24400481e58dc00282c71a4003848b99c004208012970012d0802e0804e530029f48072081fbd3000630801804f440014a5de28c00c0201ffc069c07d34c0032080008308006a103c4910058060ae00026098554004808108af000604802a08001b108003d7009a71000a03f3840074846bcc00460801169001ed8802aacf38c002c3a963c003c56e9040006080028100a028804e08039bb00b1dc80186af80400284fb084001a0800709016b38800608003a97a000c8042080753b001928801e08006c53bd2ec80180815625000f7c804008001bb00b604802440efcc00c808007370749bc805e05aaf800420801237001f7480680800095180d8481ae08003350114a881b2022cb4016e08032cf0080d882e812822801b00801b3705966880581272780002,
  0x128ad80024080078d0079e0801808000c52693d08042080edd70047f480720828b530001f88284080000772e440800a0802bbd006354803c080062b369c6c804a6e2a60009c31380800660803e0f05a8d4804e024c80011203d4ac0006029f10008408000b325e10880620800a6300f23c806a080332f05f010837a23fffc000608000fb0257b080520801ca300b19c8012080a64900016880080800eed04c6288084080316d01fa9080180930cd5000020800ac0b3340054080026900cfcc80f2480000275f9e0c23a081d80f000a3c804e0d097000160800eb168eaac808a0805f3500135080020800f5b00a15480484e6a6400420249380016036984002a1e4c08008c080100f09ef0080700800c8303bb208042061e54006c94716c00240800209306a1480a408088f30017ec813210ee5002d6080253100481c807c081b7c100018c80064075e0002a0808d71000234804472fb8c0064,
  0x6f80e80048084fc7500016881386e4c4802901af968000a0fd35c003e054628000a080023b043a94802c02ffd400400800481029b5c807e0800ab500d3b080923079c4008eb7ab3000208cd7d000a808010e7001600808e08001fd014de4801a1e0370005a03e3b401b608172a9000df0803408008cb008b38801e036bdc000ea88c30004c034c380216080c3710010d4804408ca4c004c0812c130033fc8056026a4000540829093000058800a08000e9121eb4800e08008291a561881322217a4043e3973b8012c3488300046066c0c00440824b1d000a04804c079a640020081e2650001548052080c4570004e0800849895000160800aed0098dc801208002bd1631408014083f1850001b883540800985028630802a08003fd3d30cc802e08002c5005640805a08004491d1744801e33eeb00012647afc002aa49c280018,
  0x817f21002160803624d7640038080320900aed480180800a39103f6c802e021ca80326080b3c00940220d4007e08028ed002b3881aa086266300017480fe0cb968024a10f92c001a1256b0005a0800737004b8c8034d42f2c003e0805f99026698803a866c34004e08005c909fc18801229a95400b643fe68005a08004e101b634800a080004308006f706b6710050023ff00012080ac9d00118c80240a46cc0010041604004408008a56d870c86c608082450032308012080232f0022c48004080008908002f511b3d500264728f8003a121614005a080002b1277d0803e0805c7d01451c80be13f2a800d8040098005617ffe4002414fc6c0004c64c5c0074080197901faa4807c0800b9b008ea480a404154c004c01e1d4001808026d50573fc800201e4d8001c497b80000e080429100211c80d20466c0001e01a74c020e,
  0x543280040080f02f0002b882120802a5500325c8196a3a208001a0801f4b00094c800a08000a725026080020801b7300145c804c0807807004df480ea3e0a900066cea5ac01d6d436f8024014066800343cbbb000240807771003f78801a22f744001e080eaf5003e3880729e65ac00ea080092f084e208088080018501713080c845e2c000100808fab0007208018080009508000b507e69100d80ad4c00006034b0c001208019930dedb0807204439400a808ecabb00003c807a08002ef08005d50091e900060803cd10063d480d639c99000140804bbb005af88024af7cc000c008007cd01b440847403c98800540e5190010008007cf1a35b080021de2ec001c080011905490c808a0d3da0000c0d1628004408008c34cb0408016080010702493c80081890f4004c080c24b0003b4801812ccb400fe080096b40ffc0800a0801fb507509c8002a7cf780004,
  0x801f0f00b44c80600800da30040dc80220f9138000601b5f4012001bdd4005c0800e590b3b24804c080e0270011948008077c5c0004080d45f000504805c0d634c003603a270001e05e744002a0800c11456140805a7b9404002a025b280010521ce8006608003d70549fc8050080235300265c80180874f35000044801e02edc00006ab640400300638cc000c01d16400368412d0003608007eb47afc48006080092505aba881120ee80c0038082e7c900065c80060813d0b001a18813e12d934001e0802f1109f40080540800d3f004478808402d4d00022080655700744c8092058c180030083c65f0000b882c40801c81019f00804e0840dc006a0800d8b003ab08054041cb8007e0a2924001809d494006001e4a4001e08018430bcc408038793510002a0847881000034801c081fba100012c802a08019490009f0805c,
  0x81846f0004dc805a08007c3056570801239980c00286a9c14006008161650000cc801e0803f7d05754080781a7d50000c08010fd001f6880d208003c720f4cc8072119f70008a21addc0084080125f0849248012103ef007f408022f700795880060802b690005e48054080881b000cc48052033db000020ba55c004806e1bc000407c1040006084092700022880081d97e800a008009890349c880081442680072091766100004c801e0800b150038388006689ee40054080064902aed48036038a38003408005150106808026082a7910001ac8054080045d078f1c8030d171e4000a703668003c080108730e760800e0e0c6c00580802173034f7480060805527000e28801a01a35c0010149b8c00487fb9fc002a16f410006e4a843c003c08003fb015e2c8370080006524c2f483c60800f0d0096f081382cdba0000808009fd0022108012,
  0x80fe4100567482ac01c18401ea12e460006e13c04c002e08003c7004ff8803e08014b1107d7c801e025850014208002f5c6b37c800c019fec0032080890b001330814801f32000c8033df00066080010109c40c80b208002e7cd94a080420800eed0f0024801e08004190037e080480847b0006608033a3091fa4802455c59c00020801ac910d67880041788900006050ab4005a181b90005001eb90001601a54400200801d5d01b1c48010080285105481c804408003a9261f1c80c40800a81001764802408d614700003c81ca08008510031a882dc05bea002c408016d902718880600804d6501496880300801231118fb88058183dc80078028cf8000c0800cb30f9180800c04bd08000e0820ce300012480167d00a0001801eed0008a08052c902b2e4801408001390111a48006c81208002e0804f6d034d948132b436d8008c0800097062e308036,
  0x8018b9023d78802609e862d00001480123b0f78002a0800407a54b14804608002bd014898802a0801cb7042174804454f40c0046091410001e050a3c0066794718000808071c300809880340203d000120c993c00aa080091d024158808408093dd000c70828c2c24e8004e08002f9080059f00525d006c080035502b3a4802c0e91f40012062d0800100801a3f0047e8801408066e3018b608106032d0c001808001e708002d70335dd016808020fb0d11fc818651775801f40e72e00022275ba4000e03fbc00060bb0900003428c968008c0800239010b80816209c2ec004e08000fb0a6fa0800a080340104bd14800c08028df00abb480620879fb50000d08232080018d24387c806e083c8e90000b0804c08003cbcc1c08800844b4380004ad9ac000200831645000100803c065098003a08002958d2c34801e080022300cc188030a581d80026080597b0016cc80f0,
  0x8050a1004aa480160800e7d529368809e080ab190020b4800c3387440028080ac610001d4800624a33801380800685014658801ac2eccc0016543828008013bd580048081b09d0003e8807219575400ea08001610800251014201059808006a30026708054080281f0073088032ca20640040081b10100090c800c080c731000bf48030da2b6c0096117c6000c00e5ce000e04273a0001e0680a4002208007c30136208002354bd4000c0800c913e6ef4802e02a34800360801aad000da480440800af318b0b4803a0807f15013200801e0801a6b00d4f48002c452c0004803c35001b00800f5300533080360815e510003648496450228002a083cbed00015c801a05d7f0000a06570c002a080160f06bec88024228900001e08069e300023480ba083028d0006f08006080001308000fb21627d005402160c000628000038092b0822a0804c730083bc81440801aab054e5481c6,
  0x8002330c95b880c8080986b00719884000469c8003608001b701d07c803c0800eef05424c80429c98d00008092118f0000208010081f3fd0000c0800c3130f80002588394001c0800a3d002bd480a208005ad27802880a808016ed2ab86880d420587000f608002810adaec811408009d924b5cc802e080e6810003c0805402e8780014083ff550002b0807c10246800020800827079cfc80540fbc7400468871c000b0080001f0975e0808e080258d00233481109c1c7c004649f4880008080aa3900030880300800a9f514118800c08016f9023890800a8ec4c4002409c98e900000c80060debb800f00804f3f03571880ae08017c900813c810e0590d004b00800b2d12609080201c8130007208001251b3de48006080003504d44080ae0803cf700b77c81a8317f34001408000df01321c804c08c034001a08481210000a080480805abb00fa90808e1b462c005408007cf06a2b4802c,
  0x1fb68018c08001b1080020b00cb0100ea03b17c00060800aed013ee0802e1d48dc0042080302906c0c08036059cdc005a0290a0001a0800373080080f005ce500347cd3c40012072420006c08000df027be880a4258ec0004c0795a8001a080013904c80480462acac8001e080e7670001148054dd8f8c00540807af9000b3480f80802173084e54833408054fd00173481b27522600004080010708001190150490014ab25d00040080051b00615080260800c4100355c80280801e95001914800c0803c1100f20480320805ea500650880e80805747004278805401bd2001585254d000700804ac5026310802c080061100ba28803c0800a31032b0081aa43564c019e212270007c0800eed038718801a082666b00016c802a0800035080015d07ae91000408013ff043188812008189050000d8800c08020a1016d7080241207c800623d312400480269e4000408002092489948014268024002e,
  0x674d4005a08a186d000040804004764000060801b31014a548038080035908003c70169cd00125bf8a00024080047f012848803c08256c10000e0804c0800fbb008ef8800e023324000408194f50014c4807895324400180837aad00039c80c04833cc015e0803145084a78800a5421540696020f58000e0804219000b148006080073700c2608028798330001e35073c006e08019ab0d29888048080148d38dbf8805a0800923c6151480a008105230001d48024080553d00033c8054073b6c007835d474006c0ef3940072695928005011af6800060800eed0016e4801c01effc005026d0d401060836a5d000168801201a64c0002080006b0910a0816064cf20001e2c61e400120800b6f0fc300831408265c7000ea881aa0c35acf00000480be08010a527d188800605ebb4009038ec2c001e01d3a000088ac290002e07ed44000e,
  0xbb4f400da084156d0000b0800a77c034003604a67000200809311001b70804c080063d17ea58800e0802807000acc806a0813cdf000168800807d06800a024da28001403f79005d6038d8c024a2d063000183522c0003028000030800065d28ca100c808ba2d10000508034278cb800740802ba5002380803c080438b0084c8805e11eac4001208004e13d06088084c5da20005a0947ac001e8469f000260a6d9c002202fe200060080003d08000bf7fb661000e04ddac00100800e7d03d20c803c051e64002608085a3000220800c080179504332880040803b5900954080420807c8b00ac44801208015670237d8803e029f5400223d654800600806a7b002aa8806e08122c00640801cf3002f94801808026150006b482de2b2838022002a5e8003808004b1080067900383901ce6702dc02da309eb8001208264e300006c801838afe40020,
  0x68e9800120800359204ec480180d994400420812ae70008d08072080005908007c302a2f5001e081682b002bb0804e080106953a4bc808408219970001d482a028686c0320080620900122c803a0d37b8000808009f5004da88022080078d200f7c804e082562d000f188038087f699000038805e080013301abec810a0b31f800780800923001d08806402d1b000360800067080009d031ee5002608000350f2e18804625eedc002602f60000900827f4d0000e080821fe69c00080c7c54005aa4a0880054080277300b7b08006084dd7900017c802a0801afb000dd08030080087101b49080340802b9900d1e8800c062a90001e9d6ddc00380803b53005b7c80160804d810005b880bc080011900f46081a8080015b080025907c771018604d94c0206089ddab0000388378080a1ab0028288034087fb2900012080320800a3d01084480060803bad01a890807c08002bd04b2e8803e042ed4000acda778001a080359900094c8028,
  0x4f3c4000a0829ce1000060800808003475960f08070080067f013b30800c2147e8000e080335f0064e480404ef7a403fe0800a49581f0080ee08001e700e97c80260800985256b3880a067ddd8001201b09c004208003d1750e108024082af6b000168802603079c00103dbb94002c0d826c01f00800463005f34802c0803e0502507c800c080cbb90011bc800403cf9c001208037a9000a388032080856f00289480062825d800340816c490004b0812e87adcc00a03f8844002605084800a004d418006e0800d1f23c42c811a080059508ee088382218f04007801bc9c003c396ffc002608003012a3560801e0800d2b1d5da48034080831b00164480360813c0d00045080a8080023b020ac0802608f06b500001481fe0801d8700e588801250d0a4000a0ca2c0008cb6b19800ae0802975009694801e042550010208000ad228f448078080099b05927c800a,
  0x804fdb000e48811e02bc5c028a0350d800be4d919c001808003f10076148078080047f54e4b4803e19ef70002408000a3021b388054080375d003640803a9cfc24004e08049b500a050805c0806ac9002b2880c405a1b00002080051b0ea7f4804e080100f18c3d080ca0808bdb00047480de8bde80002608006c50083cc801c08da5c005a03ca680014081ecdd000e20800c4234480012080ec2900032c806006dfb40592100003b08000c706810100960922d400200802f09007dcc80160ce9580044048320004608000970256a480200269b4004e080006d0968a880300807bfd0015688070080028d0091f88008181e38003c081e26b0019f0801c02710800a423635000881c0860000e08071510004f4812a080011903b790802c0812dc10001a8804e08010790138a480ac63257400380802351049a8481020816c7b00061080ac080179b004e4880c808012df000c08802a,
  0x8051a100243c8030080d7570002348002080385f02dd788064080003d0b82f0805408054530002b88060149a48003c0800167068130801e0804d5103bf7c801a08252af0000a081ec8c3ab800240802e0d070fc0800a2a765c0002080305b077a8880160801f7b0123e480384ad49c0006080f35b000100807cd680180066080095f688b84803c080019902f97c800c117714001e1cc890000808001cd066b208004080a1e300028880cc807e40003c15ab480038058d3800e2080017f07dd8480661a08c8006608013491947e48104080013d080033b02462d015a08022870a5b40833c4f9a2800a408000e5381a00804609d20c00b402f94c001408008e100ac34804229dee0006a0817e8700018c80c2610268006a1a1f9c0060080260f012da48020080052f22c624801e67e958000c080094d005da0803a085ff95000084800801f75c0048080293f02a784801e080848b0051d0803c,
  0x4e03d400186ef6fc001e0800f25008d10805202244c001ab0b1980012080307d00133c8018081c07900098c801c08c067900003c803208001bb035728803c0843c490000508090495590018057bfb0000404bb58009c080cf55000b70809008091f10097b081980801697059e20801463d238001e080038f00c274809ab2477801d00befb803de1ba2bc00420868dd1000178802e01acac00081b53a400100807b770001d48060087e84100003c80320800e5d016aa880122e768c00284e2c04003c08042d30003e4803808014590011fc804008000bf06cef480a208052ab008c28812209469c004e0805189003308801e0803dc1026d1c807204c778004c08105830002408006080041b1c452c800e08050ed01dba8808e080006108004930635c5002a080183703c558804808019fd0a58b8803802a00801905ca558000e05f4d4048608004bd005060811408004d508c5b8802e,
  0x52044001e08066d1002058802a083b1e300009c803001bd14000c087786300008480420807d8d001de880060802d070009548056068830009421e2f8003e0800841008f0c801609d2c0020408009f72df2b881da08058c70114b481aa080160f0010508318039a80014408001fd038d48801a08001850691cc805408269d100038c803a0874080080022ee800120d187c001e02e258006005b7c8004208165e50002bc8064050eec001e031b00001408000710304a8809008004eb00ac28802808002b30fa8788014093dc0001ebac7c4005a239d500058080074b0115208200021820002e0802419001be480e408000c5a1706c82ac30c324009c1126ec001a3008a8000a0805a9500225c801e084b52f0000a880bc080499700059080300815fa3000370801c0804eaf0120d8809c08000b5863be08294047f8800aa0802acd06fd3480460807b710022f8800e,
  0x26fd800463a2cfc000e08008cb0ea2208010080021d00ee8080268cf5e400464aad6800e41211a004e208012370b179c813608076f100753080fe08006410b0bac803c0800ed10018ac800a2a6078002cbda45000280800139080014b08bc810036080230904de14804808048f7016f2c8006078168005c0817edb0016c0801e0bcb0400b401fabc001027c09c0054082c8ed0007a48002080009708000e302d59100a805f30000606cf7c0000c0d55980034080ada50002408012080680900362480b6708f1000300800191082370800c1c3aa800160800ffd026a3c8014080035b2887cc8112080011b080022d02a9c1011a0802b69001be483740da294019808a508b00004481687566d400660801025004ce8807234501400460804c010024a8805a08016130047648002080b5a3003250802a282ed400121bfc38004009f2f1900001880740814aef0001908028080001d4623008096,
  0x2c59e4005a0800d2d001468803cc31e10000408003731286b8809608007b500324c812c0805b79010d048266d14f08004808000fb1a454880040800ed100138080500810f750026e0802a08062fb00076c801e28a230000a08004ff37dd54804408016bd000b14807c07b054002a093784900001880f80a130802a698227c00a27a72980100080007f072bb880180807a9300f04880240800b470035d0804a08003e5550eac801c08017b90015cc802c0803bd7005c54800a08004cf006df8804226b434000e51cb180040055608012e080025100724c84900ff60c001808000710402fc8048080006b08001af13794d0006080127300ad708014080035b007be8805e0800101019ee48056080074f002bc0803608005ad0477648064080011b0b3b5c80e4928a940096080001d29b48880145afa90003c2a26180016434214003808033f100436c808a062858007e430984015a080134302aeb88068,
  0x43c78009c565f1000b85bc320003c04c638003806aef80042080a75900094c80d608053e90011288072035d84037a08005fb00c9b0807c080107b002ad88014146b70004208000ef01bc648066080187702134080220eb074015807924c01fe080151f00139080400d2f90002a0f24b400bc0cfc44006c0800f592246248004604a94001e51b868006e0800971009c8c80780806607004ef4804208003e534ee78808208000170800611105d7500e0080187f01940c807208027a7000f70801601e0b4000e3da698007e052e2c004608001fd033ae08018b750100006145b540078b9b4dc0032258eb0001e0818e450006a480ee0825e110004c8800c080082309d9e081fe021b4c001408020ed002abc81ae08005b320fb20801e08040bd0260ac81fe081d4e9000708800807bb080028080963d00274880327f3024000a1e7dd0001a,
  0x6acfc00640800fad161afc806c2183dc0060103584001e1b3fa80080141d280358779da8003608166c1001e84801e1680c0003c08d71f5000048802605c6840028adb1dc002a080005904a868800223145400460801b410d312880240b65800020080033d01f9c080a60800065080052f066ded0020080024b00e36c80825f28f00020093536b000010801043719001086cd14001a058000029f006ec01608249710008348014027fec000408020b1000e04803204f7c0000602086400b8080299b00e004803208001f700f8e0804008000f1080036d025921014403a7e800f204619c009008003e5020f3c825008007bb08b254802c08003b320f61481980801a3f13376c80e86e3b8c00380800a9f002ef482ce08003d145f030801808c220000c043bd8001439c0a00042080fc01003e448016083ac4f000390800c52e468001a080c0d70045c4804e,
  0x9dc8e4000268884000460800af1761c9480127c6f500138080340f017e2080140818653002248802e5757fc001a08f2a310000388036080bd6b00353c80480800b1511d3ac8018a52434007e080090506dc4083720802795018eec80ac69564c02a20802b2706184080640297180174cc37b0004a082ddf900014c806a0802d43025d2880300d8168001e0f638400020801bbf0015b880825691cc00120800035080006b063ea10014082ca67000ad8800c080081500622080a23f772400460800de503cab0808a463d7c002608ebb430000108006081ce4700149c8004100002f3eaedc80988aa4bc00b40814b190000dc819c0802395011e44834a441688002408005d5839e10808a0418c400f6080102b0168d082e208067190002a4802e08000a35e79d0802a035dcc003c081dc9b00012c8018062cc40038080002b40eee4800a08007370022b0800c8e6de800260805e2d01a554803c,
  0xa99c2f00000880400801fff003ee8800e5f2a5c0010080c88f00570c806e4c00d000cc080570b005c38802e080067904e0e4807209d49f70000188048080079f02ab5880500800ae502bbf8801c0871d47000030808008003f108006a1006591014a030d5405460848667000050802808001bb0097e0802a0380ac00201bab94004c08fa15300003c806208008dd0028108052095ed4004a05d9c80004080066547ffd080426c4e3c0006100006d1822208084508cf8005c08182930006a0802808172790004508032040364005a080039702ac5880407c93f8000c0800511074d608020216760008a089bb85000064802203256800420800dc7005a3c80140800823006d9c80d60834c5d00033080e603bd8c04d80800233029eec82e808016452135ac80203098b4000c0800af30432d4802e4132b0000e6bb03c003a08017a52b7fa08020250ca0003c083d680076080022d0b1954803c,
  0x800e3b1cbc24806c081b1330016bc8054024c6c008a596e5006f608030d102fcdc80c20800ab5089f00807e080049d00747480042449440036080001f342ff0804401c598000c020510003a064884000203111800a8080031d070738801807c7380012080c635000134803403dd3400681bbe8400240be64c001810ff4c0024080245f0674fc8006106990000a09f114000c080020b0202d4806216e220022601d9340018026c7c00120850d130000c0800808012b5012610807808182a5000140802208c414500009c8498080025708005930113650104499fe400a80d5c1c000694a6c800d208000df010294804008023f90191c480380800cf705a41c80461d74080008087e1bb00003880640430b0003208043330015d4808208002e30800313037009006e18a0940064080041914f52c803c03981c0030080391d00128480262ae3c0018c,
  0x8007f701e3f0800208051b901103c802208135af003708801402f38000462c099400060800db78218f8802c259750001643353c0002440da0000a080085fb0385c8030080981500eed48036080033d3640808038042e500096082803d00006480280a49ac007a08008e1534b60818408004490dda18800c08188cf000a80803008000bf022ce080120802a8302fa0c807264f0080032080f0a3000124800c9c136c0658b2b5ac001e0804eb5033b1080060801d69197c94802412d3ec003616ffb0006208017e901b524806a045b5800683a8b18000a1766940074080218500195480520807a9f0045d8800808251e90000e880480da368001c555630002008003df0046f0800c080036d045938801002c9880020080c4d300228880820800277069b04801e08045af002508802a09a89c0008bc5f8400900af1bc007e027808002201c4dc00a8,
  0x800ddb0381ac805459231c002a0b7ef00010080063d051bd08090259c50017008005950a2f10804808009eb1203a0801c09d578000c080655f019ad08072080aa830026f480180802b3108fd3c80121a5e78001e08006f70b1d8c800208008ef0027588070086a8530001c8800608045d904a04c801e0800b0301f95080267467f40010d88ea401c8080020b0829ec84bc085fa790000fc801a6556d80004080a79300030080420800277080030100633d00660805c290002d0807202ed94001410f82c005e080c70d00058880420800e95006d14809e0801ff3006e98802e1fcbb400140801d630192ec805e09149a9000048811a0800347107cac80389ab88400903c5b0c0006080051708dce880400818b99001a58802604b8b40012080e2bb000d48804e1c7254000c0801a17000cbc8054084922f00046c826a0805d4700053885d0205378001602544c000608029f3007f2080020804e670003348016,
  0x118464001e1708380026100b1c0108080c56b006484804608004e13d67d0802602a34c00581e864c004402459c00160800167adaa20800e101324001c082351f000084802408007f70a661483da080473902afb0801c080d99f001638807401b0700048080d7210028a0800c028628002e0800133047394800c080122902342480a278def00006097b13500000c800c03195c005a08001c90f32288468220b1800140834800010083a0c3000120801e080038f007f5c803208086d10001c080120806fbf011c848024080345504d4d480e208000830b55f080120889101000024803e2b04b0000a08004690070a48006166a7000780f23a0004428a51800102be40800ce080201b025c2481623babd80420076d6800b4677690000408001fd013f98804208025d900279c808c0806c050046dc802a1e7528003a84411c002a6c97500092,
  0x8071050014ac807e184d40000c03d0f8001a0800bb7001a3c807e080178d0069f8812a080159100101480200800dcd001834813c93cd4402dc08004eb0c90fc8066080250700745880420f774c0120080350903d884804a03b1700030080010d0f0b9080221f00140054080a5c100188480fe080a12f0017d8800c08005c90754f080ba03f7b400360800be10017308018080025f006fa0808408601e1000028820a33b41400240808fd50013cc8004080062303faa48102654ff0006808a74430000208024133d78000a0bbddc005409f57c00963195f00024343938000801f9d800420804a570084ac80040801d890030b48032117aa800d6081189d0001d480380806b0f000394800c080775d0052948030080125f3167ec81d20800acf006b1080b00887745000050812409d1913000018806e5441bc017ed2d1d0025401b968008412c8800030080033d009e208016,
  0x8007ed8d5d6c802c029a34001e08289cf000350804202b8bc00a6625980007201c88401b68687d0016e07383c00361532280204080039750e4a081220805c87006b5c80ca080015d0800293013999017608036050016c48072043da80162080ebb7000ebc803027c2840018080229d0476fc804e2e71b8002e08277190005f48038135e2c001e032ec0001c080224f058c08808a0ada84000c0329ac0008cc1d0c0004080009708000fb01a065007e046c0800ae0800949060e7c806c0803a030007d4804e080007f08000b52f82a90578080539f0002f882920800dd5006384804a08338810000708082061e8400aa080099b6cd8b8806c93472000120800b3f00284c800608483970000b0801e0804955001244801c1a8bcc001212d9c8000c080075721ce40800808030a90045b080780801169001040805e45255c00440db7c40030038dc4000a08000a30bc0e88126,
  0x80112700156080560802bcd01c124804e080576d0190e88252037d9c046808038530039bc81025572a0000610f42c000608006fb084e6880048c36400080748cc000480800101014030803a023a6c002a127e18003008051c1038aa8803234ab1c00280a4c64001e0a1f28001202808c009610000350800071182659002a08002950092c48030080069d0a977c80120850ac7000270803602856c00ce082e95b000068807875dc48000a01d97c005a0800115052950800c0809301000e88810408cca0d00005080280eed400168187950000c0805f5d00fd68808c0804f6300c0408312080157d00b09c81ea4740d8003610ec2400620801b7f003638802a0803835000b8480460802da9000fa8805c131200002202aa14016a0a2b4800be01a9640014080010f06a964801c080657d006ce480422a5ce8005659fd1c001808012c100b26c8064,
  0x4477400820800377071f4080329fbe540082036f48031208016d301037480b408001b1136e9c803208053fb000a2880120879eef0000d4807c0801105028f44801a1396480010261348005630c44c0016080002f08000e306fde1000207f55c000408010850022a480180834f0900008480020807115000620801208000c70800133097e1d0006080492b000b3080dc2ff028002008004cf038978801208000fb1498dc802a08005cb027ec0808e11fc64006208003a1263860844e0800517016824847a195db000560805e1b0003a480100804db3006aa4803008223cd0002ac801808004e10774e48050090075100002c801008b10550000548006080396b02c4788068080135d00b8e8801e01af0c001e023720000408027c1002ce8803219318400ee08002650800509005f29009e163754000c08402e3000064801e13dff8001e76f87c001608000fb01092080380800fa301fcd080189ffc80006c08030950086d88004,
  0x5d275c0006228380003493d7580090476fe80008038b28002a0801d89023984801237f7f000520820f75000174804a39bca800240800dd308f9508022080e557005724802a080485b002b98803603ed9c000e08002e3013a3080546c5ff800882800003b7d308817c6662e0002408078350065c8809c08002a500abe08300081c9e70002e0804c324a6800c23089540162084608b00004083820800d87006fcc802a0800c910017b8802a08000ef08001150640d500120802d4d0024f080080800b2327d4e08034080008305194880140274d0001c08001e70311288030135fa8006e08036f701a8e4806a0c75780038a1d718002808003370a9d5880506f29f800520690cc00b6304618001c080008b394320803c080006b08000d39967f9006208003d102685481364c8768026c691ae001ae3e9964001208b6cb900006080c8136d900004100010706aed88002,
  0x80173307c1e8802a080047f0305c48236086da7d0000c881982263880006081f7e100031c801e0804be30004d0803a080011500e3c4801e318840001a0801ff30017b480240810d53001e44801c0800a997a64b4805c05a4fc007608129b50000d88012080094919797c800e3aa03801fc08008ef0c705080800800107080023b03f611000a080085f035b74804e4f7880004808001a5046d70803005f31000780831e8f000060800c0836c35000168804e081a3f30005ac807e087f351000030802c1bc338026e08002cf024e6481d0420794003a0801d9f038fe8816808001992be34880480804bf700130880680834d1b0000f88018068f08004eb3dd6400180802077000ea48030080059526f1f48028080160f00ca5c804808084050013448090274eb4002c03877c0042084a5070001c08072023a44020eb210400150268f20005a083d90900032480560bfa40003a067134049e080007f0208508002,
  0x80015b0ad3888008446ea8004201d3b40028080a9c10001d4806808001df08001e7015165000608024f70071788010073d28000608020270385a48018081574f0011ac80320800a217755f8803a42ac74001a0801f0117530080660806cb3008f0c8160123b6400da100000b5b16c082da4dfbd40018029a0c001417d86c0022080092b06f870801406f21800240800a81008b008024085fb7b0000c880cc7abbe0008a08086c5003f74803c9a732c02820804ad500139081020803aa50015ac802408ec83900005c800402607c004e0c6de0004808001070313508006080277309824480062529d8004e02a69c03449c54a40216080195b00194880340822e650000c0803008000bf04836080060801cb7009e04805c080044900a85c801808848db00001c803a9f70f8002408025bd009f308024080159b017928803208000d3080010f05785d00280b580c007e080394d0036d8802ab1be8c001e,
  0x800ed1005f68802e0800d3f02583c801408ebac001e09cab800f02a6fe8016c08004090570c081ac080038f00c51880580800c0b0ce0b88140d2a9d8005e053ba40006080102500357080082264e000060802c23047264800a0800641099e4083e608020ed084a9c82800800821080085d00231d00020801bbf01669080a808366000120f5bcc000408042b50004a4807e081851700016880c0090b25d000018802408030d70235b08056c4154c00360c72f80046656d8400960808945000de0800608006d9005cf4805602c588019e145b3400240f940c003408037f104128c801a0806b270029c88022080016f14b134807e08fc47b00004880068b623c0006081e3550000f080e05a69b0000a0800a1303191480c208002511611988040b5198802faa9c614026c0801ea10034f4834c2484cc014c080094d086bb480120800641016258802208007dbbeff74803c4e06b4002a,
  0x82e565000160803a3ffec4000208002e308006ad00582900100802b31059ad88054447ba0001821e610009208016c300b6b4804c0c0b3401040802da1000f8c808e08001a5249b10804e034314000e08019c7070e388036035c0c00280802a5500bc1c80021a86780078085f34100002880580803335000fd880840816f0000e080ed2f00020c801e461ff800409f4a880024cb4cf0009208020891020ac80a202dd18017808037df01306880320ebe5c00640e628c00362164e0001e180000ba9154480060800dff4890488018589ab8009c080023b0e2dd085000800d81003eb08022b31e9400d22666b800f009fcd8000210c574003007c8d4002a464bd0004660402c00440805227025bc4803c5644e4001266cec0001e0803e7700475480340a7fc1900000c801208000fb08005cb013309009808005ab003c388034080010f18d3208014,
  0x3be2000447f6948002e0801c99034f74800e08001390800737012fe1000a06489c00145495b400180800dc9013fb4800a08001cf0233a080480800251019b308006080faed00012c80a20489c000060800ffb31bccc80148203c400040805bc9003e0480980350cc00040801cf906ea84809808003c75008ac80040800d0f38c7cc808a0800b1500ee80801a080079f10a59481b40c6864039802b09400720602b001ce713b1c0160080071f042b0480660800f47138df880240800083069d208090080032b0c30c0804e0800b2d0362c480080801ac901fbbc80280822e3b000bf480488c7fcc00081af0a400643284940062b9b77800421178240046478e18001e08000df3ae8f48036080223100f4e0801ab37e44001e08004a3020a7080221ebd0c003208048cd000778804016c33800500825a47000088847a146f84034008001d30d61dc80320800f0b006b308018,
  0x3e38200044080059f6d181880f60802a8304fbec816e080146f0018108004080004308001670738d900860800623004c6c80282d4974003805b724023e08000435880008006080002b226764805608003e507b098805a1955b4008e29dd68001a08001752c101c80e80856dd700003c85122ddb70000a080161500375c80b608fa22f00005080721e379c001208000e5080025f024699000a09e5bc00200737a400043a5f54007802d77400960809931001470801e08010b109e04c800208001192bac508046080022d0a66bc802a0dfdd0023a08014e313bf0c8038080022302a3ec801008038cf0004a48044021544001208036cd0773808058abd3b0000608089390035048026241768004e01eba400a00811f7500012c8248082159b00007c80ba08c2a80030332dc80010b51cb800ba06cad4012208000f102e36082ac2dd46801623177640024081ff0d00020c802e,
  0x800107080019922407101b213510401ea03bb080096083d7a100006c80920815fcb0002a88022080384100ffcc800e16421800e8020b98003c080007f08000c1023dc1003c0800be9028a2880120800ed525bd8c80a297ed20008c08002418decf88064a5a50000c00800a49066d808038080e4e9000250802a61eeb4005205a5b8004408001e7174c10807208230b100124482520895f7b0000688100080033b08004450197e900060800259014b2c809608002c5058a7080020d87cc006c080017b00c274813602e158006208023030244848366080065359d958808e08000d30152ac800e0800af1004940805e2af4d4001e08001b737162880360808bd5000534804e0842c410003c080209764800024048f3800220811bdf001074800220ddf0004c0800e2f001e78812e19d0b401600809bc500318c803608021e50007b080b008003130145d0816808a40cb000020806a08195d10005dc803008011a10931ec801e0802d1d0005708048,
  0xd0a4b8000c0800511005110808808000f10843008008080346d0011b0806003a6300010080022d15c57080085a2e00005a08088cf008a4c81a83b61e401564fa370000e03efec002e03385800062dbcac003e1b76100094080115f0155b88072080026929d99c802c02e3fc00520800ed1033798801408018ad002260804608009ad005ba480b6080a37900b938826401a02000f6094dcef0000148004080112d03389480069eb92000440800f4d02b9788048084a67b0002a880902b8c8800cc92111001cc366d3800980805f2700fed8801818abb8002e080002917e92c80500da354004e089000002acb861c005e080083f137cd0801a5282bc00040f67740054080047f057aec8036063960007e02ca54009008139bd00017480d20802141016b6080420813b7900098480600800abd0229a4805a08257db001098800831c1680274,
  0x800581922d548034121674008438fbec00240805a01018984807a086c08009408006d3022bf084aa084081d0000fc802624bbf0001c11ff580018080016103c46880060818397000294800e080020901514080120813c2100208480340c5a84007208001f3009ed080fc08005d106c138805008017ff007f5880347c70d000140800bfb00c71881b4080058100ccc080fc080c8ed00589881400817a130026988016080f11b00060c80202ae76400180800d2d0012148018038ac40198069e74036a1a4558002c0801d69188f6080726c2a94000c663274006a080037108008050040b1002616300c006420000112cee84801a08280f9000b48806403b1c000061e279c00140fb4dc001c09ffbaf00000c8176080036d8d6658804608037ab0031bc81b608000b3020c1080b60847c8d000034803c0f98ec00be080d78300015082b80823e00278080041b11f3508040080033d00df508044,
  0x598c1c0342080006d02a740819c0632b8000202168c00b20800427352aa0800c0806809000858801208032a70010a4801e081058f0001688030090fda5000018801806652800b008006bb00e5e88376080015b03846c809c0804d05001dc4805008005d5005ce4800a0800757006360800e09183f900002c803a0800a850035d0801a0d5ab4005a0803d3f01c6788018080bc99007f88800a08002953aa39480506b726c00162b01e8001a0808c53007a6c800c080013977cddc801e0804f910024b0804c0363d803ce2941b4020407f0b40024080078d011b6c801008019a90ece14805a041f28000c040c20003c02c568001e0803f6500192c801a0805ed90006c8800448ad70002a0800713005904801a0800b1b0359f880dc161610003c080014b0ddec8805c0804d6b020e008064080281b021378801ea2348c00301ab74c003c0810fb5000744803208000a7080050b04a24101da087f2110000a48024,
  0x9dd780034080ba79003ff08012080016f00b2d48066080075501074080600800713008a00802421a99800120800fad41d8c48084c6b5bc009e0812a5b0025f0808e0d2d8c003c0863ecb0001ec80ea265d28000e38c8dc001008220df00098481220a2ba8007206fe6c00780800d550090d4810246aff001a41519b8040e080d4f500016c81240b7bc4002a08dc4cb000030803c08321490001c880120800337005d0c802a0738600012080181d0301ec8018082f0f5000084807e01bd50000e14f4940042085cf0000c08053db001ca8803408006d9008850800e2c990c004608001070653288024080026504cec080b42000003dbee98802c56e48000fa4032e402ccaf1f1400242ad6f400760b64c0000601cadc00180276cc00420fe40000261240fc004e0ab9c800300386d8004c5a31e0006e,
  0x70a71800c8080118303e7c8808e04701c018c080026506b9f48062083d6330003d0828e091fd4f00004481f608035a1000df8804e081546f000144800604c500002008001370800295013241001208001bb00a22c800a039df8000e0800029080002f05f5ad0010243f540074080252700122c8006ca3528005808029d5022c9880c803dc280114686db0015a104dfc00984838cc001208008a57555a88118080048107e888809e0805135004094805e080067f00a2c0800c08004d50d5708812608068710003248362082d6a700056880180800a5700159880160687cc0018080588d00087c802408014cb001c5c801808006c5005b8c8092080660700a690800c3919b8002a08041bf00d63c80220339c000906773a00098080087102095080720800d2b06b69c8532af0038000208d0a410000148036081714f000ce88060080018d08003710365d900360816a090009dc800608002ab059380803c080009d066f0880461560e40032,
  0x82c28700045c803838d4fc00161238b8002608866c0238080292301196480140815a21000d7c809a2d387000320800b2d0ad47c801c08070f9000d5c800e0a4c38005408024dd017d50801808009ad001780806c0800133080025903225900660819c4003408002230441cc80383cf0dc005808028c100f96c802a023a00002a08000490c5d5480b6083bc000be080015100b76c8012ddc6a0008008116a10003208022264e94000e363c40001e080e893001f9c80546e21ec0436080003508001e70d8f9101b8080ec7b00028080b208f0cdd00006c8246024f90001e5f238c002c087812b000134801009d83c004a050bd80006080280d00c4048036024410001e0808747006584802808000ef25131c80120800be97bdb608074027c080024080181d0a1390801e0800e6b0044cc803008004630036648012080157d001450806408000e304dc888080797398004c0803c350006f0824c,
  0x291cc00f8709c340012080bf4d00484080a008016390b8f8080380802e5b015df0807e1735040426081826f00026880b40800e571c472080780a95d00060039f70001008000430396f0803c16378800e001ebc8027608006530272e4801e1b95300016176cf4000ed9af78004c0586b0002a0b6afc000608002a505cd30800608019fd00411c800e23bd18004c08000fb08001d3018b71001e04044c00ea08086f50002a0811008022bd01e50080fa0801a17006edc80300800b3f00333c8042083350b0000d880426426fc008a592470022240a5a4017a088674d0000a88056080bf390001c480423993f800cc8ab6b0000469f828000808000c1080019901934900220800dff06eff4807404e94400300801813000c7c801808079730043ac80660831bfd000970805a08a571900002c807e16e2c000c608075f500b06c801e01a4e80118513cd80042,
  0x80030500eb4c802a08017f50015b8801c666db0002002891000460800779003c3c803e0447e8001008023ad00439880180800da329cdd880d808000530800257049a2900500ceed8006466aec0007213dc7c0138234e4c006201c3a800600c40d800107b0be800380801bc50249c8804e982c6c016c0800bc3237ccc84d0080221b008f2c8004140d540014080d65d00534480be0814ce70005b88006080010102294480060803bb9001680800e0cc514003c08084f70033c48024080009747cd04813608059f30027d880fe08005fb00956c80360800f29001150800c0e837800ac080009508001852b6621000c080166f00c8e880081d3d88000617588c000c080011908001cd02141d000c08035e7035f54801239af58000408002dd670530803603414c0054070df4007e0802fe700084082b846c47000060804d330043bc8030080939500d2cc802a0803eff00717080b6bf00840028,
  0x856bc007e080ea5f00010880180801297245a78801a08006f16f72ec80220801499161010801a0800fd30080bc800ac2c328002c028f90003a3c981c0002106928000c08000530a81c0801c098f280060058968012802ace802560800ae500bb2c81e23d6a78004646f5e4001e0800c73038dc08006080022d15327c804808002a5080044500e785003001d484004803b37c000801c214001e7bccf8009a04cfbc001208028210500d082640800fb507fbd8801a080188f004e34801808012b90281748030546d6c001208000c55fd02080340803fd3010cf88192080078d00aca4803c0800089080008b02c455001a083ca6f00011880520bddec006e0834519000278801208026350634ac800c0801357000e148016080003b2183408078082345f00015084381387e00038080048b003c5080124c049c00247eb264001208d7e03000020805a04f8dc00a008079c90026948038,
  0xdc3734000801aa1c000c0800c3120c3cc806a1bf2880180080743f000648810e07dc64006c08003a9005ff4802609c1580054d63bd00060080179f0142d08084080095500218880120801c2b008a5c803402fc9400a27ba66800f6080028d01692c835608004690c11808030084be000100855261000300800e08080e7001f8480660802f0b003698807208025ab00612480d60804ed70005b882300ac76790000088064080015b011a6080560806e170128748078319d9c002a0217f0014208001cd03fb7c803c2ec4ac004808010bb01effc8060080033d00fbf480080801d1b0cf9dc801008022bd01ff8c80500806265001b3480220809b35009cf080fc0805e2b00fe8883d202a4ec001402e0ac000c08001c105cbfc80362594080090627e180060080161b04cc7880a00804327024e8882720800b150028dc802a082296d000650804e08a994005a0800d81002620806608003f10072a480a0,
  0x8141830001d8805a0816361000124801e08026ad000d58800a080015b080035b051d450026d5f77800be08098dd00120c801e07a2b000360c99cc01b811405c055804055c003a08005fb039f30800c080bd59000768801a080109101c4ec8034080d48300774c801e08014e70099c0806608000e52f6c94809c087a84500009c80f6148d70005430d8a800201edd680012082dde500077c801610579800440b35d0001608af9490000b4808602e5580036080164f010de4805a08009ad028ee88040080895700823881b624da4c00f2080d6030001588028080568d001368805034adb8006c0489e0001208005090032a480046ded44001e08002b30147d880200580b801f055e0d802e408000352c759080b208002bd0074ac803e01d330001c06cb580056081560100157480062b2500005e081bacf00069c806e3db39801c00800515003498801401ce400016,
  0x80170900eca48174030ba40288080be9f0010cc809a175b90000e0532f400040800371a070648038080015d00f5fc803408000b308004bd0239c5004812bafc003c08add401166fa5e0028e0218bc015008706bd00017c808e14e5a8000c080146f11613080300803865007ef0801a080382101b254802e180b400008080357d055db0801c072948000c08005cf0f70208030653880000802b6700048c65f20004e0e138c005e0800347370b48806c0876e1f0000f080980893eb1000080801652428c0006635bc8001e154adc000c08001250561fc8048ad4f54007e08003d102e5188072080020b8ea0c480ae3932b801d60800a21001a2484740800115031dec807c090a14000c08038d50383dc810402192c00400800dd300ce4c8060082c2d500035480b00803ee7003f3480ea1731e80004b0ee00000209c20c00a0080009d08000fb31df1d0002,
  0x91d80001c1535e800da7b37ac0070082b07300014480a8080b38700198c85b4080878f002044801c08002ef1505948056319cb800120828aa100074c80161c4ef800140809737003820800a082220b0000cc80da080247f000ec880881c840800140464200010080068301c380800663f5c400122b1eb0003e0800509043d148058086a48f00006c816a080374f0007308016479b44003e08613df0000588024080991f00e1a080480800bcf013550803c0800251080040f015239008e8ef97400bc0801b910122ec80ac08016930c05dc817c0802897009e1480105942dc02580d53cc0026250da800280800373004ae8807e08311a10000848080362e9c01600801cf3117a5c8242036028006a04aea400980800b291e98bc80280800a1f03aaac8030021384000251e410000c08010a308181880420b9a9ed000004804008232630000e480240804d5100039c801a023a68007e,
  0x8011f50057cc80963c25e000b04ea240005446daf8002a0806ef900143c80040803e570054cc805408007730fe1fc80982478a40136031998023008004bd034648805408021a1000c10801003ae30003008086cf009f90800205961400460e826000301e81000054080006b08003df06d009004e0812a850015548018080800f0010d4800e0800d1f00d37080160800e9500c06c80b4021624009e080bcb9008120812c636f98002a08035ef00328c800c083ddb900004481b636709000b20801a03006084802008277d900008c801c0b640c00180e172c002a08002236746d0800e0d86ac007208012d1002cf081ea08003b963b64c802408006df0f084c808406686400c6080078ba4da2081622822f4010a4de8b80016080007f2a8c94806805c68c003010fa24002a080211300fa1880042ea3d0002c08029a7002158806008014750024f88052080abbb0023dc804a,
  0x46277400c808031d5000adc801608000c708001190dc7b900780810691001e488032192a3c000c08266f500038c8042072c68002808000470352c8808608100030006c4802408007b5333bb4802a08001eb01fb10807e0800a6102825c80d80b81e4032848dc740042080019103f03080020800281006644801e0802b4b04ff10800c03498800100dea6801582ac3e802ec0801ddb000c30804a15a5bc000408031a901ecfc802a0800287d6038080cc0800a1f0104e8800e080a04f00c1948006080040f00724080e21402440012080016f0dd028807e080043f047b5c8024080ca090012fc80140bca5c004002040c01589cf74c007008005f35ac6fc806e25af800048080645d006b90800a080079f1a02a480660c42900152079184004e0f497001241f9a58018808035bd000d78813642daac027216f0a8003008000e90a644880520800bfb001f2c8066080125300a9c88006,
  0x8007b5002394802c01bdac001208001b1080049d01a9f1019208033d3001b14800c08236230001fc8076148218004208003fd080064d0091ed0014116aa40004b1c414004408000d308002ef07d565005a09604a700002880220a6a29900000c80240801b651a05a4805c082952b00055c810c33624c0066080245f002d3080600800493819bd080247551780104860fe000d605ed7c0066080016f5a5988815208019b505374c8024b8492401c608007f700b19083ea085b24001e0800e1d026520802026bea0000c098ba80006093788700001480941824e4001a08114a70001a0801e18c6c40018080877700646c801e0802e850006388016080411503f5ac80b4082a2b100030c80021f8da000c43e0868003e08999fb000104821a08001b7026f588258080035f016578806008008bd023f888114296fd002d8092060005408057ef00308880420804d81003e8480220d563000120800101052314803c,
  0x800425007430803a080010702fed480300871a3700003c804e02a540001e0575c4002a080268f064b908018086f06b000180812c05803801320800059080006d04833d015c05cebc005a178a88004208003472416a481e8080009d8213548172080035f0c88e080062162c400140802e1f039d948040080c5d700147c800808035c300224c8016082147f000930801a0de28400602ca6940078080014b1235bc817a080189b0057e880060802d610128ec801e01a51000460b2344006e94728800ba080970d00970c808a08ae42b000020801c2fbf98006e02c3e401026183b8002408015110091c0802e0b38bc005408000590fb91c804a040868014e0821f4700009c801208005c900877880a8299e0800ba49e14400d808001af0174e4857608013270440b8802a3c66e4003e08005cf031fb8801c0801acf015900802603725c003c0800de52864ec8024080166f1013748004,
  0x3b178c004a1a901800f608032cf0008ec815059cffc00a00805a1f019be4844a08000531e8cb88014080112d1071d0801008000a70d1d9080600800db72c90d0804a9b359c006608001cd02a71082260794dc00729c14a000c2030b14000c08000c108002e3070c4d000c0801349010e1c80060800a9901e5e0806008001a57087a0803a08409c3000144802408023c903a11c803c04a37c001e08001f79108f0801e081897d0000cc801e0f0828005c080010713d300803a080432500480c80740d590400360b22e800b404e19001a80800067080008b0820810140081459d00020080ca08054490002dc80540809a8b002f4c800208001d30134c0801c0800209007ed88078080457d0011e880e0080161504e62880a8080023306af1880d208001a509e76481f208000b508000c73b0201003c06636800105ab7a800181095a8004a08002693adc2481920802635034d8080ea083bbdf0002fc80101e36e400680800dc95f9fbc8006,
  0x6e3940038080013d08001f308de45001eb920600054023458001674d3e40044082534900056c80180842da300016c802a566d400012086bfab00002c801608001cd28b5d08032484b1401d27a9ce802340803497000a808014a864a80054080ce51002a1080180a4680004203ee84001e0800281011d40800a3c5cac001e20a2d00038037400005428b2a800041e95700060080051711a6f080ba08093430005f4802c08002c5092f8c80663e57d801200f89c800280800eb70eda388098cd5b18003c0800bfb26a340805e4f9f74007213d6a00074080b8a5002a9882b8080058f14d54882aa01ab740032080082900c8b0803c0b900800105a9618002008025ab0670e88012080da7b00076480400802bcd002ba48084a127940036080006717f460802a16a184001e1dfb50009035ad50015821fc40000a,
  0x51283c001c09a2bad00000c801e12cee8001a080451100f40c80240805ad30004048022042ca800024402dc0036080102b2f9a88803c0806a9100146080180806377026e10801e0801e3d006a34802e24d638001a0214e400408e7cc40038080cd810002e480041571dc00540836b1b00024c8096080008908000c12ecd89020a080027705049c81080824cb300071484822c3d1000ea91cb04000c080d3fd0020d4807e1a678800660806e8100c964802e0801aa7008220803e0b9cbc005817b854002a141720003603315c006084f1d40032d01510003c081cc0d0016588030080220f00132880400801ce1011b388038927ce8002205e35c017008297050000648036080119b0159b8800a543eac006004a2a4007201d340001e08013af0011c4806c095933d00000c80660cd62001140415c800300807897000318843e02d9840108,
  0x80038b210f9c801e0804723004c20803003c54000440d1498000c02b9a0009c0ff328001e0c20bc00160c4e00000e5f4f4400424e2aa000040809c6700f8b8801408005b30cdab0803021c6b00084080a855000478819008033c1032ad8802c08167630017308022080b7f500483c80e6738440000608a6cf3000074840806908c038408072110008848034082d2e700005480060803c85009d38801a27bcb40022057510005a0f741c005018fe140036080026523daf080463a581c006208002bd736220801c080ae1300a9c880480802d89087ac88084080020b016d10801e0529ec003208006d9031af0809c0bd54801540801ca3003e7081740829b3900034880724daf9c00500a6e4c001208051df012f40801ec2ec540006080b8eb0006f880780d68e800aecc926c007054170400f0080b52d00513c84a408002dd00566480d4,
  0x8005ab077dfc80ce083025300005080047f4028002474b0800012081fe4002c036db400120803001001d6080e80800727018b70814c02d9f8002e55977c005008000352963b480b82d618c00260802fc30013c0800c0acac8000a08cf39d0000248038080094f06645480340807ced008e7480b40b62bc0006080f58300076880240801e89005400802604553c0058083633700083480800804087005494808203b70004740803f7900094880980a2d78007008027190335e88122080ae9d00014c803008831af000064803a0800061024ff0809c068ce8001a841e9400360800b5d208f18803c080116900cca0802808004070cb5b080120802345003c848056041a800040080096b512100806e080358100079c8064080264b004734800c91d8ec03d20290a000380d3b500024080353b00b49880940defc0002008002cf00c380801e080ac15007d2482fe08003b9480be88036,
  0x80b0410076a080ea0827d61000374819e05f3f0005a08011812663148372080063d71e2f880100800b65af4da88002064004003408006fb02b4dc80081423e40016080044300db308012080a5f700066c807e0805387017550802a0810811001a04801eb07fc0000c08adc83000018808a02036400180c0bdc004e2ef99800840a77c0001e0800065472f1480120802e850173a0811a09bcac005a0800c6d8de92880e401c5f0006208004c7246134803c2f4c34002831536c000e085231f0001e8809c08082df0113f080300817ff9000fb0802208067450004148042a697b8000c084807d0000f0809008136c700027080324947a40046080207d001200809614cff400181c20e40042033ba00302128f7402ee08009775fd040804008001a3080020900f6c1005408000e917b1b8801e526ddc004e08000119450c0801e08012c100a62c802a0800089080015d02caf1008008000c108003290194b10022,
  0xc644800645119800156037bcc01020800653b78b50809c0802af1008d48801a80e0e40058b6502c000ed82578009c08001a54fa120802e080013d00dd34807408001d300f9c4801e08009eb0588e0805412ad480024023b90007ccd49b80026080478703867480f0080010108008f5011f25003c080052f39db4481480813b8b000ce4805a08001336d0dd0808c359198019808007db1888a88034080ecf50005a08194080023308d7d881d408008234989d0806a08011631b573c80661601700014ae5c180034080083f00cde080f801eb900106025a7c000208022ed0009a08018b6e51000040254880012080010d286374810808042230003e4805008006a3005f6c80220805efd01b2d0809211810c0180086adc01b008026b3000604807c6e2dac009c01faf4002a2457a8001e0429cc001e11ee30002a08007e10028ec803608002ef7252508038,
  0x11213c002a61fa6800702a376800920a1919900001480040800ed1068c6480260800427018c5080a00800cb3016410807e080312100084c800c330504005a080092f078438803008078ad01a68881ec08010a5011a308110080d891002870820e0800115035b5c803e08000b316b3b880281234c8004eb5af9400aa080463301d06880ae08ad94001c080163d07ec0c80320800c6d018e20801e482a74004654a7b8000822bec800480804a8f001ec881a815b38802ba148a6c00100818a490001ec8018084b45d000144800808000b50678f480300801b25008b0c800608064db015a88807e31ce8c003410c19400b6080051706e58884361553ac00300801e25004434806c0722940042080d1170061b080140808ab50070288060080069d739e9880400800ed501972880740803c350015e0800c50cd58001c07b1b0002a08aa8c00020800a7b001a78800a02a2ac000e,
  0x8001e71c1b6880200a926800340822cff0003608024278ef8015e0801e1718d114800a0800a9901cfc880420c85bc000e1e996800c40811a25001f2080f6080007f0955ec82de080fd802920275340002081ed3f0004f08024084e1801c20867e8900008c812a08203cf000630800608026690296dc803c08310c00260270e000c043c220007cabb1d8001e080260b04e294800c0800713002bd48026080031d02063880420ca6f400c60462c8001008002b30800527009649000c08000611d0100800e080f67f0008ec801c0bd2c4000808332bd0000648046080006d04e75080201a87f00214083339d00004882fc15fe90013208001f704e284841408002bd0163ac80045b740c0006080011b080030105337100189d9b60004e08005111428b480300801813005814800c01e7440012080206908cec8805a080294702dda4801816086c003216a320000c0c46b80006,
  0x8fb074001808000a30dc23c817c036e5400a606cc780198c4d2c800200368a800e40800a61014770807802ac40002ea3ebdc01020887845000120817c820c4800e207da6c025a01f090005e080156700bc7c813e08935f900004880140faa30001c11c62800140802221000910800c225008006008043ed00e578804208e820700007480120800209009370801c7f6458006608007c9054f54803e08002e702191082940802fb30014d880060356ec00160807b2b00705080f62492ac003e08ee6800829e352c001e0800301434298809882b36800a608001eb075f0c8020080016f835f7c84a85627c40008028064000a0801fe706bd78803208188830006f480544ad01400100800185040704802a1556e800380831a2d000068807e2d0434018608009f7006b00804008000b5014880802a41bcd4000c08022ed0148148006,
  0x21d520006a08001af080025705f6050066080011b26b2c0803c374478009c080511101be1080660641f400300802e57015b4c815e140b2803b80800047071868809e03da8c0084b5db3c0102c82e1000180802a970334c0800a08000d308005150470ad002408053ef031cec801e0820c3f000468800c0a1130002c08038e3020a888028d1d43800560833ba10000dc80160c033000a87b2640003e0800713026b7c80dcccd6ec00120b281800780ae8580098b55938004608018d717ccdc81400978440532074a7800420ffbac0024b264c40026080132d000d40803a0802d9d007bfc80540801c2b062094812867b1dc002a080035f26a6808028530670000808006079309e08018080049301a0b0807c12c1c8005633529c002e193890000c0853d29000048806c08000d37c4700803c7d737800020c332290000048084080099b6657dc8010,
  0x3bf0d8000c08040910003e080ac0801d750055f880f8023e1804bc0804bb3006920807208002876f66048028080135d082bfc80061ea860002408006cd005118801e01d13c005a04a35800147c9ac000180800bcb04ef1080222231f4003201b3880010080006d730ea880384af498002808006f14c81c88018074bc80054044310000605e23c002408012b900567c809e080224b00206080e2462e3401508c01cc0096081c08b0004b0802a494cac01740a9f1400260618f8003c0801e0106cdd0802a08627e900003481080803b7b0008b480a20238e8010c081dff5000150817c01e748001e0802a5f000aac8172080012515e7d8807208004d501806c804408017330011e4802a0c35a8003009800800a20808dd90009dc81140eddf40084093ae03000014807208017090047c080105b13a000a2080a837008c348012080001db574a8802c,
  0x805cd700aa788082109d34054801c054005808000a3052ecc802c14059c000a08003ad00c498802408003b9038400803e02dfbc0034670e24001ea44c6000920800815001c0c80526d06980006024534000608001019cf3008044080012501db58803a08043b5011274804e034e7800020804d59005104804076d67c000e094028006608003a108005ad005f3d003cd786c400a00801d0901101c80c00800cf100789c8044085b10f0002bc803c09586c021a0807655000330834a265214001c08055a902bb0c803202942000180810d3500347080240ad0d800480808bdb00138880400802fc3059ec8803808023a701ec088040080023984a068810201a55c003e1701e8001012577800840addc000387c1cb0002a055154004604dfd000ae59ba04001e080030100742880304f2378006e08f0fcb00005c808808066cd01ff8c816a,
  0x3a0da0000e080083300770c8010080111500174c80a4069c4c0006080dff3000530800401b0d800c82e34d8007827d6a8000a8c2c14000c08009a308e71c8072080002b08005b30c07c90020050168000a0801c27000834802c255d7c001c080af9f0009cc80200413a400a0af19f4004a08013eb01fc40858e0800923075d3c80ca0807ef70057908060077d9000ba080f077000864800801fa5c00ee08020a101e690803008084130008108014082db23000478805e08024fb0f17648050b141a4002e0800fb53d9bf080247c3938000603168c003029d1a400380804417022d1480640800fe9013374802681a198007667a4e40020083a6810000a48052080732100e2c8808a94fe0c0020050a7c005408006d37ced4c802e0d4af00008981040004208037a9015efc802a07677801b6047adc0204080011b18d7a48036082ce6d0006c88048,
  0x8032c90232688018c141a800500c5668002e0e6d6c000208008710024b8801e7960e40118080006d023fdc808a404118003e08017bf10c2148076150ed0005c080062300327885e008002f9121068802608012df01cf4c801608012b30270c0802c0800fe90262e880160803ed700371480120de2e80018080166d00e238809620fb8c004e1e32a0003e02b9fc00a22023a0009c384d48018408000e3080010d0269a10056083aac004c3978e4000e088486f000040802203fa14002c0a1134001c0807d33016ddc80b608099cd001880803a1f58c4000e071b30003c08060d90010788040080032b0aa41880540b2170001e2fcf94001247a450003e08326d70000f4813c13e744031808074fb00189c8140080032b00aa8c831008036ad000d44803208164030003588078080034708007db0049b90030d57868002e08012c1000f0c800e08000950bfc008010,
  0x1fe0800240318500006086e2190000dc8004517a6400067cc950003608005cb00a11c801859fd9c001825e18c00300219e40014683e7c00281ca19c00540800af30156b4807408043af0529f4801c080187100b2bc801419d84c0028080046905100c8042080109100abd8800808009253902c880460804369000444805a082d92f000978802a0aa4d5d00000c80ba6cdd1000300808bff0072f08050933c700028c10c80001413e7e8001608002f5019a64807208001af0800647009559016e08000c102da14837411e21404000803edb02922c8006080753b0018188068bcb4d8000c1e7f3000660804903002cb4802a0801cb70295708024080446f001568801294f414000c0806a8d00094c80185a961c002e08001a5012de080202cb7600120080092f4c07208028080d26100537080180b4ea0004e08016eb011fc4801a153e30002e0519540036,
  0x5051280074080637100428082f408001eb00f1b881180800199090fd8818801e878001c0800b7b08dea0800e080016101f7e4807208057a1006be0800c080008305ed0880520800821005904801e0802f27000b28803808699cb0000388010080080fd79148801214ff34000608450d10000488038083a98b000218800608b4809000014800a8914f80090085eeb9000048807823b2d800320a25cc035a080069d21793081c20807ba900f95c80a8020abc00820840cbb00007880c00800be9001cc88008083341300066880580bef6800662a6b4c00120beba8001408000ad0800239026c8100be320f04009c08000ad56e1dc8096080429d003060806210db3400880391a4001e083191f000150801e4ea59c00202239cc000a081357f000f0080180800455420e70803204e814010832267c0040098e74001a15daa8002a0fca9400121a795002dc0d6cb804e0,
  0x69d6c00124d9540008a1aff5c00361058c0004208022210310ac8024043e14001c0801867001224802403ed0c003853b7ec003608027b300062880aea5f734001c4f077c005408161690001448060098544006e08003d70071c080182f8f100018080137b067ae0805e01aea400aa08587d10000d0800c037d68006c06152001fc08002f9023208800802be880042080016701f3e4800608000e904346880a001f338004408a88004a867da9000480800233007860802608016e100634c802808005ad0428c4802a1b897000440800445012958805406c08000c6080079d00223c800a4b6f6000240805437000eb8802c2b5ec0002a03e0a401720803f4100874880e00801df500420881326178cc002e1bcd08000c022170007e065ab4002c0802a9d0006748046a5153000e613c13c002e,
  0x27848011416c7000010045de00056767a6400d20830acd000050801c0814ed5000198800c08004c700c6c0804e08006d300248480060822dcf0000d8800808007450472a880be08008db00293481ca0802e7f0695788048080049d0051f8802a080017b07e65c801008030670795cc800208017ff0b2d5080280662a000440bfc9800e80800161096b58808035153801360803037002c4c823c2ce1d401f606b538008008be5b30000988012081acdd00125c801ca7c70c00b030db2c004608011e7038b5080540818955000108804808004930191b8801408000b5029810806c0810c8d000658801009bf8d500001880423b298c001404540c0030084967500014c8004080d51f0037748002080156700ddc0801c08003b9013b4880d4082574d0003e081e4069948054009aaf07000018800c0800047055800807e08049d3007ddc802c080b7a9001ae4806a080136d08e6988020080003b08007b50431a9001e080f18d000ca4803c,
  0x1970240012080072700da488028080028d10f42880fe080c4f700748c803c0a75b40004612d74000e0b7500001c08044bf03d518800208038ff01b974803406513c003c70d70c009c0801169001d4c800c14fd54012824a56400160802ddf01cbd8802a1143e40012c17fa0002005bf60000c0804d8300032882b608050450009e481be4cfbe0008208004934e9e3480420801e89003c78801ec3efc4000201b0e800601cfd4800d65f71bc0290b3659400f408012b300c11480440801337000eec800c080c56f004f3c80122c66e0000c0259280034080001d08e3e0803808092c300023082ca0719b4003a08039250493f8802a08018d900f60c812006447c0002080b3090001d0804c080033d6fda8880020803c17000a7c801204b230000a0800a1f1f2ad4806c190e6c002a3b1c300072080316101fd34802c8c5ea40036,
  0x80094d0c9e888050082657b000448812a08000532029d48234080035900f08480800951ac01ea09124bd000048800c0800fbb29a0308060080060ddc9dd08002080a6c90002148058020094002c0800095217b74807e029338005a178acc0016070db800242cfbe0006601ab440018080269b00063c809201b800000a0800c5b003804803c5f42f4011642018800fc065d10026a27998c00900255d4002e081f00008408000951bb1d8800e15ff4c00a60800fad016350806c08166990000a8802c090f567000020801c48ac3800d408003a90d8e8081ea08020e7016e3c803802374c000c0805fd50002e480ac080f9410005f480240800cf78407d4801e18f708006e7002f4008e08000ad167970801808085db001da08008bcba3000825bd90400b0088dc9b00002c814ea6641001fa08001c9113aac8042cb5f2800ae08062d70167548018,
  0xbeb4b4014a080047f00534880583c13f8004a0828c430004b4800a1e3300001e0a66d40066076ba8003c080003b08000976847810014021878008208001af080025100cce5000e0800d3f0011c880aca0faa0000802b73000040454f8003034e6a8002c08003050fb150831001ffb000200808945001a908070082601700021080243ce50800664104240002055978003c080026b313cc080760800f531e5dfc80c61ddb5800540801d3f0007e0816e0802d4900ba3c81e60d7da8009c08002d73fad40815c080018503c37880480809e87000348800208013810011cc800c08003e54f913c80a80800be90be97c801c0800f0b00189c8050080427304629480641a6cc40008080e76b00030480360946f0001e0543a400420800337236170811863258000b6103e3400de0e40880066080313900133c80300886b8500002c80d808020b112863c80a213b2f80070,
  0xa3169500001080400b52f000608f76f0002402a7f8032008005d500b948810e0802bf30071e4821c083e6650000ec804e08017d5003428802e0804177000c3c800e0802a2f000d60801e1d69d400280208ec0042080378d0006f080380800f53001120800a080017f04a10c800e080009d68ad1080463370bc009608009850196f88006461a9c000601f860003208088eb00e7f4802a204db800b4080197900278081cc080050b00a4b8813e08001b1080020b00e1b5002c0800aed66d73c812a08149ef000240824009d5c000c00801ae306aa4081b068832000b00809373007c00802808028310049508038080e8eb000ac080720806139001364802e080083f021600808608020770017e48036022a480082086d27d0000e480200805e130049f480240ba0f400300870efd0000f4804c29c2bc0026082acad0001488030177de8009a0d1c3402a2870560024656b634008a0f0ac0002a,
  0x3f8a0002a0800557165d8c800e654d10003601b13c00d2262b200010080049d01b840803c080179b0a402881220803ee702197484c2080010f342400821077a2e0001c085aa210001c8805c08005a7002e90800a08001a300a53c801e0800167021de08036080e3750003248008035474029408009ebbf5bf480160805615018390806008016a9029c70801e080398b001fa48030080017f00d65c800c085972f00003c80180824ae7000084800813069400068f2b70000c08c62e9000028801c020f4000360803aa503f81c8060080013723c3ac80660800aed001f688036048b04006e080085f31dc8081540894d3500001880c230c9d4003608091c1000188801014a498000cda54d0000c08acf09000018803008007610180d88030038718002a0804bbb0041dc803c08640df0001a4805408000c107ad24804a083a24d0000d080480800293021d40804e0b0ddc002801ade4003608003a9502de882cc,
  0xbfa5fc002e08018d910cbc080067ead04005008060e9000a0480825ddfb001f2080006706f56482f64f6b40010e080630d001d74801c0806c67005db4803e5b1cb001180803229005640800e08023630bb114801c02e0ec005a08e33bd000018801a08006fb00d694809604bf3800462c715c00ec32434c00a80800029082b3480c04a131400903774bc002408033c1005444806a080052f13d238803c080131900cf30802c0817819000868800a0800b99010974806808299400880801241015ce480360d5bb800180aacb8005a345a5c01b60800851018fd8857c4410f0002c080031308003a100fb99004008007db22af28802408008272c89b0800208003770c119c806c280dbc003602bf88002e3327cc0018027b04016e0800035063c6080202e8e20002a08278bf00034c80520889f8001a080b903001694805a082f8a3000280805408001b1768538807c,
  0x80026503799c801e0800dbd001298800401e750001408023f301fa98802208000c708000df01fdad00420fab6000ec0c6d18001608010030e0afc808a080198101d8f8801808003d70dad78801e08001df524fdc80442cb4540010120f9c004808053870079a4806e08001f3022858833c038d50002e0c122400120957f000020861ea100004480820814ad3000a688090080010f080013d0499990042075fcc002402a60c006202a398004c08277f7000300801ea253f40078080118100179480600806f2f00ea2480a208000670f7bf0805c026ed8004c080101f38388080080803d75007db080ac08000fb4f62a8802a0406d40128080062302d4f4806008003b3629b1c80a801dc7401601b61d4000608176f50008e8800887b6680084080399b000c808070080110b00246080b6561e7400460a6ae8001408000710f418080a655134c00aa08005bf00596080160800419005934808c,
  0x802a13009210803008004a300441080840807c8100b26880080801181009ed88006037c040052083655900034880121d57dc00060801183001758804287201c004a135020008808004cd2165108020094370013c080474b00319881a00891e130000388082080064902e6ec8542080078d002030800408000950384488030225c480080080031d381f0880700803bd1001e188056080326b00955c803425263c001e080364d004038812008091f3002ec88032885b8c000c8dfe14001e16d3c0000a0800cf7001464805c0b3e94004208001c90109708004080ee7b0003a880920abc4c00100233c4000e0800f290a9ef880f602268402ca072c2803cc191590001e080011b02be1c801608002a50b14f8802a6c65dc001a0800455060e00800c080139300b2188064080017f0bd360803e0223c4005a092c50001c0891abf00004880800467f80070196a880062,
  0x83848b00004080340804d2f00070880180803833004488800e08964b7000074807c080da0f00018c807e0800305006348800e0bd92f100000480e82f4fb4002c080335b00061480ae0d4e48020408019971155b082f866168000980801d9f01d510808a040a840316020310000208037030032b480520be2180044cf6b60000a07227c001402a5e40028080030133642c80120802af100e190800603291c00080814ab3001e7c80641bf03c002010754c003a0801fd31289e880de020b7400740808c9900c56c805208523bd0000308020080178d0037d0806408001eb074d7880149c85a0004608192a700080480aa08149a70002c0806023708000480f8a5007cc08011e7267948800608003df080041b01218d00320b12451000008800401eba0002c0214e80012080003b4bb66c800cb4367c003a02b63800da1103d400241d5d14001017a8f40036,
  0x8000b5024f5880d608006f70935dc823008005290b4704800c0bc9fc00a6080179500c37880300804d810002e881f40800449ab43a0800c094917f00002880161627ec0012027ee8001805b8a8003c086f700042039d8c000e029d70002e0e5164005a08001b100e6a0800c08009ef011ad8802008000d3574bc8800608182c50015a480c6080831b0012b0852819cde0003408008f903e508833eadae6c008e080112d009a208008080004310be9080040802aeb025e788024080011b080032b0461410084350d480060080022d0553088018713e38001208d66c001408005cf24f16c8012080046974d32880040800029069930801e01bf84001208104ad0000f0803052365000660d90bc0050384064003a3bbe9000020b1ecc000a1588f8002c01cc4000120800161042064804c08322a500006c80380800ae7005e3c805408006550e650c80844d344c0012,
  0x1bbf10010a728ddc02fa08bb58001e03eb4c006c2d5a14000a08003cb06cfc0802a080b303000dbc802a022b4800180220c800480800e21002e68802c085600007e0802c6902bf84805e080010150f718808608398e300005c8022080019108004bd00f58900c80801c451938e884980801327002ab8801608018e50ab8c4800c08011a500ac14800c561bf400380511e400180804339001334801c189fcc010e0800a757a08f8809e8b01b40034049b3c000608af289000048801a0508c4004c089b17100003c81f80828ae700050481ac064354000c0832f400120804e35001408800c0803db5001ff0809a02ad74002a544638008a50d77400cc08000a308160c81382b77cc00920801a7b00953880ccac7710005a080268103b744819e0b468001441b4438004c676b6000180800ae7001b90802a08588d3000054809002abf40032,
  0x8012e0006c0884a010000e88016647f940018086514f000084807e037d70002a08089c300d1f4800808001f7008f848048063a3400a80804dc9001c34817e08acc550000908138081b7bb0000c08038314b10000a0800025146784803c08018c700452480320380e0001e1f78f40012080131900100080284b7830002a08001b1b3fe5c803e1a8be000940800c2f9f1ed8805a022524054e0eae78000608002bd00b23c800aba0be8009208056150252ec804801d7ec00062e1608000c0803865002030802a083ccf700043480160803bad001a7080260ef20c003a0802b4f0692d0808008068c500d630832e0802b27011d6c8066769338002601add4005801f4dc001803a6a4003637b150002c21fa58001208239d70000dc808e08012af0010088008080005302bd68800408000256672c080180802e030039f081320800fa70f0a2c800804820c0016,
  0x80090700eec8802a0800883002d3c803c080080501019486020a5443100000882c8080025f09481880a40380f0008a0809007000464800a082d9530001f880381c37c800182721e8002e20a45c00482000005ce4174803627a2f0001a083c1670000dc801e080002f34e04080180800c5b19d330800a080003b08001a506d38d001a080043f08004e1003819001c08009f701cef08084080120d00223880540770a0003c0804a8f02f74880181f2288000633882c007808001b700a0a4801e08004a3133980801a080bcab00079480223393a800381bee280012081dd5900025c83d80802e3700ff0484380a8784003a080371b0196e080360809b77000aa48024080026b204b94801810000477e2c0480120e97d8004234eef4000208d2e1b000050805e08000970800107095905001aa8c0a0000c89fc08002408001bb00ef0080342b1ad800b42000003cec0708036a7523c002414b20c006c080610900246c8002,
  0x8003c700834082840802ce3046508804c08005f3003660819a0804b49000ba480a004644c00660f70e0008a75786c00260818bd5000380801005f7600038083589d000050803a0e3214000c080207703530480b60b644930000088064ca5270005a22fd64007e080146b000d80800e082464d00014c800601bec80016080038f004e84800208000a308007c30239f9003008012bf011a08805a0800377010f54800a08113cf004b008068080d1590003b0802e9bbeb400f218c370019c01e558047a08006a102f3dc82b29efca0003008052eb001200807a08006070116d4800c081d13b0005cc80120866bf9000050800a080087102fae48002080c70d000808800a082887d00048c8002071420002801a9d00044028318008208006d300266480020801615001940807e08220250000dc80122cdce0000c080098f0060b8804891dc18000a08002e305271c808c080217d0012948042ca79c80028,
  0x8005bf0f816c83aa0805a7701a54080120806db7000c7c8088027b1c005002ab14008a080754d000d5880600800ac10b1a288010bd01f800064c1cc400125cfbf80014032de000420800a9965e4b481fe08001cd0e16a0821608007f70222dc802e08019b5088c388018080821f00cb58800602f004001a080151f00584880760809d15003d4480ba08000e503bce8803008004a900f0a8803c0882e23000030800c2b8678000605409c00360801a7b0155a081f86f30f0017c0800b2300143880060699940064080063d01062c80260800be10055e88010027a68000c081e2ef0001e08026080240b03a244800c0943f4013008000e307104c801a1dfb78015c2faa700154137d7800aa04f43c0048166dcc004009c2dc006e08425e90001e88024d375c0001ca0975800920800e9b08a47c8046080b5790004f88030070338001e08065a1025d4c813e,
  0x1db4d8002a0801d9f0011d480664b3998003608005bf1a66cc80c00802d1f03ea1c80480805297019d54813e01bd0002a60a8e0c00100225fc01340814927001ea480520800b1b496158803caa42700006080044902790c803e08011d702b748808e54615c004e08001f721b310800208092570045148036838fa0002808007570061b0800e0cdc80100000480584f0f7400c6080144535e668808c08018f501c3a0800a037f740002080051100d3b880ac061110003c0811771000198817a05ec2c04560800dc9011d7882760800133032c1c8036080030101df40800e91dd44001e26ce18001e08001eb01f444800a080a5d90025c88002080017f012e6c8018082b3cd0002a4801208051070032c080601ab90000d646623c001e080e401000b8880503c1fe8000c080013304e620801e14ef7c001e4986e8007e08002230bb094805e080008903aef08038053fc00016,
  0x802501004d008106b63a3c00c60800cf70927a88038080567502930880ba0a1a2c1000014803c080010f0800923010c0d0052100f3802be054fe4004a02a5d800460805fd50002dc8050040b1c004c08000f1080010f01670500320801ddb0150b080060800f31077f748012ab200000660803edb03936480462a1638005478f600005a080067f5af93c802c0800b1b0016dc80ea0a55e0002e080158f00d83c80660ad9580002080067911647c808801f88404a0080504700043c801e037658003008000e9263c48801cb06310006808003b30bf20080100800be10034e083d408066890252f8801e08003f1005d1480341ffeb40002498e90004e058dcc00040803e05000b3480420801229006798802a080a7ab00399c80300806f85006144803c17b704004a083348002e05b11c00185819c4001a024518005208241c00b03ab4cc002a08001af5b9730803c,
  0x5364e4007808291d9000b348092d97cd80088d2628800180845b17000138800c08001f31b7470800e0812bbd00016c80e209baf00192080008908003fb02483501ec08153490002f48234080123700879c80c0080bdeb002c4c81d4080307d029ab4800e534538004e37319c001c39ee44003e612ad800160b616c000c0800b5d01373480140800463024ca4807e08003d706b3f0801c14c68800ec0800305519c408054041e180004039a50000861e400006c08010510065088084080010d22f420803c0803bff007418802a10fe34000a08000610cb04080080804d0002a0b9e7fd000004800609a9a49000010807c225fa801ce0236ac00500803d0d0184c480420cef1800700804f63000df882c450d390005a080149912c30c80b6558ef000300800db7041230801c0821d5b000588801a081b3ad0000d4807208c2cad000020801e05ae5c0048144efc008a,
  0x8157c3002b58817e0800cfb262794837a0804fff006388800c0b1640001208029bf002404801e086f6000701c47000008ad4ad0004001d31000ae02469c000608073030009788008080078d046978800608022870480c48016080000b617c40802a23da8c000c0800a57011fac8030024ccc013e08004070cb68880f0080321d03ce88803e28160c001249ad6801261bd82c005408011c300640c8078023e7c06b2030ff000203c9950004208000df1a7124804e03dcd00006192c2c0040082991700006c800605b4e800500802a89008338800a0802ec0032049d20001e080bc1d005bb48028080178d05b85480120803347002b50808c08019a30090288028080ea850013f88044121600008e0355ec000679d4180018080244d00202880020800b2d01ddac8028080011557fe1c801a0802b3f001d60802808001b10086108014080083f020ff88016,
  0x1cd004002a0659e800740800b3f0f08b0806416f9c800360800a1f0390848002080510d000638804011ae88001801ff980044072e20004e0a361c00820dddc0004208004ff1c56fc80140804789034edc80420801d991507708058080018d080035f00cea1004208cd9bd00005480c8034ad40586082326d00024081d608003e575e87c802a080020b26f5c08082080006131bc6c804a21a4c80006080288100939480700804223044ff48098080022308003ad00d58d000a037d580054085766d000090805c080062f38d62880180410a80006092e3c003c02e5f400520f42c000060920af3000024803e03fdb8007003fa08002a08029ab03677480240806a9300065480144e9f44001609e44800120803b1b01af7c800c067af400020807a59009d4880420803af3000b54807012969c001e08005d500613880aa081196b0001dc82640801337000fac80e406454c016e,
  0x4700800280358f800ba08026c90006848108083574300045c807e04e348010a08011d1001e04800a026b80003008002ab03dce0805cafc6d800600800b930ef1c880825c1264002a04017000aa08000e3080017b040c9501b008005cf00848c81303d164c000e08079c900202080d80800233025c708018081a245001340802a08009770045ac8036080041929378080ac2f15e80036084d78f000054801e08001750800239022081000808019db011dd0804c0800427004d28805608034ff001d2c807608000a3534b40802a080094f003a4480a8064cec01f4029b3402c808006f70031a4805606e938001608002e30080f4803802291c008208004bd611fb880ae08000df080028d0a917d00620800239080069d00836901d408005ad3e91b0821608022f70230d4801608007ed004938801408003b3081ef080a6080358106a7348054080c6a1006a5c80120dbc48002408109c900015080ba0804bb500159c8014037634009604f658002e,
  0x8072cd0023ec80280802b6d003abc809608039bf0135f080240800e09219a0880180800095080024b032e69004269ed6c00022c47d0001001ccb000f208ed3c000aa3ff980048080006502db8880480802077000b888014080191b0cbc90809418d4580050a590c801fe050ac403f42ba574001208007370888008006ba768c00064c25b8000608064c000e0800281009ac080420806efb00166c813e080146f051740800a08027c10005c480d20e5ab80024093fc0000608012bf09feac807808031670077c4800e07535800603dee38004e088ba405160801511008a208016080215b02ca54806c8ad5cc004e080ae05003a80802a080055113464c806e08006f10ee250800c080033501f528803c08001610da8c0806a0cfcfc000c0800bcf0012fc801e6a2c78000c0826c81000180800603068400960391380032b461b400340c9f540002,
  0x802a6b00286c800608020270013d8801c0800b933c90c0801a0800ab50026ec800a109968000663d6d4001e32a2d0002a0841f9f0000cc800c04d5140042050640000e08011c54664bc806c441554001c08143230000b480120800455c181b080140802eeb03f7188016080042d109104801e0664e0002609033400f42fc55c00240801e07152ff482ea1b50f0002e080038f14bf2c807a0721c00034b3d258007201efcc0006081165900301880380803c97017818801c080b9cb005ac080860800301006a6c803c0800277013f9480960801eef095c30801c0599e8002c080062f00950080042f0d1800180804087003dc88020191ed800460804ac500203480122d1908003c0802a6500126080143b36f804a4081d285001a9080220801d4b002574800e08068870083f0806698114c030003295c0040035c7c00060803e6300af98801a21b80c012c,
  0x82b97f00013080d008004b10c8130808c9d586800520800503031fd4801e0c8328004a10189c00100d2c540032024880002808019490500d08032121864002e0808acd0042908002c4ed94001c70c164000c080065504db1480140308ec0016080003b3b39e8804241157c00322deba0000a3a1c04001202f9e800380801349058558864653c2bc0176083ffa3000040806c080044300e608807e05ea8c000c0855c3900008c8052080f9a9000b7080300d6fb0002c122878004c0803bcb0023a0800c4e607800b6037c4c00180802afb00196c8112080107b2871a88048080028330fd38803c899d00000e3b55d4000a054090000c08005db0d0278801210001a501722c80a448f2cc00883525e4010a08006df9f00e88064080417b00a260811c5d2ff8017408034f105744085200806f79000c0080200800dd35006c0801e,
  0x80276d005c38809c05717000180802b5502c6c08004080031d0750488018113838009e0801c4f005b5480520800fbb0676f8807e0801c81001efc801e0800287ac8990802c472628008208003d721cd1480b023c80c00060800493dc5418800608006df002e048030080472f007fc4806aa6ce780024080214f0140a0804a0c9af51000004815002158406240800e3500297480c40d74540072080246b017838804808005951194a8802606c4640006032890001608000970e219480680800c2500b51c807c0801e13002d548048080008308002b311088d000808214c900158c8010ae785400120216a8008c2c0aa0002e09677b900000c804808002937e5694808a0800acf47bfe0803c080035b08004d500a60900060bfdcc000e2dc2c00006080028303e4d480241c792400dc08154c00d40ef1f404680866140214080262900084c801a080032b0282e080180983b000700837f670000908050,
  0x8004cf00d2a8803c072de000020ff274005408006a3005044800a08004c1008e20802c0dad580064081640f0010808014371558009408005cf0267f0805003d130001e60f52c005a083ef450000a08622065f7c0002027ef8006630c4cc00d2080e893002888804e1de3ac01d42226bc003a08010af002bb0801808081530027008056082f1f500037c8022080089b00baf08042091074002a080671f01d268805a01acac000c4decec003ea65fd0001c080033d013248801e09c0bd100000c801e0243c000200803daf015d00800601a914005877f70c000c9f8d3c008caa3cb4002208019cf0e61f081823450940034100001d49434c80480800cfb0ec6ac8018080022300a044801a0801273040a5080100800337015090803c08000130d0bd880660800a4900159c82b8027774025e04c02002f408005d500c9188044080bd170002908024,
  0x8551230000d8801a080c34f00032c8012080016701fdf080c6080102b056d74800a889230002608007c300649480460410e80056031444003606d78000a60efc640078080244d00714c822a08094690002f0829801f7400264083966d0000a8809e08062e900464c802802403c00420863b2900004880d40b1bc0000a0808021000e4c802a08001df01e3d8805008003a10250d880300801ad5003cc88030080609d00717880360800745144bec81180801345063dec800208001e73363f8804208002f90a274c803a078de0001a08009f700a3f4802808030a900bd84802c0621a4008e0363a80020023b8800660ab974000a080163d001c6880740801625017a20815449333802ba540c34009a080817d000270815c059e980360080028780bf6880380802975002a5880040802e57043ce08024be9f38000c08005db1289408002021544004c086e32100003c8020080de9d00182c8046,
  0x17fb2c004e0800649002730803c3f580800c608027d10246e4801e01d9700054aaeb4800ba7d20bc004a7dc560000610a23400280805cdd0006cc80369b8248001e1b4674000608144130000f080183861600008080059901b6d080100c11d000480806ff1001c208032055924008e080ba0d0002a08066080f7d3000b348050028b8c001015a89c001808aca7d00006c800608000b504819880c0080006508000bf284a49003c31626000b40821d430004f8807a0801ae3107d4480040a0834f00000c804209ceb8001e614e44009002cae4000c0801dc500272480020235c00064080035b251bc880440800095080035f02e31100180311c000120803a310010348136080017b022ad082640806b87002e088062b521e4001e1b2bd80024080c013002b6080840874d6b000028819002f328024e610454000a58c84800188410f80018,
  0x95be6c001a080760f00057880340802ce101d370811407d838013a08007bb448664804c080102100197480382213ec000608000a723ff0080580800c5b7f3c50805a04dfac00380800af100377c8022080413b008808809018e0b800a2083be4500051c85000803dc100d49c801208757bb00002080420800d7900d7d480706180b400440800e9b02c974807007740c00260806b89008fa8802e0800f291730c4801a08005ad00a2088040080010f03e118800e048f64003608001c90b177080600803fbf000890815a2b6aac0024080004f0413ac806208062ad00043080340800db703aea880a8080009d05d2e8801e0f41c4007a0207880012383b0c000a02235000aa080163d006d848054080f54700454480120800223bdec50822e0800335137c2c82e808020e70026548246081285d0003b88010080079f0161e88050537c0800b808000b30a3338805008016f7001318802e05af3c000c080128f0057548084,
  0x8000df080018511712100aa1bf1b4000a391b180006080146f32c37c80de179df0014ca2bff800061d51cc00220802af1000be880062351ac00cc080036d034ac4803c2f241c0012080ac0900061880260801843006c64803c1343ec0042080009d0ca3c08150bca7a0002889dff0003608008e1350f4c8032137c80001001e960004403d4480022080071f0325448012080357701aa908012089773f000084800e082332d0003d0821c6cfe7800d201bdcc03842239240024043dcc008208001f7031e008018080003b074d90809c020118007e08028750035c480302d3dbc00442365f4016c080224b0d7a848012080020b5cbc088006b041d40006080b70d000ae0809c1a5ab8000c5a0bd0009602dabc00b608003cb026a68801e028b640054080e8a900029c80162ef06800620800e71002984802e031188001e,
  0x8009496f87f080060800dab5e47b4800c0698c4004e08011d12add7080bc109a9802dc08003b30094c0826e0820a11000f9c82ea03439000d808001910110e0800a03255c00060802965006cc08002470224007608004a908004c1005731002c0812c470024f88012032774000cac6f7c00040a8bde100000c80d802123400542c9664002408003cb0059dc8060080008b0698ac801404dddc0082080002f08000fb05728900720536f4003220d2e00328080c6b9000210806603006c0074081956b00094c8030080305508a284801609b73000180802eeb0019e08042080061f06444c8020dde5d4003a087c609000078802c08059b100475082e2042db400d808077b90001fc800467cdf40024080d013000444803c0802b990aa54480560802cb7094558801c080006d21a7d0802a08a18c00625c05780076080074b002e2c805c034cfc03f02b3edc01a8080296f00435c8012,
  0x46d99000780800097080033503560100060828aa7000194809012c4e40126080a6ab00b99880120802d4900fc1c8048083866b00043c8082080425b015ab0804e6be0a4006e11942800cc01d14003ca0805d470004bc8008080634f0020a48096086cb7b000070801c0800e5d3af9088066b99544002427a44c005c3222ec000c0458fc007801ab8400ca081467b0026d08056080010d01a054801c0832140066081af7b0010e08030080eec1000cc08020080002b080008321020100ac080010f77a9788030083e989000078806c2215b001c41e5578000c0800bf5006970800c43ceb800605cb8b800820f873c003c1b687c000808080d7013edc806408021d70e4edc81b08064fc00120a30e0043a0b28f4000c0216a4000c08e604003cbe6eec000a5d38d000081cc8a000240800d6908396880a00800b6500613880ce0805c2900f4cc8046,
  0x80750700dbb8801c0803541000780802c0824a99000f8880360815ea700010c80828c710800982e6508009a616d1c00ea2dee80001408032cb00162880ba083bdc000a080160721993080440800aed004018827c0df81000160800ec300819c8044080afd50088dc80a61cc350004e0802e1f001e54811ab7bb80001808017bf1911f0804805b2c001bc0800329ca36f8804a080652f003784804208083a70004d081e0054050005a692aec005a08035bf0007e8800401a70000180561f00038080145903c2208042100006d20485c802203d0c8003e4d7fc4011208011a704669880ec022e20000aa903bc006e080062b0068b0813630d98c01e807ada400dc0800233023724817408069e30132cc80662f5ba800600801d630d1898802a080051b0288fc80fc080247901851c8038080159b000e2c8016080049d71106080c00890dab000120803208001bb065ee48006,
  0x3e5100046008087770044408054080002bc005b8809e08036590017d4800a080ff7f0003488002210ddc000a0801c45000990801e08002a1080037102b165003008005e700fbf4800e021f080054080074f5aa01080d234857403e21636c8004408003d10078a08052080e243001f1480260d6e70000c081468d001948803045a35800344f61d00030081dbfd000e10804e0801bf716016480060803b1b06f0d8801808007574b6f78801831e3780024062b2000320800745032aac8084080254b0132a4807209b82ed000010818c0800869011cd883ac16f620001e55e54c00120853f690000c0803e0802777037b2c8004080032b064eb4809e038480000a0801dd7001164803e068b100030085d19f000290801208008150053d48016080161b00fe4080323b83340016a590f0005a0801c09189c6c808a195eb8009e08c11d5000014823804e324007e637bc0000e11cbcc0036,
  0x11f8f000120bdd64000a7b9348000602cea40026a75f00006605500c000646458800040821745001260800e66616c00100d377c000802ad4c00663d6d48001c08046030003f080840e9ec80038158858005e0838d2500048c82700873d4b00015c81040802f7d0077d4801e695ae8005223ffdc0032080253d0034d0801e0f436c0030080b38700023c80180800aa90e6f848034080aeb9000d8c802c5bfc1c03520411c00254080026501bab880289e1fa8000e0adcbc0052a7b728000e2cc894002e12291000ae080649f000ef4804208005819fb91080e008004d502cf90806aca407c00c80806bbf00887c814804a27400e60800be9017dd0803408914ef000078803226690c002a0c6fd0000a09c06c001a046f8800a0231bb8008608007730152148070739014000e,
  0x809841000edc810a080004f03f25080de3ec37400640800e3500141c80301dd15c00800961b4300002c8006081cce500068080100800071077e208014d45c88004008ae7b10000188018165078004208018130a467c807e0800241027ee880480ccb58001e0802d9d0032f4803c0800f2900cec4805a080610900903080a8dd70c0008606f14c0046080c5090017b880600814c8d0008e8841c0c2cf0002804a82000145738c8009c080007f0800083023681001008000b5065e20800e080018d3455748042080275f054340801c080b1bf001f38800206f2740022080083f00774080182d07b0000608013bb27d554803e08032f9052918802a01eecc01a20a0b90037208069bb00446481b6080007f08000bf0db061000e0800199011f8c803c0bd40400060800b7b951a00805808003ad5a67508050d56910001808020470113808030080066532f6e08082080028d01485c8288d206fc001a055e580024,
  0x802cff04f6ac8088743664011a0800107051990809c08009f70096d880f221931400a008001fd5f562c8026080025104cbc880100800a8b001998826c0800151080016f0a0d51028e08016f90053e480220327f00012080833300030c80ea4035480036189a8c01080c0dec0012080040f0057a8802008002690ca0b8801c08024d704b00080180800b65010d7080067714ec001401ba94004608021350793b08002b8fb7400a8080972b0012ac81b630ed10000a08000a301ed14807e080014b09714080240800df30010688090a438380014080b91b000a30801e6e911c0010428754005a06c66000681408100006038cd400460801693000d9880e0254a9800d80800e1d002a5884561c17f4015c1e32a4004601ae38000c080673f0003c0809008022b7017760801208000a708008cb01ce9d0024aa8ac4000e080e2570001488024082ab45000a90800a115dac009c,
  0x80006d023f40802a0800cf1114fcc80a209271800384ac2d800100800cb90feb9880080822c8001c08000e91d9070800c08c1ba700001880c608003d7045894802a080035f08005cb00b4d9004e080085f00c33c8014aefb8c007009d9ccb00000c8396033e280044080a3ff003080805203294c0002057f6800820805c3902c73c808a08000890800175022741002a08b2fc002a32e4880180cc9108000611fdcc000e08001cf080051b0167f10010080013d1271108044080006b04aff8800c0bd9d0009c080009702bfe8826a080105100158c811a080015d00f550807808001b1258500801c021498002a4e98dc00a4088a355000074803c0299e4006408006f7017c048036080163d01f980805c01de480072080061f01a9548082080109101a5208014080ca25006f288168d86a88004c08006533cd6b0800e08166e1000224805e087ffab0000a8800c080045d0d9260803e0219c400160326580032,
  0x800a7b0a93d8801c044490000808001372af58080be0800e09008b7480ae2bb8b800062200ec00140800b6f002c24803a080062300ea00848008007e100870081880aadd0021408000f104093880f616fddc000e4ae04000180804d83000770808408044ad01682880040800779014b80801408009d958a738802408eae53000050803a085047d00006c80ae0803dc900ffc0803e08007b503685c800a2976900044085862b000328800601f354002e3191400018b84e5000061b0da400269cf778008a08030fd00530c81686ee89401b00801d21002a1484263508a80018080184d1ab678801009eda8001a2d849400584190ac0048555d5c00622d8e60011e053a24003008000d330cccc8012080022d01ed20805409a5a8001487103000723b5cac007c08204d900015c800608039950009188054080da5d000600803008000530481208030,
  0x5d80f402e232a8d001da0282fc0002080599f004ef8807e10c69c001e19d0200064080002b06718880264816f400540800e5d02e7a482d61bf3e800a2080341b03e15c804e74a1d80042088aeb30000a48024087b6b3000154803008075e501282480e210d95800600800fad0bbf0880120819a93001ddc800c0807e5500cbac8086058f600040080078d163860800673fa7c002408029ab0d320c802c08036ad00374c800a080068300de60804a080c3170019248034070224002a0d44f000141b200800d225558c015a08001eb056df0801a080675b00069481de08004450cd3e080c8082573f00011084b608003cb0800779005e0500780800f670da20c800a082a7c300006080380804f75015e30801008005d5922e308030025b900054080688700ad288006417084015e893900000a088a9400361b0d800026d96e94002a0805a4d000ee0800a3ae36c0002,
  0x822180006088dd3100003c801806006c019a0800b9b01508880a006895801dc080004708000b523af51002808001390800313049d41000e40421c0064081df7500015c80260804f19001a3081aa080010f0189c4837e566a40002e02fafc000c080800301566c80260801d7b009a0080700800551017ca0800c080081500ad88801e150ccc004202a9a800f208001374050c480e40801169006bb4827cab844c0012080013d03ec80801c080867d000348801235f2d4000e2840780016256104001e08008e101c0e080260801a210616e4804631f158003008002835bef788044d151e0001008002dd5316c0802c08003f1020c18801020a618006008000650aac58814a194cf4002a035d60000208034c9017c84801c01a1b400f202f38000100803ee1023fa080180802a01005610803c0800fbb0af1e880268dc83c00429250a8001694562400a4080363704c30c8010,
  0x8593db0002c480440c872a7000004802e080275f00c978804208001cd072774800e0831d450001e880042be450000c091c2ab000048800e08019b508453c8036285130003a0800529005eec804a0801c990008388010080006b0333d8801e080160f07ca4c803608001af129d20804e080016f0545dc82be080142f01255880f00c9f78006c22131000e402c358000812a10800420802ee70081bc80060803a31006518805477f440001008002cf01ffe081100806ceb000580804c080a52b00a3c8821c0801d4100969082c013421000ca080018d049164803608c5b0001a082c9150001c4801e0740c000060800139080047f030d5500300a44c4002802697c004a0800955003410800a080307d000714801208011050172c8821e44e1b40084021404008208003b90074108120745dd001640309880028067d28001a08cc74001217294000761dc07c0014080004308002bd21fee5009a,
  0x84f8730003588172869c7c00ea080312700bb208008054a100034081dc8d0000d8808408000ad069360800808021a1006910807808029d5004ca08010080c1e10042c0800608002c5953afc80080803d1f0008148058080028700d0d4803c07a88c005a08b212d000078800803ae28002a0800649074dc480a0621114003c01db140026080f2ff004a20807053fe80008c0800aa99260a8800a080001f66950480721004d00026cdd57c000a3568b000300784b0001e080006107aae4802c5c1c4c001c08c4c1900009c802a50bfb000140819021002398805a08029ed0005d480220801eef004a70806602e3ec0012146580004228103400e008017bf009d9c808802afcc02240611240156143d2803660fbd2c015c27e29401ce0833bdd00047880060803ae500123480160800f470059a08060080c179003ea080020800f0d002134803a08000a3021df88006,
  0x4e59400961605d8002a768954006201ada0004c08052a500e1a8800e0801f910049c4807615018001ac0867f800e8080007f054b28801801a508001208253b50000fc808408001750378cc803c0a038c00140807c190019cc805ea484a0001e08005b308793c803c08023ef08784c801817e0a400620890f8003608009350629cc803a080cca30005e8802a085c231000054801a0803dc1005870808e29916c0020081acc051456cab40008acb79400ca051258000e0800abd02eb4c806617908000fc080136d006d58817a4213dc01620eef30003a056574001e0808465001ce0803c08bf5d5000018807e0aacb9f00000c803208104bd0037488010157ff800360800137a61eec803e12e440000a6122f400360800c8300abc0800608286d500030c8008c7729c009a150e1000380807e9d0002008024080224b0009288450,
  0x80023b02332c80880a662f300000c8054643f14004e37da48001e0804d29003084804e0800443005d308002b981ec00123eae0800963d080400240802f4101675480c6089d68001201af2c0016ccad2800c808025b100aec8800c01c09000221d198400560cfdc0001808052c3006470813808002f9018a6080cc08002ef13c61882acb6f7d0036608006d3006fac805a0803e1d0003b080041e361800b6325144000a0683280012080233301499480122ecf20005a0b41a40014d212d400042d3aec009e080017b010e4080160d470c009603eda800420800a99655fa4802a080025944ab7080300800871006810803c080013d035d18808014ccc800420c7b2c00220be950003c08001eb00edd88090080214100145880620800049932204800c516a84005208047ed018a9880260302e4023a08063c500144882da,
  0x8003770051dc803626602000c008001fd20f8a0805208039eb04dfc4802408010af38ebfc800c080011b0380f4801e13d3a0000c0800fa10c83b880660d245c001a08002e78897f880348b90e003141d4598001608004818bc35c80060800233036c00806e1b9154006a207630015808520150003a08018080008b08000ad1f90310058080215b02bd40801417cfc80016080f5830009fc802a0806ca9006b8880060854b9900003c800e04ee5000588ec14002e20bddbc015802d55400060bc0c0002240a94c003806214c003a0eb2d800180c35b80048d2b9e8000e081bacf000bbc808e956fa0046e080260b0028ec80aa046a30000a032bd400440800611009274801c0800a8100b964800e7c4380005413a7e80084080026537a4b0806c5a0b48002a0836f7d0004c4805e05c5c8026c01ac9000880800b8d07ad008002,
  0x1dc6c000c0b75d40090080e16d00013480e40800fa7182f0c8024127a84004826a584002208d4e002127226cc022e080335b006ee0806648fd9c00180800af3002654801e0804997000e4880220f09fc0078044964000608020e30267d8801e920c7c0074080c301004bbc806a0800c0b0087f080320801369010234801c080438d014934802c081e8ff000f5c81a2038928006e05f3d400de6f89e0017a0802a650119a481b6080214f01cf00806408003e511e27880909ac758000622dd6c000c0801aad007b0c801e211218003c04e0c0006c0801e01008118802a97c854004487dc7c000408046e500324c804805bd9400300d40dc00061891f8005a6822e4002048259c02b037df940074080582b006fbc803c0809efb0004f480ae08016cf0017c88360188168005a3c14bc001c08024050c65ac80e0,
  0x668f6400200808eb100055c801e0458c0006608026dd0009ac8060081dae90011bc803608004a902df08806a083e1b500030c8062098770b00001080880800d015839e080380ae29000b42b15d8039c7de21000e297ba4400120801c450058f88078028338002408011d70015f080600874b0002c0263f8002208002ef01cb3c801a1b1ea0001005eec0006c0804fa50040f8817c080578900d2b0828e27f9f4001e0c8fd8002808003056c5d488024080280300ba008024080062f4c4178801e08311bf000534801a08009fd01ed48805808112e500010880f0080033b0ed97882840800e2f01bf10807e082ee850007f48006152978004e037c7c0024089befd00001c804c025efc00420800067080041b038b0900a203a8fc00780800eef4262dc80a208005270054908060080011b080036d01ae510192080f9fd00015c80a2080007f188118812619671c01269c97b00002081e60d00011c8018,
  0xcfe7d80054081e763000150801401e0580034426d2000329b5a74001c4df8ec00a208007f7008400802c0a9888059202085c00421800007080007123280100bc081490f001c7880a00801885009b5881283cf728013201a0cc002808024fb02376c801e08c7343000078802c1761700022080007f5bb5c4802403a62c00060808e25000ac8800e0801e1711320c80880802467008f3480200800a3914038c806a0890caf0000a88050027aa8006408052bb0116d080200811449003bb080180806efb00590081a213487402fa084c2df000048801a0c8884000c0800c5f14e9b48006080290500439080060809c6700115480960b4c735000008810808024af0700d881140800cb9001c00828008012311ebd0080e4080163d0dbcd880060a634f700000c800c080425b001c5c803008002570062dc8002d40350004603da7c001e25492800440800755002020800c232738003008004a30049888016,
  0xd41604001c08018f506669c801a1ebf8000225ecca4002a080e521001a588024080039702d1e0800e1ae73c003a080042d026730815c08095050003488066080395b002d5483480805f5700219c8120080011937233c802c081082300013480ae0d97980090084f6b500009880a809c8d800b85c9358006e0c8fd09000004807205b9b800e820d528003270dbf40028080718300021c80ae0a4bf8000e0882640006d34c2000040348a80002080028d010c0c8016209a7800c866b2e8004608001a5532e548138332a5403b623a3d0002808000c12713e08014080188f00242880d001f278000630992400723ea49800b66557140144022c9c02640a0effd000014800a08089d1000618801408008ef0b77f0801c08006f70c7db8800630318c000e08012b90084b0800a08009f7058c748068080010727440c802417e0dc0046,
  0x56fc400120e4ac800500cb948003a08052c70008348026080057723477880960d0664000a0800257017d78809808279cb000578801e180394000a0804a1d0046c8802a08001cf046cd4806609c7f59000018806e03ee9400060804bdf009470807008027ef0037b08008080001f080013753c1e1000c08195850019b880a6133ac4016e06912001f203882c004e08005a75c3be08036080014b02cf348014080030518fe44807e0800233006d10802a0311d4008e081f6f9000360802408000ef0430f88014080003b080097704961100220648e4000eaad0d000541c3f58006a080172302cc64832a0800d8700234080020d564c003006358400d20800199044738806009ae88001e08681e500020c80780dc7d4004e0807a6500077080280805cdd000a20804408118b50002f8801811e5880082d6593c00ba08004bd005550826c2b4c38001808074390032f8801c623cd00002,
  0x802a5500511881ac23eca00004207d380008080fc79000a7880160821ca700117c808c14494400240803119000b9c807c0800d21044d3c825a08000d301d05080be3748ec0044086575900002c80103dd79c00020806f7d00192880760817c6b0001bc801401c0dc00225041b0000211b29400460f2e80005408015c50020e8811c0803e2f052420826e0800cf78df3fc801a080123714d2f080c6aaefdc016c868fa4015208002ab01e668800a978894003c08021b5002364803602fe50006011c3d000628e34b4000a12af38003808078e500ab38811806cd9801020800ae5001d1c8026080049300c8c880e40814cd10002c0809cc3c538015a08098bf000b7c80120805f1100a5908002080023b04eee4801802d04c00c408bb3db0000b4800808008ef009bcc8088adff6400b414b9a4017c0262c4012a080fdf3003360801401a138044e,
  0x3a81c047a5f637803180807087000fc880400800095080011b6de859001860b088002408002391679d08074200a08001e080009d018c048004630b94001405fbc4002408012fd0010cc8016170328006239754c00180812ac7002b7c806aa0e9c0003e1f54ac00100801d23000e0480060854c05000048805a2467a4000608000350800053191dd9004a08276f10000a480a008004cf278c64815808005b3009e14807c01d01c000683ac90005a0b61b4006010000291c1ebc855a5b4648006a08000b501b06c8032061c10000a0801c810014dc80660479d0016e0203940042080009d08003a901c29100609e1e70000e01c84c001c557fc400320f4738000c080051b0087208004724158001a01a6ec000608008db001a68803c080271705a820802a0801367002fcc800608005951ae700800c080069d168b188036085391b00004481a8080283100ed0c82fa,
  0x8024a1001f80801212b22c03cc175cec008472a4f400ec674f6c007c08008150074c481b8082bae900025480ea080039701947880520800065030da4808c09d58b5000014801204c6180034040560000cc0d0080080080077304436880761bd4f4007e080187702f4608008031e10004804f840000408004cf012a6880381ee548005e080007108004eb07a2a5000c084a5090000b4806e0800e9500219880700808e630001c880382aeb7802f40b396002e80800c410a007082d602b1b4005a0800a99313e10806a08001f30369fc802c08019c7000b8480041d483400665a555000320800277005e9c8030080238f0018dc803408009590029f4806e080044f9b74188022080d235007464801208016ed157ec0803c080016100b32880600819bdd000378813808005517fe1f88018327c48007e09cedc00b4080370301da9c81020451800002082a8fb0001cc803428917c0014,
  0x8001c9080035f019269001808c76810000688066080064700a9e4803a631ff8000218c26c00880800e170916a4802a0800047063300802a0ba96c002408001df013f74808608010af259e38809608618a300016c809a0803263000dc8802008006fb03c2088046080011907f9a4803008020b100777c80201f1f6c0028137f04004808001990cedcc805005d6dc049e370d9003ba238c6c000a080001f08003010f6379003e4035440030080141b002794804c08000a30800139048055001e08001a5074988806c04b840004e08032ed04aa248026394648000c6ac340001c08007613f922880240814a170000c0801e0d6fbc003008005d500ed84803e0800083080008913ece9002e080013d068cf4801e080986b00e7908050080013901bc1080220cc3b40054080074f00c71480500800fa100140c806a0801223106a70801e08d2c400140667fc0022305d48003c50751000960850dcd0001ec804a0879abf0000708118,
  0x8080e70004a4808408003d702d99c81340801b91002a7480821676100188333c40005e0800b1b00372c801e237a980024080021d101d00800e0831040004080187100822c8002086838d000208802a08080410019c480a208001190a9f408006044ee401541000025a931348086285e80001c089435b000048809c080a9fd00d7d0802c0816a9f00050880fa2b11240006044e68003608004190123e481be08ce839000070825008000670365108018080019115930080a4080398b001ac8815a080003d080019905f3dd012202eac000122c580400303e63cc01da0334a80058070ab8003c01ba200024080011517cb988066075864000e04879000242842b8005e0800239008514800608187490005a080200b08a000640448c80014082f3390000d080167ecf9c0128080da5d0006a486ba19ae00001673dc34003c08071590127ec801408005150b3abc80ae,
  0xaa0a3700000c8044080098f149a34800a08003d707ccb0800808000df01acc0800a080512500030c802001f0ac0006052ca0005e08009c73f0fe4802a725f70002401beb8007208374b70002348074c20e0c001601ad9005ee71c3ac00fe08031c300356880287796580026063494004e080038b17b600800c08000e501256880420b63d4005ac53950007c08076b500316880ce654fc40004081480100027c801a0801b830106608018080edd70011508010113df000205902900018080327b02dfe0802208232c700006c8050080490d0004cc800a8f93b8003205f20c003c0803d9d02a28c804206faa80054c6c2e000be08000832e56b48054083b41900005480b65b7690001c0801cc9080bf8814c08139c90005c080580830b8f000930823008001a35bfff0800608dca9300002c80dc06707400ba06aa28014008001990508b8805e0800d3d03e9c4803c,
  0x1befc021c0803f3b05322484e608daf9f00005880282796a800186f29b8002a1d0f1c001850d024005c08006df29a874801e0f1bd00004432dc800120a53baf00000c80082076dc009a0800859002a00801a08000670800133081ed500de0955d6d0000108030080088300d5708072080f877000124803a52ccc8001a6ff58400160211380084bace700078669000006008058c100edc080aa0819d21000314800408984670000848044295c0c00640289ec04560800241071e0882c40802d49008b208018080bfdd003e708032080760f0060ac804e0800d3d01f9f08058080aa57000d80803808011e7489a30808208c3dc006804868c003c01ced4006608001f704d468802208907c0062171b30000608000c701e7f4807023c4cc0014119b6c006c08024a10032e48006067ee80024080476f006590800448b2f8000608005c90560048018,
  0x111954002c0802fed027c3485100801afb00388c82fe54c720001e080011b48ee148072080002508000f1222a81000e08000b508000c10417ed00660800de7010928800c08007e10029808078080023301c630801c0809cd9000e88807240abec003016dc7c003001e29400bc0969a8900002c80361f5bb0000a6f530400140863ce300004c800a08002b319d280801e292134001e0802cb700d998801e057d4401d4081352f000bf4800e336538003c0801e25006eb0801202653c006a01a3e801c808007dbbf73d881dc82fcd0013e080509f002a14816c4548fc01d60800337027430806631036400420800095025d0080180804121000890805408035090021c8802e04adcc005653282000040802ec10004f8806008001a301e2588020061fb8001c12e3a0004e8ed82c00240801609026acc8018080d67b000c3c802c0854afd0002d480420896557000070800a0eec2c0038,
  0x1830b8001604c6d40024aad78c002c0800cbb0567648238d0abbc006e0812e27000440805a2abb54015c22b53c001c0804fdb009b7c80f208010390728a8805a53afac0022557ac0006032898000666f932400060800829026178802a0f12fc00206095fc001c08027c10114cc804809aaac008a087bd5100007884f40800ce552b9b0821c0805315002a28800c0836ab1000500800a08001df009e34800c080d76b000bc4801e0877680024080d0e70005d08084080246b0a9f38809008bbc0f00001880083d7488008e080089f00e9048024080bd0d00632480540811d110000e48044022384001e0a0c7fb000008801208060850013c4803c080010d080017b0771dd00720800125029b4880d67101fc003c39ec7c001808088ed00e76c8012080562301c2f0802a080438b00054c8042024408000668f10c00081b635c002408047cb0007fc806002cf3c00a0,
  0x2ebca0000a01e714002008004190109948006080017b00c5808036083faf10000a480104626fc000e133228007208001d30b4f44801e0a7ad750000088060080189d039458801e30c52c00b408058d50168d48072c4fbb0006603193404921f1a8000c008001510169008102080051b46c27480940800dfd00780c804a080890b0001c0800a0802bf3001434802008038e300c3ac80120804a8f02495881680e574801b004ebf8003a088be0b000054801e08016f9009d3880480858e250002888006080052733f9b48012037a880038080015b2c231880220a08d9f00000c8042080fc6d000ab080120801517000bac800c080157d0cbd2480d24810b000f60800da30026ac827e0801a87000ec8814e0dfeb400300ff7bc002c1ddd0c00369eae38006a080d8e900080480300801d990aead480da0800067080006d032781004069c60000ec0b5f1801e4080524300e7608018047f10002c,
  0x82bfd300062480960806d99013d88802405ffa0028a085e6ab00010480180814a6d0001248012080088366eff88030080bd8f00066880460804511008d54804808000fb33195c80840800b9926586c804e03a1e800380800097080034705951900042b45e0001e066204003001df4c00860808c7b0006f880f408003fd183ff0800c080011508002bd0b95c9002a08001fd04224c801e02a4f8000208007db001c54808208003b30094e0803008004813c36c081e60815a5b000b1c8014028cc40048080009d0800503049cb5000a041118003c08044bd0013b0817a08142c011a0802a83000bb8801e080022d2e449c802c834a1c00281f0d64001a05c7100382030c2400420800d2103214880060800455005e7480540800ad90028ec811c080357103ceb4805a2883e8000c124fd000185800002898468c01c7a3b380008068c68000a0800043080083f03d02d00800553b400964c25c800ba01af740012,
  0x2190800700800b2925342880260809cd700e8e480040802363025194803808004c10406dc800a20139000320803a6301066c800c080321d00065c813c812bec009c58f71c002408002dd008124802a080290300b8988210080004308006d905bd890032080047f00319c861c0e0fac0014163acc00049ab5c4009608000c703b9108024083e75f0001c88042080008308000b503b04d00200816565000704804e080025f032ed8801208008c300386c8024035fcc00360805c0b000650802408015d7038a988054055240000a09fbc4000e0b71f000a811abc0000a08024b5003a5c80aa2ddef800720800a973ffe84801c086f4a9000054800208003fdc38d3880420b075c001c08005bf449484806eac5fe0000a9b55fc002019922c0054080aced000634838ab77190030047d850004c080004308000c51f82890024080071f005730804e14f9dc002a0804601022ec0800208f98b100001c8034,
  0x8002390fe394844a080425b00862882d6080156b00708c802c0802ddf0006bc801008001f701b444805a4e2e80002c08dda4300005880061f507400220805dfd0003788042024fe400060812ab70013388008076bc80006091cac000603e4e000186a1b1000a80eba60000650324c0018080091d0021c4801c080075701ca34804e3556500038080038bb45da0800408010c9002d48801a0808acb0010b4804e0800b6f004aa88024080094d03e900804c284b68004e074a0c001a043b58008214a09c002403150c002643460001d405da480102335534036c0e323c02e82173f4010e03b2f0000a10000c16204b480b40571bc001a286ba00022080016f25c7648018080189d04a3648048081967b000e1c801207c728004808005ad204af8800e081ef6b000094802e0811bfd001cb0804e094724500000c801e080003b08000b50814090008,
  0x8e272d00001482887ff94c01ae03bb6800560800355105514810808013d90014a4808e4502400180080249b0009c0803008a8145000060803e687a64001e080022d01eab88030080c07f001af88028080327b0006d8802a080060701455c802c0807859003a9c806608001fdd937808004080181300190880422a01d400200802f4b01638480160804561041aa8806c080050b03d830809e08000f1080013904cded01de085bd23000048815e06fd6401620800a9f010c588436080006b08003c70a4395001408001f70075bc8036080c5ef000128805808000ad6fcfa880ba0808c81001b9c80b6081c8bb0006b8806c08d490000608538a30001b4804e080326f004e88800a03d14c000208021fb010a308030d9bbf0005208004cf006b0480121c4838003c087036300003080327bf58c0030080359901f61c806404fd1c001e1c6a88002c3940f00004081061f0004088084025440000c08000610800107029d490078119b3802a6,
  0x1fb90000080903cd900001080120808f2d0002bc8054083880700075480220801cf9016f208006dc74e40024080b0b100021c80b408343c0014533a7c000408004c73055ec80180801f490007ec8018080246700261c8042080ce93004230801e02331c004204233000620800f9500edac8028080016f039c84802a08002c5090dc88062082d6d70004548132085448d0000408090221ba000d0080006d04bf0080d21980fc01f21bc7980284050cf0005208bb5400500802605004dfc8064cc38340090aa51dc00f26d20e00004300c18000e082494f000134800a0801aff003c18801e083eddf000324808697c3a0007624ee74005a080035f00e4c0810808be30001e0865e390000e480080837327000164802a08009f50046d080064895cc006c5c4d0c00840800dfd008c3c80281154f4000e220f78004c0820dbf0001e08050081104d000a0081fe,
  0x8007e10061bc800e0800d5505fd888042080041900b3ec806cb73c4c001e080008908000c1066e810028080c4cf002d3080021385bc003c23102c003401ea74003c0800c77064a94804e080062b0997c8808c0800071080007f8382e1430401f3c80038080024b0283a8868203bbbc003c26ebb4002c08027370a1ef4803408000bf080031308253d0030080183b0037d4800c024aa4002a06a3e000024bc69400420853a770000c8801c0804e8b0028e0801e04a30400780a146c000208017f304ee30800c732778001602cd84008c068c7400120366d0001c080033500bdd880aa70cccc003c4c4e9c00180806dc1003434809aaa2038000205cddc0018080faab000644805a08022db007de08198061ff003c0080003d08000fb32b6f10498080a4d1003500801e6f6c04000a08008f9242af080060c602400320220c0004c0801655084198800c0828c6d0001508048,
  0x80259d002a6083a40900a2900002880160800c5f0035c4800808245c5000974801c080428900087c801e08006550a5fd8805408000b30e9a00808408007c900d3388428508d48003401fa4000022208c4002a0800d8b400e68803625322c00421bafd80058080289f047988806214f2e40004606cfc00120800829005688801e2684f40020118b8c006ac38fe8001e08009d9009a74801e08008bd04be10806e08027a70af21c809a0801f7b0a6380800808001670913f0827c279508021c1841c0009a16c6ec0510063e4c0002080006b02eec880dc035d90000c08001a51e77b8805c0800f0d141520800a0fc4ec00061c3a40003c064578002a0801d95005fc480080805c3900076c800a080003508000491cfe3100140260480004080801500af20801208004810fe5bc80120e01780030080cd150032e88014080582b00fc508016a0d73c000208091270029608076,
  0x8319400040801b4700162c8054075d740042080019902c1a881b8103d48005a03e9b40210030adc004ca4a8340036080013908d9c0800c11764800740805cbf0053c08016080294700d83c801a028ae0000c08056e700458880e801b3d8000208006d907130c808a0e1ca0001609608401fe080c091001a8882c40804e6701cef0801238ae64000e08032590042d0801e080227f006b2c80420801d3f0066d0801c0830f8b0000a881ec2a7920019a08008dd0f20e480e4b5490c006a0800cb91d0af080807671100034080af2700193880b0080307d0004d8801808006fb002438800a08817a3000024801202cee00032250e34006c1225dc004808024b500273480102a7dac005a0800409312000803808002b3261550807e755c9c0016080006b08000e5075c194006209e5c009208feb800b80836f770000a880e0080166d00a05881480869637000078806c,
  0x8001a30624308008031780000a1f9b2400187ac12400120805261011b9880180ece38001e08030ef045dec80060808dcb0001e08062048de400a64ad57006c208004c7b4665c80220800b5d4e3648807a95ade4002a08015c109aa8080120807d7500062c803017aae400340800e59069f3c803c024234001e140460003e03ab1c00100800829049ddc80180494c400320804ec101aad0801c08007cd162d088048080387101c518806202ea2c019c08001c101619480da041ca80028031b7800546ed3c0000608001cd1a9604807a0800301026440802a774f94007c1f7a9c00c01767cc004a08127330008608024083f853000488812602b184047e08005d1004a7080066f45b40008458cbc007c348e3400420800ad900ee38800208025930054ec801208008cb181c10801608006ad0787bc80020802cdb001fa0800ac5b8b40008,
  0x800709281bd4801e080048b0143d0800e086a81d000044802887270c0032cac9a0001605ae0400f8bd262c002a02b1f0018008003cb0060108124101418002c082411b000110806a537c6c01b01464e4003c0c56c40062080163912bce08436080386500cd74803c0a9bcc00ae0800dcd009c608002080051b14d0a480108025b4006e0731e000305b3f400018100000b835fd0802e02d27c00069eeb18004a0807a9300020c809a0801bef000f608032080118d0034c48012080078b14f70881f808013af11888881d40800ce30674c0803008005650096a0808208001fd01c23c8104467b8400220951813000030803808107f90006e08016082b8ad00018c803208021c1094c9080f64010a400480817087000dac81381db8c4007010d0f400426d68c000c2080031da81f348090083590f0007248028080344500318c80481ab0bc001e091c800078,
  0x74a34007e6893900022080014b0b79fc800e08028bb0054508186094a2c500002c80f00804c3300d7848046075168001e0801025262b3c802a026c28005a08008ad02e5cc800c860e74006208003fb00db3880d2147cc4057a0801307000e4080200ed50000c40400380012080d21700024c801a0808105000b20807e100001f1238ec803a080016f4c46108006038a6c006810e124001e3c28a8002a08025d901c78c800404b44400b4026de400180e6cc4001a0c421000c4421698000e9afd9c004c085620300021c80260819fd3000148809007e5f800fa472fbc016a081676900020080280801a89002cd08030084ab7900009080b0080b449001b10804208006c5d48d24804e080025105183080d00800ed1001d10828a06688c016020be8400a217a9d801460800fa30a3ebc8036091bfdf0000208012086d77500003480160314d00072,
  0x92baa700002480740800337004eac8004080055d02550c805a08000c708000e502bf51003cbd9ee8003612c0cc001408006f101477480700421bc00a81634ac001a080421f001fa08102080ed550007f4809428b9b4000e0809c230001a880b2080207d09b2ec80501366e403a0080002b1c68e48012773130003e080930b004b64805e0800419080051b00a24900380801c1900dd1880960829e210000648082023b680030080013d03aab8805a033024003608009eb7b319883e0080c18d0002688006047a040022532518000e08416390000448024155884005e4bd3c8004a1ba61c004c0800eed002a0c8036080260b048630800608300310000cc803264e760000a9f62dc005408018d9035db480060baee80020abc54800405530f8004a1a40c4005208430550001e0801208001b7259c4480de080004308000c713fec1008c0676d8005484548000280834b830004508032,
  0x8003ad08004ff006f6100326ad7bc00541a9b1c003c086284000ad34cb80002749dac001206a160000a0b580c005c080a493001964802a0809a4b002540801c57cc18005008008693bf8588018080142f034078801808117130000f8800c085d1c70000508034080585b000468814008003fd00d2e882ec080fa43002fd0831a08038570010b480120810f7500017880120800e2105f1f480301d3d7400f602c798004c080127902445080120800bdd067194800232f93800940800611395280802008000ef080059f02bac1001e08003b900f7e4801247cae00010082e95b0000c08006080078b00371480660801d7b00c588806213d044002a08497000460801391136e0c801467d4d400ac042ad400300a3b12300000c806c10a9640030123984001e0800d130efd9084260818b35002454820c083b1a300007480301d0dc4007e0a54700066084b56b000064822e20c5a8006a,
  0xd09d08003414cd3000e408001a503967880080800425042fb8800a08014a1038694800e28f79800ae0801741079534801e0800dcd23af70800a349f440050080a5d300088c878c080159704cff480e443c0fc008804f5540006047f40001408008bd087b68800a080002966bcdc80360800d810c7d288032a0af5c002e3cd728003c08008f9bd56a08012303f3c000e0aba6000700fa740003602580c00a202d2d0000e0f6bd4001c08409850000cc80085cc074003608005d5013340801c0800eb1001f98804421c500007c1d884800d208010b11183ec80c60800e6b00574880061716e400747394cc034c08052e502accc844408000530470f4809602947800200b57080012080c7e10005b48064080095f32931c80082b2d1c007e08338750000e08036080161b12ed4c80160801ea10c82f8804408061f1001840800a40c08c0006,
  0xbfd60002608010f3002434803c08003370e8b7c81140800425018af4818a1922a002d6080009508d3cc800eb0748800065df5e40004080782b0033e480b67bc028001e07a9cc00be080112d4100a080300987000038b663b0001008007cf2eae5080620804e1901ed9c808805430c002c08018c7008734805a2fae50000c0aa2a8003c08002e3020300815608019ab0509b48094082393b00012c8096080260f01c200802a080197900144c815c08008dd89f5bc8110189b140084080294701860480284d846400380321a40090080292300182c80223bb278012cc0ef70043444cf380006080397d048ecc804e17cd400016925eb40014080028113f2f4801c09345c00500808e7500065c80f6022388002216f08c00140ce6f1d00000480460800bcf1336b080b00819b0b00061080180b15600010082e37b000180803008002516751e08014,
  0xb5d04029608038c501f4788028334b1800788efe1801260801f7501248c80bc16aaa403d04568f4000e0300080058080aeb90002588044126220000c077b28001808008a540638880c408015c1026610805008014cb026ed0804e080bb9d00613c804608683a10001f880360800be18eb564802a08009a367e2e8806256270c00a02c21c4001a0808e630001f0801e0405bc00de0804f090011a880b208005aba02e6481c817dd14002450418c0098053f6c000608f6e0001e08002ab1bc7948024080038b0423f4801c0aa07c008408079af0007ec8026080230b00197084301490d000244e3f180120082c05300022880066308340032c48f280024080018d0126b08028,
]

theorem S0 : RSFrame.seg 52999986000000 52999986998086 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100514104004154550045014455444504515504015114555455514514144505014515555110551515510515154500500115514554415154504514514540055514514154154115505454514511554514555554554514515115151544505555515514155544554115555545115515154150545555555555154550514555154114514554515555555415515514555555554505105411454551545515505555514115555555554555155155115150514514554415155551554515414554545515515015554555555555514514504555515555555554555555554155555515555555515554555555554154555555555555555555555515545555555545555555155555545555555555555555555555554555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999985991808 0x0 D0 7635 = true := by decide +kernel

theorem F : RSFrame.finOK 52999986000000 52999987000000 52999986998086 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100514104004154550045014455444504515504015114555455514514144505014515555110551515510515154500500115514554415154504514514540055514514154154115505454514511554514555554554514515115151544505555515514155544554115555545115515154150545555555555154550514555154114514554515555555415515514555555554505105411454551545515505555514115555555554555155155115150514514554415155551554515414554545515515015554555555555514514504555515555555554555555554155555515555555515554555555554154555555555555555555555515545555555545555555155555545555555555555555555555554555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999986 * 1000000 ≤ n → n < 52999987 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999986000000 52999985991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999986 <= b) (hhi : b < 52999987) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999986 52999987 RSData.cov b hb hlo hhi
