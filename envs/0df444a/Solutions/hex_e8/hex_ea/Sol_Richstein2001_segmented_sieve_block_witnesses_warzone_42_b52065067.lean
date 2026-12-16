-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065067
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:25.525417+00:00
-- url     : https://prove2.me/submissions/67837c41-ee42-4964-986b-5f4541eb25a4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065067. Every even n in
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
  0x2da284001e080dcc70011b8803c080521f000f60809608112f9000984803622e91800123808ec00620b97e001c80803335080d50801cb9059800800801733004b288022080074503d32c80240819a0b00102c801259f118003c0803e870006f0803663b1fc004e82a028000e0811e3d00174480900803f3b0145f480660802ea5002260830a0800139080013d10e8f501f419bf4c001e198e18001e053dec002e08000fb0983108036080028779e4d480f00802e1908cebc80ce080006702e718819608006f70e4c3c815208107f90015c880241b6790006a314afc00480606cc004e080063d0368d0802c08017090023f8801c08016b500108080782b09b00008080006d080011b293d810022524a24008603c6b0001608001370de7ec804a08055b70015108042277f54004e605990004008004bd00b3d0800c08000970b11f880307e7e48001a07893400523937801604,
  0x804e5f008bf8800e080d4a5000e3c840c0800035080044911f19d001208001f71a0160807808078ad000390809208015670032fc802a084c01b0000c8800c0835cc50000e0802e080049d00ac8c801408003050055cc801e032f20000c08245750005c88054802060007805165000185000002c5e3fcc0882a8670003208000a708000ad06884d0010080083f0374c48032616408003604b40c00100800377206f348110086bb8d00002c807e1e502000040802b4b000a988002080127d1988ec80a001a3f40062245350000c040ac8000408031db01a37080380800cb31040c08040082c1bb000540802c38ca6800a207405c0004080931900d1ac802c907d5c041a08009497e319080e8080013346dc40802608001d30b1b2c801c019a640008034b2c005e01fad0001e0a6acc100000c800808027530020bc801c036e940018021cfc001a0800355007b28804c081396f001fb0801808047050033c08096,
  0x8cac55000018857804e0f8000c02a550004c08052b1001158800208007ed9ca67c803a08007790d21e0801208000e5018ec4803e08001370b4c80803c177208013002a94800320364e4003010aaec004e083e45f0000c88084082240003a0c7ca40014216b3c005a0829d41000190804697bc9c001e0800be975dfc880020802a1300259c806c377c24004e0801de1008290809a08376c001e121d40006209c3025000014807604d4f00164c09ad800a86ff718026808030290158b88168046878017608002c500b59c8034121ecc004a0800f4700247081360801297084c8480500ac42400a00806b9300131480a20800eb95e1460800e1bf2fc000609c388001608000b5080059f0280d500120801f39003408804408000970800167024aa100040801c13000b8880923645dc0024080045501cf1c805a01bed800e20b598c017a0805197000a808204,
  0x801a6b0027ec80fa0ff34800140816a23000640831804d3b0016e08010bb016acc8010080f2db00242480900800137080021d062b15003608007c9010ed88002080085f002d4c802209b1c0002a08293b700012c805a080ad050007f8808a1533fc01b2025c4000600831fa3000700825e0815c73000c04800a0801c8102e2f0800612f5ac0012080003d060c008050658120000c088ae59000028808e0804faf00687c80782ad3a40030454aac004e080001f08003df0b0dc1000615f69c00900803cdd0244ec8020810e5c01d804f9ec01dc0813fed00392c80ae0467f000100258300002b585ec005202c1d80048087658f0001988008138cc8006cbeded000ac1e8f2800c0d4cc8800aa04d354012008be85f000034804c02352c0002080044f00b8d8803408006df209ee080308e44000078347790005a0615e4008c4cdf740106,
  0x2fbc68004408465e3000100842008037c900614080660812805003a348030af51e4007808023830052b480880803d0d00042c807e08b64e3000078801808032630004c88038b1c3580016080181d01c95c8024080060d007bb4800c0803dc100aadc80b60800ffb009200831c0ed438004a0b48b4004801f06c002438fa040070089671f000084803c0e1f9c012c08052c900075c814c080006112ddb4800408018d10a517480060809d3d000c008030647be0001e5e3a640024100002f09e4cc811a28e0d801da0208bc003805317400e4081963d00018480240804c6700115c801e08008ad00486880280802b6900aff88038321338005a0801505016c2480a8022a4400cc093794016e0815a99002140802a103de4001e8f309001180810f61002580807a0800869069464802a020e78003608001192116248004047d6c003c2661e4007e0801ba7014b50807a,
  0x809809000174804a0801bc503f850802e0800551003d748002085b74b000050803c0428d8000a080312705006480320807169000460805408003f1005a5880120800e7d0030a4808408007d3318e9c804004e45c00061ba980003008002231f1160802008006230030e08244087468006807682800426bb39400a637d0e8002c3531a000880810f070002d0801808053fb01dee0854c57244800320802dc500116c80461b7218002a0816a77001e54800208000a70739c080180800e6b049bd0802261401c00323cd05800104c6368009808009070c5878802a0800e71012e8c803a080101f0077108008084a7ad000040804008003b90564c0805008196ed0001a0803a024504002085d894002e0807ebb000210800e11a22c000a083978500012080500679c0016e3c0f2c027a3f519000b60806bbd013f04803a8a5cd0002403ac68000e0820ce30000c48052,
  0x8002ef0074dc801a8576c000780803c4f018350800a080052703752480240802ce1007dac801808005776fafbc807e08df9c700004880064a289c00de0a60800020402dc000060b962c003a08009890134408084080005308001251b4d89083608001af0221d4802a0800871951c2880220be8240002083680f000230805205eb84004e0717f0002a0801091005bbc805c81d7d400d2ad80c0000621ce740016080130d135b588026165a6c00160801051004e9080240fa878002c0800b3f009530804608003e502c46c80441858e4000c08057a101144480485d574c0040080247904341c80240848e9b000054804a05684800340800425d8b0d08018083d60100024080780b91f000546c517801ce080017f1e3cb480720800445130908823601e7e4046c265cec00328032000006287b7c00e21d4c30001401a0a8001c0930f00006,
  0x37f6800127e79bc00260809a610004a88004080030115e070800c08017b3006f488012caa3ac005008ce0c00120302f00106043ac400140801fb510e11c8042080009d08001c103acd9002a049624001808b87fb00002c801e080149f004dd881c0080472901306880080802af10c3a28808208012b905e43481acb858d400e8080063d02d99c81b0088f6a500009c83ae080025f0503a0810e40fb8400420800503bb7100802009e54000240801c8d125f18801e1715a4000408007734a8b9c800808002ab0751fc800c5447cc000a03cdf8005a080c6a90018e480240800e8703af2c80200801d9f0012d4803c082b06300008c80720867b8b0001a0809a1fd43c00c208000c7080079d0128d9006006b668022806623802d00d5ea80384153bf00046080fe4d003cb4804a12da3000540a624c3000008802408065ff001060801c38c988001e0800d3d66a88480060d39200036,
  0x800665031f3880080803f6700fd18802a08005d1008084813e029a280022034d4c0044080394d00bb9480a0080177700209480c00803ed701ad3c80440bb33c00e4035a1c00600803581000734802808c8a4003c08035dd00501c800e0c3d88000c0800359336580805e082345f0003e480b412f774010a08000c70194388174081436f000260832a0807a11004b34800a02d3780008146e2800280801639000ca8801e08009ad079cd4803e08003291955e080d0080065b003fc080840852ea10000d8801e0811e7300264c80381498fc00786ab17c006a09093b7000018803c0800cf766cc30815808085090111a081360800a3912fd4480d20807381002a90803e36fc2c0016080028708004a900f5e900127722fc00300813dcf00069c800e081b4f1000f3880645e8780029c07a91803ac08001910c7470806216fda4000a080040900b808805a8e527c005604a888003c3facc0001c,
  0x800c830ca85c800a0803acd01c4e880660800bf5007d94801808008f501412480ec080185500130c807e8b4228001c139fb001d6683b4c00ca0800397007710802a664c8c00060801ad5000cf0803202dc14005e080040900cf9080200b7670002e0802359000834801e0800cc766d938806e080aee90003d48028080019112375c802c904c6c001c6e925c027812c86c00b84c743c01b008001513306e4819e127c20004e2103b40002080ad45000ac0803c8c6c0800240800b472db90080482a74b0001208dfa8d00001480b8d1a7d40006080041900ab9080500800d8701531080a0080029300fc30818e08007d31908c481ea7c800000f00800c779929a0801a07c2c4004e080548f01e6b0801608026cb0014ac806c080002bb8a5d480f2041878009c08020e301c7f082ac75f4e80010080013d00d45880180802417006ac8804e0ac91ef00000c81740808747006e948006,
  0x3039800048083ec4b000190805840c5c0004208017cb00132c8036080c349000b7081102abed0026203e27401fe080075711445081ec03bd1800060804f190008c4802a03a63800121f155c0002080281b00f7d080127b6814003c08004bd13878480481b925c0058080033d004c5c800e05e4d8000c024500007c70039800383c3fb8001203661c00ba080119b061000846008000d3181bc0826608128e1000404803a23be00004a08008bf17dc648018080026b456d0480041306440078080164f13055480321d7560021c08001a528dc988028080f5f9004ab8800609273c00060c99c0001a0fd3cc00301aba5400fc59c2340012080094f0042d0806a080029500f6b480a80210cc0038087fbfd0000348006236e90005808001d3465240800c0801aab0242b880800800841005278805a361dec056a080fe93000ce080ea,
  0x8080db0007308078038e0000303b4220000aa185e400600800e4b00381c80ba08000e9010d8880020c0c04001c08028df08154c808c6fcebc000c095224004c080149901a8bc807425562c002e08d09000da0800e71257ad48070abbae40032085936f0000c88172080067900c954800208003591207308034091d97d000018801208001152578148002080e0e3000220806a81abb4012e08002c502e49080ee08006fb03e814805c081cb0d00031c80ca05ecf8001808001332bb0788002080033b0e674485940ee47400a2080022d23eda88004080eeab0031e080180438900024080033b74d10880380800577203d988054089b9000be080064101bfcc804e0800eef009c48808ab95b5400fe3b52e800040802fdd001920800608013af003594806c080419300057c8060022a1c001401d02c001e080023300ea288010080050901d0e8803808003b3144f38807008004bd0036188074,
  0x2bd45400c20802383006038801c0ca710002a0802f570ab90c80300800a67194a248048162774000807fa440046080033b176010802608029a701072480b4080f79f000284800a032a180020080580f004718802ad4e6c40046080082300c588804803607800d21269540008080ea6d001924808e079b48001ebb2c6c001804ee0400ba061a880006080157f0dfd0480b401b4a401b00a8ef400600e445c01a63b6f78025c0817153000b70809c04855800f805567800040801dc51851c08008c116f000181ceb8000180804813000bf08022086fd5500006c80380822b4700126480722d1dc8003a081557d000f3c80205f37f401cc0a0be402cc1d368c00460801c9900a428800c08769000080f66e000360804b770047b4818c02a32c00040807cf7000414805c080bfdd000c4c80060c55d000f0,
  0x55a3400440805f47002dec80a60809127004980800e08005e7004ea482220800fad3b162080040801d1b0020e88062021a84003002596403e42f0d7c02a6080001d4d3b60803403b2f8003008001fd007cf8800802dde80034080de4d0015608026cbaaac00220f1a100024078ac8000e08080ff0070f48004080008b05fa24802a08117a9000a50801e08011fb001e3c803c09ab3c006c0801997003414801e08001151a5308805a0c6f540054024aec006c0800449006b1c8002d8b3b000100800137015870801808024d90036008044053bd800124d19f400284097f4001816d30400ba0521a000240802527034ea8808008003051a95d8801601a6dc0108074ae400b6080043f00a0f080b87f5f0000e614f65c001c9caecc002416fc5c003805e99c075c0a5a7c00480810127000154801e08004551b5bc0803a,
  0x80059f320bd4801a088ee000042665f800124d2a4c00361b51d8002444a480002c0845bcb000058819e4e99dc01ba0ef5380168080063d080079f003f4900021ce4e40060050954002e0638b8016e080a5c5000b0480f2080026501106881f2193264002a54635000c408000add39b788036080bedb000b9480bc0970e370000148018080d16b0080bc80189549a400463fd3080018723438000608004bd085adc8038034f3401000801b4f003da4830e080351d0005b0809c04a5e800340804b59000c3080081f8ac0001612e2ec00363225d800cc0800a8508997081080803d19009a808264066948007e080d2e90001a4800c578994000208003cb0733a08006280a8c005405c95c0006080349d0515e0804e08071db0003448016325578003c0479a0002c0b5a1f7000008809a080d1d7000114805c0801f39097b948004,
  0x48a90c001c13509c0008080478300ae948036d87be800340802c57001710803c14e9f800508b9aa8021a080023b09954c8480080364d00f774802c103b1c001608006df22b00080440a0eaed00000880541374d000063b105c0028080116902efbc8048080973300030c8086072fb8011e08127a3001a7c80c601a7300002080040f0700e4800408000e902b1348006086448002661a4ec003c20fe24005207deb0007a18a03c004e263e000034080011b0c9d6880201aff48012074ccf804e008002d700ed5881da215efc00220813c1b0008a08056031e14000a08008151ae3e080120804561001df4809601dc10004808041f900084080429fac2c017c0803995002954801e0800883008b88800c0822cd3000470801208006c50394f480340803d3700eae4802a0b7990004e021dd4001208008f9199bf080b607dd440028,
  0xce0dc001e080f661002a608078090f3000740531b8000a08017a527f2ac80187d100c003e080341b0279388012578a7c00160800bfb00217880303a59d80024425bb00038082a979000b608010021fc000500800463024d60803a08024f7018f548036080006d968dc0801e080008b02654480f2080017f080033d023921003a14e7dc000808002870131b4802a08008bf03bfa8803a02637c000208119a5000170804c12a128011c497900041289c97c028e08001390caec0804801fd10000808008ad0794208016080864d00029480200891c3d00004c806613f9b8008a080015d61e4ac801008032b7003774800c0800ac100c0e4804e08003731938008018080397d00fc90802608000a308001f3029f2d003a10ec9001a608c474001808115eb004c4c805a0801b7f00aea0806a0800281080075500af15008a0800257015c1880020bba6c0036080b989000448802401e6400016080048b006b048014,
  0x80e63f0011f4801a08cab190000408054b64ad8002a5501a40064080011b01fd4c83d20800455046a8880f60d97940078080059f067af480b408013eb3650dc8008b53444009408002f51166c48014080092f005884807202f8d00028234180001408026270042c880180819f97000268801808005ad00b66880485b1948013c0d4fd0000c053e980056080107300181480fc0ad444021a6d8c000066080281300b3c480440825f3d00040c80880804b40014080116f213e9c8036080017f033b1880064bf224002408004e10cc164805a08000bfa5a00080ea061d9c00f0081674007208018d7000db8812c20f15000a2548774000c197e9400160801d390177d8800608001992e2da480720800e9b006d08802408035090719d080145e73d8000a04f95c006c1574f40072199c98002601bc74072402759400060e48e8004e,
  0x803ed700050c802208001b74620008048040470000808003f1675260802202595c001201cae80032080a8c7000adc8078080062319de6c8084080137b1ab324804e08002e7058c00804046098000420829d77000384803c081c7b7000dd480209baf1c006a0ea750001a0802573006f1c805808009a9005664808a080004f0800133322009000208008e100de74803478660c00260801fa5014a40802408003df021238802a53b04c0172080050900bf4081fe080357d0013ec802a0802b55070830803808009ad001e8080360826005000274803c0803857006f8c805a0802047000ad8803c0805d6d0133f08046080006d04971c8026080024b021ea8800c080062b13a4808012080103d00c224803008013930c1ed4805a02f428002a080dcc7000154804e4c7e2800820802d1d002844801e6855a8008408426190004b0817c08041cb0014788166a2999c00920800823004d78801808048cd00036880160800097040e0c80321dee08003a,
  0x2b4dc00d202b878003e0800d85001ff48046573b400008082f173000610802a0803dbb00125c80b20805a4d0181388090026628000641b6d40006677f4000325b5c4c002206e3b800b608000254830dc802a097b2802144c233003920a906400ca0800d03222978805c08086d10002c081c00567c0003e0801091000dcc8012080002b08005270a1fe1002a08d5bc004624abc000440821d8d000118800408026d50033f0803616a37c001e0b37a80092b998cc00babe9c900004083256100004880240801b41008ca0808a08064f900225c803c08afb4000208038710679d0807c08000c7865ff880e01bcb480028107fb8001e080035f009d2c80420800869070cc8813a01eaf4018a082520d0000c0800239112c0012040f180012080174100a7e480d60676f80014080011b01ca60862205079c004e0800083080008b055ec1003e,
  0x800607012c18800208045bb0045348030cee4e4001208015972755108048080f87b0012a0800c5c025804d20805cd1002ff4803c080022d028efc80682a2b0400280802e1f00237c80240801e3d173e2c8048080119b0058d48020bb03fc003008b809d000014802aaedc0001980a3d9002a008032b7000ad08028022140002609b3f7f000014802208003a91afd9080424662fc00120808e1f000288800e3a9f0c001001a0340024080486d0040a4805a080125f0070b080140814f8f000bf88004082296f000120802c1799c8005a088636b00002c801e0804ac5003aa8801c20e0e0004a8ed114000a08017bf01b408804e0800de700183c80a2082e77b0000a880bc08046a900c02080ee462f6c029c0801ebb000ea4813c08004ff004824803891e39400ac0800e6b5dedfc807a02232800a8080038b19f92880300800c4100674880be6da9ac000244343800a608017c90103a48078,
  0xa67fc002a081dd9b0002f083640b4e88006c08000c70a353080020806fb50009ec8034083c6710006248062080006508001b105f78100460800a8b00201c82d00a4de4029408003b300a4c4801208032ad009d68802c429bb0002e081002b00035480020634700030080083f009950800a01ec3c003208573800600809d61001c288064080028308005cf00fab1000e219cdc0060081e8590010e4804e080127317e89881420807973001c74808a5b7760001a0804a45022edc807e01ea3000600c9ef00084035e4800520800029105d5c8054101bec003e0240e0028815a87004240800581004b18803273db3c001e28ffb8005e080028100ed9c802a0800a992408b88012080016108001cd01214500060d1fb8003e08009890296bc8052516a6800b4080004708000536566a1008a08244f100021c803608004c71a9e20800e24d41400480802419000dfc8136087f78003608021950252b48012,
  0x80019904b0f0805a09da1c005a0bb7880030080142f0343f881aa08003a100552c804e0802d9d003ee8808040a8a8000408039bb00063080aa080027725fab4809008008510c4b648054080982f0002b4813808003d11a2bd48234080c14900088c828ed17440002e5e26540020080909b0103c480043b29a4006c080139134140c803e8645380012082c18900010c803c080b7c100293c80643a5564000201a9e0003a8e293c000c0804dfb000894808a081c3df0000c08026a3c564007c99063c006c1d616c0066080fbc50005888074080007f08000e53414d100ee07086c0132080305b07c11080ba08e2c9f00003c80980814ddd00013483480815c230000c480c408011a100f5c480d8080580d0014c4801207c6e0004e7490dc002608007db007118809c080010708003c704e281003c080afab000da8806c0932d9f00001080583fd680004a0803b21001db4800603c320001614b7040008,
  0x217040012080187703d4c08114080118d0030b8802e0924cc00bc08001e7080031d00a91d001208024df0335e08012020074005e08af6150000c081c8370710031207674c010e0800269023fd0804a080085901df44800608001cd0338f08042036e5c00300801777161974807208011ef01a9a880060808bd90001b4801608004a901ca70800e65b214002e080219700412880b60804bbb0005ec8196083f6f500024081ec080065b0064c8804e10cb84004a08003730074c8801eb068f4002809693c00260e87600040083fc6d0002a080600ccba0000208013d900edac801e0ea820002a07b794003ad44408006c0800017080009d0bff4100a80815d730028b081a602cd94001e0802e9300bd888550080543b020c88800c5f8650003008146b90004b0807a0499ac00060c419000240800d85003da8804e080207700eb0c8082052ea8000202aff4001c04a124004e,
  0x8002e305b39c80047cd16c00a808036e9007b54804808006fb01a2ec8074082f0e70000dc809625a4e001f21ab7fc01420800d69017958804a083e5750000a4809a08005fb2b8e7080b00801cb501ac3083960f40f4007e084d48004c054570004e08031090103448062053b10001c9d7328000c0637e0008a0800b1500d92c801a1badf8004608006ad9816fc8036039060000c08013070520f880020806b27000854808a1528900078080016f02cec08064080a3b7000258800e08160550000ec80580439740014080963d0016b48034022c8c008048e6540006099fe1700001082aa0801b6b026ebc81201245cc00021386e8004e0895711000034800c72f5ec002808001f70a763480a208007b552d7f0829408012af00466880f608005ab66410481084a7b34005a08047ed002b0880060aa6a6300000c800e276fd0000c081a8a5002258802e35ecec002c,
  0x803f7d00073c80161f8ba0006e080065b02cd1c801c080016f08002e300e51500328beab800c408a12000f8243fd006d808271510002c080400800d0300204080200800013080003d4b8981001c0801cb70d5a68804a080045d08af8c800604fec80022084f16f00006c806208006fb0037a0800a080010d0ac0bc802a08003f10057d8800c080177b0040208012080075133fbc480b608019790090d080820801b3b002694807808059b30060e4803c08028d500156c800e048fb8002e080017b353454800608049b500d020801e1569540002186d60001c86ab28000208005d1080064700596d005a0a0cd470000108156c60e0c001c08007d30e6e1481201f872c0314082e3ed000134803c0800edb03234480100809095011fdc806c02112c004275fbd000200805975000cd080460daa8401a6080aec5000148804e080095919855c803c08044ab005f14802aa99e70000a080266500093c801a08004eb171fb8802408042190160608042,
  0x8089db000edc806608000fb17c208806e0306ec00121434b8000c0800617c7ccc080b802691003260800ad918941c8040d590cc010e0803623002ec880060803ad5007bfc80027e944800960817f51002584804c5e5c9c000e0800dbd004e288012080f80b000d84804e080881b0001d8805205c544005c0c1d84004c080095903099c800c080166d002c4c806e080d463000550808a0bea7400847fafe4010e346598037e0d90f4001008001c902790c80120800281045408805c080159b145d208070080050354e040808a08077710022ec800ebdff7000dc0804e8b00667880803d6798000c08079f30064408024098fa8001204882c00f4080007f4ae26c816a0800e17172ee880100801183410b68802c08034ff00cca0802208045490004d480a4083949d00011c805a08051890007a080fc086b9e7000178801008006cd01b468800c08000831500f0805a063534000c08252a70010ec802c,
  0x8001af044fe8808c056270001802aac000240dd3d8003a08045f700a524801408001f7018cd4801608009ef03a4d0803c1a86c8000801da98002e098c3400fe0800ed502e1b080881167c00186a15cec0056080a9a3000a78800c080023b050210804208000a311ce64802a75c0880058ca282800140800a630181c080c00800a93010040805a0802cad089044801e62edf0007c08002830059b88026029174005a080018d040fa88016081ba25000f6c803808005db15d7cc80360e7c1000f00b519001d2024c0c00180800ceb641e2c80a4061ba400cc01c5c400240806485002ad480ac0800b231595dc80780bc6c4001208061870126a8801416712000280b0190006e080183b026e64803604e068000a2868e4001208005b300a410801e08695cf00003c802a08000590800061028f81005c0852f810000b880e408000a303e20080fa31643402f4,
  0x8086ef003fe08082080b311003ccc810a08013eb0085288438084eb2f00012880ae0824a7300016480240837db900004480060a97757000008802203329400425389e000442cda78001c0ccf6000c208150a70018ac809c036efc008a08034c9006550817202d36c019408008f500d3dc800a1bad70000808013190154a080226ea32400060804243000a50800e083541f00007c80b2cdc470004e08003cb02f5bc80bc08008718b705c81c60358b004763cddfc00100c114c002a3b45d0002608018b90c8a14803a08005657a5bf0804803b100005a45e73c00085fdfdc00060800b9949e31080060806971005f3c801c080088306cef4805405a9e4001e0809f43002568802608025b1012764801e08005950930808036076594001c080246b00485480120801ca50ac0f880140884e6f000050817a98c9cc00240801f99001b7480a81607b40184076e6c023a,
  0x460c4001008135cd00152480369843f00020080103d008b70800601c3cc001c080134500b46c803e08020c3021250801e873e4400363635c8023a080120d0031ac81181227b400f60802033002328800808006c51a760880b8080169f04669880020a66ac006cd997ec01ae1d3c4001dc4358a8001e0805f7b00101c8046370a4000066acf4400441cd71400c0080089b005e0c80baa6c95800280814c3900313880e41aec2000140800359006cf8829a35f42c003608087350013b8804808003b901416880ee08269b1000264809c075d74003002d5f4002a080001708000b516b00140e4a5be08001e3ce6ac00620a25f8008a084a99b000124804608020fb03f4c88270b90448008cb725600058080072719677080eaa01a8400184b8c1c00380800bf5004154800a080110b000eb8801a4b256c001208011830010108018,
  0x80615700faec846ea37958000cc0e4f000180870c0006e034ad400060800b150faca880580437280014080700f00d100806602317c000c057694000c01da2c004c080031304fca4806204ca98004608003fd027ad4800e0800d3f001a00800c0860a80018080010f08006bb01b519002e080027700e43c800e96844001900544e001c808075b900a5308014080193100374880420d825c003c6df72c00182b176400040626940002861af0003605fddc000608039cd06015880460801c27001a7c80aa033ba8000a080404500af8c81100a253c014208003ad0064e082c0080017503d2e081300800665003e4081d60a33fc0010085824030c3eddbc001a0801693000ef8801c085eb850000308002634904001e197650002e080299b0031ec801408000a3cd300c80ae080003d0aaa10803c029ed8002201cecc002c,
  0x73e820009c08005570266d8800a05b824002008052c7002d5c803c5493bc001c080e903000b04800e082942b00068880280808dc5002ad8800608bb13500003c80aa08019b1002b48810c0800161207c008092527c2402768aedd000424d3b04041e03eb500030a4eb9000060801b7f00186c805a0954300002080018d089ef4808208004fd051e2880200802c3500d1f88082080ac4f0001748006080059900a09880600a4988001808fbb070000188018066258001208009ad00c2c4802608008830020688036080481d029c4481600815aed00020480da08000e5022078811a08002f90800955004bc500365040c8001804bd78003a0800139080018501836d0030080121f00ccb480e6080cbdd0008c8800a08003554bafbc800c0800ffd000e4c802c0cfdcc00240a300c0052080038b59e338803008001df00d3688030080275f041b98806804064800f6080657d003c94832e01d610008a08030e500056480cc,
  0x1a66c400020800d8d114a90806c0886d31000038804808032ed003f9880b408008ad008c0080dc080047f055578820005aad8034e0cfb4401900a90e9d00000c802a0be758004808001b700811880ce50af4c005211b9f800501357b8001204066c002208005db0acce080bc1abcd80030080089f0a26b88034081e917000d208066081fce70001448006080d42f000198800e081975f000344806c3c36ec0046080059532a168802a04df4c00240800295b33d548084080139f04149c803008994c000e0446f80016080b0510006fc800e04a960000408234370001388008471b98004e0b0834001008094450006e4815011c57400bc080f1b7001b2c80a2080042701045080763ba444019e01a898049a200d8c00048c394c0036080041b00c5a0801a08372970000748064561dd400e0080dc510001fc800a0801741004d7080142eb4780024,
  0x7e04c001253ce28000c02dfe0004c55ad4802a01d6a1804b208109570033948018080075102e22c802a0415a0001c0800515003bb88050080156b23f548800639ea5c0012198758004e080307d0087148034080015d31fc448062168f5001c607d88c001a0800fef10289080340244f800660801349002e44803608072e3001710801e04dde4000e08203350012288084080072728547080247221580012083447500056c80068085e800220803d9d0571bc80c006c5ac00ae0382c8029408003d105c5b081f40800b7b001d6881c81be33800cc0818d0900080080f40802f4b061c08800e08064c7015df48010022cec001a08057130007e880040835b990002a0809608008db20e29c802008011832610c4800a02b3e000180d6e300008087ca000a801c93000fa080016700f56480360800f07299f708032880c54004e080049308004cf0068f1002e,
  0x8012793ac53c800c0801ca5051d14803e0802ec1010af880046666900072082718d00018c80600465cc000e071650000603eec4002e08018b3023e0880fe0f0d4c032e48d6b0007e19e32406140811c1d000c748012183cc8003001eb680016878c94000813fe34003430660c001408058d300b23c8028082a14500078c8002080775d018f28804008b5d77000048802a6cef1c003ca69b54006c08085d3012ef48002391e80000424b5680008600b68002e048a8c001e08006fd007a70806e09386c00100800823004adc801808f724000c08094670006cc80f0c89754004a080d265000808802808001af00f4c8809c963750003c656d78004e0820491000444801865a564001208001f300a758801402f800001608008059b310c801e0800b512cc2f88042036f6c008408000b508000ef482935003e3e2670011a,
  0x8000ad566b5c80020267f8001204fde4002a052420001c01e078003c0806943000690804a05334402da01e1f80288033498006c7d4600005a145e2400021769f800de080fb3f00041c802496fab40018453064001e076eb80072174b44000a0800dc902bfe08002080c1c3004dbc8046ce955000306b9610003e48e5f40028080002f0800209196fa500020805ca7001a2080280813bd1000150801a30f5a4001008004a3055ddc801408010bb113524803608005ab005638800c196db00028080475104b780801408017bf000ed880a032caa8003c7274a00860080329f0270e081500413c00018081415b00077080060e8d3c00120801c2b000a60803c0801c81076f58802825a98800320822f070000ac80400800095080014b2150f500c00b484c002408001c9080028d009ccd00260800577005da0800493139800bc0801163009a60800a,
  0x8074b90008f0810e080565f000844804e0800653378b4880240800aed15ead0803c0394a8007006e6b80338080028106c4b881080225f8007c080032b55e720807862c0d000240975a800b4143400004203c0e4001a03351800760260c40002080074f007238802808008f900c468801e08002590173f4801203a218002408011c3006d2080182a7b90015e083603700004c83601e433c000a0232e00002080024b080040900fd6d003c489a4c001008015b50148d4804e08002e3005c88804208016af0c813c804a08001f34ec07080280800b93049b00802008039a1001040801e0901231000014808ec10c0802583e6b98018608679c021208027a706f4d880820808d5b0003cc82ae9295a800241cf1e0002e0802c810005dc801e08001b71c1808801e0805c3900335480a20c0d0800742cc7a0000cd7c00800941ee760000e04f7bc0094,
  0xb08c400541b2d2c0004080130d005304802c080457d000814801c08003711266b480020704a8001e08003df0844348034080359b000da481ca5ff200051c4652f8001c03b490005412e74800561cd1d400a00803ec50033e4808429bc74000c44e4340096080d0ab00231080c83fe7a000120800167067afc80120807a11000748807e08001a3038bc48054ae797c0016365f8800540800ae7021ae08038080022303f430800a08003cb036dbc805a082c6b7000078804e141564000202375800fc081b08900089080520802f83003d5c810e0853b250000308042088af400a8080349703705c81860817d730005d08240080686b004590813e195bac01e010053c00120832c650000f0806241b72c00060f3740000608008f521d61c800a11a8a0000204c60c00c4943fec003cae4a64000e094f00004208000c7122b648006,
  0x72ca00000c08430610002a8804e095864005e08000590994508020b537f00054060e98001808544b70000f8802808a302b0000a88014080026b00b300803408c38e100001880f80c9088004e0801f4b01bd64804e080061120b8d0803601ed3c005a17213001427d52b400423bebd801020802afb00aa34803601d5c8001403afd0001c081d9b300061880260b290c002493698c009008001e7007f3c80280ac02df00000c80382b43fc0024092d1a7000014804e0369e0001e0812d51002284803c9e507c019e0370d004440801f51005ee881800802cad000e48805e0480cc002608016af1866e0801c080b82d001f38809008007e100c528807e0801337055fbc800608001d30150c0809c080016708006f10109c9005a080017f080031300a53d0158080153d00d094802208120d3000c608018080a7650021f080320ff92c00101d514c008401ed5c00080801433276ddc800c,
  0x8001af016260802003e2a0005a09d604006a0800c075f94d880244f48500012098a37f00000c8024090cfc005a08001c1024ed080365ba9340014080085d1ed2bc8028197b2c0042057138001404126000040a6a88005608013491c200480e29f24a8001e08008210e69dc801201ca280012083fb090000b480300802a8900956480f20361a001660800371055554834a08000430ec54082dc080071fb9cca880780b8258001c921120002a083074f0008dc80ce4252d00024080446f0132c880d0080fd7b0037f8804808af363000048806802bd48001e0818f050004dc80160245400018080009d094d10804202826c000e1fbbb000220800b1103ecf4803208000bf01ce98805a0803a2b00101c805e2174b800d8080010f0977b8808405316000a808015cd145290836c081bd0d00013881fe0800ad902d06c8090080963b00045c80020f7fa8006c,
  0x80032b011174800408009350028a480f28b4360004e0296d40088080823100318c80360800971a68d98801413b8e0000a4ac13c002602d280000a080076d8d050480680803d2d000ff4841a15e54804fc08001a3062d90806e08003cb02644480520849b49000450801e080341300720c8006396e280014080100f442d80800a080205f03a164802a1b889800680853b4f00009880061db6540016185af00008091f00005830c2700006019f740012080037100b8e080240803745002e9880021a854c000c04b8ec00b202aa0800320840fed000064808458435c002e080e1bf0001508020d8a310001c08402f10000d8800608003351d0fdc802417073c00da0302900024080009708001b708115900220800b2d195e0481285f1c4c013239c65004ce0834c45000064805a080003b080028d06f681024c080009d62fe4880967afc8c00700803833009eac801e,
  0x952cab000010807808000e515ec0080280f459000780818b1d001d4080440800c910345f8801e567214022e01df20008803f2d00060081b9730000f081b20d75240040359e8c001e080197904251080600805f57003f90805408010a3018d9880a4080247d019d0080a808009fd200d5082a605d6dc0034048c9c004e0628200090416640006c082d7bd0001688026087f0930000bc80a6aa6bb0008a0802bfd021b948044080151700c22480544f1df400060800fb300b680814e0800abd001a34801a08006831202f08054080b6e300815882b208034190090a4810208111a3000220801008003c77aec80801e080f11b00015c80240805aef000dbc809e08006d90541c0803a5f229c044602054000460801b910046ec80300800511008b5c801e080366b00475880620802e3f00e0ec801c0c5934001e06e6a0000c08004b19649988002c16c94006476f2e400120800955031e488026,
  0xa9e8000700800b8d6b9e20805608005b30031c4800a08217c10001e080180805a9d0006f08042080ce2f00380481ee8e56d0022608003713b460c821c0800b3f26856c802c01b754004211dd9000100c0f30001e08015650592a4800c7adfcc001a6791c8001e0801669000f1c807815063400600a8bd4001c080008b3ee3a4814a080866301575080626f4b04000c047c3c002a0806caf00a2a08036080457f016e4c802e08286030002b8806243339c014a08003df38d14081fc08004090e314880a8058ff802cc1d4e20001e47e27c004213d8a000580806727004410804ad5a7fc002e0800cfb27f300800c2be378004a080962f0074fc80a80800445005eb480344a0a0c00b001acfc002808898c00e608039bf0024e080ac0667f8011609473c0004325bfc001e080c763002268806e080bd6b001b8c8094236d6c0032,
  0x81c38d0000908056080092f00349c800c080d88f005d348054402f74003c252824000a13eb58003602ac6c01d0c9c70c002a0a1f215000008801c080dcd30009c0801408010c11abb08819208086b300d60c816e08000c108001190269a9007031b8b800b00800a57001918820808008db03c378806608011a70015cc800c060fb4001208032a70012c0800c312e58005c0542f0002e08005172e6e54802c081d2cf000224801e0800883168700805e08002a500b8bc805095f7c4020a752470000a08018fd0016bc803208008e9002378835e08015c5024ec4800c08031d5008cac804e0800053041c2880600807fb5000468808c080045d080077300385100245c498800460385d400500800dcd00406480a81a939c005208024f7021b588014277e4000b8080260b008a90805a4b6dbc02d02c277c000e2ce760003a080049d12b40c80540476c40014080315d000644802408010a301cdcc802a,
  0x8004eb002e7c80fa375ca80044098d6e500001080543bbbc8001203b81c008208000f108002590367e1000202a8ec002e08003fd010800800e08171b900083c809402fa6c0032080906d005a2881ea075d8c0020ade9b4001008005b303bf0480b608058a90002a88142a3c70400c00386ac00bc734ad40012080005304a1288016080314b000eac80060820e0d001320809696825c010a0800851024b60810008000e908001df023be1002008002771708a0803c04dfd8000c034c70004e6329bc0024080da9f0018048006064c60010c0207a8002408005cb076380860e08032c9074adc802808153350000fc80840800be127e034801808001af0167348026080392f001550801c0d94b8000801fb68006a0802e19001b3c80600800c6d00ba5480c201ee900064089daf50000188120045c78003c188c70005c0e5b58003608009fd078a0c802408001bb080020b0c898d003a,
  0x12cc0400304b9d6c00c60a5ec8002402a650007808006f1002840802e0800f6728f4c4806c6dc2540132080006b08001b702df490006083c93500003c80141c7384002a0c8fe0002408009e39a2188805e08000b308000ef11c76d003e08029a100076080120beeac001e080063d4ce1c080a00801eef08e380808008000e3022d80802a0800d850fb2f480fc08001af06910c815a0800c0738b08081ce01f97400de080061114f0e880a808011592031d8801a080075704474480060a31e8d00000880067aacec00844d9944004808a40ff000034801e0b4146d0000088040826c08006e02c464000c04405c001e03455800225b0c1400260804639000ea8811e080327b00255c82e4059aa400420ecb70001e075a8400101f011c003e023cc8004802486800d8080074542191880340f1e900006624aa4002054a5c40012086500002a,
  0x8004075c90cc8018093c7f300002c801c080c3d1000aa4802608000ad027880810c08110e100439882a00803cdd0009d880c608008bf01bec480b602c0b00066c04e2c00240800dab41bebc804c02aeac003202f86000300801327023440800a092435b000024810e0802c810064b080980a7d2000600801a351ce9e0805408530e900005883760749dc003c0c993c00200efc8c001e08005d164a8d880dc0f39600020230ae0000a08004bd06338480380bc0fc00300863eb700004480540800c4100bb6480160813099001a88814a3effdc022e08094a500055881020809b5100b7fc819e98f80800f008012df0defd8800602171400080551ec000a43d4a8000209919bf0000148078080a0790005148016080008b570d68801408047050008608024158938000c1fb580004608000b52a876c800e080e7670000f880d80301d8001e0801e010cad14805a08000e5080013704ca69002a,
  0x8015cd02a3ac804001b9fc0012080164f03fcf08032092b2c1000014802201cb18009208106930055b480040800c0b23c994801822ec0c001e08000f10207308038019e800004089c81b000018803808218c50000f88028023b98002c1e1e2002080800a3d024750800e08017ff026b9480341c81d4009608169a5000ea0802ccfcc9800100506e8007e0802a5f04c2fc804a080009d0f149880ae080236b000cd480ea08029d500b528801c486570003e5f0e1c0046080074591861881880808a5f0001d880820f8c1c006006255c00120800fb5017af080e0080251300275080e234f8840078080292301cdac800e0812a2d0000e080060808c6f00023c805a1ebda0007e08045d900dc04806a4cce30001208016e10070a4804a0803c17000d5883ca08000e91858a48102080652f0003c080780800097033db0800214872c002468e09c002a080009501bc10805e0820489000bdc81a0,
  0x81a7d1000eb080343f7968001408021f1017ea082d01445c000e808003fd00a470813e2041a40024089918b000024805c0800ae50a0744800a0800e2f457860808a2f4e4c0036b1f660000208000c101d11c803a080059f105cd8802001fe980018080063d3767f880180800cf10024c8803a080092309b064803008004ff0030cc80060808eb10003d880c80450e800bacfb0840208069d5c0116037da800a208018ad0b6f4481b6080041b0043d880fc08050fb002f808186080b633003b9c80a0080096b00594c802004972c005840601400260b15077000008802e08016130405548056473c90006c0206f800100801ad50029588072121644000c08000592047d48036080020b00f390804e124bb400140801bd90804ec8028080269f005fac80200801eef001da4802e08001f3668be083240876d7100010880723aad6c00860821cd3000328837808059d1022da880ee0703a40104,
  0x800935033654803808045ad0367f4801e2b7b180018094cd80010080076d9189a8800808043a90300f88028101d18000202f83c005e021e28004408007ed3ea1f080120916a37000014805a0ca828003004da68000c08003f503d40080900822ffd000ca0801c78d788000608000c108000fb04029d007808034c005cd51934009409d803300000c808c08001d301d284852e05939801c208234b3000bd48030087bd4003a0800013080001db22001003008003730047a0807ad6b4c400b2080010f02c598809034c7880050a7cdc800968b19440012080204701f1088016080cb17000c8480063e8e00001808001072363d0804e0800a6142596480f80802ea3042d6481680801e950537ec8004080007108000b3090c85003c08008bd00aaf480480818d69000cfc8024080051b04f2cc8066080319f00f81080f0046530000c0383b80042a470540014038504000a03abd80014,
  0x806f8f0008f08046083ff5f00006c8006021558005623a3dc005e2afff00048091500000816ded000163125040050080038f2f7934806408017a50681b4803c270ccc00207623ec009608003f1008cf881ce0ceaec00460801d23010230818c08005fb004218813eaeab0c014608013af01165082fe08000ad080015101557d001808007ed050f7c804a1938d0002e05081400140804783009854801c02678400b00800b2300574c8066080006b029c48801e105af4003413d22c003808003772a179c802a0b52200004080067f01e2b8804e080009508000e51bef35000808001cf04ec14800c0800709003cf480162483280054080b0ed000480800e08076df005ee4849c0800a3d04782c83f20804c01000b78801208106bd0012d4805808053ef000e9480420802a8900f6f0801ac5cac40028081a8f70014dc802a08021b50032e880088b4408006c0802c77004c7081180801de10048008006,
  0x502f8000c080010009c0820e970000a88002125ee4002a15d700001269f3d4004e08005032d50c080340800fd10ef088805a21cc6c0020081bc850002b48012081e8bd001040801601dbd40024080c07d00027c812805447c04e01b1a1400be0822d110000c080122caccc00aa0538b801740808d2901282080ac631608003c171a50001a19436c0048081c6a30000f4807608033ad0023a0810401d038000a080010704af4c804a0474d00024080005906ab08801c080026918e73080660871e690000b4800c0843613000054801a09c153900000880220802f7d002b74812e702298009c080048b06cd40807003dda004ac063cf802c251ae9c001a08001b70097908046080dc31000744804e04fc98003208003d700694c807808003df13e91480700800a1f18e7b480260b02d8009a080143300cda480020800409139e7080220808e73001254800e,
  0x4f280037e0822af300025480e2082cba30009c082b8080297509ebb08144080071300b058801205d8ac0020075794001208004bd0499c0800c16f3a80030080c8e3008e28804c039750000e233344000a02e50000260800101531e84800c080348b0004b4804c08023d50858b480960812fa3000a68809008276b5000e58809e0801a1103730c81fc1405a4016208002770d65c080080800185067bb080460803aa50161ac8032080143303c640800c080010108001af02a729004e0939441000014806608003b900aac0800a333bac001a044158001e0803a150378bc80160800d8707e810800e0800bdd00ad1480c408121730015cc85ca08ee9ff0000188002744c2c00400805455006d44800c080f7310006cc8080021ed401680933b3500002c80a00806155004dac80ec0801bc50ea1548012080cb65005990801c0800ab50175988002080030102f234800a0800185019620808c0801ab908eef8804210d98c00103a164c007e,
  0x23ccd8000c032b30001c08002870424c880c00ed048006e0356cc00a8080529d002e5480b459b0b401f8080afbb00a48c80600808ab5003a8480300860e4007e046fa8002808008f90495a8802408000c7015720802ccdf9e8003a08a8dc003c0807685000b1c800608b05000360932a5d00000c804e08009f5011c888048080003b0800043063109015c0801f0d07a58080b608008c30134e484240800aed3185c4809808020c304d45c80ae055e40006a08001d35570f4807808006f7003c6c804208024df017c288012b11464000c08000a302d7bc808409d524005008007135527e4815a079020000c2170c8000e08014d50085c480100806a75000ce4806e0800dcd064c30803a07b384000c244104004490aef400be0800b03007c20807a02f13400e8088a385000084802a023d18001e0b3c94001e08000f1080010702a931009e082d27500074c801ec62278000c,
  0x59e38c0366641c88002001fef8022c0800ac10af230800c08001a5390b58801208023330308f48008120e5c001608000610397388050d98a7800361d5ffc006a080024b0900d8800805cae8003608fc61f00005c8006080010d1e6f1080240a760800600800e0900683880820800757005a3c801408002ef0b656c802a0800c8305e38880281943e800320801ff3001384801c080078d007cec817c080226301214c817e080018d080033b03ab490206062a34009636c3b0002251db6c00cc2000003080008968be0d00420800d1f019a7080563ef0e400ca7d26b001a67c05dc014e09c078011409d020002608023f901ce5c802e03a5d8000c08004a3045060806201c724000605507000280aefc0003238576c000ad600080008080023b4beb488066081b0e500145c817808c2e2b00003c81860801567042db080fc049c9801e20507140006,
  0xdbc6080016080022daad32480020c82b8000a0800a7f17b29c8024214fbc00260801ec501fb10802804ef600024080001308002510f0a0900d852c6c8002c080161b2e3bb080ae1b196400180834667000124802408004259bafc480161297b000d20800f7f001a7c800808005fb144be48004226f5c004808028130defcc815884d51c00246307dc06543016e4005808003fd00f2dc80da08000250eefc0800408026cb0047e880448c33f0000a080103f00759c8078080059f002a3c801408000d39315dc8024081a6bf00029c8052080060701aa18800c01aa0000600800241dbd2c0803c1cb198002a08221ef00030c801e080201d0256988066080080f001fec801213a628000c2ccfd000140800be99dde28806a0801d5d012c9c802a0800869046aa0802036a72000ba01c21c0004080149f302e448032b1acc0001e080021d085dec803c08005cf008eac80ac08028970009848300,
  0xfdf14002c1ebc7400ac0803d0300c1a4801e9717f0004e2a3d14008a095e2000de08008f500512480ba080015100b97080380806f170077808012093020500002c8034505a04036c01f11c01b0080169f02256c809c0808d910005948068bfa46c00060826eaf000458800c0400100048064100003c049c580174080178d00562080b2080095500ba6c810e08013c30038a0805075088000120241e4002a022ac80042082a703000094802a0800a7b0f0d70800411bfc8003c08003cb08006d9007f51001e08013bb14b47c800e0800a3102baa880b4080035510aa10801008000fb014b5080120fc41400120233e80014025b20011808038c9019b908018032100000e080095902225c8006080a829000a1880b40801e9500d5b0804608005db00996c822a074710001808000712f75e0803c01adb8004e82477c036a0802ee7002538833c080092500300080bc,
  0x8000fb083b688056080017f03e0ec8040082c5e10003b48006140c100030080559700699080b60d111c00423288e000300899d33000080806a02d624004a0801acf1f9fa8804808000f1080011535ba390016080285d0041f4807a0803ea10005f880060a1fb57000014806c4d3f6c001079fb54008c0800281129934807e0801cb70036b0801e04903400180665fc001008145cf00120c802a312c30009808618a7000040801e083270500040c803a0801aff000b70805010002f90170508012080d62d0022c4820a08002e3030518805a7477940006585cf8001e312db4007c08156f50000cc81dc0b26ac00423d982801fe08003f100ddbc8030080f21b001bec80ee087e1000800802acd059ef080c06268d000300846db9000350801044c67000300801c8d00105080420e0f7c000e08056ff0009d080340801bbf06739881140bf04000c608002bd0150fc80360b17680006,
  0x12846000300762c0002008002e306f20080362420e4002401fb8c00d008014e304dba480260aa5a00018080010d04b8b0804e0802fb304d254801e08002d76e2478800c0340c0008a08003e5078b5c803a491cb802c6080183506f1e48528080017519c27480b40d47c4011a08005ad0abdc0802808026c90367b0803808a069900008080160809a4f002ea4801208016eb012210800cbf93e80048019e18004208081af01670480060805bd5020d4880360c057c002c0841cc900046c800a3e39a000b608000b307bf8cc03c048cd40064080ab89009f3c802409c84c000e75d310002e0302dc0012080f377002070800e457714004c0cf084001e0805dad003c60800c0802383000ca8803005c5c80006080095f0c84fc80420816375000d9880180800cb900aab8803608001e77a3a5480502db0fc0022080e351001398813e759414004a0835e6f00012886d0,
  0xe5a500046080006b080033b03f84d00ae080153d02440880120800d8d01818c804a080051101b950807e0b019400be1db1b8046808006d94e475883b60811cb90009d4805e080c4010046e0803008067df00078080200884a0100004080060d5664008208001250dfe908020c688100048054c20004808023dd009530805424cce80088080b9f9000318807806ea48001451a00000100801525032be0805c0ad50c5000008803484d2c0001825b870001a01ba6400423aa7c8006c08064f90193008016092a08700003c84c808001eb05271c803805b93c001808006d940579c8030774e0c000c0d246c001e024df0000608005e70395bc804e289108004008005110031c883ea080069d01350c811c28430c0082080004708000890680e900720815e030001d4803208016db00fad0800a0a9f4ef00000c80121c0458002608001eb009494809a080f80500055880082354380004,
  0x801a050987688334080bc8f0007e0830e095ac0d000014805808043cf00186c802408029050018fc80f694a520000e061cac0036080082900e2e8801008000ef080048b015e59000e04e5ec000c080048100346c800a080002f1eb130c03c0807f6d010f688012758214001408383450002cc803c080015d08006fb00f28d0028080214915189c8056bd6da8006a029d9c024c045e1c002a08001bb0daa48800e58093c000a08002abca3d28804a0800d2d0169948072080004f0dd7b0800c0838d610003c880180801ecb0713f8806a49b774009c08000b308004270447b50018828e3400c2080dabd001a38856a04d5640058032ebc0006080224b083778801a8afc7c00360a41b8002e0810999000c8480780800de700135c8014080336b0004e480d8019a3c001e080135d001298803a08000f100f6e4801e24f7f8000e1154bc0028057e4c000208019c70297c880181a3af8002a080006708001d315b06d0012,
  0x4b32a8000c0807a9f0049c081de54174c018c10d96402160d95c0020a08027b301db8c802c6e831c00123421300024c88df800f00823321001238803c08002e300ca708010048a50009208025cd011954802a204818001c0800071358a40801e0800d0f43e39c803c0808ed30008ac8098080890b00705480120804541000668800c080015122c5a0803a0bf8ec000c05c5ec00481687a4008a873c9000600806989016110813a088440f00002c828806b24c003a08b35f3000018805c0c0d00004036828002900802ce30006e080700800209093d808098080020b13d95080cc08053f3003b9880b408077ef000dd08016085aac0030080067f2312dc80f211bde000169ec3dc000c08007c9004f8c80a806d97400240497c4001a08003f505e03080460800c910305c480140802a5f00176c80580800c1102e1f4803808030fd005d14802e2e9860002c,
  0x81d111000ad4827605f9b8016a0800d791403d48126080283f072a78819008516b9000198803839fe1800661f8064001208340ed000118807009985800420819085000a74801460479c005439cbcc0010080092b0a2e34805c139ffc009a2b666800600800c773522a8806696fad40080054e0c014e0819d590002a0800e080144d008f2c8060080082916403c801c020dcc00e4080059302f36485720bb1e000ee03ed24002408004eb0092dc80360cb010003808146b7001de0800a080017b00daf4800e080011b0800175026bd100120e7644000c057d24003472ffe4001208074dd003bb8808c080038b126d90809c09264801600800209083838803e06be34001618b430005a2dd28400560800b930e6c30801c080254b000d68802a08314a1000564804a080043f0041b0806c080397d0352a881420e688c006e082aa3d00017880060621c4008a,
  0x1165ec0060087f9df0000248018257fdc005608019ed010c30818a6e41440018080184d20fe8c80020802795087aa8802e049f5c000e2050f00042080463300143c8064080010117a69c805c09fdb400700805dc700087c804a1430d8000419da9000240800665010fc880f6096364300000c8032679358010e0807621018e8c81daafefb803d808003c703ca1882100800aabd35568807032bb78000c0800557092580800e03c734000a08006fb007b90803c08008f50205c8802c08025f70f038080160800b9b035364802408080db00047480320800ef94a468880160a0434001a129b08002208001b705ffc481220f134000160800529010d648056080302900f2f88018080448f023e78804c080052f01b8a0801808004bd054690804211925c001e08009550031b080800801d3f03d01080fa0800fd100606c809c2ffa0c00bc4bb2b4004c118434007208048f701ccb0807e,
  0x80004f03813080f808013190d4680807c53728803080be73800c00800455017728805e22e9840024080100f02178c80022ba410001c106698001202ec2c002008096e5000a64808e0800d0f01be58806263ab1400281000011262d34803e136a4800c407c620003608061b501121480329987d0003a08e6d4001e2a2e2000a2080307d0008c480262e0270012401ebe800f808000c52339f880040800e21001a70808c0b6c9800c6080033700a28c8042080183507bbf880fa0803a4b00063c83fe08003b35af938803006866800280d3de800e008f0380046081cfa3000084801a0783b800f64a546c0012080042d018d78801c43fbc0001e0509c400901b407400920800653164a4080360984940006059d5801240800029112500c0420800a6101ac7c800e09292d10000208012080059902ae548022080026908005110082f90036,
  0x20678005e08000b508002f90569c500320800943049898802e033d14001403877c001e06f63800060978a4002e0801349105450800c02a978003e0848ba100004480240e016400721d5af00010023730000e08016130275a4806a080472f0003c0802009488000820806e29015804803e081d7f1001100803c080085d009d48806008043ed00183881c00926ee100001880fe068adc015008029f300091480180e7e9c00100adc1c0048080011b01c32c801e0737d000803026b0001808012733b7820837c080041b032808804e39d86c0002080ba7f002948800402b8c00074049448000408018c701b4b080380801ba700d4e0803a13adfc012c027da4008c03179c00a816aabc0258080335f04568c817a0cd8f80112ad81ac003e0b0fa80046080655f015bac800608073c9001590801e08058ff00ab54809654d008003c,
  0xd073800167ea5540002080098f00b7f88048053fd80024080096b03f20080120800e952ddc6c80340804409000f3c80725efc5000060807e91000c6c80081e4234002231cfb0003e080006708000f104c6f500882f655c0036080d74d0010c880260f770c0198beca4402f208020e70494b8829c01bc2000420802cff02a34c806667efd00016a46a0c02d20802f6f01f780801e080392901ba34803a11b9b0000c0f32e8009c080008b08000ef0b928100481502d0000c080040fb6563880542bd370003c0473580006080619300e5d4805648000027a1142c012024d6400780ac8c4009002410c000a09777a9000018806208000c109ec148012080a18d00025080ac08112690019c88012d004ac002432dabc014408005d10ba3e484580322e4000c0221540046070dd000780802bcd00174082d008001fd00a2608066080159b04262480fe,
  0x819025001c1c80602278dc00e873b6e4003e0245f800282dc9a800923900ac00460c71b8003608033a100a074801296b7480098080980b0032a8801c080406d000870808008025310c9d70805e20708400a808052bb000834804415d0b400460965db100003080d202cebc03260509e002ac0804cf3008cf8802208008c30046448002029f00000609bbe6d0000148016405108001a080057702bc7c800a08568001080811a130015f0808c156638002a0620bc001c08001b7872ab481ec04b114005a10fd40007208021f500e7fc800e0800e7571e840800a8a0c24003e1063d0002e153f9c004e1004e8000209b7440016080429d02dc48804e0800de5006d74806e10b670000a0ea1140048083844006608000650a52a08018080026b5230b0801e0818017000804821cb105640360080021dc8a054801a,
  0x4e2b7400561f7468001c08000955cee6080d88e5cf0007a2d8354003405abdc00d80802c87001fbc80ea0803ad503afb0803808009ef06f8208060080a5dd009fa08024080015b059a38804608052090007bc801401cd54009034a1ec006c3ea1c400240800abd00e7dc806a080022302e8308050028670019e0cd32bd000004831008004550a302c8026052eb8000c12b7700006c96c7c00160814395000258808a0801d350098dc800209f1a0001e08008bd01dc54801c08020fb001fd48038080134f0057d4810008003292c040c80540801d9f000b3480240802a83057bac80d2080003b08000437c7b09000208030230005cc805867bdbc00860867f8003a0800b5d19d6ac802608002f50bad88801c08012970532b08074080074b02eda8816c74535000500802ba5014bd0833008000ad03d0f0802e01ffa4006c037b840128089434009408005cb011c3480bc0801d630d447c800c,
  0x2589fc005a08b710000c240c480090080035f56e638800e88da04002e024de000180801e2b001b9080480800029cdd160804e0c5ed400060800377489bb88038080137b004ee8803a0a4f64001e09f168021805055800b208028f70166448030080008b1030ec8044082127700007c803c298aa4003c089bb400180801b25042d94803a0835d790004388018b6d91800240800c1100b4f080f252eba401fc080009d080014b022255008407adfc0084080c2bd000354820ccc75ec0118080201b00c36c801a0f8d9800943de240004e0811a3d00012c805c05815c000c043294004e081810d000da8808a31a54c003c0800cbb013aec801808020a101a1dc805808000b50c3ccc804e08000df02ffd0801808033d3040e0083ba080113900206480020a25a80012080563f000bd480783db33400662b3b580016273fcc00500cd6b4004c,
  0x2f725c004208002652bfdc0804c02ad380012b4915c001a0801d9f114e90806601e80c012001accc00a60aaef80012100013d137f1c80660800161080026b00a6f9000602d294001208026b30366d8800c08036350369c080200800595019c00801c081588001808167ad0000d8805ac32f040068083456d00030480040803b450369248012080049d007a5880801671b803de080061f004a2c80040a7dc6100000c8014080085101143481720800dbd00445882b4ae4a5000100800989007170805c0801eef0bbbf8806a080019103caec806808d83d100004c800a080127d065ca0800c78ae48001e15a434000e080ab5b002ab08016080078b0065f4805c08048cd02893c808e086f481000090800808019db129fe080d0080016f5d2a0080308c26e00014080eec9002498800a08005090cf6cc800e0807f1301346880420800fad001b1480420800c61020cc081f23a01d4022e08003a100500081ce03e0740010,
  0x800529a22b0880aa491b34002a0802db50043a0801208001a300fc4c803c19096c00fc32a0a4001e034cf000a00516f0005608d0523000064806694115800348938b000300800a5713c0b080d4080055d2c90088010af48f800860800dd57e265c80c40800c8300e664804a080155f001b20804612fb340090023ea40054cd09a4012e0c5dd001320306c401c001a1840218080076101353480180573d4002e080050900fab0803002d8d000e60f63d4001e34dd68006401cda0000c09970800803ff578002813d028006c18e8e000027f4abc002e0800049080041b063001002a0806c350008ac804a04f46800580355f8005634090c001603dd10005c080030500a598801e8fc98c003a89dbb8044c0800a1f00451080a208002930570ec81ae08002090503d0807a080122b0011cc815c,
  0x80349d002b68804a0801567030704801ebe36e8003a080011508005cf0133bd00129705f00042d68564000e0332f0001608008830064148044076324001611af300018080013701d8e0801210218c004203afc80020080227f0884c88022042c9c001e02e4e800500e4158034c080009d08000b3235081010a096a84009a0801505071e6881ee0bec0c00dc080007f0bcf048012069780000e08047400107fa094003620d828004eb629a400560535f000040801645001098805a03939c006608000711f1268801a080029500cf1c8016ce17c8003263c6ac00420800fb5008ec080ae8f35940070080e22b00087c8038080018d0259f480124a935000225b7c04002a080132d07a0b8827c080143b044520824ecf38fc003607ee180238080023b016038802a0218c400241aac0c00200817e9700110c8082,
  0x8010390014dc804e0800f4d0c9348802c082a90b000490800c0821187000418804e0800fa703bdec800c081091b000614801e08004450183988024080202d064f0080280801d89005af0800e03f65c0030083b12b000044803a070bc00144080253101462880c20801a89001ea4807e0802c350009b880a008001a508001bb06a93906a802bd88000e0c80a400a008000c1066e64800808005c900c56c8064080f8590016bc80180801231068f648074025fe40012081539b0023188066090a6950000148030aa764400160be6e00014273238006c082db290005e080400800425005520800c0800409b33fe8800e0800c2500301c801808004ff00e054803008003f500b5f480d608022db02db70800608001c91954ec802603f9c801aaaf6d3c007e08002231416f8806c4e1f70002236f1a400ba0b43a800f208069e50010f485dc04987c00120801f0f135508802224e61c0002d0fe50006408006d92f85a88018,
  0x861d27000038800c080014b0494908090080aa4d0011b080420bfd96d000004800415a3440050042f4c001e4ff978009022c8f800ca1a52e400080800e8f00ff04804208005173116c0800c0578c8003c02c51001202299700046080002b080009d06d585063208004e1013e8080d2422014002208001370411a88018080032b09c498800808013ed004df8800408053f3029430801208001a302e74c801a01a9a8000c0800511004a60807ca167180006080128f27b94c8054a5852c00380803f3d000f8c804808295990002b480b2080189d0b51d0819208010934cc8b480920800b8d0188d880523c93e400660801f4900382880b0080023303c328801e08026f500e3b48054029674001e08003f50060c880c408000df0722708006080325900a05c80ce080136d003b38802293d28405d80800f590460b480340384e400b020eef4000c15b83c00162731f80006d15d34000c,
  0x6f66c00012080062f080085100261d0002080078d29ab08804616c9d400c2561a18001c080002f15e3d08012b97c9c00f00bc46c008a0801db701e3a88054080078b45b0d0803008000bf013fb08036c5b1940056ab3d58006c06c04000420231ac00401c959c0020021854000a5642580018057b58007e151b0c0062a5f05800180a8d317000008800c127c100040b16e10008c0803b03000ba880a2188a940004081d9e100032480e408000c731e09c835412039c0042080042504585881860366b402dc66945c004403a46c0046109c80000e04698400360427d8002808a695d0000d8804a08004c10d9ccc800c2e8dfc001e082385d0001c0801208b38400240800d6907f87c80720801d63012590803a0800a1f001e3c808a252c4800200516080022061ee4006808005932423fc8036,
  0x5b2cf0004a6dbb2400d608054f700507085a03c0270004215bf4c01320800b5d9a567880320801a691a48d480960814d0b0005c8800a08014e7003804803c1d48f40008081f2bf000a2480240802d43000a0c809c34563400840800be1173dd4801e0800161a86fc88006080bcb90065bc802e0801741001fb0805604b15400ae08006170d76388054080556f0092c080343e8938000c0832e4900084080440803071000a78801806bb7800880800b8904bd98806e07de24002208001cf033df881340996e4300001080ba080658f0195a4805a10001a301f3a880b4080065321c5e0802801abb0005c7823c8024c029d40027008005a7003aa0801c080065523abb881b8080016f64458880303a9c28001603eb5c002a393768000cafb840000865e1b00046608fdc0066199188001801f818007201c71c00c04e5ba4001804a214002a,
  0x80e3c500017080041d8ab8006002dd68001808009250e5f98800608005033f31d480060802db3042fc0803818ad3001088cedc0046608002cf03d0a480180a9f98d00000c815c08010a301a12481f2c34d580002080121f003e5c80b40807beb002d748060768574001608052150002d080180803d0d0016e0800eafb5ec00040e5b6c00120800b51002418808408026f5002f70801a08344c002a5992280022080e1590003248008080d0330085e4807e0846b07000218806408068b10123308086081d741000f3480a80800043080020b4ab3ad01c608003b303bef881a417d780002608006fd0f67b4802a0809221002d2080420806cb3016fe4808a0da28800243f950002b8039490001e098e8ab000014800a08021950288c0801e0800607007b0c802cdad4fc00b208000e50107b880de0e7fe40038080006507d5dc808208001b7d372c88068080396b061048c0302969c8001008004b10059e8800c,
  0x80f99d0002ac83f8080006708001c9047d950052086138500016881b6081aa53001f74825883a114001808025f70006e4803e08227e3000250805408000c5080063d0153f9000608002d75ccf14802802b53c002608005bf1fee00802a08002a104096c8046080655301e4e08038c107500016c9948c0080080736100067c800cca1adc001c08006fb021bc4804808664b50000cc804408003777fa684801e083a1870000a080de081075d002d2c802e145098000212e06c001c080169f00ccfc803c08049b501aebc803e82d4f806fc441020004808000bf080026b04f6f100280800005895440802005428000422c509400520805a77008e088012080015d013bfc801a6e6200001001e5a0003c20c8f8002a7e021c00080dbb3c0082080009708000b30f0001007a0804109008a44801004521c00aa08001d30d73188034090330004e080001f0de444802a08045f70003c08014080018500b33880a2080819b0166248042,
  0x8005cf1dac1880264371ec00ac08000e55009c4800e1774e8001e0c56cc000a064638001a0b94c40030080004f07255480f0080016f0312ac826208001850212d0800605aa740060080222b0087b4800e071968002857a9c8006e2b0eac0054bccbe40036c437f800f645178c038a0800185254618800a0d59240054063c840090490254001a0814bb700015880842242f0000a0808c9f000834802c3861f4000408039790317dc800c137c340104080094f006be48048080578900e71c84c6080009508000c112ccc10024119b08001e096a14001408f6ec0004140bd4000808015cd089354805ab48e480034080154100cd208006048f6c001e08007eb004b7880b40800065080037306ced1002a0801d530021b48008082a0110001cc806c080955f00c70c80420803059013f70800408013f9019a588002084be4d000064808a080044f5021b08112,
  0x806a8700047480e48cec8c00321b5cf800ae6b98cc00d262bfa802e203a3cc055e08000130800565191db90022366234003208002a52a66d0800408002e3024468803e08007090282ec800a0800c9d2c5bd88018080082100bc28809033f648000c0806da50141f0804e0c738c00620800335008b1080642000003ce4bb880205ddeb800700807ca3000558809202d2bc00160902e80006298944002c08000e9062abc807e0c9968001002ea28005608013d90caa44801c0809c670002dc805c4acb94028002835c01f2080b213002fe8852e1ac07c000808092d5008a2c8028a54fd4000201de88001c080188525bae08026595c54001208009fd017ab080280801f97002520800e021e24006608c8353000088803c0800b8d01cb40803006f26000b45452e8001e08087c5000cdc8070080a0df006a5c802408026ef06668480c00809d55007c2c804e,
  0x80011906c36080020805aa900153480a62bb330006608017d5002304806c0800989026a0c800e35fa10007e98dd84001ccd2b1c002a08007cf61ff0880320802f11074e6480040801039007dac8026211930010008006f703ad1080d46a7908007c080023b006510804a0802527068924803408001a31e68c4802c1ac8dc00420800a7b3815f8802a080616f000494803008005fb6a41f4801c0800191022a04805a4cc6f8004201d07c003608001cf111528803208045e303e62c800408186970018e4809839cfa4001218f36804ce080181d00591482e608001fd01c32081f83fb2500036080348101ed2c80300534e4002a080361103f510800c0828a110002e88008080c63500158880060cbb0870000048016110850000e0806811003244802e08005770ac00880120807d3b00165c8006080b5fd003828803214a044000a02a750004a2b64cc00a2049e58006c0866e0008e,
  0x82c3590002e880620804283004c84804805489c001e15fc68002243866c005608001fd080031d0125c9000608000e304ab6480cc0805c2f00ccdc80e470a93c003a088ab8003c08001910395d080020800e5749bf6480100800d810075cc8002b88878000a0800397016cec803675e4180024099a20006e02e874003c20fa9400406db144007e08006c55a0e1080b681791c00965d77380330a0cbb801b0a666e80046080004f1e855c801408feaad0000148034080161500564c80c608005d54db890800c0835d1f0000a8808c0800067050020800a0f81e4000608003730c0cc080200801e17016300801608150a700266480268de9d8007008358730001088008080c5db0002f8809a082271100009c80dac50ff000820370a400260804fcf01342080360c59d4001e080b5df00045880e208001af017afc806816d584011e08018b30c9c488620080187d01bdd88004,
  0x80146f02c17c802a084d23f0000a0800c0801d21020068808a080312705788c811a0800be91c1b408058080008908000e90edf31000e080139302f21c802408000c709b474801e08009057492d0801c02e45800500502d800700809887009948803608005ab05ab1c80305f49b4034a080094326e438840c08083b9000b4080080800bb728e230807e4fcb7c00060800a671519b88016365b44007e02f880002a02df3c01860801391014be0802603ad24002208001af05c1308044080033d00c0f8800408000b5203d008026141fc4000a08151db0004e08020080013d01b5e0800a080247f00fbdc80140979c4016e080109d0776c880ee18c8f4005a0802beb0011e88024080183b008730812608030c7001e84800206e960000c080e68d004be8800c2d70700058077dc002f4082e873000198834a08005cb76f3f4800a08003470c5490800c51c97800140232100096038f6c005a080387d0010f08034,
  0x1f5a380024080fb2d0000f081040811b31000fc880ead689c4001803276400461f7ec8000666f81c0036058680006608007130a8f0c806608003ad007308805a1c74cc00320800241645250810001b510005a0800aed00d8b48126103ef0000801cfc000522570ac006e0c21400010053ee00038080976f00277080d20802d9d01fc9c80b8ac0b3c0284085c0b300016c8316082b9cf0000d880300858799000078800e0803f8b0225ac804e0366b000285ef5000014080668b00ee58800a3f35c40012080002f0538e080623303040022080029301efd881160800a6fa12afc81bc094e77d000034802211b77000e008008230188b080940805e45000258806c2ff8b0002a2614d400144a356c000408023ef00087c80ce01bfd0004e0c93d4000423fa0c005a7332a8033070b0d8014a08005930239f480c8,
  0x5312180066081374b001a8c805a0906f8003408004bd1a8020801e080135719a6c4800e090ef80108080cf790001e8804804bdd8004c03093000c8080010f09650080485dd190003a153eac001808028bb0019d480324315a8000608003cb03c26c80124b7d08002824b088000208015bb1e2b8480ae4eb84800a008026050006a880c208363010002cc812c081832f0004dc802e01d190005a01c4340032080038f131b5880ae06ee9402046414bc01304f54bc027c29063401400803d7904c294801005fc940048080109100bb5c801208001bb1a9988802a08003f502724c80c6080a56d000bb880a226a54c003c0816073002d6c80023942f8004e01d0bc001e08545cb000290807e1bbd14006426de0400b00969df900002c814a41d03800e408012df00611080660800469003fc4815cc9fa6c00b4080003b07684c8016,
  0xd00980014080335b02d37080d6080569b026a5480180800e7523a60c803ca251540018089f161000024801a03b468000406771000060800ae5b689d480143c9ae4000c510dc4006407650c00140387d4000a3d5ea000d40802f410101c8836c08000d302d0e08004080048b071bc8800618662401be08016190cdc7080782f9ba001aa080021d4192cc826a0810c790027f880066b3a7c001008014bd012f8480180805afd0004a4801206be98001e0804f1901401c802a080063d0a3b48806c08000259ae7b0801a08001eb0a2764805a247748000a080229d00080480d4080450500071c801c080141b0121bc80060a6878004a080340f00097c810608016250d7028800c0801d75058470806244bcf4008e08023c90008d080120800755c8a4748048034a640006080065300969086d814da20001205322c00060cb55000260bb7181000004803a080005908000c5047c710014,
  0x80286701296880060802b8d000af48012218a98001c080052fcca470805aa01cac006e4bece00064080300100115880300806073003ee880200800259007cd880160f672c008001cda4024c08003df00a6348318027434005208814c3000060801408027c1031d6880ba08007db005df480520804ffd006ea0800c04b4f80084299f40004e033b04011a08021af0070b080c82d21e001f2034a54001201a2e80030027d88003431f4700008588b00002208093010002dc800c0819a930000fc801808013430099cc8006080028308004450082090036058dc4039e0801ca5021bc0807e3bfa4c0052080db730002a080d84e89d0002a0800b2905ad5c800cd8387c000c095fdc002c0805d1701154c81140800133080016f0121f5006c023254002e08001eb6b76a8800228b8ec004639dfc80054b88600027049e06001ee0e0c5c0076,
  0x6085c002208000ad0218e8801408616f90001f0802a05b7d400121451a8000c0800aab0704e0804e21908c000a0802113100410802c080b61b0002c880b409eb90009c105e48004208098290001dc803c26d67c009401f38c0104047e040012080011503f68880a2033d5400840cfca4004008003b305e20c802464406400e008001cd2dbb3c802203141000d40ffab8002208123730004d4801e294108001e3697bc003608002955a60c08020080008b025b80807e080026511b00c8096be2e18002a08013ff01276c80300806cfd00d69c800c0800b1118da54801c080308500074484a6080017bc4aab880ea081854014808001a50506c4803212184000b208015b509f024801409691ab000014800a08013d9081ba0805a041f64004e080493700a8f0805a0287f40042080006102f9e88072082ef330006b481dc0800c9500257c80644b285c000e,
  0xbf5b00072269784009c080080f0d75bc81080800eed0034d480260800d3d0013d8808e08042890044f48002b9738800100802c5901c9f8802008963dd0000b8800cc8d3a000948a391800780d963801f208000a7080019935b95d030208018f50015e0808e0fde0c00261aa428002205298c004408039ef00747480de080ca25003170800a08013c300350481d40800017080006d1ad445000c08027ef05be548056082aa51000cd081080801e130507208028080151f086eb08006080c02f004bb4804e397cf800140800599034780800c081683b0016a88012128134003408713bf00003c8020289c8400420a856fd00000880e81324c8028e098c6402b814ff640048080401b01473c802a16b19800a808066f50074588014080260f011360800611575c000a08003cb0176408014081386b0000e8804808079730002088054089398300002081480320d002460812289000264800e0800bf50d23388006,
  0xc04a4009008005e71f47cc804408d770700004480762f2ce00078080020b024db08270085efb100021083fc0800c0b3fb688818c14eb000002522b0c002a0800c1100d52881260807d1d00052c805e24c96000304ac7c0003e3a862c003012eabc007c08000c7080040f02c46d00140800517022274800608134810001b8808a080215f00c194801e2327680028021d38005caf96a000ea4657640030080021d080065500ac3d002408036cd0005cc804208002810187a0801c0800e4b008f88803c0800043219390807409f203b000008800a091bfc0132080340f008af080e618349403a80807ca300ae4c82081d9cdc0126080179f00a998801a0781f400e866837c0014080009d0f92ec803c1d7b7400dc08024410036b4802602111000460800c9505a654800e080f1b700113880120805d950151cc803c08004a30b0ccc806a08127330040f8804880d4c8002c874f700040,
  0x80244d02bd70800e3ab08c00b4080b4670041e4810e08117130001d0818408001af6dd6e8832a080047f00fe4c8138226284018e0593a800a8080c203006538802e1723a400680542d400060888f7b000020800408010513b2fc88002081d35100058c81bc089d97b00001c80120801faf00140880060834ac0010080052f029eec80060a44c0002a096b01900000c801a0809929006188800a0809953000354802c080259300369480461b9fc000383628d002800800b93740bb0819a080beb7002cbc84a808006070146048002080032902c3c88042081429f000134808405dd540034080432701c98c806608005db0aadd880863bd1b4000411d5f400980e1de4000a4a81d0006808003ad04ca20801e01dabc00220800bfb081360800802e6300004082a07d00067880b008093a7000de8801608002f503cfcc80140be9e4004e08004bd127d98803c0801d3f003700803a095cac000c,
  0xa2be0300000c807243987801b0080139d0047b882c00803c4f0195b880040800049080020b068d01005a0a59b4002008014d500bb1c802208000355d1b188108080743f0154f8803c2e53c0009603129c007e08132d900127880a40802f7d0017508070080002b08002e3086b51003e0a591400c4080605f001224808c035ddc00100859b1f000054805008016a915115480100ae54c000e829738003a1963d4008aae91b000200207d0004e080180713afec801c0800469013c14800e0801b3b027020803008007570602c0807c0859e9f0000a8807208006fd25bbf4849208001fd1e9840822808024cb00da7080aa080116f0337ac80360801ce1000970801ec824bc000a01abe00072080003522083c80d408000a3370a8c80520800167026eb0805c080149919d97880040800139014430802a0803923000834804a08058a30098c880300800dbd28965880dc080280d00141080200811d110000d0800608018a70018ec80340803a4b0007a48006,
  0xdffa801086a6f480630085126900023880242fca2000a0080e71f0003608054170898000c08006470b4f60800608541c0030080006b0356f4804808002812b4a6c801e8af5e8000c080015d00b6708020060a7000461865c4008a0218100044080ecbf0067e8804808010f1031ca8804e033bbc0070094a32900000c802aac17a8001238040c001203c3c0004e08004bd006d8c801e0800b3f007d58803c08245750001b0808c09e338000619fd5400b2080109d0a939880306151980194951b2001de594f240008080a6ff00715c806c047f1402ee3fa6a001e678b3fc000a080005308000c11c5901001217754c007a0800f4d37326880ea080183503844c807008000f10262148054080035501611c803c072b1c002c7bae4c004cda79cc0050047e5400600cc13c0036082c8b50000988004080006508000d3884d910042,
  0x8002dd008bb080981a624001020804e8b0012ac81742045840024100bf4004208001f309c878800a080018d5ec0bc804e08006b92fa7f8800205c2ac000408029e90723b4803c08e7b2d0000548018210a44003c08000c581d17c8012080083302c628802aa25394006c0f387c026001f7cc0004315c9c047403105c004825ecb400e608015cd00cd108004080402b0022c8800c7d4e70002006cad000109324f000540800233010cc880960d11e4005013b43400940804dcf01d31c800c0804e2b02f9ac80561bd6d0006005fd1000361fdf0c0010081c58b000cb4802408003c74a408480181145dc007e08000f103c2d08020080f9e9001d3080661a7704003cab4a0c0022080025708a9488038140d5800cc08004c10040a080fc0801a2f013088807648870c002408206f30000cc801a3f9f80003a2ca66c001a,
  0xdaec24022804a3fc02620a9e00003008006a30a8de0802c080625300d0a8800a0810a7500024c801403394c00360802755012aa080340801d4b00c198808008025430d48b8803408000594dbe30806208004d500319480820805243002388808c050c50000c0817e15002648800a0800ad9060edc8072c33d20032408110b100277880963495fc003e0803235002ad0802808016130018608026080028301138480180801387002ee4802e03850800380801c4b000968802e0802d1f00783c80e0d9b7cc0184026154001ea24e18007467811000345cb278002608191cb00009480100809fc10014ac808c5e1fa40022038fa0001802d99000380800115080016703dc41016e0c36409000004816e080782b0060b880e436db40004c080065325e348802408002231519e08002152bcc003a01cea8013408002bd0475008136591324005402d264008c2e9bc400b2,
  0x4ba74c00b40f00e4026c071474021608126ad0001008160b007c0002608f2f9b00001c8106089b8e5000078802a080069d02307c8012138f300080081d61d0003d0804608009e30097d4804a05dd30003008049450037f0801208005270030ec801825023400580802c2301764c8002020d08005a8ac50c003a0816735000b4080140bc4f8000a080026903ea6c8054080602f00bd54839c080017f398bd4838a083073f000090812c08e828f000018803808011a100462880160800b4700498c800602f190000208000470bed5c80180802a6500541c801008007e10dd78480c2084f15300003880121234fc0078022cfc001e0800b8d09caa8800a083b3f900066c805c049474001c08046c902cebc81201a62ec000201eca000060bb7779000004800a08002d7006c00802a080005907ce0c806201d5480054080149f02ffc0806c01db2801fc080121f037e90809c080003d08cd788092,
  0x8014d50092a8805a084a0bd000074803403b15400aa0805f7b00797880361062a4001e09546cf000010800c087b0a10001188036080157d010db4804e0807bc7000a70807808103a3005860809608003f5004124803453763c000608007ebb1c9c080440803dc100b9a88010146238006208021590018f480106bfd84004a080018d08003550258e1000a028bfc00200222d4000a08210710013088038080020904b89880040800bc3018e408044080016f00a01880b408003f103be9080dc0800af100190883c8080e580040929aa8001442c46000d808001a51a54f0808408297d1000478824c026a7000a2085710d000314803a050028004a08058550021bc802208020b90019808054020598004e080009d08000c705634d002608039bf00f6b080040ac6c800a20622ec007261a040002a027894001403dd9c0090080070900862c80046dbfe4008c2f3e0c002e0800751004fc8801e,
  0x80d1d50002ac8048080df990026648092144718002206990c0054367f74003c080287507584c803c080027700ea3c80363ea000001e0cb7e4000863badc0022058cb000240803bd101d53880260d3c94002e0800be900dc80813a1f18940156045e20017e0860317000084800808052ab00076c803408001510328bc80320857b9b00026880887e8388002a0800a610189fc80c6be252802fc0800cb54ae720804e60e03c007608078d9007308807a08063670058fc80547a7fa4001008003f51918ec80187bcaa40044964fe400d016b8f400c001d06403b40800f1744c514800e9476000010275a60000808001af2c365080540a744ef000008802e0245940032174e38003c0687b001180429c000baa365cc00080801afb004b3480240801d3f000854819c04061401b603117000660800dc700594c803e,
  0x8003733c419c801608f16000847de5a8001e0d8bf400060804d590299d080200800f070bac7080540805bf1002ca88012891664003a0801a930af41080480820275000480801abd7a1400282452bc00900409140246a34130009e2e315c001c083425500030c8012080008903bc588020080079f006f68801c081b5e10009c081fe08009fd2932bc837e1d8f3800d214fe5c0012080037102238080020c3dec7000004801c08018f50023dc8020073bbc004801cba400b4080143b00155c8022067998002007d398003c0800aed0cdff080580bcd6000020cf9f400900831d770001ac800608006d300703080040800869002088801e0800a319b7a5c80aabc5ce8000412baf00056101c4401f808833f300002c803607c0a8008808beaad00004880ec08007f73ef32085ee78bb0c001208016ed001ea08028080026508002d702b2f10008023d400022,
  0xa5ec28000e0d228c000401a3ac004408000290f5f8c802208038a7002ef880600e4228011640e07c00a00800a7f02ed7c8192080016f0503e8850a0800e4b00c0e4811a080002b08000f11dca01013e08f64c000c0833cc7000054801e0424b000080800f4d001d60800408001a308d22880140803fdd002a5080580800cbb0ae840800250905400a8080012523f0fc803c080aa4700022c8010d805ac0068082261b00013c802e026058000e080094913ef1c80e408024670b3efc8018538fac009a08009eb02f6a080143cbcc8002408001510a87708006a331bc006c0801ff301d804802e0d2390008606208c0066080010d088fb88180040c8805940b31100010aba170000208002570433b4803c0819e8b00017c806c080373f02ccbc800c0804c330008fc805808000b3015114802408005270776f4802c08001eb011eb48010080033b0aa46c805a02fb8000ec7969b8004e,
  0x81604b000200805814f5b00080205030008a030734002206cd98001208341590003fc80142524fc0004086cb0f00006c80267928980046080b1f10003cc804e08d09000089cbea0000a3ca1ac00245613540008036124004608012290071b8801e08006fb139ca4805a090a9cb000018800601f9bc001e2813d0008c08002ef080036d00e73900ae09fb4401c808001a30688ac85dc0800b0302bd4481620836b47000790800a22cbcc0026abe4b0005808014bd0146a0802a080062b003354805c0836b4500010c804c0808ecf00507c800208000c501ffb88016076ca4000207c0b800040807c690004808054080025f017328801e080f47f00243c805a09f3043000018806208051c100062c801e1345e8000a081753d00210c80120800a61133dd0802008017b9011f30800a083f6e50001a4800c0886f7500006c805a2a83d0005a080a0990002ac80081329640022,
  0x80004908000b35f3869000c09be8000b40802d3b0096a8809c086c3e300012080aa10c2ac008e4546b001a420df78001208006df002964801a0815b410003d0803a0800acf004adc8066023790005a371c7c03500800407019144820e16c9e00014082091b000148802e3fe55c0068081cf3d000d94806a01b9a8009008210dd000d0880020800d21005974803608018d9025948809a044544000208008211b9130801808000433dd000808a080f971000284806008396e9000044802ac7779800e80800251080059f0064f90012080017f080034701d7cd003c0808ff9001f2c806808023dd041344804e0800b290436008066605744000ab3b860008c13f328000601e1f4005a03bb780046080008908001eb0239c50008080c101001fc486d207cbb8021c080b58d0002f0801ebac314003a089520003888c130000a080102b013794801e080026b045ea0801e0cfc3c00189cddf4007a,
  0x8000490800101047455002c068abc00a20801a7d00e588829408000d3380e00848008000c502c900801c02c44800840804109005c40801408321190000e8800c080244d0b6380803a0889bc007e08002a1009e10800e03812c024c080085d0079048012044d58000ad0434c003c09150c001803558c001208003550095888030111f780048080037300c1988036952cec000808016a90012f480520b2fc8002c0802ac501b07080ca0c25ec015e080082900686080541675280028567888001e08014a10032c480900800f6b00a02c801e08000c70480f08180961d7001c808000df3a428080fe0800edb1bf3c480c0080718300037c82e208001d30280c080307cfe20002a087af6f00010c8034080006b02634c801417885c007806e7d40046080007f10b18080c201cc4c01321567a800580800097080042504a1d900026a47dc00120cb3c0006a0805da300a314802a,
  0x806ebf0030f480120a7b580024037040002204babc00061c4730007e0805c4b0109d48204792f84039c080782b01569c80e40d71b4007a080a76f001d4880c445501000180800f0700d2c0803c0246d8009c0800aa90aacd080200ef4d000120803bb7000514804e0800d79026090805a4381fc00c0cbe6fc003c06ca0c001208054c50031c080180803a27070cd080de771034001028f71c0026105e1800460800e2701c53c80180773f4002408006230da67c82302140f4020a5f4b5002ca0800a2120bc24805e0807b9b000660803c0826fe90003d88068026d38003c08096ef000520806acc849c005408101a500044480480a6960f00000c802c82a28400e8a7b76400540e16b401080800eed021abc802a08001af00e2e0802c0801115007b6880040800e751b69c08002036434001e05a28000462a4be40018,
  0x800293080042d00d7b1003c095cf8006c08006d30cdf40800a080366b027e648002ab5968003c1bf310000a08002e308004250136d5001a1cb808007808824d700002880301601d8004201f64c002202541000200ad6b0000a08802c0032080024b00a02883f008000c10defc8806a0801aab000a2c80440801d870032ec80160e56b000148952b800a81ecd88000608010fd0010fc805208025f70152e8800c091470003c027138000c203b2001fa0763f400282acccc00960c5a3000200800151080019100cf51001608a24c0042028c80005a03b31c00366cb9a000d812075002c60961f40048080694900403480fa01bde0000808092f3006a9081fc3b22d800c00b39e80030080cf550017b880064e77ac000e08eed29000010801e24a9e40036082a1990001e8800623cc8c00720812d2d0008088066,
  0x8002b30104e880060825cfd0000b48084029b5c000c0806b75003744803605e800001a038fbc004e0881d730000b080c0080015b0105b080eab21be400280249e400ae08003350769b0800c42310800748a38b000700802ccf00273080080800a63001cc0801c08024af07ae0881580802345009508812a08000f10374c480a2130a400404080281b001018812a0800de70012b48020081cc97000794800a4fa5b0000c01cc68003c0800067080012505e681000204930c00180800a4900533c808408008bf0028dc800c8201bc002a080050b0619d8806a1899e400e0025c3c002208e20001923c0e4c003016314c006808cf84008e02721000543646c800aa08018d702f834808e01eac8028e0802ce9005ed4831404bd9c00100801229004e9c803808431150002b4803c26a914002403486400a008065a100030c801e0804091042888802c,
  0x81251500036480520800359199458803218b0cc00460802db5063f18805449ec00010e01fc74009044ca24006e081ba4b000478805202778c02d0083cbd500045c818c5f0e7401b80803bf5030d04801eb2552000340800f0b003eb8805008000e31a5528800a08012bf0af1ac80201d65840018085155300022c800c5bbea4001e0dbb000034075df8039e072ba40136120f3000728aba3c00240800779003dec800c04b74400860846f630003a0800aa0b204009e0780b000340643380050080074501ef68800673bb6c001cd28ed400b4082bbdf0006e480b608002b304b55080c608034010007dc801e0801915009fb880240207a000240220d801900800011497b68805a080038f2d837c805c1e63140672083d65b0002c8804e08085db0018ec8004080040702af2480780817a3700077480062b8c480014a21de00004,
  0x7c3f60001208032d1000ab4800c9a89140030084a1830000dc80660801727046508804208dc440022080219500a770802008098830094d0803c03c21800240607700018080069d4bda008010080010709d260800803e23000ea0803afd00082481a20816411001c9880500800175133f588004080021d053f1080180800269006120801e1f11cc000208003470155e0807808331cd000050801208036bb000cec8048481d2c0018023e1c00421aafb800b84a99e801c8020aa8003e49f84c004601bb4000020804cfd03bee480600800655003f34803a64dd7800ce27c39401c808038d700a21c823a0800c6d0174f8801208001c900a54c8022090000005a0802b130c2eec80380dbc64000a080065b11386880380ce03801b602b814011a48f608007c084ff450000c0800c080faab0016f88014b4b18000344b94c800420e8b9c002c,
  0x8d3a24001e22a1a000341cf21800f208161230001c4803608037d5019448807208077cf00031c82101d8c24000c097b7bf00001c802a12cbd8002e04554c000208016ed032e18806a08000d329db9480140804b49002f0c801608001cf080032900fff100120a2a8c0024090f79b000024801e084237f0000a8818c0800359015270829c81f7a803c60c8264003c03e234000611433800400b16d8007208110810020c480780789b4000c080070900317480080966dc0066080582702512080121e3a9c001e080d289000b00800a071a54001a0800eb1001268804603738c0030ce1f8400ba045228004a1f127c010039261c00722bbde000082398d0005e08ea4c0024612ccc009608052c301fc2081ce2b704c0030080074f804d14826406171c0246092159d0000308030651ff0002a0800a8116257c809e,
  0x802c590c0b108072021a14011402c1fc00368c58a8003e08006f70045c4800a1f06f800320804fd9004a9c801c092a0c006e0800115080031d00ef3100180284e0008225a70c0002080011905ddd8804208058c7004754801661b70800300801a170215e880201a6d98000608409d3000544807e0511c000306b31200006274ef4002a080154920030080a2080030500ae44822e327da000c00835c8d0001a083c00809343000260800c0805449004d788046082094b00027c8018021dbc0002cd881800280805b870009d88048081479d0000d8800802b3b800348b0590006c15cc780026080d0850078bc8046089b80000c08502ed0001688096081c4db000294801801da3c00180ba2dc007807068c00f6080122902a000814602f7ec030a080b729000420807408035330032a88028477cd800960803d7b002e14803c020ab40074,
  0x80d0c1002bec8008080059900c104801c967b0c001e031d58001202e22400720801c8101359080060f4cec00ba080708d00bb5080a80c74a0004808001f7bc7c9080360807f31002e14802a0800c91012ed080b408000e9080035b0210490012080d4ab0001748168080657d00039c80360800b1506cdf880380802b13003128805408007610020b0800c052628000a206e740024a2d0140072082260d0008288062080033d09b4f483de080b5af0003f88214142fb0004e02676c006208007cd00e470805208006bb2107bc805608003a100fbc0800ca42748000a0559ec00b608037610036e880c6080cac30002e4807c084055900024c8122080050983f66080100808ca70003c0801408175f30002a8801c08057ef004da0808c08065c501ad988010080004308005150824290018188388003208004c1027bbc802e077ce801be08507cd000104819c080003534a2448006096a29f00001881621c94dc034806c81c002a,
  0x80317302f690809a080010d0205ec832c080034702220481da083cdc70001f081f2082236f00110c800c0800139028fcc801c08035990030248024082203100027c80021966d00030080033d058fd0806a236f94003608007b500beb080180803f3700054080d20801c3d19f584803cc68cf4005a08001bb2eb69080240803ec5004ea8803e95e96c0016086b8000380806b5f014c50804608102df00026481281c686403f00d4b9c002e0c3fa8003c080002b722580804831da300002019c7c003401ebdc00180b2bb40006088998001a042694000a69a500002a84c444004899e7cc001a4306e8003a080124701554c80060d1898001a892bdc0028080001f080007f33d075004810c44c00661a3c2800060806745008bec8014034904005a0818a9d0000a0800a30744c004e65fd90006664df34004e0800067080009d02d3a90006,
  0x985edc003a08456530000c08066080106900b154803821864401a8080dff3002c3481f4080097105acac81a80825dbd0001d4806e0807a270044e0802a084fe6d0000dc81440bf604d000004804c34838400542a2db40056080010f1754f88052080109d009834801e080faed000738801a9a86040064080114502bb3c80ae06b1600006070374003c080061108008690034a5005c08001bb0560a4805808000b30657e4803808dbbb300001c804c2eded4004a26a8a8018a083a69f0003cc80b608017b3017318807804ad58019e13b134025602784000f208009f72c983c810e182fc000600800e8f0c0080800a0800a492d9dbc802a0800a39056c5880120808189000fb48104099a90f000014800a0e56c8002008002d701373880160804adb0006fc8006143ca0001e080020b0326f480020800191100520801001bc0000b608001e702c074809a08007eb012f60804436ed0800103c3c180074,
  0x1c638002c0801b2500b8a0800a080c7f90017c4802408004cd0bfd24800e3919e80088832f98002008001fd00b30880940801d3904a790806203200c03cc0802ce300814c810208007378564f080ea08206710002cc822e0804c1b0047e081ce835564000c080ae9b0005bc803c7f5ee400060976101000028809408002335a9300802a0802065007224806608037f300a920801208003fd011f1c800e30ef60001e0800577002ce4800a0800b5d81861080240801639072d08801869acc800184a69e8002a348f3c001e080029503586880a8080010108004c700dfc9004208000a3080010d09e75504d40801fe70491c481f436b9ec0012080003b0455f0801001c1d0002614c27c001608001510bfda880ae0567cc000e0b188000582e1670006e080d0cd001cfc801e01c048001c1fc08000fe080062b8324ec8088080052f1c6b84802a02d1e000e04cb22000900234400006,
  0x82f38f000060800e0800b5101328c800c08012cd17b6dc805808001673a011c800c0803ee7030e1c80a8081672700042c813208002770d9770810e08062a50026dc808c080bd71000634804c2067b40398080107908049480ee0399a80074100000b08000fb727a51000a19496400240784740002080801d0009d080b40804813014858811a0dd29400900801c2704d68c81a8080386500edb480080618640018082d5e700040c806008005e700544c802208004c10054c08014b8b778003a08016bd14c31c801208005a72f3a008050244be0009a080524300204c801403006400100801f5101cd7c8266917068028608217c003e9be070016608075a100092481340893d250000bc8022080d9f7004ba8802a09d4a3d00000c803803f73c005a08005510be1e0804e09c28c003c59035400100491dc0056d22440007c080ff7100139880ae49cd4c0048080025900a2e480360947d0009c,
  0x1394540096080313900065080340812b570001688050142c88000c0803e8100bd708088087cbdd000180802027d1c0016c08003b908006cd007579003002fb68003e08009a90018ac8054080be8d0006d480040829a4006e03a300002801af7000f20800aab001a74801c358f1400260800097032078800c0800b650223f0809c080085302e4a880287fb49802ccb328500144430928016008004ff76ccf88002080889301489480420800283067cc0802a6b33d400520834dcb000228801e080010722629c8030063ccc01f850b23c00141e406c0012021e90017a08df6550000148016080011508005cb02949100120d1b14000c04085400300803d190070bc80845960f400d4080bbb100400481c82d355c02880887f9d00007c81ae72c318000610227c00240422ac004e047538003e04a36c001c08153a7000c54801a083b100028,
  0x80099b00a42480180800c95002c54801201ed90007e2f449c007888195c0006046c480024080210d056950801e08025b10d6894807808231d9000ab4806c080692f007bc4800c0643fc0018080083f003c048058080bcd500063c800c0205a40056080ad5d009b50800a0397740002080374f00078880843d4210032e028c5c007e0804c7f024b888014975ad001c00800223080052f010351001481534800a2082f44100013c802208036f70487e08006be293c002636fd18005a0808003000964814201a5b0005608082b10010f48018022c0c004e08344dd0001a881140802e390383f08010080109d001050803808002390357a0807c0334f8009c0803d37000a5080de01fee400e40ca224015c6294b400560c1a68008a0800ac1001654816608016ed00250882e20802d1f0007d4806e0810a750007d8802a0bc854002a47746000300800083042e008012,
  0x80909d0012ec800a081313b0006f08012080050b66f744802001ca54003a4b9e880044080092b0032f0801606b00400560800943002098800464a6100044080285b00c69880b808059f500208880060fa8fc002011633c002804b8940008080aaef0003ac80a80805c7d0050ec80d2038198002a080b8eb0006a48058c06c54001453243c004208115f9000538807c0800463024870804a0962bed00001c80fc0806b9f009a1c80a608084a9005d48812c24e4600372b8e8c402f408002f904db8c8108080015d33837c800205ef40002408007552da7f8802235385c001a08005db23e600c01208007cf002b24805a0ac5c01000008801e080277f0013cc80286ea90c0020088269d000064807c123a44003c0803551003aec802c080008b046bac80400801d1b004bcc824075d9d4002a0803b710003c0804a0800af3010b7c80060a96a000a203649400340802831026ea48038,
  0x227198004c0803571004230801259e4f4006208002bd8292b880302d75c800489d47e8001606cf24003e08002f901a530807634a49c009e08002655be118810e0975cc900001480168e19a0003008000ef0800293043bc1005c09d763b0000088048080690d01b3f8802e08006490f8f3481f8080473501095c83328e56380484066240000c080085302410880120893fa9000084801807b60c009e058b3800460801faf01cc14800c3a0fec0026080e8bd000118801e19c24c004e0b55b00066080006d1177cc803a080235905205080320806253000994801808165b5002c8c804602adb00006019c8c003208021a1002c00803608de1a30000348024087d0090000ec802a0800641012278802a08ad1fd00005c801e049918000a1ea7dc004808003d709f6cc80240802f7d024b1c806694803000c8087a1010000e082b808006a3002e10803408066e300025885460db36c002c,
  0xcb22e400120802773005d00803e08022b7002e04800a556ef000200a5c70b000010803a08109c9002cc4803e0800509b8b94080340800dc90bed88804a024eec00a60800313394368801e18083400080800d4f111cc4804e080010100dbb080a803b0c00084081adc10002a88274023a30015824e4e0002a2339cc0022359388004207c26c004a080029314693080b80812491003900818e0236cc00460801b37037b18804e8c5944001a02301800302dbcc8033a080156702ab4c811408000650ecebc80320801069002888801c0fb7f0003043a85000c808002b3043300803408005d103fbb8801a08053f500244c8022026820006c179b98004a9691040010024aa4002608008a5c70d9880602751b8019008007cd00a9c883aa080762100281c800a0800a63032100805c08008e903fc8880183c6f2800400800e3500b718800c038280002c,
  0x8bee0004e07316c0228092654019808046790003bc81d40800a3131a984805408011ef00674c8078080020b03a76c8082482dc0002408003f50061f8802a0804c21017bd480840824679000504804207474800120819a3b0001d4807a08001df03278080400802063017d00801409f028f000008804008004fd07bf18805a02a48c009808014e30528dc812008003ad053d6482da0801813076f80846a9f8ccc001608003ad007080802008003050393408012080045507399c808a08034bb0030f88070080025fb9e5d8800c022890003004b6900078080003508001190da341006e08051b900116c800408149ef0022bc805407be04002a08071fb0005a080184dc73000360749c4003838005c001e043ec8004008017e1005cb8805c2620a000540b3f68016e080742d000d0c8502080146f004f9881fa13a9e4006a01c290002608004cd063ae4804608000c1046d28801ea40b74006c,
  0x805bc900029480203d53bc00d2ad9e8801aa084003100007481cc080030108003b9004fbd00ce372e8000300812fe9000760801c080004f080011510bbe90002b1938c0016735798001a2e156c0084037774001608030bf000f30801808028ed032520800e2affac001c08d8cef00003c800e0800bcf8ef190805808002bd75b100805a08082330001ec801e05aab0006e3827bc006a0539a001fa01d93c063a34cab8008408001615aa05080aa0800e9500107c800c08001a30d3eec806a080035947f9d0807a080071f0f18ec800ac606d8000c04c890000c08001af00c2b88056299b7c006408010c10015cc800c08022030127a4803e0f6fb00006347204003c04a2f40018080fbc50006ec8054082932700007c80160800b1b0028c880de0804045000d44801e030690004e08cc94026a194580001a08004fd1a669c801e01b9d0003672745c0042,
  0x2e620017408002bd13d5f88126301cbc003c83c9ac00320801db300e390806c1c341800dc344d0002d8080026b042d10801e0801aff0060f4801c083e40b000114806811f98c001e02c9f00048d1b84000100807e710050a0800e08020ed0568fc800a080023bce7990804a251ddc00646be38c005a08001bb305d6080a20802b3f04de2c8030082f7a70000cc808654e8d000a8082a7f70000a0819c056f58005008010c100216880b408a8079000020837201d5b401ea08000df012a08803208a3a1d000034800404f3a4004805517c000e93b0f0000a4f1f7c0072059658005408007137e41d0800831cd6000228c55fc003c0802e0d004adc8008230fa400060804df9001168816ccd1d90001208d840900003c801208746bf0000a880360800c25014f7c8020080045d06cf44832a0800aa91bb3388046080075101299c806204a0180076,
  0x8000a301f70480180de624001208000ad569eb080260800cb3023b84802e1d5ab8009c0800209010ef0805c0801e170734988010025308003c08003cb00b0a0802c08012c10015e880103e90880038066c2800300824a8004c080006503c9008002029cfc003c5279d4001c08032d10215c480020803cf7000b18807055aec8010a08007db006a0c835e067db8037a0f51a401ec085d8c300023c80b40fd1d4001c080116304ea5c8026cefce0002a08024f5045ac480940801931000e64800608103c300013880060800e3b1af0f4801e49d310003215124c00040a7918700000c800e304dd8002e08042dd0253d480060800a67001860801208005150046a4801a08035bd00e188814426fa40005e08fe2c001a0439d0002402d7b8001009f1c8003208000d308000e91912ad0034410b8c000209d6551000008804c18000059e5980821c02e9c801d4,
  0x800599cf3654800e0801edd00085080b224d32c0026080098f020120801605e1c400020806241007510801c0800f0708ce68805c0803ba500800081e00800e8702cbc080180267b007f20444c40010080139d002fdc8036080587b002220801e080b0e900069c80025e9e20001e0ec4a4002408001fd00f244800a54094800260808e7f00e38c800c0802fab0062d4801c0800607055e3c800c0209f400020503f000343607c8003cb622f000b426d9180024080092546b1808018214ef000060877dc500012c8072080c8b70002a0800e0800a8b011f8c808208010930654c08018d65cf00030080059522dfd0803008003d70046b0806607290c0054051564002c080385f0120148088080157f0027b480300808261003b0480060801c81002538802c5e9c7000a61238dc002401f3d4004408003550048d48150090571900002c857a0800407172500804ab8c3340004,
  0x800161016cf88054080036d1994d080080826657000320801e043bd4001e5df4a8002204d99400bc4bfb740244080137b002b1481100802d070011a480cc0806d0d000b8c802a0804cfd003098811a374954002e3102a800720802fc3008e2c800208004d50069e0800405dc18002a08042290014dc801e080007f2273888068080524b0065d880900c66c8008e081023d0015cc8072080197902611880120801e9519c3d48012080007103aa70802a080024169935480380822c85000364807e08001cd03f850807c08004eb0049c88056080103d33b35c82da0800d8b493ea883740d06d001ea48c1bc00544fe77400622bdb30003608005116c3fd48012082cd5500010080b2080121f0c6084801e08001a30097e080320c289400b81b327c000608069bb013380800e0811ca7002dc48028040b0c00420801feb00627080140831c850002088004080003b08004cf0d1fa10018080177700a110802a0ffce40078,
  0x809409000230800c0802275003a288030c394e800480800cb30027b8804e123dc4002808028f70956dc850a08007bb15a608803604ec6c01d00818e6300182c8088080013d03a9ec8054bdd8240048080d211000d5c801208019510309f0802c01b81800a6b4f414001a0801139218398800408076db007830805c0257d8003c08034d300082080360804291000bec801808001d30155748018083fb0f0004dc810608021730020e881260ae7740032080033500b48880060800815001de4800425d52c000eb1c77800ba0824433000be48042080147138ef3080963ae49c033c15f934004c0c0aa400a2080033708005db00c211000c038aa80038ce98880016080164f0e9d54800e1a30e000dc17893800d208058a30046a4806828e25c009033d3c400a833070c039c027a6c001c080394d0045cc801243e090003008025d9003ab0800c040f380030,
  0x2a78f00012080621d0015248096080214f0382e0805c131248009cbd7f90004607a01c0072d41b40001a081d07500053c8028321c0c006e080063d15aea0801c0800977002ad8800e08179db000944806001d1040010080041b1f9704801e0800cfb3a3f50801a01b044001608001bb0800359033f31001444b168008e080efc300098480e403c984000621c918005a17199c00020f80c000462101ec00c6afada8003e08d7c1b000014808a2616e801120801e8f006ef483b45bdb14043a0805d13000868801c107160000e0ad884004610a6e80068082efcd000058800a03101400427f0110000808003e5108040803048b2a00016080094301d3ac80780fcf5400060345180042080116f0068348008081f0f10004b4806408021350033e4805c1b17bc005a98ed500028084c7c90002a0800e05615c002a,
  0x8024af0007d880244cbe200060117860000408000e90691f8804a08042d30012c4800c08035ef001c648064127d4c001a0a523000640e4f48017c6914f0028e08010fd01a14c836001a81c012614d848001c0828697000c3080440800751002048802201ae74006e022e0800349ba30000500802f570215608040080843b0007e080060808ed300054c808a080236303fb408026660cc400048bcfd4002408010930021fc805a0800089080010d029311405c0800e2100e8b8801c080065b1d1780800c028c98002403762000060fe61c0008086fbb30000d4801008009c7001a1c804a0d7650014a65cc2c0088080020b05fff4800208001af00ed088064080010f032460802a0800f430539f4803008792230000b4800e0776300094081124f0030a8804e080009d0e831480805faf4c025259e5f8043603096c004a08000df0c59c880d80beac80004,
  0x10f7d0003208ecfc00301534fc0040046044003208012b5017c6880220816903000114802443f77c003808070c701b83c81060801b9d00306080842dbaa800ce39c95c030408005bf096e0480bc080015100c5e481200bd3d4019208002956f821881bc08026590005e080ae0804d59001ae480160282a80066ab6b7c002a028c38002603250400420285b8002802c6b8000c0800ed1053700802008a7a89000040802808009fd0026108050027a700034080074516132880601fd178004e45e094002a08006df021228808a0829c990000e4805c1259e4041431aa34026a08967550000708006080227f0008bc800414e8fc000604afd0000e08231b50008b48046d80348002a053784001e0a1778002408654a90000f080360409a40072080001f080018590a20100f00804067003c6080481c26900048081300008c,
  0x8009fd003aa881b60213d404380808e7500e1ec81d437d4bc001c027a8c001e08013c30019e0800c047bf8004e08002a1057b4c808608003fb044ae0803408000ef01f668803c0a98c00024255cd800300881ebf000138802001a3d8000a08003f1010fa4800e0802f41001e5880464323fc018211e5b800d208002230102ac80346fcb7c000818fc04000a0800fe94e3978805404bcc00018086e05300003080060238ec000e077008002a0800a3932a67c8046089de1f000078806c435450044c080038b0c7f48832208018a709cb9480200800a970070c4801e173c6800d20805d3d01478c801683ddc8002c0805197007910807208000b3185bcc802a29a538001008002a501e078809003d218003c8d17400006081702d0006cc80540c07d4001a086bb130001188012080046928831c8010388854002408013f908811c801408008590a1f5480ca,
  0x524558003a7cdd3c02060342c800a698667c004a0801241001c78800c0827be700014080de5b813400d00800061080019102a8dd017c0800ffd00f53c8054a06f6c001e080023b08006650082b9002408003011b56c081a8042ed00012080085d30264c8030021f840078080094300201c80180800f5b0028ec801208008cb289b488024080089b7637a0807266fdbc005c08bf7c7000044805a5f303000c4132c4803d8027e280114080035f00b310805c08044170139b880060229cc00487869dc00480909169000034802e12b31000320818bf30000ec80540801ec7024f3480a80800233030f5c80e8d91f0400920947200096693a4c006025964c001208026ef023510801008000df01323080020966f4001805bffc002808802a9000054801a124378005408013d900c830802ec149040048080217d0e6004806c080004f02f10c801808000e3080010f0f966d0122,
  0x4061803cc0781900004052c08001801b6a80018080050306fbe880120c9edc006608000490e0fe8805c0b65c0006a085854005a4b7698001e196a7c003e0800013400000802a08051a700091c80c6080042d1f8b60800617897c002a080424301dec080466b1ad4000c1907c400780c0a5c0048083082d0006e480180800d2d0036e4807e0800871004a7080420840b2b0000b4804a7f7668001c08087c50016e0801408020b9054488800a08018550bb53c808003e83c0082080360701932081b008004c101218084c4084db800341589d000d208294670000fc804215c8b80090080491f0298c8803808001e70246f8800c056e40002474de08000a08008530b0754812e0814f45000b68803418ab60001a080112d17e5dc803622ea00009c1cd91800240802b4f000b808028080103d00d530804e01ca1c001a080531d0006a08054,
  0x8026ad007c68801e5140d4001e087cf7b0000308018080d0bd00024080980307f0001808000b50548e0801208008e906e38c8016044970001a18417400121bd3a8002208016151011cc801a13e7c0002404fdc8006a080089b45d0448012054480007a0ad85400160800fd124e9a0807808001cd0c4f5080500807e2b000c10840c486ac805660476e40078080012502722c800408329a500006c8024080017f0af62c802a084b52f00010880120800d2b1de7dc800207fe700028080138701cce08042080060d035b4480142f03fc00060c7828004208023b10247fc801208001eb00a880804004f500009c083c1970006a8800608376550004a48014520d0c0018184d5c000a080038b153810803801a620000acf4f140006b205c000200800bcf03e980802e58f56c00180800a93079bfc804e0801fa50007088078080a4ff0007f8800e057cbc0432,
  0x816bb9000b2c80820f05280044080c88d000d10800a02b74c003e080204d001540800c08017b3000d28863c08090230008b0809608038d70120a480640d062c000c28dafc000208293c30008e0805808000a7029a90801802c1c0003c03bf280032080017501b67c8012080094d01e2c0803a0802309049c14803208029f3037b68809a080ea71005f7c801401a2c400060f1400003620d1640064080a8050003cc807e0800bb703d590800e0f87c4002e08013d900ccd880120802cef00cdd48024080135d021924801a08005c902f698801e08cdac0130080139f00216c8012d53cd8007e08001c900e4b4839c0a40ac001a0375b004e651673400240818fc007e03de80007608005c90042fc802408059e300b4cc800c03753c00365f2bd8002c076bd0000c08028070022d880040210f0003005abd0000c0800223599f5880320800d3f017bfc8046,
  0x5ca78800223ae2dc0018080013702fb8c802c080041903e854808e01b57000180801b650285c08050daf5a00034085100100025880320801afb000dac802a864c80001e452b34001608010fd0073388024027510006c08b8e2b0000a8802a14319c000c080e52500087c80020880159000038805408008530511a080100800427d8a8c0803208011fb07c6c4801808005f331eca480d608000f15b3f80802610000253142b4819008076c300120c812c081064500021c85f00802d6500143c800c08001fd080047f00881d000caff894003002bd14003a1a3bc8000c08018c7094bc080440802e97016e688118080006108000831f28b900180807b8b0116288032019ae4001e43c418003c0800049050fc0805e080202700818480240862ff90000fc803802d154003c2703bc0072022490002201e804005ad73f88004208006ad038214801446d62c00129e5df8008216eb340224,
  0x4d9c08002207320c006e30096800040323100020bebe30001c58f6680014080413f00c79080be070a340012080041b2b17908090258330005a08001b7009f6c805a08013ff0067f8800e45a5a40018059644006608002e71052b082b6423804001404d5b4028208dd8800464e2ab40002080577d0012b8800a080bee5002a9c83a207209001b80f0e800010080107b04d2208024b9cc28001a08000250fc10c802a08045bb02b6f080340800a9f5c9868801e0af38c00180801f850066548014080a04f002dc4800a04638000b6676664001c08023e30008dc802c082d3590005848012080446f0056e0805e7b1dac000e10000e512ecc8801e0802e0706f0c4801614a5a0000c08110f50004c88038043138004610ff5c002a5241a803c8080045d25c9d8801e0800581a6018c854c0830cc500030480400800f43003cfc803e,
  0x800a990031588028080166d25a8f8805656656c00b8080094903179480440801b6501f69c803c02a8cc004c0804ea1004eb4800c5452a4019e5ab25000ea080006d08003cb06cd5d001a080d5c1000358809cc1a2f000b215bf7c002450efd400aa08279d70000d08018027500003c0f6d58005a14bd3c03c402fc7c003e1fc190008a677b9c0010080398b001aac8060080024b05c58c80aa0472a800a6107d5400623ae1d800ca097f2c0230088159500006480220805579000840801a0800b6f003d7c8064089107500003c800c678bac005608006df0045808004089b567000048806c080062304db20803e304f0c00460be158003008003fd003f488066080122300786c805009f3ec003c85b5e4010e080013d00b908847a2319f40046080032b0236288128080ef45003a5880240807a2d013060802a0800ffb0a54fc801009ba24001a,
  0x5c910030c08b9c45000018802408001fd00d470800e7a110400120800fd10e7a90808e08069b500080480060800a8504b558801408000c101a1208114523508004209383bf00001480040824dcd000edc803208043c70013e880300b1c34900000880341b96c000380801f850034d080182aad6001120800ed503630c807a0e4ae800d2080079d080444825c080201d005ebc8024080024b0e34cc8032080b8d5006b8080040804e0b0003d88026080f2b900013c801c080061f00855c801208b9efd0000308038530ba00040521ee0000e4778bc01141112bc00ae3c25c002fa082888f00038c816e0801cc90138d0808a080098903f56c806406f21c002008017e900a76c806410e92400500800f432d5f8c802808008510a0794801e01cf20000c08008ad0111a880620800257080037100a7e50034080098f00d914806c084e03500012c82b20801625036ba0804e029fc4007209756000e6cb0ef40066,
  0x80134900f43c80420801181272450801e0800511008b24801e080015d2af148805e06daac00126208f8002a1000047038de4801e0803bc30277c8815c080205f01a7f0801a080070945f514800c2681bc002208987550000c080a4220f78007c04878000d402ddd80300580a18008e0803cb504afac802c4062ec000a080114717e650805c08027b3000938802a080df87000ea480340809a7500078c8026081cab3001cd08016afce2403380ab9740144080279d004324804208001c98ee868800408014b7029be0802a08001fd05baac8042080095953c2f88080386b58006a9c4a04004e080be210001c8801e08077710159248044080cb7100024480547b36a4003a084a77d000048800c08086d700ebe08018080029500a9508038080003d0b4b00809608090950003ec81120804c21005430801e0800f6b067f8c80680816bcb0001248070080044f0bf7248068080be5d00073481720801a2f08e0b080720504e4010e,
  0x9c4278001e08025f9007cd4802c0803103000e8c80360803a87018ce8800c0833be70006108012320f24007608001a314730080200800eef029b40808e0846a5100006c8024709a040008663a0c007c0d380c008005c74c00b288c41005b80800595080068500648101d4080a10b002d788020080becf0006c8802a248c44003c06cd1c006008017b300968c800c2a008c005acc4c40000c0800be13f3b98803a2e34f4003e0c0278015c0812fc1000b8080060806dc10014fc802e088bffd0001088018080031306a938802adaaad40012110a900014080023b126ed88070081f069000078801e080c8db0001a48014118924001208021130b012080880800ae50bbb30803c028ff800a4030010009a0809ce900060c806c080025f0800419009b6502060812077000788806039dfb802ac97ad2001f616b08401f206d410005414faa8001a08001f30800287007aa50060,
  0x8cd41d000030805a080059500d1948002175fe8006473fb90009008036e90118b0800626532c000eb664b8007299565c01ec080189d0035fc81c0080012500d4dc814c14387c002206a7d0000608005b300909c80d208004a3045f60802a0200f4000631be400036083647900063c80e4080003d0eb2e4804808156400329bb1c8001c02d1e0006c023958002008001eb0156588054083112f0000e0815a05a6cc00b60c110000063a2034001e26c7c800367ed3c4006c051c34068408024dd01957480040800971004194802a0878161000030804e0861bc1000144800208019b1067fd0808a5ff7a40006085e0a9000110807c08033a3020898802a2712240060080049d1124ac80200bc090d0000048016045648001e081c03700039c8092d793f8001248d8bc00240805a110032ec803a747a38002aa8a914010e,
  0x95c9dc0068098c54005408169cf00221c80060800557008e488040239dd800360800c9500543c82060802329003e3080340829c80008104438000c08994090000408006c840bc001e0800e3b0375988040080030173d658800c08003fd2eede080da83e6fc056a0a2ee5f00000880ba0809017000a6c801008099e500e9348054080727f00126c8042d579380012081675d0001148054060b7c0024723c0c001a0807b9b000430800456a9d8005008000c7080058103e7c9011a080305500463c805208035d5020250802631e05c00042b224c006c04308c001a080f7d3000f108130129db000bc08002cf00660880a8080289f002ed883c6080997d00217c834e1e136000040800665052f3880240800679010b308002085acef0001c48046080008b08001b7024b41003c08000e302fce8800c4fa0700026510a0c0034080260b00222c8008019c0400e435ec2400281d6eec0012,
  0x869afd00005880040823cab000540803608112b70003e4805a0801c4b009de080a808022e1008bb080a408007cd00b4e8801c08012df004590801e080594b007cbc801208010f10834f08014080033d0044988012080232700136c804601bca8007a099c14009a08010a31bd17080680a73e001b4080366b0278b880ba080156502a6fc81700878ba10000c482a4b9502c006e0801b3b0647c0801265425c00940800ac1002c4c803608075f50027a88062083d34f00022c8046081f5e3000768804e17e7c4007839498c006e0fee7000120802807003644800c0819f330002bc800403d1ac001e0800047080009d8ef83100620c7084002407affc012408002e30371f482128b008800400801e1700583880420806d0d006414808a0800cf7001d40825434a90801f008001b1014f28819e0296ac000e0668e0004008072550046e080420825e4300087c800e08001a3080026901894100060865b1300022c801051f8640024,
  0x3091c00720800869008f008004c803880066322f44004e080204d0049b080ce080428300c5a4803a021d8000800820ab3000280804e049504012408003015563ec81ee01a240009a08014d50bb41c801436159400186773a4003a10a7c0021e075c34041808039a701a07c80120800a9739d71080200800fd90da930809a0a8e4c00240800061080059502ccf5000e08003d163f0588004080386f003e108060080026b77f130800801cb8000d2082951b0000ac804c37ef3c00186224f4006e0adbde9000008809c080402b002c00805a4116dc002802a624000c284a9c00120255c0006008086e90006008032111b6c005a02dff80004080032b00606080500e1ec0001e08129d300011c81f00800eb700458480420833c950005a080e08589e000420800a6706593c8552b1323800d20eb3f4000a080003d088b0080481127700014,
  0x803be3000694800c080013d3641748034080006707115480266366b8000a06c084012e05e6580318b304c8004203b614001208003fb04d7e082f4080016f26c55882ac08127010005e080480e0a10001c0a0a88000c030840003c08000972789b880540810ae9002e2080783f94b000180808cab000480802a080335f00542480180803d6f003a748008082334b00025c802a0805beb01dcd8800408092c30018f080020800551238f34801e08024d70914b080160803853041b14807e0587e8002408c5821000060809608052bb0016148074085585500026c80160ab1e0006c08024170c217880120801b73036e64805412d1dc001e07a7c0003c080450500238880fc0800a810af590811c9241d800cc08000fb080033d02fc8101aa0893d6700007c80c401e39c0062026620025626334c003002ac8400380efb4c0058029d540080080080f6b9554805e08004c7006318810a,
  0x98574027e0801223013240800a528f3c03de080014b014370802a428904008a2445780008068878006408013690081f08036080038f01137c811617fcc800480801e3d01eb48800c862610009008010a500413080069ab9bc00760807d8d00d968800c0800745034a4080d8034710002a0800aa9002a0c802a2b36c800c2080e08f00430c802e0801db3000c4880180dd5c8007a0818103000154805e9318d80014080fabd00058080ee08033250011ac806e35ecb8004842caa8009c01c70000040810003000588804408096fb0003d081962475e4018808005ab0cae2c80640801ead0e748c82f60800503008380817e5fcb5c015e08004cd01484880042c7b400012080026b005b4480560801ea102c2708004034ae800a80806e45000258800808451ed000158805e08000bf08001c926fa9d003c08025cf0090cc80482102f4004a1c0510000a08035ef06d65c8014,
  0x2e3e0003e080061f007724802a080051b01cc10804208082810110748042034fe803420305e400de0843b73000208819008420fb000078804e080020b0091d480060800f31334ec0800608adcdb00003c805408007e104794c804e47c1f000e60800aed0507f4833a823fb0001e080060d4611fc800c080007f08000d3021265003c074694004a0a0210001e0858c630001848022080031300531080063b8014003008045a3005acc80240803dab002f4c800202b40800ae0bc08e10000048006080079d02ec7080300200f0002e08011692f396480621f79f002280806c67002f2080f00800a9300850080f01aa3e0004008004c70c7f20809c18e448002413f9200008080c8e3000770801e0821d8d0000a48052080015d080031d05415100360814741000e048062021d0000242c73c800ea0802287017f74803408a8bf900006c80060801e6d15351080440801945017078801e0cd51c007c080f1d5000c54803c,
  0xbb6668000e01aa340028099787b00000c80207376ec00060802f2904b050803c33afb80048080b4f70001a88052019b8400140af4cc005e042780002c0dd7f802444083600020080078b01ef20812a080704f00140481021de3680050083047f000488800c0802803005710803a2bdb4400aa085cc1b0001b8802a0800a573367dc807e08002a501cec8800a08000bf01b8ac804a11eb5000480257000082158e8c0126080c56b00549080020804d3300896c80ca080058f0039488008081bfb90002a880360b7184007e08004a91118e0801839a51000ee263c0400b40800a3901f56c83b60640c000a20802beb004f6c806c0fd3c4001c080003508000f1753e4d004a080a135002fc8806a08004e100b8ec8062080676f0005c0800a0800397239e44800c75966c000c080588d00dbb480c6080c091000ff080140386a8004608047cb00056480084934e40046,
  0x80752500300c80368981e8009008040df01b6d880b608024d90e3a4480284f545c00c8060644029e080021d02724080020801e95000e6c833a08ae305000018804a0801a23002b9c80420802af10055d080841c7de8000c08011630c38b0802e08006cd34338c804a080443f01b460809608023c5075cdc809c1ab48400040271a4002a0803599066420801a080009d019834804039234c006073ac9400c60827c050000608056783a3c0042083a2d3000050804602619c002a0803541048e7080120a9e8400ae082d32b000630845c080028101c36880902637d8005a02c64c00060c93d800c0080431f0005e88044025a30006408000c108000f10a4ad9028e08032ed04a52c80080819c45000cc480240e4604002a60b9e0007c0804e2b006378805001e65800180801aa7000aa8800a3de864003208000df274420806608019db077eac8016089b3e7000018844c081033900047080c4,
  0x8085b7008268801802d378007e0815fa700257480aa080159121b4088036594d64002808530e900005480aa2d5c480058080028300dae880de08003c701133481281e8c5400f615ae200006080da8d0006a48028080147501a16c801408021b300bc848004b575a4003c08004c716863c8018367314009608084ef001440800208018c118a81c8048080114539707c821a0823fdb000168800e036734007e0800de700d1608004080120d00ba788030094bff10000188038209728003c080035505977083ca02c964003e028a0000160800b1b04584c800832549c00960800277a4d3c8809a31e05400c60800abdae7638801208119a7000384801821974400562e65f8005a080d3750008fc80900809355000364812a080cf89000390801e3e1c6c003ea26628001267553c0016087cae30000488042057a44007a08062d5021a10808e0801c2718404480089b546c0058,
  0x1c42c00012080132d0f409c802208ede8001a0802b97000dac819805cbf400640802419015ffc805408012d1009c24804408062ff01b7c4801812f97c003608276b50001a080041447980002080844f0002fc800a0800443200f40800e0800d79008834802e08051070218e88008102608001e080af7f000194804806f44c004c080098f01368c805c0800185088c7c80761120b000980802a1304e680800c07dff80096080259f0006948036080d433002510801e080066511660c80fc32d8a40040080136900d5b480e03b08cc02f40720f40132256430006ca40708001008050710164e8801e0802e3300a524803608071c30023d080187b0e40004e0857f0500030c813a08013eb136810834601a46c002403fef4002435dd5c00080804423000c04800a585690002409d158004a0375d4005809d4f4003e747748005a127814002e,
  0x80139f0051fc80120800b15184ea880200b6a2800520800175026e5c800608000c1080040702e9c900a408009eb00ad30805ed9799400c2081744f00085080d008018370356108030182af0014a08018c7002bec812e08463b70000a085760802a1d0011ec80063357f8000a12ebbc00082270d4000c080094900b7ec80fa01b3d800900802b31021c1880423c03e4002c08068ed000994802413409c001c051474000c19d13c004e0813405000e2880080800f5b2706c880580806e75000228809008000df036d68801a720dac00ac0b609400023371f800526d959c001a08001f31e974080960804a7d006b6c8016080397d007cc880b0080215901b59880040800185152d00801208011ef004fec80680edbe400a64680c0003c320d480002282b3c002aa6b5f0008a084ef1f0002848286029d90049208330fb0005f4812c24fd2c000c0801b37003624803e,
  0x8008cb00d888800c1eb3b0000a08cf6400f20bf09800840800b89002770801843fea0008e05b6bc00780dcadc002a0802e8500198080020243940018150fd4010029c694037421ce5c0226082608018808001f702da788070080052f260658800c080025901fa7080060802e9700594c80260801597009a488022141cb4000202fe10001811ca4000402be24000bc145d98004e0800101080042502860d000ac2b96800740f4ed000100801a510087f08066147c8400842362bc003c17d1a400300803ab703afec800c080394d000d8c80c808059f5013064806008002770a328c82dc08003f500db9481b01d2f8401da080ba7f001bb0812408005bf0a1fb881880800943005be880165445b40038080048b9d3bf48016080a72d0002708066998d540008259ed4000601f22800041000043080004f0e982100380809cf1004df08022,
  0x80004903c4b0800e0804643001474800671a728003c141310006c95c0f8000404df70003808020ab001280807e60b7d400ae,
]

theorem S0 : RSFrame.seg 52065067000000 52065067997884 0x410504104110545155045154145141515515154515145145555544111155515155145155545145555555555555545544155155155145155055555545545545155145555155555555555155545555145555555555145555555545555555155555555555545555545545555555145145145555555155155545555555145155545555555155555145555155555555545555555555555555555545155555555555555505545555555555155555545555555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555155554555555555555155555555555555555545555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555545555555555555555555555155555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065066991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52065067000000 52065068000000 52065067997884 0x410504104110545155045154145141515515154515145145555544111155515155145155545145555555555555545544155155155145155055555545545545155145555155555555555155545555145555555555145555555545555555155555555555545555545545555555145145145555555155155545555555145155545555555155555145555155555555545555555555555555555545155555555555555505545555555555155555545555555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555155554555555555555155555555555555555545555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555545555555555555555555555155555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065067 * 1000000 ≤ n → n < 52065068 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065067000000 52065066991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065067 <= b) (hhi : b < 52065068) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065067 52065068 RSData.cov b hb hlo hhi
