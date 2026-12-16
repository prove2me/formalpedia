-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999740
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:52.963727+00:00
-- url     : https://prove2.me/submissions/dbdad234-3bf9-4457-aaa1-0ad8700ace6e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999740. Every even n in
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
  0x2cdf000262be01c003a0808f450001b0800611d93c00a401af44002e08004cd01df4080501d5ee00046732e4c000e08003fd1588488036080183b003ddc806a0807d0900094880180800a7f230808804408012d105cf808160220bc0000c080002b08004091fa2c9001a08c11b9000014801e084d28003a0833dd500015c807a08000650800481052851000c0800251006f0886ac030de001520812b3b0011b4802809e67c008ca6a2f4000690acd80024080e7670014008018080c623007250801c0800907022c08800813f08800700801093000f18803008005a7031128805a08000e3080018d01a9dd00020800407004e50802808080db009e40800608001cf0eb77c80240802e0301ac7c80e407b774009c08010730010d4800c0802f75034b0c8072903e1000320800ddb09f7348036080f563000da08004498dc8003c02f820001e581db4005c0804f8100032c801c1f7f0400803341a415be,
  0x80001108000e5466201001843821000500800449014770804049353000ba08013810aaed480a20849f5d000258804e08000a314b5248138080012501979485d00800265022e24803e602e300012080a855001c248016080006b167880800c1b8688009c2c6c1000141137e80066080017f00b3ec800c087b15700011c805a0a4930002408001a303c658807208ddadf00001c81ec081a9c9000574805408002f525b10c80340816bf1000f3c800c0800b2371654480066244c8002c0801cc90220a0804608080ad00114c807e08af9b1000048803e1f2a3400d208018e5263d38817401e650007608006fd00acbc800e02bcd8007208ab3c00280757440018080085305c5d480606b43e4011a73b810004a0800aed093c2c83f0ca3ffc0010083c0b5000414802a7784b8007871842800260832269000254804608185f5000240803c634c9800660800f7f0376a480300e0f7c0036,
  0x537d8c001e3345a8007406f730000c0801b470111e88016104124008c04263400a8080082922b58c8070180b7c003c080051101284c803e0470f000b20800025154aac80080d94a4001c081dc350000cc801803cdec00740822e73000a7c80340802e2505616c813e08000951a143880382f36d8002808000ef08001a30105d9001a0800d1300710c803c0a211b9000014803408201950016d4804e01c09803a408004cd01205081cc2dfee8005608004270471d4800408365b30002048008080943f001e8c801e0828fcf000118803473e5700078080b015002be0808c058dd8003402e1a000d81eeb5000203a4a700150023c500180177e3000240801c3300c778802408002c517db008036080f595005c74804808ea68b000014802891797c001e081dae90000788048080245f118b78808a080001708002e71e2bd500360808eaf00d6088056080035b55d534805a08009255b3bc88004,
  0x2ecf000cc04f108018c0801e0b000ec0804208001c9892c7c801c080576100bf4c800e08064c1001378801003ab48000c08d8100002080203304cf2480966acd8000a2080205100467c800a4add38003c080a4c300033080626490dc000a4e7818001e084cff10001d48006089ed5f000030801e08003fb00423c8024074ebc0008081fa690007c480f019270c02380817b390002948002097588006408024c506ace0803c7fc1e800440281e0014202384400128dd3f800787099c800360cbf04020409e73c02480807a1100124c8030022fcc0052080009d032c408008185ff000062a78ec016c0387cc0056d4eba001aa023b3c012c1b617c008203123000260803f8b003f4c80d20800043080008b26c201001208017e10099ac8004080271907398c801e03aa880024080015d354b7080c008000c7080013301a851001e,
  0x803173020a1080342ab98800324795e400d608021b508f8088006080008308f25c8026089154d00002080580801999039210802608010910039c48034082c10b000654802c08002b325f50480420cbb60000408005c900817880960ff77400440811da100029c820e940d5801dc080dff1000a7080c40853149000168803026f41800cc080003b0800061045ed100300800dd56081f08020696370002402336800c40737a0037408f34390000688048080079d043328801e08012cd1afd74800a08001fd0cd2a8802c08001b7170440806c1caf08009407044000e0080218503f400808a0f185c006408021350781ec812844944c00160800a81a76868803c08012bf020df080320803e6300067c801208005b339d9a8805e0800b8913db74800c10bc3c008c08565af0002b4804002406c02360800e8f637790816c08017630010f8803c080a27d001f808006081fdf90011ac80243b07cc00540800dcd1e4ddc828a,
  0x13fc0800920800c416cefb480100f2904004a08087c5000c10806c0801a3f09ce1881f6031ddc00f60802f0b035e808026518044000c08001cf2590048046080de830002d0806e0801b2f02a56c84a80803217014f348066052758004e047bd40050021704007608031ff0004b080080747a0002a023c44008a07b83800540805c39019850800a01a454005007081c001c08004cf8c35d4803c0a599c001e0852f810002d080780800bc310c5c080860800241007c548030094eb0b00002c8024080128f2061f4802803939c00203d73cc00520800dc70098888038080022300f5f880f40803e29018780805a0801981009da48042c10d58002a08000970427d4802008174550000f4802a01b0a0013008003550048008060081396900324082f408070750064c8815e6a645400be08015d7001860813e0800115080062300f715001a484af0018c0919d31000028806c080004308002ab17ac810108,
  0x80006108005bf0441b506140800a7f6a2e848012095ae8002e06855c0074708e840006032bb800220ecdcc000e080013d9a7a9880226d36740006080015108002a500f019001809bf8800260800373021dcc8048afe5a4007827d91c0262027a08000c0800cb30c9510801a08043cf001f0480780a639c001e0879b7d00005080280802cb708f34080180800481389490800635f0ac00441043b400220801aa70010c880440800883072fb080ee1016f400de0800ed1002b988014080e33b0005f08046213b1c000e080e3290021588042080013901ab1c80280801f1b02001c849a023540000608f1040060080019100f85c8112602af000060800d8d002a6c800c159c9c00660898200074050d980004128370004456f1e8007e0803d6f064b5c803608001a501da80801008029bf0073e0807e8ce7dc002c080139f0012ec807058b3e40012,
  0x1d8d400e60801ec5001178800a08043ed015474803c8f673c00a4080065b00655c806002d074017e084152500043881e204e04401ba080065301530080309253200026726d0c00fa0745e001b00820027000900802a082b29700017480ea25d748004a0803daf001db4802436579400960c3bb000660804ac301fedc805a080c0d30039d0802808001372553008066024bdc00380812f3500068c809c026644006a079338023a080f5470016bc8198080e00500546c8174089abe90000b4800e08022250921108030052130001e080012508001eb0cc2ed00420ef9f0001e080006703b01481a8480ad40078093c3d900000c80022b285000100801b310e47508068080008b080009d0977810006080025901f66c804e0800b152a30b8802a08077e1007d8c805e0536e800a4d1f980002a08007450026fc807626a240001a08252e500019c80280809f77002ba4801ab07e08003a,
  0x12743400262c1cb0003a08002593521f4803e08047fb006760808801cb9000980802c2f003b60801e042cac02101ffb1402d4036c0c0006080475d004530805a080052902d33c807e2a0ae000140800e350192888004105e70008408e2d8000210ec04000cb1d7ec00040801a2f013e248018081ebcb000b1c801e9ef178000c08001b1c1e00080da0805c87013c948028080a309001fbc811401f704018808008690031c481ec63b4d40012080018d0b4c0883ea0802f6f02084c812c08004cd0721f4812c08122f90009d48006081a75b000da88016084f0af00003c80080818fad00019c801608001b70220b0803085a3d0007808001a301c38080600462c0000e080dab3000d7c8028079fbc002a08000c7017700801e08000ad028bcc80080840a4001604729800480a7178002a08000619a0a7c807208050b701c7408054064bd8001a09b4640028,
  0x8000a702727c8012ab9288001e080abc1000f8480480e03940012081669f002ad8800e15757c004e3321b000160ea9240014084743b00005c80160800e5900b550802c0801115004e8880ae081006f0002a4802427b09c000a080028303d5008066080001f08004252aa65d001405008c000a0806bef007e18800c074a6001143dde38000605441406cc21e91c01b6bd80b80026d931a4000c19f114000608004cd069b7880a2080033d035da48018325054002e0e0538001e0800829014ab4800c0800e3b683ed480303f168c004a02efa000460801d710de144801e0800e8703d5a8804a080f4df00078480c00800ad90259548018a7333c004c084270d00003c805c0842a0700004c80580609b4003c08005990030848158023444002e75ae9000c25a98cc02ac080006504dfa4802e182e0800143e3330000608000d302b7b48004,
  0x258f80042199d7400180801e0b00089c801608392800260ba56c002a0805d6700156880820800e270021fc80325e3210005208001bb015864817c0800c83006e2c800a0214e00026080353b03eb0c8004080026b005f7c800e0810f51003e908010085ec55000030808a0c5d6c00c00800de55edeec816e085c41f0001e0808a0be4f40086026a4001ec08180130000f8827c0813537000370826acf82ac00481c71f4000a0801a171cab38801e080041905af3c801208003b30889388014397210007e10d02c000a08001cf0bfa60806043ab20000e11643400300c3f0f7000004800a0803413036c30803008003fb008d9080440e99980042081212b0004fc805e0801505014298802a15bc4c001208000e908000ef0798f1002021e030000408341e90000a8828a0800bcf0bf774804e08deb530000388552036b6c00a808020e701ec7c803002083c005883073c000c,
  0x800bfb0927cc804a2c8bb0000c18500801080fa9e8003408162df000960808405dee800aa0800283861b3c80a2080240b0377c080040962e8005c0800407020f80801e1a96cc008e0800617131088807408002bd009340809a08039010098dc82781b9704003c1dda3c06220803c0d000420802c08000975cc348800a0800b990059f4802008004d5436e1c80280d410c002a08000ad0800199023671009c0801981077118800e081943b000524803a0435a8002088f4f8008808033fd04a8c8800202510c005a36efc0002244ab1c002c70c01c0054196c6c0118d1e914007e0905f25000030800211542c005809f29d300000c80026531c80064080027703d1d080480800683003240800208004691583d480066ce990001e045a4c002208001bb08001e70d75b10422081686d0003f483760823bcd000300805c061b98003c081259900023080040801607004e788068,
  0x3d2c0000800805ed901670082a029c840015408006f7170688804a06320c001c0dbd2c00120802fb309742880720a3f2c003c080055d0038dc816808012fd006384827e080094f004d00802a021a3c005e080802100207080542c6da800620807b71009d1c8012082573f00062080c0047c200054070678001c03b40000060800a99002fac802408000ef0be5cc802c024f1400286d215c002408003fd00ca2c800ec315a000f6cf419c00240808b070008d4801808084ef00070c802408002dd645014812033dd74002208e2123000030812c020a4802100810b89000258800cd69da0008c2e0208001c058a70003208094e70049fc836a08078d3008c8880f80806e89000418811e080064d00240c811a0244c8002c09661930000208090086bcdb000080802206a434001e046e00000c0957d8000e08001fd018f94802a0913233000028803a,
  0x8027ef02f6c0801208001f700b2e4822608005fb0028b0802ac65124002a08001e725b378803e36727401ae0805e2100411080ce080111500229c800c080276b003fdc805a08428a5000178803cb159500118a56e400032080a02100067480121c0e0800362827fc001e08002cf439490802208449f90003cc80fc1b077400140516940046080016f0373208018080038f0dccb0801aaec0a400221ab0c8004408020690814f0803029a590000c081db15000ad8802a033d840166080150b0a8df886320800c0b025dec800c0800b3f03247480ee3fbd0000e0080008b08001af035ec10010642d20002a08009d9008124802c1ba154002208000c708001071a091100a2038a54001e08018eb00d1108014073d48000c08f85f10000108030080098f2dd75080166e60ac00205a78ec003096f0bc000c080b7cb0004fc8024715d2c00a20867753000160805a05e2ec0076,
  0x80b39300146080121611c4002a8b6088000c080265902fd708012025da400100800a8b20856c801e0800ec300123080c802de0000ac8fb8a800e4080003d08000e9055021002a39d104006e08001f705d070800a01b06c001e0ad1600014c66128000c08080ab014860800c080013302f25880183e6218000c08004550152c08012082814000c094c9e9000014800c08016d3000a6c8024080bf8d000e448016080002508000b3121b79000e08028970006bc804c08145450005dc8144081debd00129c80cc08076690086dc801408001910340648016080020b0d40d0806808072e3000200800608065c50013c4808408004e109548c805a0616b8002a08012d10060c480420802e0103bba080ae026ef400ee0802e6f0680588024d3fda00024080028708002a5007ab900601b0af800fe0802e97000f34815455a39400d8080008b080021d0c7bb500142d29cc00660840c21000350803c0800359004378800605f5f40066,
  0x8016e50eec308010081428b0003f08006080079f3f76a48018356bbc003808006f737a62c801c0801c2b007ee480484cf5cc00d4b3797400d8080320900c7b481f691c2d8012008000fb08002ab04987901bc080031d00a020829408ee780002080738d010f648006074108001861f928002407cd30001208040310088948006234d40001c081d95d000798835a080551b01395c802a08038d7001f80800c0800455008dd880140c0ec0000a08031f70883bc80140802a83003be480300800b0302dfac80d2080003b07870080120881d51000064803c0809311001ff4802a548830006c0800c110037288096060bbc0058082b8370000848036080016f00ed9080202e4cb0001808000112b7680800408033eb05785880060801183174804804808000650aa0dc80020802a8b01c7a8800a08ab3eb00006c8174087e037000114800e13a840002205711406d21f0578009808001a508001df020ff9007208298c300098c8012,
  0x370aa00078080009508001850609f10156054e6403960d2078000e298534029a080169f000f28801e3f189400341a7fe400440800aa9007d3c8012086e4d700008880420800d1f021614803c09c54400dc082fde90000fc8054be433400360847dc100039080560823d5900108480220800139040980807408040bd002458800a080d117000d44800c08018b900c42c8008aea8a40024149e9c018c080006508001f323620d002a1455b80024080028d0800313008da1001620b854002a0801d711412a0800c08002ef014ef88014080011508001190947e1003608003fb01ba348034080329f07e4148086083dccd0005c0804008036590006c08290817de0018a04200c03c60801459145f80818e08005d1180d84806008006491c720c80460800d8d0010c880500805579002408802408003ad0054d0807c08014e30179e880025a5cbc0028080015100b34c800897ee2c000c09e624b00001480941b5784002c1b3ecc0006,
  0x8020ab00276c8006084760f0000f080b4032c58006e0c718c002a0a49f8001218b794001c080496d001aac800c08100fd00012c80a2084e7e50000608014080a1e3005468802e13434c000c0802c230027248018086d2190000fc8012080008b36c21080325b798c001c29c99400da08b2c33000020806009fca00030629f00000a08014bd00d47c803c08033cb01cac4804e0840cff00007882d008004a92e6b48803008012fd3ad178809c5c5320030202336c00a80805fd50020d482b808029d50842548054080d94300040c800a08001eb0800265034861002606be0400a040b7bc004e0520680014098b30000c5730c8001608023e30022a4809c080074f1385f4804205db70003208002f51f11948054085d93b0002a480482de86c003a08000c70800119148741003e100003b0800061140add00169b5ab8013e0928e0900003c80c80802363000fdc80227ce468003239b1ac00e2,
  0xccee0001e0433fc001012a7dc000e0801d891412a8811e08003d10ab32480268058a0001e797c5400280c25bc000e0538a801b008000a7b85418845001d9a8006a01ff140018080c3cb007df48018167694010408daf6300005c80248ae57c00540567ec01060800d03116880805003896000ba0810d1b0003ac80be080ed11000e1080320800443019f3c8016080023b013e608012080743f00021c8096082f5430000f0804e08006a3017d9c8006080062300a00880308f821800020904240028080158f063a448024080002b055e9c8032aa318800660800989008b54801c08015bb31c28480480ea4ec003c08017e102ac3c801408001754153e4800a0801393001440803c080078b00a458808a080f17b003ffc84a6080b1b9004fd882a6020b640040d74594002a08a2c950000a8801e0803e65008fc480ba08029ed03c52880440800c5f03eb108052080cf6d001b6c8018,
  0x82893f00019c803408007bb0084e480183cf5ac004a07a870003c08003f1015638807808cff65000068834208018a7002d0482b810265c00100800f0b2b1ba48038080074f13af9c800a080001108002ab68f971003c080341b000ac8800e52a02c00b4444424001e05ae6800400800ceb003f7880540253b0001e08010f30113f4805a0804739021ea0800608004cfcf24b4803e11dde80064080118322443080142731e8001e18289c001c24bc64001e0845cfd000048801809137f1000018802a025c2c0056080022d00b018805a154a3c01a8084a53100018c803c0485f4003c3ba5ac00ae0800449114be880180841e730001c8819a7d372c01d2028470007e08003a94ff4c480606214d4005a314ac0007a2b5604002e0d9ef000f0080060d00273080e008063b3004b1080120800295038aa4803a06a1e800480ee188006208001f702593c8042,
  0x270380064080060757cc90819a137324002208009fd003e2880680800e1d050018807208009ef2db6fc801c1202dc00de04d3d001340328e8004008000ef0800233012bb904a689ca04004e080110b106d60820e088ab59000114801a080125300fc10806a02655c002a08008dd00874880301196580014087c1710000a0801c090f3df00001880600800593002e9880140230c0004e5c712400840804969003f7c8028080317f015a748032080139f024a4880060801b3b0123f480360810843001930806003c910003a02a0b400963504f00038081500d0002208004080268f000af8806008000132941088068086c29f00008880700803263009858804e0bc7cc0048049e6c00440e78a4006402352c000c0801655001be4807208000df0604b081b2440134000c0800e2f0079f480580812289000324800202ad00006608009f500485c801608131c500010880b027486802a6,
  0x80059f1122608204133788046e09cad400082f7284002a0800cf700501880540813c0f000ad0800a08012b301440c800e160c40003c080560b012a78804608022e100e76c80060805a1f006c9080b003fd30007eaf24040030080116f00db7c802845707400020204e000125e864c002a0800be1278198801c035010001a0801ae302260c8054080060d01475c80360278c80076089a61b00003c801e08010a33b9700801808001330197108080d75b5001360481ec023cb2f0e400b46a62a400360aa1e800101ab488001a088574700008c81080b7f4d7000004840008016e10836f4803c080071f1b6b1c80380806e45019ccc8042170cc8003a03567c0048080035b008f34800214da40001c04c6f800260bb4bc0052080018d660378802c0801f01000ac08024100007f0354f880220253a4004a0800223023720800c0fac580078,
  0x803079000de8802805ae88004e072954000e095fe9f000010801c0ce298002c080067900ab8080760801549000cfc8096080958f008f88814608004a301298c882e08003130aec808076083e51b00003c800c08004490e2d34803008009ef457554801809d788700000c8060486f0c004e08038dd036870802a2f1ffc00140800827002cec80340bbfec00021cac38001eb98f3c00421ae528009a080061700708c803601a778000611f154000804c78c002a080074b20de68836c08004c109ec008004046a8800060c8c1c0054080d65500027c803c0801b3700948c800e2563f00016080091d65852480180c677400140848a97000074806c080064902f20480a0080103f0a87ec80440803a510073b48250080016703b37c800c041b8c001a13f420004809a55e300001080d801dc20001008003adc1fa408074023258001608466ab0000e4804e2328f00018,
  0x8015670012e88016155d3c00489fdbcc0050a75244002e1ade7000140800ddb00da9880de0392e4009c0c983c000c08004190069dc800a080038b00eda8803008099d7002478803608001a308007bb00894d006c09df44001208041b704d880802a0801d7101f554802a0ce328002416563001100800509038db0808e0802653003f3c801e082e8a90005e8806cc6ad40001208101590000fc810e080160f09fc00808408005f3052698802c08062510168e0805a0801ac90036f4801808069c5000bec801004bb34008a08004bd13cae8800c0805efd0045f080060800fd322e444806c08003977911b48068080949f00142c8610080c0d30017dc8056037870001c063558007834777801bc333d500080080187d00ac30810208029bf000bd4800607b14000122c722c001c08002f907af1c8002684b20001c08de395000078800213e614004c1664f400724186080008,
  0x8002e7035f9080c40800ab512295881c8080005303dba8805a3f9684001208000170800025118801003e080074512a28c800a0800d3d0011d080440804f910004e880100800d81001878805608034ff00060480720f5c18006c063c200076081e6910005dc802c03705400400354cc00020800a7f004c1880481c0768009c026e70000408094e7002c5880200891333000038803c32a4f0009a08006b985709481ce080003d08005c903bc4102c64519c40012080187100383080360800f4f019e1c8082080f69b004f2080260809e27005bcc804801a04400840839d6d00038c801e0800c6d03b20080120821607000f7c80780246ec013c087cf990000248036034398001208000c70800649016045005a080008b06a59082968de264002a08151bd0000b0800a08024af001fbc804a0650d8006a08010bb00810c800e0b2cb1500000880d6080368f005304801e08059ed002d9080c60581c4003e08203350002c881c802fdb80228,
  0x80059900571082ca080649f0070fc810008194c3000354802c08053630035bc800a080112d443550806008000530800251103231009808011e707dd2080de8eee9c005a1ace9000c4044448005402a480000808002416231d080340800fa309cfa880060804eb5000dec80060800ed5566310802c077398004c03a800001a08051d30074cc80480800ab5005e1c8064080e43b0008dc80f0190f4401b03affec0380080018d01b724816803e47c004e080061f0121b8807008000f1157db880b4080004904f3808018217e30005608000470f0eec811824e85c002004fffc001608001e7080033b02d9a9003203b66c0018081d98d00025c80886d4d24003208003011493008090080c0b30093a0804202077c002e078f00001210000a7324c9c801e081043900042080660809397000744801208014e7002790802c523808033a21638401e2080067f10e8208118080003508001b70bc9d1000e025b640072,
  0x5359800260800a39001c4c810e020fc000460826a9b000e04802ace45a0002a0605ac00bc0800aab00206c808a8fc60002341cf3a800300800c411b3668805e080038faf983c8074062174001c098f8a100000c801e4a96a00054081156f000468809e5bd7a402627981c8003c034800006c081e2a10012a8800605118c004a08005950109b88070032f280032084ebc500008c8034080135700f0e4804e0b25c0004408002f50262e881da3fdb4c01e6080107b00186880060e7b8c019e08381a700025080cc266138001c08099cd0001e08008281650007c0800f070489d88024081af7b000ab0807e315324001414ba5c00101892dc0032d7525800ac0801fe70237f0801e110d6c005a1a9760008a08001a508003f500cabd0090029ed4007808dee53000054801e08014e30079808128085d75d000050817208006fb00729c809e,
  0x80353b038634801208e1d6300006080204453a0006a08000bf11f9f4804a0801981002668801e0d79d40168447d64021614b0c0014403a1f801241005f0004e080300102589c8006ca5a38002408001670e25008036082d9af0003e4802c567e1400108d8a84005a0801c450ce1788018080244d001cf8802602acc4007008001bb154584806208007f700a208801c18de3001820800419016e9481b608027e30210e080305ec540003608c6b2f00001c802e080235900e628800c082fe51000a208042111ef400a20801ab105485883cc08001a5a47c0080b40805e570014e8805601ccf40082b22918000e424cf40066080444502180080600800bb701f040807c0800fd3003f7881ac322d3001380800119016180800a0892b3900002480060807ded0001e080020801db700163c801e7d03e000d208086b30003dc80d0080059500b3c4802c0800151014f24802408004a9005924800a,
  0x440be40156080375d010310816c270288003808002f900e3a880520800ceb0bf5148006029118006608002dd30843c8008433c24000c08000e9043f1c80cc080adc300028c803c08015430109e4801c0801c55001fd480560801a030028d0802a087246700010480d2b11228000a0802fed07614c802a032250003c0737b800ec08004bd043de082146410b8022e08019ed0028bc82d0043b6c000e08137a1000560800c68dfc80060080074f006e78802217763c00240803347037adc801489fef4002a08a86bb00004080dc08001af6c736880c801d3980016080193102577c810801f1dc0032032b88000c0801d69026fc080281e02d0000e154094001ecdabd80010080045d2b6b7880e60800dc9001e8c80d6207480002c034d680040080878f00022880201bd73800460801bd901956c827e0808fb9006e20801e395204001c61deec0054,
  0x10ba7400780280a4003241a2c8000a0800a490dcaf4801a30d840004c08000471a4d98800804d798002803451800c0054fd8008408009a3006fc0818808001f70a61f080940d159800e613ed84003a07c128001e246954004eadfdf000cc08031ff00c67880f80827c1700011880a810eb7804f80809f2300953880360803d7b0007f4801008be3f100003c805a048eb8003042895800140318e0000a0804897003c24800608fdc000140800aab166d78801208069a300eb0c803a075a8000c808033a106b3f082a6080040f7ec1fc807c08001a502372480140804fdb0066ac80164b0558006c08000ef08002830fa381001a327604004208026c30085a8805809531a9000018805a0800305080033d006ccd00420802f57085ce0800609a2bc700000c80240800e7d02f09480360801529006060804208003df08e6d48126166b9001f40800d0f0038d880ae17f59c0078,
  0x159888002604421c000c08166a30005a480468ccbc8004208ac82b00003c8030080102b001584802c450224002e08491b700009080b408013bb01be58811a080009d08001013df4dd04500823ab3000fe4808a4c2540003e080c96b0001e4803c1e8384010c095840100000c803c0804f07000a5c806e0800161012c2080280dce300008080060717200080acbe6218008c02d130009608ef3c005a275870002881b2e0005c080316d00c5c880400806e77000ee8800c080356f000ff0802c0837ceb000068801c0819f9d000180801e080051b003d5c80020dc5400004229248005a024294000c0de4a401a611f9200198081da19000230807201f00c00ba228c3801fe9883340144080048106a3948096020608003c080079d0049f0800a08192d30007d4807e080a511007da0801e068d6c00360996d03000018807203fa140038bd2ad40004,
  0x2adcd401be08024fb045da8823213d664001a081538b000440820e09979cb00000c803008004d51fe984800208057d10293c0801c0802f830011b8809605bfbc002a09ded8009276ad7c01260800dcd0798f8800a1332e4001a0800665156ad0805a042824003a1d7ca8008c0800c9d0078b0807e081fb91000cec80d20c05b0000a0801271010e0c80120807ca3001698804e080d415002cc4800e0895ee100008080400f5d0000320800b4729ae84801008013df2c3d6c818609d6b000fe0804e35020f2481d20966ef1000030807e118f8c000c081e43100053480420803dc9000f188090080009508001390753d9039e06946c005403d21c002a08060e90002e0807642a3d400800801eef00422c8084080a53b006a6480064cd86000520806c350026ac804a7cf6a8001c103f500002332a2c00040812f910001d48054080352d0006248050752e7c0028080474d00d644811a,
  0x80084101fa58805008004cf225478801e088ee7900013480101259ac008c08021e500092c810c08004ff00c6b482602ecda400640805fd50021fc803ed71898001608182c9000da4803c5db154003202f0500058416640002a0800167121eb481e608003d12936a0802aa84914002022443400040206f4002408042cb0003b4806844224c007e08000f1047f308018208f40010808034c902dd90803c466418001e01fd6c0052080602f000af880320a105c0024082715d00006480160862800044080576d002a588310080b41300040880260800551007c0c824a08029a1001cf8815816bba8006486e6800002031ffc0094086822d000024805c01d354004003099c002c70915c00ba1289b000700352500048084997500006080140809c2b00ed98802e0808893007cd48032080004904c4a8802e0d6b24004a0808c17000368815a,
  0x9758440034080b30300a044800803f604008208051250338b8802a11895c002604554800341f9fb00014136dd80004086a93100012080320dcc7c004646af70002c0800fb5073238800a08538f100009c8008080bcff003e44805a8ad900003a0dd03400200803cbf008aac80d208004430800641005939033c0908ac70000108664931cf8002433dce0000c1cd6e800120801307026dcc8020078cd4000608182e10001d8802a369b9c00a2066100000a16578c006c080729b0078b4806202e1f0004c08006fd01d4d880380b41b80004100011b118bc080540810391000a68802a1057d4000c10aafc001a4f6fb8002805f0880038080051b486608807c06f0c0000c080227500700881d40226800002080014b13397c802a0a28a930000088060156e48007e0801319008b7c808a08009711932b88160a2af6801f8,
  0x44bb0005a14ee840018435504006228991800a0033ee8003208302b3000494809c080904300a57c80a6023520003c080036d035928800e832f6400160800ddb12d86080026c292c0012029978000a080539901a4b4800e080335b000f688064081656b000a8080380800a9f02d41080760801d3f13a99481ce54d78800500d4ff8004608004a300b5a4807a0800a7f0051e880100802f750011b880e6081794d000eb480223c11b80030080a9310002588050080019108002ab01ddf9020a0ceac4000a08004c7999e70800208d78bd00002c80180cc322b000004800408007090b1e1c800891a014001208006fd008ea08090056480003408011fb001848803c080275300102080a808013eb2ae7f0803804dba0004008012c10040e0805a082866700086480d80804d270011f483420800edb026178815c080ace10012c0800e08205b5000094836401ff4400c031ca64001a1e22d8002a,
  0x1a4a00005208001bb086b5c803c0803c3500135c800c1951d40036080f779000120803e07cccc000a080006b06ddd0800e080c8ef000c04804e082ca1d000128804c0854e6f00018080b4080551b0065288014080833f0044308016086c41b00003c803c0298740018428c3400680802a8302b8748040080011500cda4805c5bc0f40028083124012031599c033e08091d9000188802808141370014e880080ef2b800300d0768000404d4c0004408064ab001298803c0611c0048608008bf008e84818008005a700425c803c08c0ec003a035b38000808043ed000d788040080006b045c48800208006410178dc802863fffc007208039af01f98080180802519035310800629ea4c000608043e702d0a8801408f466d000010809408002830068e8812e02bab400400d11fc000608000e3010800801808000df04c0b080920800fe90010c481080801afb0842a4800a5169d805ac,
  0x4b2fdc009808001b105a80c814abcc7d000b8080644f011a00804a0f75dc0070080017b7a4aa4805008028310005b48028080003508000471c11b5007808008052890ec800c171d5c0066096d08024e05ee44006c4ed96c03a802eabc007008000a308000a72e4fdd000e498688000a0802683001ecc803c080eacb001a3480060812ed100159080483143a0000c08039790023888024045d80005408007bb03ae7881b2314a1c00180810007001fb480420801aa701dcc08024299f08003a0804dcf02f2d4801a0801d1b044d50804008af30005a06b0340026070f30004608008e10cdbcc808c25c3e400ac0800bcb1238dc80f208001eb03bdb0802e0804bf1000f3c801808001a517ff7c801208005956d89c0806c0344b80186082646d00099c820608035bd018130802460f028014808004630032b881403b255801b6080138b00166c8030080cd9f001834803608331c30004c08120,
  0x8000c7258780800c080125f0335e880480811ba900424880540eecb0000e095fc5500001c802a38dac0003001de6000a2080f0770043b4810822a24c010e0801ea1003b908064081c06d000b5881ce080094313d97c814408016c30244ec811c0809ba70067f4800a16cd28006809bcc8003a0ec25c006608353ff00004880020826a5f0005a4807808da940060196c0c001c080d7210042fc80020801ec50ca2388034029370005c052e2800100800335012d68805c49e04000de32bea400760ebdb8023c270d600442080855d0010bc801e04f6e0000e059cfc006008008f93b0ecc8010088824005408041bf000d44801e18390000560860c7d0000dc805808673ff00008480a4273e5c01a242385800140802ce9003610801e080007139be6c8016080020b080024b010819403808006a11e6ea880e810e168002c2c3ef0002e080035b3014348030,
  0x80024b0477408064080025900f3788042443664009c131c4c0060523f14001408066cd022c04801e0692080016080085d008724809808014b70fd48c80540802c59008e04801e0819777000538803c3717a0002a0800c770265fc80ee080b15b00153080c20805e27003704800c08002a500b26c8036080063d054bd880ca0d751400980806aa30007fc80120800de70c9a408034bddbd8001ea27a64003808023dd00077c8004212784005a080008b080023914079100060b2cbc00a2080011506ca20801208036ad001bfc8090d5a29c004230cf48014408008e1258e70801414da58024407386002a001d4600042080c037009e348014025f1c005a08006d30212008070080554f005a6080f0a5eac0017001c16000121c14c400040808e9100027c801eb02c680002080c6f100365c80361a2f18002407dfc000286c7cb001be3d875400fa,
  0x80022308006cd007da1001808009430080108042534864006e08030e50005f0801e20e2d4002a0800bfb165a40803a1baddc00680810ff700065c80040800185069a448042699bd000a4080b0bf005038806a0349740158021eb40028080201117e71c8042081aa2f00045080680bbd80001e01b514007e082575d000088820e20342401160800d81460d00803605c35400420801d7d07bc10800a6c1d4c000e08003a10110e080460802b6d00341480780c0e940096080364f01da18804e08005ab22133480a46bc5ac02e2081def100043080deca65a401de0805c0b009138802408008532941b0800c0800d131a2ea880fe0af40c001808da1c005408009e3041ee4801208316fd0008c0803a4a2fbc005c08024df04d68480160801bef001488804e031614000c02f15400260801ab9009358805808148a90003a8801405b4b0010074f910046e6fb154013a,
  0x2acb58000c08003a901b24080380800515007670800a080d71500030c806c080103900ae0c807a08034d30034308004080ec0b000d688054087ae3f0000c0806608020770050dc8090080003d08000a738af3d00ae02c14800540802965020af08060080215b004d70801e426eac000e5bfeb8004e022b8c0048262f4c0030080c371000154812c25b0ac004e142ec801da0ec36c022e08002650142a882105625c80096080257301c2d48036080048b2b0090801c08c0c49000078804e08000c10800397041395003c0841b7b000084801a63dc70001808000bf080015b0306410034080026b049638801808000e908005db030a69006e080824300055c806c0ee15400761951680062080205f01a9e4800a0e36d0009c0800059087cd880300800acf001cc8807e089567100009c803c080079daab8848068043f7c01fc08aef0500003c81e20ac8ecb0000088268080dc9d0040c8802a080068500c42c8002080009502a070808e66eba400ba,
  0x8037f101649c83ba92f16802b80800c6d0fdbb880160807f6d001b6c802a102378004e2bb45c00364969e000320c1874001e0803cdd02bb8080041b9a38000c0f3a2000360bda8c0054210744001e08011a1147e1080500806779009f708016459174001e08ee18014c08007550069d080467e37d4000208000359145a08010dd00400044080146f1472c881ba983fdc016a081653d00025083dc0e6a7801a609e3bc000a080103f23224880120800b57028f8c801408019ab001694801c084cfc000608004bd0b3fe8801408015490044e0807e80c1a4008e3e2db8000801e5c8000cb2b6e0003a513bdc004e080010f08002410291910006021f24001a08006790064f0808a080862f002f848108791fec000608008e11c6160823a080093503bcfc816008017e1001644803e068d10015637bfc400a608005ad01b46881b0,
  0x80e0050018f480a2b12468001c08024dd0059408060080100f260a008038ba5b9000f4080abf5000c48800c0be410000211736400c462a1bc000e0802fdd01c83881480824880012083412100005480e60801cc9000c2880ac08076690004b08068022b400058794e50003206c70400b40800b650776cc81200800f5900ef9c8028035fac006229663000b8080045d1b4800821808eb8b3000010822c0800a8b00b2f8806804136801e40801ec51814a0800608019a901722c803c55f25400240800175350d248024080002f080040908db95000e0801421009730801c082337d0001388048080024124e358801a329fec001c08513490000cc802a08004450d45f880a408005bf014ba080d608035ef039c6c800c08004ff052b0c802a080163300f55880080800101020c3880160801e070643148024025a7c002014b5a4006416a1fc0002080110500ad688060080116f0036c880180cede8025e,
  0x904cb9000010800a0800f0723403c802a0985569000018801e08024190af584806c080dc7b001164806008032b70010d48020383ca400160f23b8000608004b1095f34802c32eef40052080023b00dda0803c054af8006008016ed138918805c08011ab0024708118080006708000c724840104d656ac340054080139f04bd04800a01ac880050854098004c0807f31014be0806c0803ab7007ae8805a01f0d4000c06d59c002a08003d70103988098a588e8023a03162400040800cb50e06ac808401b9cc003e143558004c4df520001e0e280c003e0803925000988803a22a8d400480800a3dcfb55c80180671640080080bff3000754804208004eb0b89d0809008001bb00adb082e64b726c020c085cd2f00005c802a025198003c08b1d3d0000a0805808002e70105308006023c340014080363b0004fc8010081c1710004ec80c6080009708000c190e851000c0804d3300c198803e,
  0x188a780042080079f0dee1c80c608005d53ffc48800808000ef038e28804008058bd0066188026080683f002bcc8016080146f000db0806c0806d610002e8801a0917dc3000044806008012af000d5480e20802141007da080aa0800a99007ef480e80800043080007f0f1f8d01be255c80011808003df00417080f60b16cc00c2080e0f3000d608018079df0000c019fe8004e08131b30012a4830a0d9968001e08019c71fde5c800208007eb03bb58800a07701c000608022b7000798801a080060d080065b004dd5007c0819fb100015c806e9f0b80023a040fb400060716000210083168d00056080e401c4a800462a0bac001e080006708000ef026d91002a0972cbb00000c800801c624008e08023590fe0d080020811be1000964801004437c0054cb9e5c0060080018500a17c8018025e3c005408627ef0000848060b9c5d4000608002a10088e0805408028df02d4c8805608026ef016e0481c208004fd4634a880fc,
  0x800139c3f41480380809635000604801c0841d490000548018cf5c04003e908b2803580805197000e88807a31acec001e0800a8b026d28800a02775c00780800a9709edb480740805585001f24803c08008e910928c80d20800e6b002ae08004080004308000d323b849000c08007eb13a40080a8080893900b010803208085eb002cfc806602a38001980800685d9ebf0826a0489a4000c08b811b00009480460805c8702146880242fa81000561b7a2c001008005bf079b6c805023ac94000a048b70001408009ad35f5e88022080059507f71c80540a685400420803b9b0519488018080169f0d3668802408001f30f9f008132080069d009a7481700bfb0c00ae080022300b420806a02ff34005a080cb3b0018a8827c0800a61010da080140b70097000008809c10838000580802cad0779d08032041e0400100800f593ce34c80f001f1c400d2080055d007818811c080059f315d708048080176302d500801c,
  0x8009ad002730801a080187f1e8c6c80281adef4002019d534001c29a954006008004bd1b4ac480060800f17001ab8808c08001b1015950805a26832400a2080107935f3d881a20800cc70015cc8044082fd2f000a0c800a96d6f8001ec9ab84005608002930fa090807e1258f401cc080082101818c8036087b00d000030807410000292a88e880b8362ef800720278c40038067d7400280801e490032ac8008080a94007097e954009202f6200208023730016a080008b02fd448042080356500081880540646f002fe08008ef50f22c80180808ef7000bc4802a19bff0007409d55800700e6aa8003808293630000588096080aa35001e7480c408001c1030504803608001fd008aa8801408025f70d105080ea0812a3700025480340800061029afc806cc563c4001e08030cb00054081107bffe000d002988000321056a4004c080253100216c8114,
  0x8002390083b8803607d394001e083645100006080a806a29003f008000a3044d90800c08062e90019688042165a2c00360804f630008b880de080835d00087c804e08006650194d08006080b5ff00033c80140d04d4004808008ef0e536c802ad789e8002a2ed80c0046080022d03bfb880501d2328002e0800bc31299cc803ec03260001ec920ec00de0800d3d841828801e086f2e10000348006083f2db0000a0801e08053ef000f64800c08044db003d4c803006205c0004106af40266080e77f0000f882f2082d04029602c488000607966c001c0385d4006003a9140056080035500908880187bd258004008000e925a868800e0804c8d036364802e08000530e9b50801a0a16840004080094900234c80ec08130cf00036481720807c1b0055088266bfb94c001e5ad6d000dc9cef58000208001bb01e71c800a1bbca000180263d00030,
  0x806f9d00177882380979e1b00001880b608044c903d86480a8024d04001e2b225000c40812d190002b882361107f4022e5d28a0002416283800348df090003c061ff8004879a5f8004248a9440002080006704c72080be1a48ac003e080017b00ec9880c00800185053a8880420415b4001c0800b03002f7c80480800d0f003e1c8002bb362800520800ffd008bbc800608023c9004128803e7d6b0c00960800089080019104b681002813d790029c080094d091ac883fc01cc00005804a4f0002c0a7e24900000880960c92cc00520531480014046900000a327c840006b1fc600062316cac00160800137095b50802a080059301f5b480480807aed0058a4803c8e19dc005a0803aeb012120803c7669380012092f4c0020a8e2cc004008003011cf734800608066b90089888092080754d001d7481748591a400b2,
  0x808a5b00210080fc029358011608df74025e57ef200010033600003c0805b0f0132a8824801b958011209c366f00000c8042c90e70000c314688000c0800371040fe080560801de1000f2c8022025ef000060967a1900000c80180803e41000bdc80f20a865000427de6dc017208025e100a848800c08004690bfa30804201c56c00380b5f2400060859401000050806c0846ce50003b8801808006553c8e88809408006070088e0802ca6b0680148606a680138069a3800c2364b4400600b6bdc00061ec78800b408001a310441080d208069bb00a744838808001f7007644800e19fb80009c0e6c38001005d4f8001e08000bf08000e306c26500260323e000060808e73002a5c801008002dd01386c800846c4fc00102508240036044dd8000e0801efd000fa4803a0801669001608810e040254000c080098f059ea4803e,
  0x8021e9011d3080140801b550080a88024110bc000300801df500c4a0800a699d2c00600686940030085d883000084804808029a70809f48062080337300dda8801608185ef001c8c80ba5567e8000e080236301ea24806a08006fb0f8a48808c080015d080030103e171005a0800c6d06854c801c029184000c058fd4016208133d3000108806e08030230129dc800a051fd8001e0872937000024808a08000b586c7a8801408048190005808052175f1401503e72f400b689bdb001e686e66403040d9d64004a01e3c80040080011501dfb8800202aa1c0034080175d0388d4806e08001f701366080240cd288024608004ff017534805208010b153dfa880800a28c8000426556000602f6ca0002a0802513048744801e08037d5079c50800808001a50233c080040d20a80036080188500315c803e0800071093c10804608022ed000e4c8008022ec4004808002510e7e8c8052,
  0x3b38500012080061f0024e4801a080545f0160d88028302f58001e080716300024c808c161cec002e08000bf080015d36c5b900180801a93003a68806c093f55900003080e40800191080034702e249000285a5dc000a084d7b300003080a83f7500003e03a01c000c0807ba90013848010625b9c007a08a43e700003880763b2dc4004e0811f7500015080540802f4d056958807429c440025c0240a8009608046d501614c848608003a9154230800e064d5400c611a2c8001c25599000d2080016758ba74803c08001df02493c80ae0800581027888801e080c1970011f4800e0803091045460800c08bf861000028800408002f5b9d780801e0800617004284801a055730000408000d3015c1880142c6de00012080078b009124801ea2268000120237440012c11158002a0800b230207ec806c087b22100016480224481b80146080043f006df483ae5808e002620802dc5000ec48036,
  0x80164f10959c809c08003e51c1754807208001eb766578801e026ba403420802969055068815608000591aac0c80a80c8afc000c080d51f00551480309fb5d4000208350e70000a08036080f9a900083c80a84039340012076ac0001208019c70b842c801e08069170014e080849fb708005a022394006c8be80c04008b07c4003c04c52400320800d2d059e10802a0800e3b00c3048004328fbc000208000bf0226f0809001c810001e36c2a4003a080089f337440803e01a2e400460917fa90000488030093ee1b00001881fab8b2ec024408e57c300002480180bfde4000c1ddda400180ebca400540807a4b00ca14802608000df08001f7026931000a03c4ec008c082c755000064801e08008e9062cc8803604726c02400800e7d458fbc82e20801f4900161880060815c8b002164803c080db1700031c8040081466b0001bc806025f194001a0f4ba00028,
  0x802f2702ddb8804e0800427c5d64c804c01c344003c080064116e0b4802a0800883002418804a0809a7f00018480220801fe1000ba082280800923555c308096092e81b00003c800208006ad0025a080280822b11001170803211bab4003008569c0094474aec01940521140364102bc4018e09f0d1d000008800603701c0004020b8c005c080028d0087148004081f5dd0005f4800604837800900805e8b001848806c08008f901038080200801e13024dc080761c341c0006346698002c080033d10951080280800061409620825a33c60400760800049080024b141c01011008eed050000208006080b37d000eec80ee080556303163881a6080bd710001f4805e1263f000380e038000540802c770819f880360806a8d0041548016039e400020123a00002e315f0c001408288350005fc802808001a336006c801808001cf13bf6c815e121f400256404b74001401ca84007c,
  0x42a97401880268c4007e08038c900471880220800959ca2edc80420800373397ec0800c08014e711f7a8806614171400060800d21001d1081767f618c0018377d5c002a02e72000de0800bb90510dc81c004f0ec01520800125041a8080546b9cd8004edafd2c001608016130b0970805a08d04a700006c808008f4937000014801e08003e502fda0800408023f901b9488014094a65f0000108022080b83900057c801817cf4c009808010f3002884801008008410950c4802c08001a5055cc480100800be1060fcc8008080048b7009dc8034bcc064003209bca80052b658fc00800a5bcc0304080110b02c43c80440803af30003d480340a05cc0030157b2400c208000b3080017f1f0079009603cc8c006408044450009e48204080254f05f604800e08002cf00d4c0801ed2e644000497533c00200809fc70007e480b207bee8003c08928fd000120803808021c7011ff0803c,
  0x406c00000408011d10ffb5880080224980078027e98017a0800e2100241c802802757c0018080260f0021cc815601f9980030050268008408003e55454f080441bd9e8015c080022d08005950138d1009a080008906ab3c8006080006b1ef690801208005ab0033fc802a01a1a800180b8fc80012ad7c2400621ee56000700800617008b8083480805fd5003b70817c85aa5800060345ac00163e9040004e08006a101c7f4802012b9840030081b3ad0001248052080002b08001a507f261008012172000180800d8b00197080100800fa1125970800c08076db00700880300800dd300bf288056323d6400d8af8304002201f18804460800281066d948028092dd690000248056d0e5f000360800dff025834804208018f5000e0080040800ad901a32880360800557004104802402e13400140c7c94002408046f900902c80460cdf3800fe084effd00029c825c,
  0x223068003623639400e60560c0004c08009eb0e67d8810408004a935b8a0801e083c90d000044803c083959b0003448024081a22d001bbc8070080091d16f884807a08695ad00007080226de09c004a324bf800062b6d3c00e80801cb50a8b4c801408005a702579c800a080015b1adba08104088fc6f00002880be5f8c1401a6080634f00667083dc0b6e680026174b6c000402889c0006080a5fb001038803c080010f01a70080180807a5700c4b0802608056710137a4801212ef2000100800095080015d0552c10128c591d002c8135a20005001ebc0002e0285240024033ccc001435cdf4005408125650008b480160863de70001e080020833c3d0000c480100809733001ca480a406f0d4039012544c00420b67100004c328f800369ee4c4003c08029bf001bcc819204fb00001404d5a80036086c2170000ac80280800269016944800e,
  0x80927500c5d08008086762d000040806a08000a7080046302262d002408004fd00963c805408051a100087c806841050c0306080022d17f1e0800a94dc040044080973900de44801c08001d30262bc80200bda9c00ea12f60804f215a5f4000408009c74c893c805a1a2758001e0eea64000e080539f0047c0803c0c8ee8005e05b86c001e080004909345080380337a000420803c650003f4805a082a8f90002988022084ab3300032480023440e000040831dc900004880180838f6b000108800208b3de500008c8004080ca39000f248072080024108b458807e0903bbf00002480187de1ac002a08235cf0007f8801808002c5011e08803608793e100006c80a20809bcf00043880182cf4a800360801ead011e44801e280000371b200801e0821a3f0000e4812e69e3080142080f2db001e5481fa0808c5300f0708484080268f01dfe88018155e98000c3a7fa00014080624b0062488004036870003c,
  0x81889f00070c803a2c64c001d4085f5b50001688504080049d283dd0800e0467fc002824ee8c00020800377004a60807608025e100096c80140f90f4004822a1640022b7628800380889ce10000288054022360003c08002870066c8803003eb5800ee08000b501f6bc802613fa2000a202a044007c08005a7019d9480c6080718003208030ef006d7c8010080554f00597c80ba08022ed016920802608088510026ec807e080af9f002cf88004080970d00081080140851425000068842a0800139047b7481c4043e04016608006ad078240801e13f734001451596c000a08007cf185e688032074d7c00180800e170bf2cc8034080cfef005004802c0803001007c1c8084089e927000064801208a7b8001e0807e9b00f8e480cc0807fcd00048480060530d80010080dcdf001008801a05585c003c51ab1c01060801c4f02acf080a208070c70005048024080060d2fced4805a,
  0x2beb9400bc52cf9400fa03ed48005008023c900564883de0800cfb005b9c820403f7c4000a08005110037e0807a080031301a50481b6080042500e480812c08036590035f8800423e7a0003812931000360800b9905c30c800a080d76b0003f0806009eaf00002081a5f70002bc801c14232c000e06b3a8004c208080002408035d50005e8801e0d87a4003c08059170016ec80180800de700179480564f4c98000a08033c100078c813e0a84c8003e0801709004afc82380201cc02940800a490025d4808a08008e90f2fd080f208005cb0393948046080006708000fb04cc81002608004cf080074500599d002208057a90053d0800804b8e00012080c575002b34800c15401c004c08000a72b91c4805c08014d51e0c9481fe08015c502e838807036e5c8003e080abfb0002a4801208f0b7d0000388066080011501ccfc801008025010165e4806c05b8e400428da0b000560468340018,
  0xf491400080826b7f000064804e08007d300998880160800fd308a0fc800c0800bf5334bb4801e080b58d004fc88092130804000605004800420800a390772548162334d8003a202cc2401da08001b102dc98800c01a9f00046080585b00038481b60374b8000e029f14003c24a28c00520800de50cedc08024080319f00c918802ccafd600042912d6400960803bd1000410804e084107700016c80701ae5b4002a08010c9155be080061f998c0006024af800121057bc001e0a99f8006c6db0f0005a17ebfc019a052be800400800481018d688104be862002581d4310010c081bce3000588803208024d7001e1c807805428400480daccc00584bc8c400b40808da7000534812e6353c000060997dc001c082607d000a5c80064e69f000060422ac001e080e7f10055c8806208bdaaf00005c8010,
  0xeeb60006e2ec19c00f4173fc402a2080a543001d088036081c2e5000374800a080008308668880140fcef0009452a23800a403e500050e08000e5044a6c8018080f25700392480a808019b103492c80081f933c000c080050b0de3148064080055d179904800e35e88800d80db9e80004080222506c8a0802608001cd0192a4808a08279ef000dc0800a080008303663c80a201cff800740b0f00000c02b7c8006402e8600032305354000c087c7d700002c80ba1b95b000525105f4003608001cd1108e08072028c14000e08001b100a9a0801e021064006608014e706e3f8802208126050029c4828408c9773000044828608000ad08002cf068641036c246888004e080075106c0e48012081753d000bb8800201a594005a85259000060809737000a0480221d3820000608166c100186c802a08006a3002940819a01d1140016080b8190002a0801e,
  0x802d430005dc802a6e416800080e3008001c08012fd03b2b0806ebe529c00280800da30040a480140800059078a4c802e0800cf100804080240838963000168801408003c703d6d0803c574838000405aed0004e392d3c0044080264b055a14803c08016eb0879748004080bde3001134801a0805c7d0160588016080ba5f0004a4805a08113ab002ef8804e0803f7d014fdc801e16b840004801b510000c09ce36700001880120804bbb00267c803c0813ab700234c804208064f1011d48802c081331f0005208042080135d01495484742f1554028e0801b41002398819006d338005c084db01000040806a08001990bea64801e0800259869bb0803626e9140012080042500a4a080080808bf70027b0803408028670031988014081fb0b000080803c7a98e8003a0800a7b68f844800808068bd0010248004036dec00de097ec0003c08dc255000018802401e000005c2d53a8006a08009c78aefc4802a,
  0x80020b1b8a14800a0800a570aaf28802c6f3c700042080c80300042480e80802f11052cd4803e08003f5333400807608024290074dc81b02f313c00c203d030007e035e4c02a4083fca10005dc822405f60c000a080008904b390805a08186e50003b48092754fd8004e3507ec001c08183a900012c805c0803e8100047c801c037adc001208009fdc9a410802c084245b0004188028080025f00d6c8801a229504004801c82c001c6e8e3c01b208016db1ccad881f0233ce800a40801a891cbb6080244d1fb8014e08003770155dc809e39e180000408002e3031c388036242b2c0018bb36ec0014055e8c005a080012500f800808e080e3fb006bf48054080b52d00285c80205864fc0072089c7190000f88076080078bc6e8ec80840803a63003474809c0266c400140806d7301232c803601c32800124f04cc06784288840192080002b5226a0800a,
  0x80395b04354882c60b290400a20807fed009538800a08001c902f5bc8054080143b01b1a4807402c524000402fe8c001228efa800449985900016080022300b6ac803e081fee30000e880720800283011ee48028082931b00006c800c08000d320b05c80140804b1f0079cc800a0802593033cc0803e954644002a069110011e0800f0d1d075483ec086034f000044800408033070014f4800603760800442753c003ae08012310adcd4804e0804e37000ae88016099a8c0018041e14007a070e680016081c7ef000084802a2b0c0801760801f970324d480040800ddb04be1c800c16a13c00440802be70010b4801c6f408c00325f7b98008208132eb0001a48048080144d0204fc80084696b4010e0800059080017f667bc9012c021f70008259c5a40020026e3c002e2c055000b40800e5d008208806613f86c00120846a800240805afd0025b0801a,
  0x800175080074f00ab55002602af980010080f547000be8803210e55c001e11ee08000a10a1cc00900f65c4001441f50c002808072d700186c800608000c56cbac0800622c98c008a08001af03b8e0807408002770913b88024088bba100005080640801231001d88806c08003470134d080cc0807d3b001a58806e0800dc7004a8480b4080b9a70068e48142080122944343082e401a76800ee0853f9b0000cc839ea96f100006535b1c002e0f412800086a2928000c080004f093580803443b5b8000808004c7045128805e3faeb4008008011690013b4800c084148b000044800408094450007d4803e0834165000410801c5173c800b60800fe903e22480466fa6800054057ac80012081e925000084805608045e300b188809c0800029218cf083ca0808a23011d6c800e080028d3f85a080340800ce303f228806c0800e750035a0801a0801fbb00e7c480060800301007c60801c08029ab03a4b88168,
  0x803b45058490804e08000c1080016f22a6a5005805ee8400e008b0f0f000094809c080380500076c8036080062b103a00811e7d7abc001e70d11800da0803ab7002d34859a05e660001608061ff01295480cc08055a901689c803c08eb11700006c8018081b09d0015fc801405b264001601bba00054341508002a0801a3f008b74800c08003550be52480568e78a0004846541000fa02bfd400803e9c3c002405094400100800fa10bafcc80cc3de63c006e08008a505174080460800679006ad48006079c98003c080092b114db08018b797800014ac8d5800280802cad008298800e08000e9080028702014d00100942caf00000c80ba080015b08004090307c9000e03d7240040080013d0482ac80fc0802e03005d8480c0080198107976480240800a93002484814c5a9de40210118c34049c088f32f0000fc80380801a21005d14801c08028bd07b30c80120800017142440801409171f1000028800a,
  0x8074b9007b9c801a365c9001cc0d879801d6189b2400ac08003a9044ae4808a379ec0032c03baf8002808021e5002ce8808008013870059d8800c080044f199d00801e0c724400460bd82800380856af10000f8804008035b7002bc8802a0f3ccc0074d2ed1c0046080018508c28080bc039518000a93306c001a080179504dd4080960824e7b000a1c80420800925050c30801608003b964f50c80020698e000640802911004e1880ce0803d9d00a51480121980280034055410007817520005ee3cbf9401e2037be0001c080238f01a5c8803208003016c9154802a0805491000550800a080078d09612c80320800119051b0880900802777005368802276b66c002a080094917c64080020802285090d64801603897001589e62a00006080016706a91c801c168edc00240800fd10467c480360a97580014088a221000040800a211884003e,
  0xa72498006c08015b502c800800a080340f00b8a4808404f6140036026a18004208006a33a965c803e1fe728001c0802c6901fa4080e01b208000220594cc01be08003290079c0810008003a9010a408098066730006c1025480070080019902b6f8806208435cd00008c802836bba4002a080017f021a5081aac898d4007a08003f112cfc8816c1e3bd000f808000ad0cc220803008009ad1d6000800c1efe48011a231cdc001808016f70254fc804c11061c00420800137013e48803036358800f20358cc00dc08024df05d4bc8008080125300fe14803408080ff003264800e136b0800f01970380204d7f69000e41a7608000c080f02b000910808e88da3c001202c010002a149f04001e08064390015c0800c026328005a08005110384248014083418f0003a4802e0356100030080023900f99080e030d1b00016,
  0x9c1b8000c08000590800347049b1100300806e15000dd0805299bf4c007a08002ab4600a8803a080038b60b63480180801d7d006834803002a27c000608007b500f3d880200801675008f4880042a3240000e080047f00773c80b804ae44003c08001d327d794803e0802e97006dc0805e02afcc0024085f11700006c82721b45b800700af698000c080a00d0002a080723000003847b9482ee080179f021060804a34274c001c0800b8d0077c48050074e64012a080c8570002a080420ae1a4005a0800bf50ff0a8801a49258c004608000b5080011b052a59003e1f4a1c00660805c89000860804e0db02c00dc0801fd3089dfc800c0200c401280801b4f0061e4801205bb4000a008015290079808024087b419000048805a0800305048924802c0800d3f00286c810e248890011434dfd801200327c8014a0837b7300021480fa03fc6001400329e000be0a443c0026,
  0x80345700728c8046a95270002c0809a55002938803408003fb007ef0801808065c500048080240826cdd000ee8801a0813ee50001f48108080493700fd9480127c41d0000c088454b000058800a0804ad500897c807207074000de08003010053ac803631f78800c2058294004286d2900042080808f00913c81ce0e0c5001c008013f902e77083c29ff5cc003c7f9f9c0028080201d0030e4800608ca0f7000048807a78a67c003478620401380218c4007404ea34004e0609e8007c0801e2f06a2f0801a0800eb714cdbc80ac0800053080013d04f77d002c0a34d4001008000dfab8b148026080dca900070080460800de52049cc80661441c8002c080402b03f0b0802208013ed01140c80f008016d90121bc818008f3dc030e0802c410041b08006080036d00616c806c88c4b401ce188e90027008002ef0097d080a00247b0003c080be27004c38804e08001df026b5c801a,
  0x83ec450003508030027230006641011c0040080033d00bcf481a66ac86800041c00b0005004ab70001208105250000ec80240801cf90064c4802e0803fd3005748800608057b50029f4803609425f10000308062215f3c0120080010d051a04811801bc2401c40801c270833cc846c0800ceb11b5b4803005970c00204728340004080849500510c800c0801c331098fc801442c23c008e170ce8009e08c96d7000064802a32054800f60b67dc000a0816a2d0000a8801804ca280042627d8c00184eac5c004e080148d0128b880fe842f2c0012a1efe800821ffee4004e08031990037c8817c0800eb102053080e412b81800e80815c1300034881165a293c002a08044d704b0288040080134301f93880540813bdf000ed081e2154dd4029208001f700844880720800d036b97cc801227c5400002029d94003403e7b4002c,
  0x8c94c006c05310c00060804b850015c08044159aa8005a080824f00029c80340800eb9272a6c80a408020c5025c1c808e0803e77003138804a031174004201ee60001e0367cc004803476c0232080102b005a30803601ce240014080017508f7bc80b80849f7b00006c80482c4b04002c0a37d4064c080028700b784800c08030850027e480080814741000334805a08041ab02ec7080160ed32400060293e800020800c9100193c803608004ff0082b8801e01e3a40006032e60000a08e41af00003c804a08077b9001118803a0800f4f12c1d4804803d2cc001a0805f95020bc080ca082cc5d0000e48134021bec009a08000656cbeb0802608011f5108ae4800c08040b100516480e2080018d080025f00b47902b208005c95d55d483720800b15001b60805c0802b4b049b0880041a75a0001e080005308000b5232c2d004253c8e00062081727f000f3480d2080144d001768807e0801e6d0220cc8006,
  0x804a45003fa08012835dfc00604e199c002a06b73800400800985004908800608000ad0800269054bdd002a0d0008001e082ad010004bc800608027370075008014081ee09000c3880280800be1001d5881140802f4d003ea0803601c4c4001408020b113c9948004080023b40373480d26838e0002401eb88000e31381c00463e223003aa02bb740070bac5640014a1860c00340813d1d000d4480360801d2318c600812c080174108902882c608059ed00566c805e08000650f9ae08008232f3000540824731000278802e3a50fc002001f49c005a25fd98002a080283d02852c80242e07840018351f3400420aa70800a2080a9fd00927480dc6506c4000608007c3499b008002dce6dc0028080b9e70056048026080beb70004a08010080277f03abc08054080082928dd488038026528004201aeb4001c15d3d4002a08000c508000df0ba3d905fa,
  0x8008ef00b530801c063468002a3904d4004208007cd01da608012d9b324003e01e50000300825baf00022080068c7664004e1eaee80034080001127153080922f5364005219b9a8004e26fcdc005a023c58004804225802ee0912cc052a082b1cf0001e8805808044830023b880300808df70094988012056cc400ba0802f510a70708012bbc5fc004202b7b80006081f0e70004a4808c04157c0060228db400580800b03003aa4800e3853a8000678a1bc003c0805d7900047c80600813753000cdc803c0801e4f1774dc8028227e2c003835479c0030b2000400880801e2509cd448036080112d0421e080c2022814006605525000460ef5a40024081a2eb00021c815e08015d7218680861c06d848008a08063ef004674801a0802c77070600809008011470012e08060313a20002a0801d53001e648036,
  0x81195f0020788024d430b000403994b00048080d23b0051c0805431e8e800cc03d380008004498000480800493009a70813252e0ec06cc050a3400241a34c40010168a8c005a080010f08001cd05d9a9005a0800293033b948048080384b00057c8012080252700bc70800c08003012887f88020080028d14eb88803a54ea2400500806faf00ff5c802e08008270087a8800c08004090c9bd0805c08002410164a880300807dad006d8880280800025202e48802a1948140066753798003c51ff3000560841ac7000104803698aa480024075a3000ae080b8b7000ee4801008000ad088194808c0224fc01ec080c8db0051ec800601c8c800400802665062ce880420800061080007f0aef5500c008001b7130bb4803c080031d00cc24803c080003b08006fb05184d00c02314ec02d205da6000be194dfc01be05bbf80120080121f005c388072082c1430007b48006083196d0002488024,
  0x424784006408002ab9758ac84b2080cbb30001788060080048b08006df003d1900160cc93c006c08000fb0125ac8012080006b04b27080840800115080015102d709005408036e30099608014040d38003a09ed3c000c0800de50084cc80540cbacc000e2ba948001008023e30024d88006080095900bb1480269d3ab00024088f5a5000038803c080079f0415d0804c0280f8008c1349c000c60a1d94009c086798b0000c4806608001750403d081d4083111b0000688004080475d0015008048089464b00003080080800da30652a0801057b1c0000c031c68006c2769f00024080062323cf2880420808b9300821480d208000670c9360807203de6c027e080068576a90080d0081ca470010e08030080074b003900818808ac9430000508076081400900041480200805cf901e24480120802fdb0043a0801608024cb001194800c0800c5b1a9b5c804201a8c8000c08003cb98f9408002046694000c53dddc00c6,
  0x958f8003e0b2bac000a1ac7d8007e0254340060080e33900041482c008006855464e4800c0801b370b1d648052080066503df80802008024bb000a408024080035b098558800a08001cd036bdc802a09ce70010a3b78cc0036080035f00c7d081ba082ebe300087c804402adfc001032fea400363beba8004e08002231247c4806e04fc9003b80800bfb2a19208002079a24004045d6ec00061b6e1001dc080034708005fb00aca901da0804ac5000a848042080049d00dca080784b2990002a080875b002f54800c080136702c57c802208103db0019808006ba6c6c00180832b0300006c809008004d5b24f04803c029f4c006608020a1001560804202178c0086080188f078110801008001eb11da50800c17b848000c0800815016b0080120801979011e5c806e080036d5eb800800606e204008408041090015a480fa0525a80332080033d080064d00aafd00160278580002,
  0x184ba800480801af3017598803008137470004c880ae794cdc007a0800e21001c18805a24afdc00600378d40136080015b19b6a8806206ba7c00160a7aa800ae080023995517c8072082e18005a0a9e83700000c800e08016a903f4b880300f03e8000c2a6280007006af2000320aed540030a87c5403ca0809af30055f880ecc47330026808001c9080033b0350a1007208010730094a48042080013701297880a40800af35a5110800a08019fd010d1c805c10a89c00228f4360006236dd54003418e5140038080265900887c800c074b04002e08000fb053eb080de081c33900030c804e132be8005408003fb00e490802007f910001e08000a308001f30490650078378344008808045d900254480205ed71400a808011630032b485f4d31414000a0a2228000608001f301ae8c802a5fb488000808022f70070a8802208bb0c0006,
  0x1e618c002a080006728320080f82be9d002aad4afe4007a08001850185a8832808097b100b92880a80801609033a0880020807b35001cfc805a080a9d900b77080162f63c4001a081607f0022708036080ac9d00a6b4806a4bc0900006080015b0b69c48032080142f019ba0800a080615700a3bc804408102170033c4803a262b9000e408017b90646c88032080062b00b7bc80cc0801a6b000a94838a0800c730739a8803408004e1003cf0804e4b1b9c0006080008305a5e880b0080015d132568809413b7e0002047d1a0001c47b39800140dacc000660acb5c00e40b8bbc015a08196d30001f8817099b6a8000608005d101423c80180801d950a4b1c801c21350400080802beb001a5c802271e9b000320803ea105c4ac81de080016700c3f08032080075105684c83ca0800709448f6880a80800175080026b020089004a1000233048b3c806a080d171001c8080740215a8001c08004c10074a08024,
  0x80007f08000bf0ebdfd032808050a101a04c85b405cd34000a04258800320f200c0022064560007e025c8c000e0800a7b006c88801c082b1710000f08012080051b05199c800223ed080028080080f0bd498801e08049e7014ba4804403e3a4001006b06400500cc58400d80287bc000c085f74d00002c803a080052f002c88802c0800e1d094a00806a19fcbc001e0c2790002c13226800ae08013af06740c804c08007090a4e14802cb37cdc001608000f108002e30131a1002c0800b1b54ac28805810d958028a5cedb4012c0800bdd1f4734844e02c130003208027ef0145ac8076082fc4b000240801208010a3012804800808453bb000044800a08000470478f8802008a0e800580814db50014588014080240b003620802808c4f0003e741c7400180805a770164b480404a47d400026ef5a000160817fa50002c4805a2bc80002420bc5ac0094,
  0x417cc00018080042d0c5130808a080004908001cd051b1d001e080be75003fc0804e9818ac0060786abc0026021898002a490aa4002808040f900060c8072065cd00090165450000c08000c50800139104d7900365a51fc0048080296900aadc801e0802e3701ad60805a080010f00fbf480ea2f3c28001a0800425005dac832e08001fd00c708857825cca8004e03b65c000a105af8002408011c50d58a080180efc700060080484701ef30800c08014bd06a608802a03948c0080681d840028081a4fd00102c8002756ad00012bdde2c001e080094900f91080460dcb54004e9deb280014318740000a2066ac000e080008308000a7047b9100700800aa90588308044080006702a218802a080454100c4ac804c9151a4007a08072d9013978801c08002e70b33d080624d311c000a48dd88000e1aac4c004e080078b015b808028d74330006e,
  0x80ec29005b28804608da54900002480141ce0dc002e08032ed0005b8836831adf8002a29729c004c26d99c00240295440072315db0000c072498001eb9e614000e0802479085b208060080188500da208082247f5c000e0804d1b00508081f008000ad1609e0807a05ea5c001e258bb0006a08004a9034bb480020800a6100287880d086d978003219ed7c014a08000bf22190080ca080587b0035348054094362100002480e60bc608051c082f1d100034081920809acf000524801e082bc51000160800a0803469013c4480060800f0d0a884080de080130d003a74801206a4a000080fff70002803b700005c08027b9031178801c080224f04d4f080668c904c00021f76c000160dc86c003608e0783000048801401d6800022086f91f000024800208006110d48b880060800c9d305d2c800404f23c006001d0c400020801eef03f0e08010,
  0x8dae500046157c14003c08000e908003df016b850002470a58007008083e9000cd8809c0801bbf000e1080201614b0000a202dc40084030bdc0030080010d2ca87c800849a444002a08056e7002bf0812c094bf8007809770802e642f204003601e81000180802861000c6080060803bff00cb64800c097374004a0547a8004c0817995001b3080080800061339580801808005db041cf0811802202000480800745a155f081fa0803b11009cf4824408000b5075fe4808a080073700db0080980800139229f7081080810cd30001c080300803aa90030e0800c093ba800403b8de800020833e1500008c803608190630000e881b66f991c01f2080091d1ca4f8804009fd34700001880242bf5c0002cd3cb2800760802135006654801408084130141448094080033702b23c80300804ccd039294805a080e8010006a8802408007eb17cbb08006bcac3c0008081703500022c8036,
  0xa1c5c002a0807f3d0003b881c008006a14ab66881ca0ccf8c00f436eeec02d626bfe0006808062ad001e70800c0817cb30000f880360370ac00043294e400da08005cf539cb08076783d5c0158080298300158c8048ba046c001008001cf010554801431eafc00c61e6d7000be6c722400140819a0b0000d48048082528b0002bc800a080028d0274988048059598000808001f7080037302cb79001812af18002408050c9001a90801c02d468000e18c67c001208163f10001188070932d48003e0af13c00760800851002a90816a3f8d4400cc04a6cc02e008001d3081174801a0803e11000730800a022e8400080507ac00460802e1903a920806e08024f500d7d481b0079f7c03ae08cd4db0000388028083ce99000408801e0801faf036294802a076e7800180800493746e988048080048b0214f8802c12f290002e08001370b38448032,
  0x802ce106e2f080242be54800640d644000183350100042080049d005c4c805002b3c400be0800a7f42e01084b025b7b000061525d40008058fcc003408015830cbafc82467d3d00017a080214900909c803c1e4e840020080402b007004808aa71340005408005d5023248801816638800780a013f1000008801808005e701df98800a081326700011480120802fed00e1f0801e0801bef000ce4801e0864ab7000168800e1127ec006c062a1c000a0800c250032d0803c080020b81dea8804e0a5e4c003e32ef000096080aee90018bc804e0afca8000a08000e5041fdc80180802cef00096c803808017cb002ef4801606e778006c8266800062dafb0c002a0803067024f6880120759dc002408023c90a0c9c801208001390163588006085bf9100004c80243cd4fc00060801d35000938804e082ee7900005c80160bdc90001491d5480096,
  0x80004f080022d25174901c4080052f00656080245bae2801980842007000038802e366aa400240801a350016bc806827bf9c00360801003000e68806a08004cd009da48024baa7ac002a080033d1ac3588056080e6750007ac807008001bb08002b3035f350012082043d000108803c9f6990000c0824e75000258803e24c76c00d20803821001d4880940811933000c3081da1e7854001482c6dc00d2080134341755080180810795005620803c158af800100c19c80042055d3401c4064cdc05380cd8e400540d215c003c01ebdc00020801387004138801e05ca34001c080069d0fee2c801e06ab180020080c48004008000a708002511a788900029681c40016cd3c08005a0a3bfc00440814ecf000adc803a080045d08004eb004189014608557890001fc8046080002508003b90b6401004a080026b11b88c804808049e500544c8034084fdfb0001d4805a080a29500024080260802a8b057cec8012,
  0x8144c1001394801c08016151d658c80181368e4001e56fa000074595e98001e0802b6f01f05480160801edd001bf080660605ac002408022e104d79c80080570640078080055108a77c800c080df330004c4801e021bd8007056c7d802d2629a14013c0800fad0463d4836670d2800198080040704a310801e0810223001d1c802a080015d013ec0800e1f45fc0042045e20003a08006df00a89c8002080263b04ea488004080040986bc2080500800f6b005300802e080123121d3ec803208023030a6540805408015cd07aa2880300803e230186888094080007f080040f03d3b1004402af38000c08000650b79d0800c0806647012a888030080089b032168801e582ba400160800251008f1080260808717008ee480548024cc00a80802cff000e2c8102080430f03036882e6420e4c01043a06dc0006085dc31000098805208025970128f48018c7ee6400123d9c5000b6080468d00274480ee,
  0x3446340066080172713e37880d207869c00240805707006234804a08020630cbd58827c0835cd100005081a82d75c0002c0a75d8008e037104000c080021d08002bd015dd500380ae244002402881c00a608011ab1871d08044a097980028080030503d2788038077818003c0800347038750805e02841c008c08057130016dc804c0800ec315fbdc801208002f928506080ba080033500e94c8056080025792584080100938a00050080015100c08080520869485000204803004cd4c009808000c7080031d0159ed00dc083a621000414803e088f3c5000098805e4391c4005a0801afb003cd88006080018d03344480fe080059300292080220800f311b87b485b40800a2102689c806408016a909ffe4806008000670faddc805c0800bb900f62c804e253a180070080c97d00601880b60b7adc008a23d8680012080099b37b5848006080040f031d78801208a132f00005c800a08167cb0010b081a00821d010004f08036,
  0x62458003c080032b8983708018c1918001660803d8500b9c48222080043f08006ad0045f10114b1931802b80800161081b2882a2080b417007564802403ed8c000c03917c007e081fcaf000238802208dccc002a347220003c084317b0001f8801a0801391149aec800c086f70d00005c80126a14b80048647ea8000c0241f000600ae83000161f9ac4007808002771f14b48026b7fae8000a08030ef000744803c08000a312717c80620800ad916c59884da0800f07064d5c83c008008c313fc04803c6e017c002a7e9908000a08053f501a454801e089d421000018801206273c0012080d1ff00030080060800acf6bde64804208008e12f00d0802a4d5674008408000e90c009c8014083f01300010c802254d218001eaa2164000c847074000e080307d0009f880124b6154000a08000e302ac008042080cfb3002b4480026dd73800225354340030,
  0x8000b5080020b13efe9007834cd08001c0800655146af0800608009ad02a5c48026080300d0099c880a8c88958001e080c115000334809004c0e40022080bf8d000eb8803210d414002202fb800002080208900866c8010078294001806c30c001a08002d70ba9c8803a2652cc001e04156800ce0522bc057439885c02965ea738000a0800b3f02724c802403ebbc007a087806b00002880ee160a34000601b960002608000bf26819c804c0800cb92fa054803e080017b02cb00801c01db9800ce04ad040006362fe0005812e130000208163250000dc801808005bf003464803a0826c8004e911b44000834a8e4002212f588002492cc1000980844f710000a0801809cf10001c337fc8005c080fc650004c0804208209a70001cc808e01aee00026117484002a0800fa1058600801210bae4005a,
  0x80285b00a00c800c122b94004208004bd0800551004601003c9e08180052127a3400240800d4f04683c800209c8d80066084ad9d000044801c3bcacc003c080632f00030c815e100002b2ba2a0828e05bb14003a99ad10002408251ff000228800e080b1d30001e4800601a1a000340e29c8006e080648d00062c8052080458f000be8803c135c00001a03143c00042852f400f019359c001e096e233000018801a0a159c00d20b855001aa02206401480826dc10004d4802a72c7380054080ed2f000b10814a719c94000e180001d18a04080060802ea302279c802a038ae0003408039790157f8800c840720000e4b4acc005e4a3538005a22b3cc00b00805beb005d74819008003010618e483200bb3e33000004803608055b7000658801c0805e27000690803e01b2d400280801db3014cf48156492738003c0800185222a808074,
  0x8000d3080042701b0090054080025108002dd016c010072020ad4003c080644f0064fc800a0800fa3003c908038071e6000541b03e80018082a2d700024880280800dab005148800208003551c4524801e0800eb10041d880060804b31000d84801808128cb0006d4812608017ff000c7081900800d2b005f10802408000b508c4188014080179b0011208012080f60b00430c80a6084d987000030824e080218502d314802e6370f8001403fa30001e0800f7f024c148012081423700011080240802eb7001808802e0578c4001408015c1001ad480182a6b2c00b40245fc005214c238000208002ab0093c480dc38fc7c00b608008f50152808184607b180012080041b9df404800e023a98001254cca400a60809a91000af8813a082a9f700057480e204afd000fc25d4d803240828ad500033080240803341000bb88008079d48004263fb44001025fecc00145a2a1c000c129eec003c,
  0x8007e115da1080fe549a5400280804a1d00e73c800e080110b12f898800c027970001ca40c58000225fc4c008208008dbb3d990801e9a0164003e080101f05640881b6080035f06971c80f4b372c400e6052b08012c0d982001e4080553d001bd880146bb5d0003611a014001008748e10000248024c2102400060800b030b6670806801ca00006c0800d133047f88024080008b0276e0808807593001500806b75000c30807808003050065408054080041b0505f8802408001670676b0800c08057b500b4a880020803749004234807e357668014208011ab0840b485fa48a5c000de0912055000054803c2f928c000e8b2650000c477688000c7f0840003008011d1145820801c07f278000e0c9134002a080b8c70095c88036b158fc001608008c30c22e08084080010100ef588002081280b000d1c80967cc028001010cf980050,
  0x80156b030ed081c405b628015408245c5000a80823c01cec801000801849003228812e0804a6b000fbc806c07d4ec00180918c4001e0800d21023fa880400816d590000d8802a08000c7034b84802a027fc000741f34c8011203cc0c00140800cb900244c803408097d90080c4801408ec5a500004480240674bc001e080009708001f705cc390022088d64003c6004a400060800a7508115081380801ecb0ee14080bc5ee59801420800869191a3c80c6080004308001b703865902660839bb70000bc8028080980500e964805002956c00600803f8b03f05c804e0803f590003e081e46e74f80014080036d4a22b0808a08027e30025e4801208002f9094fb880183a9d38002e08e0b93000054800c08005510074048014081c6a300193c80360802065020840816c08196ab0001c882040802bbd006660802c081f69300014880820801ec500a5fc8036071d48004e1a38bc024e0c63e0000c01a948001c,
  0x80269b00c6488090052cf8008a5389bc01500251640032080098f008060803470c21800183beb78001a08039eb03154c8066081a2a3000268801c081302b0013b0803e08042b50154cc801c08012af0068c480b608003e50cb4b0801c0631c80008080344507f768801008004c10229c8801a08000c508005b301999d008423770c01482f1cb400e41e0ad404520809017005d10801809386000400ddb20002612460c0052080006107e690800c09a2a800440800347080037701c6f1001608103910003b48096d0bf18009208024670b14048070a42e6c0024080042728902c804a066278006c080753d005780802a260d44005a0cddc800301c298800220801625062844804208000538b047080480800dc91329c0802602e07c00360800d1f001d68801208ff97100001c803c01b14c00463b1c600014448fe8003008113570006688066080363b0122cc80ee,
  0x3f50400600806cf500aa64800e0b1f54900000880062df76c001e080e56d00109080909a8a90008241559c004e0801da5026a30804408003b308003b900606900160800a210075fc80500801ead016994803c080481d0005ec80b40916ec900002c801e080006d08006fb020fe100942c7018001850b848012861c088000c080078b08b8a0808408011592e3c78801809d898001e02abb4000c4dc86c0022081d66b0001b08056d8b83c0202080002908000e508e0e1009e081ebc9000c7481a208016e5279660804e0803079060474801e08000530800185269fb900ce0800dd50ea1948126318560008e080a3a9000384800208003cb28cdc0800608004cfbcc0cc8004080092fd66374804209a938000c08002ab00ab908050022970003640096401de805c68023008048310038a881b40800b1100fd80807a086095b0000dc807c08003cb02ec4480063786d80008080595d00bb488016ab02ac000e8603f0004c,
  0x3e7d44000e0618100024c43808001613eabc00260800161080035f00f411006c1b66f8000c08000c1019f00805203cef4002a080103d006258803c68e230006c08002cf2bbbe8819808002839256f8805c080be5d0004908060156f7000e804e84000840434580006080141b00ea5480180b442c016a248738027615eeac02520218a8000c08026c9001180800a02a51c0066085707f0002a0801e08013371237bc805c08011d10442e48040ab2ed400020803299012278804001cd58004208005cb00461480a40802ce1018b0c8184080042501403480601ea524007a0801b23000be080040801d6300f378814431c8f00002081ad89000e24801808000d308491c80305bd474007847452c0118080477d0493bc81ec19c17c019808040f70007a4821c0802b4b0010ec80080818ed7001cac807c080cac9000b6480380802a83000bcc806c09aec4004c,
  0x78438001e0814cfb0004ec8014080009548f5bc804696f5280044080276b04d5c08282080010108001250150f501da0921fa500003880101033f8002c0813d570004908046bc79fc0014080032b2fb5f4809a02407800242bb2a000240860f25000078803c08006832d32a0800808020ab001eb080c00801237012250802216ce9c01c2020da8017c0800527003670805808001d36ca9e0807401e5380022180fb4002042daa4007c080441700fb94807805826c006e04f930020208011630ae32480240800e3501a10c826c08002590127f4804602f340000608032ad009a4480060801a3f02d25880aa0268cc0018089958100001c80100f30fc0002080098908cc00806c0807f8d0026488018a07138006a056acc006e096dfb3000028812a0800185043554804a0800e2f00c4a081fe2123240472032280001808000b508001b1031e31000e462a9c000408025f704c35c8030,
  0x396168003e08007bb28495c8018080f155001d3c801c18f65400ba0802d490006f0802a080e311001194803606a1100056091005f000014802a0806e17000fd08028080377f00bfa08012080f1070034448032347c6803ea081f12d00030482fe080020b03139880660813e3700102c805408079d900789c80080800313005d14801e01cd780064080009d79f200801a08057e502582c8052080fd67000348800c167c100014021de800700809e330038588008146678001e08001c9254b04808a0800c25014e888076b6a024000c08016eb00e39480900c6e04003208184c70000e080d203baf4018c08026dd00080c8166130cc800ba8d245400420abae0000808014e302d770800a0811731000114802a9f59e800200337d800460825b010002c480bc08075f500571c828803a40c005e081167d003dc8827c0334e000b0080002f33a340809c0800acf185948800c08774b3000110801c,
  0x803d7301301480380800c610fff0480be1929f00008080351d0690808082080a9c00020c75c8005408046c701a9908100080259302cf708042080433703870c80080ce9540060068624001808019991b64248028080107902ff6480203418f4004669663000208aa9f0026e08016330adc948120081434b00053481320562b0001a080426100fa34801e0800935025600814e027534001e08009d922d808802c080285d021850808a08000e950b0cc825608000b507ee7081620b7b1c0008080b069000e248022033528000eae8a7c008408030df002c24801c01cdc400020800a6f2b38388082080040700cc248054431f7c017008013af00154c80a217001800102c8ff80078080296501d8f8805408040a3007590806242830c01020800ad90059d882640800c9111cf80816665d114008c080357b00265c80a8034a3c003421170400120801003047c40803c,
  0x20a80000408006c500da88816e080259d002634800eb6248000e40811b810002c8808a1e5adc008402e3f40102080016f719cd8805408030b901a8f0807c08000a3080058f016ae9000e08520a90001dc806c08b5d1700001484320243e00060080144d2c9b608016080070901ef848024ca3eb4001a032318001c0807187000300804e0800f2931806c808402b28400d20800d4f0037f88032080546d000964808a99c8c0001608012c115a9ec806c080db250001a4806e080180700d2a0805ac1406c002266b508002c08054e9000430802246f92c000608000e5076ec080060801a111838ac80a804110c003c080142f000d2c80500808ad7000704808208233dd0004c8802408005290c0f00809008026f500efa08014723a18001cd3248000120803fe900f66c875208f5e3900006880480800a93079a388004080035506c5a080600860b7d000060803608000f103075c80140814093000c4c8016152ca00012,
  0x54475000040e7ee800260da51c001e08003d10473c08010080004906dfe0800c0830b9f000168817c08039ef0063b08028043bc004a6087e7c300015481ec080063d03cc34804c037d1c005008112cf000254813222db00002808096fb0008d0800e023bc400645a8e74002a080ae61000e888054080091d0044108018119b20000e0271f4000c04619c002201e828006e0800a1f00f1fc805e080e8930011708030080e2c90011d0810208051a300fc2480020801fd30ee22880902ba0a801502c4368018608003cb1c46fc8034080057700627c8020187c9c011e087dca500016881088cc1a801080805e4900037881bc08008db09eb2081a40803b2100a968806e24bf140048080099b02adf480100800e6b021bc4800e0801d41044ef0802e08006f1447b7c800814d9a400480801021008714807c0fe03400d2082ada3000198809c0806e95000d20800e080266f027a0c8042,
  0x801a6907e724801e08002f50800515007701003c7c6048009a473034010a13b040043c0803d9700fa38803c080c0110018f0806c0800dd505a34880540800b2d0042308090080007f02ddb08020a818d001240fb80800480807895000918801a11b69c00043b9f4c00062393d00014056e78003a09c17d900000c800c08295670003fc800e0803469002c80803008005fb0053e0809c1f0fe800720fa09c0070080112d01968c806838de74016c08995d7000024802608004cd01135080120803ad500056c808208013c30160c882c633af84006a080020b049c988054080001d080015d0e70010066081c0c30000b4803608026c904e738808c178bb0001e15df7c003081f9740016080183b024ac88102603504033608141d30001c88044320330005a03cdf4009408046090123548008080fc590001ac80160800dff003f48800e080452b0019f4802e20d5a000c0080085f02e7a08008,
  0x806caf0024c08302080035b00476c807c0908dff000024801a07e61000429fbd7c00220800815a26c48800608071e1002d8480d80a0e9c001402dc94003c0a85d4002808308ab000654805a355278001871434800081d3978002e2b233c0042080085d04546880c8076498006035fea801301f62a8004406c970009408046010006188050152b88001808412af00006885b221887c00b40800cbb007b4c80c00432ac00820838359000048801834aef8000e0811aaf000a248102ba2c78001c08001f720004080720802b990aa274801208001f3241d28805a080362301aa5480081d9914001e0390c8000aa162140020080a5350002e480580800ddb005274801e08005b3009fa880060817d190000cc800608002a5019aa08012dd84dc0006c67e3000420872b330000b48036080033d00ccc080680af8d0001608000e9080030503c99d0044,
  0xa57dc003408390400240338c40096441600002a6ed15c003002c4fc013402877400160802719053778800208008bd002294801008046790275f48018080084100752480620800aa9001ea0803c365d0800161117d4005a080dca900055880fc05ceb000180fe22000500204800040081c8df00030080560a9fe400ea757280035e08004d5006abc802619140800584dd258007a4972640246028c88023a02ef64006a177000001e269ae4001256976000020800445596e2480401199340006080644900c5d0803056c130001e1c0434000e2c84d800600800c5b01310880a008000a70239b8805a0805c0b00123c805c08002870800335009efd0048205654004631cb90000c080156b01fc688024081304b001590800e08024cd00910c80100800059080021d069dd500ae0897feb00001880c203928403ca,
  0x806b4100edc8814408034af000f20801c0820275000438801829d8b80012340734001a0800737002060802807a3d0002c0800ac10031a880d84f7f0802980800f310034c8800c0d08c006862fcf2c000608005fb002918800a080010d080038f00ec05000c15cdbc004208011a5047aa8805c0875151000140800c08103ed0000f8803a6e067c002a7f22a0003008004a300b40080800818f110001008006081ad7700022c800a08000bf034aa080062dd05c00329d265000543ab84800365e6ad4000608007ed00ac90801c13d388015c080001f1004a080a80800a7f0059d0806e098912100001c802e0f88980018080003b055d88800c08001370456f08008083774b000080806a080366d000e1c80e608825a1000020818c039f08001e01c30401da2881e803b4090d1e3000010802801dbe00008082f2b100005080780801da5002da0805e856134001e189bb80026,
  0x4d3bc001003768c006008000c123c814803608773770000308038029ae0005e03a6bc027e8cb35805fa1b39a4001608030850962e88008086f7e7000068801008029f30048d8800208013bb002f448018070964001c08009ef00acd4802426eb6c00542592cc0042b561580002dac3fc0028091128d00003c800e1de2e8002e08180170000b481d69a8f80001806f2f0000606e834000c080167501ea1cc00c23930c004604ff68004e1b558c00a2086114b0000a8801e03fa4401501f0c5c002608a38000c4cc4a580072271c14025a044a2000d60811c5d00036c80aa08032e9006be0807c080014b0147d8808608b16c019628ae50034a0692bc000c0801169002bc480160801cc900d0c8804a65814400040863ead000054801208000df0197588032080183500161c807208001070523908054,
  0x2a3d00004b8d568002608030fd0249148004080131901260c801808033c100cd5c8006080316d000f488198080023b08003770312d900e40801a052079c0814412dc380068081fe590000e8808e1ff284000c05958c000208007eb00619080060b5f7c008a080035b97f5508048080076d03fe80807008002650076e08410039e80012a080220304c98c800c158d540038035a0400780b7d24000c0803cb50136b4801c0740c4010a03e81002d008006b948dc108004080c277000738807204c434002a0ad970005401fb18000c250ad000300815adf000390801a03a8d400760801ba70fb07080260822d110005b480048cc28c00bc11200c0046080010d029a48801a085f167000134803c1fdfbc00460802b69002a60800204504c001607467000140efd98000c0805bf3009fd0807202069c00deb34890010c08006cd01f6c8806e,
  0x2f748001a0832a89000104800408098fb000c9c809c3c30fc002c01db240036274820004c754998001ece7b04005a0800925001a5881220cae5c00c4080074b001f2c81ca0800907040d68866a08013ff027114800c36ce1c0044b8be9c000436d8cc000608015d7214170803e081bf2f00020c801c39df8c002a0835e63000198800c18b8b00014a1bdf8001808020650078b8800c77d260001e0814c8d0001f4809062a22c001007e8c4003007b5dc003e5a3638002808006b901f60880b617864c0096952be000820587340062080103906678881c00800071080024b057bb9003c08020510047a0801e080055104bc5480209d88d40004080ae590002f480ea088495500004880065e638c001e08008dd0a7e80812c080122910a4d880ce2668940246080028d027d0080061cb73c006a041220004a081975f001174801e,
  0x80029502fe7480680800f0701ef2c84de2f3e2000c60e8c44000224f9b00024080006108001514d30c9400a0802e9700936c80660800985002178819808000ad01b648803c1000017080004fcaa1c100080c67d0000c08d81a9000028807c080028d300960809038f880008c3c1aa800a0080685d002478804a160e1c004c080078d0038ac802c080121d008834805208011150a7100801a2be38c0018080215f001db480580c04d40042021a68003e1a2714014a2e353800ea08008bf02d40c80ae0800397046d1880de08002f901c3f485ac0801b7f0516048070248724000608000b5046b188008080fa430001e8806a080585500063c802c080460101d38c803c093ef4f00002c8024080285d000de48028057e34001208f4fc7000018806001f9f800181e7938003207beec002402014400040802683000e9480422a04b000540827e8000608016a9020afc800c7816440036,
  0x56e9e400ae0817c6300010080340800065080006d07ba990030080315d07edf88006080193301b3cc80080800b9b007dbc800a08065f30029e8803c71c670001a19952c003402da14006207253000221b47940102a6ace8004e080413b03c60c800608066d100894080085f57f0006608084f10003bc821a034c50014674f31405f40800cf13391b4801e08333910000808084080a765003158801c06d5c0000c059d78001e0de69c00120358080038039b18000a1a16cc005a082c773000b108084080668900f438800e08008e1c0c9c480120817761000ea8801c02ffd000360829339000144804a0801c190081508034061ff8002c4ddc1000e20f585c00629f62780024a6b280002e080001d080001f1f0cd5002601c1780018080e7670000f880280803367060b888038247dd80024080030105c2a0809c0802027003c28805a080269b0071848004,
  0x80a4c500489c8024d684140044080152b00407c80460853521000030804202723400fc03521400621a46d0003c080cec9002ba8802405999000720807a270030dc83a84901fc025e0800ae73639e080641504c8008c0d3900002a28b6f4007809ab5c008e7f692000920810e0700085c807620d390007e096d0f300000c80420800869002850803c11b278008401be10004808000650800241027f0100180800bfb455cd080600801b7f0452d08024080421f00160880268e204400180800e9520e574806a01eeb8000e035b5400064d1ef000160800119011904803c08225bb0010a4804a38cc18004608002f9080035b00decd02400842ec500012c83420802669002dd8800e080043f321244800a61a448003208140d1000284804c08000477b0a148074080010f080026502b30500303f4b1400360802a4f001228803c04d0f0003005a05000540805cc3000dd88366,
  0x9e900006a19d0ac003208002f508002f900845905f80899fa1000018800c080007f08001fd07e541001e082742700021c807801ef3c004ed051c8000605e38c005008063670015dc8088080155f33282c801e08001194b3c00802c080092345f0c880041561e000320fd954008808032d1004dc480e0080c8ed000284800608001a33612a0802e4e4cec005a0816add0000f08002080697100748c808e02b95000421ffbe4002608b869700002080663f3f7c007c0800c4102fd8480420800241da9aa880320804643000a3c808a08008db01a920803c08002ab060418805a0e97040174080025f0321a480220808f650002288060563448002a080038f35025c805a08004a9007c80809c0adb080294b16d2000d20852a9300027c8050b0fda400700800371010be481f80800883030c54818c0800c91047c34800e5105980018080167502ecd8800c0800191a57d50805898fe20002c080ae9b00c478802e,
  0x800577173fe0800c084dd8002e022b84002c0806d3100d9b48024080491f0263b48054593a14054608135c5000238800a0a4e30b00000c8002080120d1a4380802e05157c00360800a810042a880b408033a3058590806808032f9016e808004080019908001fd062bc9000608007cd00ecdc804a8dd5f80024046d90003c04cc1800484ba988004e08007bb37e02c8088739cbc004e0801181043a40800609a884001408081af0010dc802a839ca8010e579a0400961ad1f0003a9bf5a401f40800e7d126c94805201cc50014408d8b801940800acf0070408010080003508000ad0d326100260d3b8c002e08005f302365880fe0806d9900efe481ba103848004a583c3c000415b4e40060d04034000c08018c700af8c805a04c0e0018e24525400400808d910008c4801a09dacf7000010802808022bd0018c0809808000659e359080c0080e4eb0011908048,
  0x80df4b000fa881e80ddc4800300801ab901a468800408001850260d0801a0c52f4000c080c30700116c811a105230000a080051b68994c806e0800257094100801008005516d70a080f0047700000e15c89c00820803d7303df208044080146b24a1f8802a080221b014f5c803a08295d3000a50801243b4a400f00788dc000e0802bfd08749080600803001000df0800a080f11500284480362e5c90000258a18c0018080bc5d00843480041845cc00600802383026b1480ea30d6e001b0080075139390081d631d1a40012650210002e081de9f0002f4801e908a780096080124700699c846e0802b33000990800c77e7b800300806d7f01b768800808008150de4b8804e08031670008bc801001a01c0068158f3c003c0be42c0016142b48005c0808759003d60801e0313040028080b939000a5c800808075b50042a480040803e8700a5cc80c8080024b007c7c8006,
  0x80010713e96c802c036104003a080416b000828802601bb84000a080040f00b3888080b99408000c080a5c5000d70801c0800ab502092880d4080033534ed1081024a4164004208005650052e88010060d380066080028100942c8074cbdd9400160c98880026a16c2c0022314b68006009f122d0000188042088b9490000fc8056594598003c0e15f000340803fe90004c880da0e1dfc019e34b50802e8137578021408047170005a08018080062b0070b0805408000df47314880180766f8003002d1680002046534003c762acc002e08064c10017a080ea19df9400300801f99004074804a080293f0031e8803c0809b9300166080100800209565a40808c08003ad00548880540800061206600801c0270a800080800e090030e8801cac1b8000ba715344005604b46000120800829008914802e082ca0500006080f8100019109c1908424,
  0x27ff240090cbbcbc001a1741e8001c08000675d00008096158f7c00020801d8906c25080124260f40018084c0ff000214807e36ba800010080005308000955fac61006c0800ed504b918801a452254005a55bee0027008000e308001f3019c41002e08001df5991b480500cb502700000480a20f7a8002a0080014b45b24083b492d088000c0803055017e40804808236570000708046083265300098480300826b67000e04800c04ce9c00061ea320000801f210002402d4e80006080016f2ddebc80168ccbb0000603786c001808045af03d76480300811c03004bb4804e080e7cd0001f8800c0813a030003c08008080044308007d30043f100042588b800060801ac90018cc802a614ce8009602fcc40048020ff4010e0802a2f0059d080303dd790003c080020b0479288012080013717bc1480fc987aec0008080028d02354c80ca68c568012e056fec0454,
  0x4dfd2c00160f2cb80030080018d4264c8800229bb4c00180802e7f00e5dc80480800fa7001a548094064d9400200803b9f0080fc80169685e00030088a40002611a67c004601d41800f65559e4010408007b500d414836408007ed010f5c814614d6a0016008007c3596be0800c08005bf03e2c880300800a3101876880020e6aac00480800751966ae4802e080049d003048812e08078d300b3d480a008012b903ec34801e77d2a0005008b929f00008080122df35c001210469800160817e7f000ce4802c080102500e41480420800455b56c108034080243d009d688044080110b0e2cc0809001c460003c08000c503954880220802c2f0b3f7c802c027464003c08199af00065c80520dd670010e08000bf1fee34865a5168a00012080ea4d00138c8020080015b21a80480120801f750266f8800a0802bf90bae34800c080ecf50007bc8020030fa4009608012bf0d5a00803a,
  0x80004f1aff4c8002080e63f000848827008011e70dbff8810007ce4800180805d5b001d28809c080006b671010801408d573f000028806c1f59100022080594500072c80082490dc0012081235b004a68802a08000a7453bd4803608004cd08e1c8800a080019108002ab011c050060832d7c001e0832da300052880540800025285300800e080044548a65480067fdbd802041e3a7001ba0a3c46500000c80d8036c9c03120800a3d6267d8809c2c4cf000780800013080010f2fbb6100180412b0002c6b2fe8000c08033fd000dc0801206b9e40114081476500131c809408013ff080a24815e16dcb0000608025e10015bc801e0e26d8000c0821b57000190806408000d32231e88008080074f012d2880be0bdad4000206182800044e5df000da0212cc0070080335f02042484a6080008b026db080180803d3f0515c0808e1ac124001e08080e700fca88050080061fae26088046080076119b054805c,
  0x1c6c800300805585000c48808a08010a31fa0f480d2080023b93ada0803e0807211001ccc8058080183b004344800c080006d080009d026a9d006608052a50016b080442894a8004602061c006e8d5c60007642b79c004808008217cc6d480321e33800012b951cc00300804787000544802e08003770581a0811c01c5f802f20551dc002610376800220803d750608648102080179506f57080a20802a97021c2481aa0800b1b0750a880a4110050002202d54c000608000d3869f408092080044300364c8096080082300ccb08022080012507ccec802c08006790780bc80ae08004cf026a58804e08000c12cf09c80d607da90000808d3200006080ba650009a48040374154000c0803ee1000c9c803039d824003808002930646ac8106792de0008a0809bb10001bc80380800773151d548342084726f00032880400840229000108801438f4d0004c0380580038080310900054880d6,
  0x800097017a4c8028080f7d3000ccc8056080a1ed003770801828c160001e22454c002e0800fad02ea58800e0298cc00880aeb4c001e08035bd026a60805408302800120800083057684804a2a09800004081600f00088882c608005c900805480dc08000c1080067f01fa1d007a0807ea7004c40806c87266800d680409c018208028970057e8827608312e900007c8066080043f0af000800cc87cb800240801159009b2081da362854000a0e31a80030080035b090678803c071700003c1bbfe8000e0800595b88d4c801c08003b91015a480120586b0003001acd0000220c81c001e0800e5702d410802201bce400180800067080028d0bb6a50002082d8d70003e880fa0374c400aaa674d0040602547c00a80819d87000204803c794e5c002403657c000608008510061f8804a2ed79400240800977008a5c805e666ff0003815e7800004,
  0x80393d02217c8048080312d00852c805a080000373548082042802a80030080a6bb0092288054080042d363e70807a080089b04a9e480240800dd3003f3480820305700078080026501284081ec09ad88018208006f700f74c80280803413016e3c80d47d05dc0030080051101b82c80060800ac1040d008064249558001a0304940036c8939800641a1450004408052150047a8803c0802d1f0007708082080228500f9fc8084125604013452567400b25e19880050060608004e16ebfc000a08211af00028880784b1e18001a080357d006e5481ea080dde7002f1084021baf440008c3c824009009a78c0052033ca8002408000f10fc5d0802a0804dc902d5f48044494d1400a88631c4003408106930025bc8020080c31100029c8046080051b00c6f08044080033b00467880120805e75000484800a331bf0010a0801529008abc805e0804807003ae0804a,
  0xbbd04001a9b3968024c278770035891e300000651378c001e08b32750000a880ba0801d210e1ec48002072440000a061b240078081aa730002c4803806eb0c000a02b4b8000e0802911035ac4805829f34c000e08000e501d050804202ec0c01da0802831005f68826a0806d3f000274802e079cf8000e08045530009dc804e08123e9000370800a9fbfdc00a4b8010c0006101fa800dc022bf0020c08015110010288010083478005a0b942400440809ef90025b4801e58bfe000160999e400120801cb707ec90803c0800acf007578800624cdbc0038119a0400042c7e040042080013901db508020138190005a080269f00ac3480700804357001f1480361f7c10003c0804de10172988036080c8530007d4800c080003d08003ad09eea5001a08012b5002c60805808028d5020eb0804808031f704d760806e248ca40160,
  0x803dab00246080123201b4000c1745c4006816f8040016080201d018d088030080010108001eb0c56290036084a2570001448272a02038006608069c500256c8142080602f0002b880240803e29004e60800e85d7bc00a018d2fc007808002e7018edc807e09966c90000188090080181300a7888002135854000a01b66000060f4e0c002a0c450000e608423af00043c811a28a90002d008bf569000020802202657400020802fed000c088012080240b00236c803408064db0050648050080009d11aa9480820800445007ff8816208035d500dddc80861982a800040948337000030803c080034701f5d8800608176ad000da4805c633bd402bc2ddc1401f208000830222a880020628cc0034081f90d000bc4802a2914c800563f90440030080885100029c80060804a410044e0804e087732f00002c80067343c8004c052fe0005654def4001208060e9015e90800a,
  0x800599004ad080ba0807d770013748134086374900004c808e215b38002a081bd25000084804408053b9003aac80700800841dcc914802a3315d8005008035170071f8805a6fe23c0022c9d95000d8080006d08000ef4a004101ca1d6f2c00460800b579f3ba0801401a9d8002a23c08401cc489b0402e22f5308001a070a0c006008002571325b48010080079f96b43c802c04d524000627a0100096098751100001480ea080333501ab1081c808003cb005b40800408004810088f880420802b99004614801408002591a8e5c8084080673700157480a60ecc58005408004cd366390804e0800373006d74802a080095f0184e080380803635003fd0809608602db00003480a06adba40014082106700079c8018023d740006080035b0148a08028759f3001640800d010056f882d066e0c802c406a7e00084081794d0004488004180001760d23080542175d800080800017130d08807c,
  0x27cc8004609030cd000054803003c0b400120ec148001406b870007208000c101799c805a0801c450062788076080055704b384804e0801bf7001ad080320803d9d0062cc801802e424008204be2800aa0799cc00d003456c024808000c5034694c0ba08028db080fc082c4080351d00234880cc080420700362080e40800833059d08801e08008050f41148064080007f04016480540805345000ad4804a118688000a0482040048080454100191480f820f3440070083298900012c803642610800120807e7300a3bc807407684c00280800a6f02223c8018080113900519c800c72cc24002408010b12cbcbc800c080281b00234c80600800923286c14828e1d97d8006c0800083080018501b3010008026330006008a730000602c2f4004609bb68000e18470c01cc0802a6b000bac8012080217d0006c081f49b2df800ee0800e2126ebfc802c0802e97000d6c800a,
  0x80538101786480240627dc003c3b89f4007cc69084001a08cee0d000028801e08022db004a74835e02133000381b42a00258163850001628394402d2233120001c08011630035e88032080006d08000d322a90d001c08001c970de5c803608001eb010ce08074ab8228001608007cf0f0924801808003552f6c94806c063ad40002080010d4fea4080c6080340f00a07c803008615f1000064803a0802d070095a0807e08011810010bc803c0801a7d0610d4800801ab6400480808d850016dc807e08005cb07387082be81f05c0034080002f079134801e08004197aac308054033cd800480241f8004e0800dd503fc6c80060bc2b00060080122311eb308072080a3af00095480320805a0d013258819e080106900770c82460800923006680801c748cf8002408000fb08001f7060301001217e55400420810cd30012a8803c08000471d35e080240803b8100376880e60e212c000a27bb080008,
  0x83805d0001308006080c065002aec809408000ad04dd6c8024080078dd0d1fc8020080102b01d2cc83880809733001f7480260800427062a68831617cb4400240a8ac7500000c8038030b6c00280800e0946ca7c8080088d4d900007c804e43a0f8001e0800dbd05e36c805401e64c000a08010790032d0803608007730df284801eb0a8b8002008ba3a7000028806c0801c090756d0802e82140c004a08011e700fe0080d279423c00420800ae70018f88040080046308b36880140804e170010d080540cb288004801d0f80040509598004808001eb009a38801202cb7400360e23c800621ee72c013808005091a3a2c835e08001af141af8806c025a100174071ec80194661a800040080143b14c7008012080001708000356a395d000215c8a8006a08da815000024802008003fd00f014804608168fd00034880e0080166918a108804c08009556f3060805c337be8010c0800ec300eb50800e,
  0xa8770005808003d7004740802a17016c006208012710044988054080b165002000804c3bc568002a080152b129dbc802002011400100f137400126f8a3000ae63f3cc0078080052f59ae6482760800cbb00127881ce021a2c002408083350004ec8110238d1403ca080079d00264081984986300072080745d00d1ac8036080001f0b85c080323e0714000c08335b900026c801e080e81b000398800c0800be1826490802a086e640018032324003401c0d40026045fb8009a042e940012080191b0b0220800204bc64001e080010d0309e0801216a2c400840828e610002ec8142080028704c650825208004c703c8c4817608fea0021a080170f00344483c20937a8000605b84400060802e03000610802e14d4bc0012db3510003e08007451542bc8016baeef8004413bfa000520802e9d0006248012084179d0000788044,
  0x4be358000e0cdc9c005a2d1438004608001b7328fa4804208000a7022a88800c0efcd00012080033b080067f006fcd001e08008f905d75080360801acf013554803c080156b00788480b0080002f08000b50d717d02507ee2a4009808001bb340da480f0080052f05005482623c4f08008a0802c3503858c8006261438000c08002f57b5ac0803601afdc0128080044316d7bc801e1425f800182df0e8002e080092303ba248020080253d0506fc80460800d852066d0801201f02c00120800f25010098802cdb455001660800f43023e74826c6d683400ac065424004e0800eb107ae68803c01c5c0010417b4480120bbbb18026e07ce84001408003f108004c100691500340811ddd0001bc8062021ef8001c0802513001470800e08018c705b1fc8012080008909ab50803a208bb400aa866f3800400806155000c78801e080beb10029648038088bdc00181ac57c001e,
  0x801da5058bb4807e462180000c0805b49000528801e5abff400120f6d9800a4028e40000c080092f04abb8803a080066500398480b408ff4c005a08027af000ee8803cdd2ce0002a7468ec00ce0877b09000190808214409c01a42593ec017a08029a107407084742d7668005c0223300016080abf100024c801208007e103a980800e0800a491507e48030dd8d0c0010080021d011ab480060269e8001409acf810000108030080055d083f508060061190008408005d182b3388082d330ec00660800da3006318801208b95c00260813b6d0001888006080f44b0022cc80060801db3080b1080ae6ea9640006130768016c3c2f100032095183100002c8102080041b008e4880e80802417007fc880bc08007db010e408138171a90008a08007ed007f548244080015b08001f704a2bd0030a6449c00f82aaaec023a0803d0d000d10800414d3780030,
  0x12df740024080ae4f0002f4804a037090008a080e54500044c801808201c001056ba9400365c1420001291ad5408041cb144004e080669500946880140802353001070803008003fd02071080120b8db4000608043ed0014e080100800c072466c0801e2f73e4000c3bffdc0044080844701499c8048082465500028480de08098810019e8802808004c708b0688012080a54003808030fd011d94802a24b12000280800859d791f0805a080062b0029f480800800df30015d480040804555002424802a0802b9700720080380d83b000d206ac8400cc15f544046e187e58036c097ca000040803161024498804a0e6ffc004c08071db0182ac800e0800611005530805208008a512a2fc806208000a3080024b04914900160800c8904212c80240c411c001203fc90005c6979b8000a084799500003c802005b68400240800d790204ac80360803103000a70800a,
  0x800ce315be248010080004f0db81c803e080007f03acc0800c2b94a8009030918800660800e9b0d1d1c800a299e3800440800167018d60801e02665c00421ff1600064080349d0124c8808c08032d101dc8081d23ca62c00800800241080025f0113a50262080098f01fa58811a10000252ba64c801401ce94003c0800397131b0480e42af78400961d5810001e08057a1018f4480a00801a87001764801a080dc5100112080600827737000460802808000ef0476d08020080c857000a30806625eddc00f658784800fc079ca00010027480007208008330227c4804208004a91548d8802a0804897008b7480660800529006ac880500d6a9804d42accd001ce1e6fa400642a97d400121dd8880018080c547000b888006082b583000114806e080151101433080480805eaf002a80801e0800c910ff49c801803c094003a0e5c2000240827d79000a38802a080bd6700038480fc,
  0x2b5e9800160807c37000e4c804a080a4c3002d9880120801b6b00fe84800c03241c008a080004f04e8f8801c08000ad0274208062020be4068a080035f00a2e8804c70119000020801aab005654804608009c755f6e0800840d1b000220800b23001bcc80c6080011908002930a8fc1402008018d900178080060802683003cc4809a822b400128580f9000824c8d5c0002080b7c100098880e85e34580002080146f1571a4803a08008051625a0801e08002cf01137c80020808ad701016080120be62970000048058080007f02f10c808c08016f707df3c801c132c6c003e0e0ec000120800cc7001454800a0800e95109128812e01a144012a08dc81d000018839c080010704dd608240142aa0018004332000a810ac70000220893c0012080063d0f4a388040a4d0780008115678001c0790e00014112b28001e08010a30909d4800408001af29540480080a8d940084,
  0x6a391c00541eb0d4009c429784003408010bb2fa3b48002080615b002f20800c08095b100aaf8803a08041cb0013448020b0e084001209b829d000010801608157870002f4801e08015c101dd7880440800df3101cc080060af6b40034080006d0c0fe480f20802479000728800a2819f400b60d35e8006c4bf0d001de06a55400b608d7791000038800a08004630078848024099a4400240882e5500002484fe08000bf0d77d8818c08ed700014080575f01bda880065f8f64004c2883540018080091d001df4801a0b7700006c080042d0062a88042bdfcac000408009e34387ec802c436a74000c047da400300803775000acc802e01b33000aa3edf5c00062a3f10001008001070800233029311008aa1826c0246893370000e0803b210099dc801e08b2145000038803c64d68000300801b730014e0800a0801639178c8c805a0801e13000a088038,
  0x80273702ca708150080015d02767081020bb444007e11ef100004080017f00d5a8803208cb335000094801c08e04df00003c80e608008410128e080161f866c000220173000060ab2d400581927a400600800853014f04804408010b10ccb2480160802d1f000e40800808be8eb000070801c0847191000348805a084289b00003c815c08005177539e48050080038f067fb4822208016b50219e88256081374d000a7480e60800ad9bc8d3080120b219c001219bde8002a081ded3000f14800a0800359007800800c08017a5000a68801e089d7b1000084804238bb18005408001250112808042045ad4003e08002a100c580800c080dff30005a880160211bc00720802ccf02d198802a088978500003c816a0800b51026ab08048080037300cce080404ac0a000380801ad707511080405b50f00140aae030006a09cc6c01bc0539dc022a080468b022db082e608016bd0018fc80060800c95811ed88026,
  0x80093500a924801e773800005298bbcc00200277e4002808001cf02e14c802c088b3400520803f5f0013b0802008fdd75000010808a0800907005cbc80120805c3900107880a601c35c03f80448f4050203e658001255b5f40014080023929b42c800c02c0440028031b9c00920805c4b010fc0802408000e303713880040803a1f0051f080541127e8000208000c701933c80220800329065a00805c08000e511a788808ab4c7ac000a8fe7a000060d05cc00260832c510008f8800a080033d080047f004c8d01ac7cf204001c0800a81027bc4807e081a123000d388042a311b400680b7ab400961280080064089d703000060801a0800107080015b01a7ad000a08b8a17000078805c08014450f7f60801c080022d02fb98805a08000c5080044304aed500b419f26c0062047a580538097c380024080001725aa308066080013d08001a3046c5d00260802975005d98800a02ad8c00da,
  0x18cd9000c6080f2570002bc80220a5f60001408001a501ceb880a0786d68001e080a793003dbc80145a0afc0076080022303f19880260800ad9445a5c80b202191801682e5dc800b60814831000244810808db5404e6a30ee001c2082742d000214802e902e80001a5d82fc000a6b28a800360800509003b94802c080429704d854807c080014b4876d480023a116800600803b2d00ffc880040802851001e30805442229800360669fc000208005bf003ec880108e8bb8000e81107c003a08ec3690000188078080010d600df8809c08121db000540806008ee00006e081d55d00027480300813f0d00154c801ccf1fd4006c0b80bc0234084a9bd0001bc833608001070287a080ae01a5bc01e60800b510015a880629882d4001e08025d90447f8800a08b974007e080018d5c61a880320b7d38700000480180255d4004e08004cd4bb108801e,
  0x36ae8007ccc5d60006208001b789fecc801e87bae0003008016db02fc80801e08008f903607c800a5476b0000c02e2480062080534700b3b4804834d35c002a645b30006c5007f800820800b230a260c84d00c20dfd00000482320800e5d001470802c02d0b8005e0829e090005f481a68689100024080340f0192f880466e74a400300809d9f0033b4800608007790075f0816808005b31003e0800659dc24000e08112f90017c8801e226d54001e08003cb01af8080040806d250003788042080d1ff00026480081fa41c001e0805219002d08806a1b4ee40162096506d00003081c808217f1000d8080f60800125046734804a0804b77001f00805408004a9008198803c0205a00078080025101ed10800c080253d011b88802401f81000360807e910119fc82380802b7b00d02c81be08000c723ce7880180800b230368c880be0800115287154801e083190002a71f9c40026,
  0x72d9dc0046081bae70000a8805402529000f289ad84004c0920af100003c80080e5e4c00160825285000528801e08000530e0de480140e617c00d608007578a7518805408236410000c081740805a010008e881680d29d802ac0802add0c3d5081160800727062dbc82260801741007ea880bc080006108006f704b141001c058d58000e0b2d6c006a0800419056418800e0c085400e208049730064088018082287f000198804401a90000040806209013ba880180800557003be88074082989d0000e080360ba718f000004800608258950000888036168bb40082495378000c0800083080092502292100260807f61002dd48072092233500001081d80800fd300c90080aa08002e309a0fc804cc4b51c02ca08001df027780814a0800cf73e90c482220800151031038805440f80000140800a6f21a988808208002c500e184804201e0f00020080015b559d9080341db2480006080bb91000384803e0800cb91069608024,
  0x809509005370800c08015430310f880a8086268001e437844000e08017090cfc70804e79246400fa08902e700012080ec80066800b409f1600366080817d00020c804208008bf02be1080720800191128d64801008005e7011b8c80ce08005f301c1b0800422ba9800320c658bf0000048010080015108001c9015e65001e080071f002418803633b85c00063932d000c00800d8b2e5510800c080107b09ebf880240806c0500de30800c080207712c4c8801a080006107ce7c803422383c01020800761005f88804208224ef0002f480260800fad0097a880840801d4b00e480829a0813735001d2481e44340c400260531c8003a925284005c0801a3500202480100208a4009c49c68c00a8393dbc01ca07c1f000c0080b5870029f0800a01c314001e080033d00a2008032080086907abe480160800f430157b08006080b609000744802cdccb9400120251d8001c08006858d15308026,
  0x5779400e2b8917000380885b230000808054086ea3d0000b880169036fc0012080023b0817f8802a96e2a40144080cd150004bc82ae0800bfb007d50834208001b1088ffc8028080015d08002a101b5c5000e14542000040801e2f0116b8804205bd3400740afdbc01660800d2100132080140802593007708801203811c001c03eafc007808004097368b480061c2ba00008581a70001c0800161080036d00d5490014039670000a0800af301f5cc8080c8e57c00844354040030107294004608004fd05806880c0080073709f858802c21d1b0012c5098180190618c4801bc0816025002520824646e3e401ce568788000c0805111000420804408003590135f880480785f80012081c3c90011cc80b408000bf0511b4806408004cd0361d480060802f57003b288074091840001c2be1380008023488001e080010700d8a4801e08001b7015e008028,
  0x803091083000801808190930018d080880802905017dc080360ea1740042080011b013d10806e5c1dfc004e080493d000d188118230bf8003201ba840168038474007e8c1a58002e0800f0d0649a480b00854e6f0002bc801862f644001006921c005a2d3228004e63d50c0138d4351405720823a71000f08806a088f80d00003c802c0804fdb00ebc480420800cc70025a8804e0849b6d00010c8048080013700b89c801c03c2c400360586c80092080541100c52c8040080335f007ca4807450744c00b40808fad0054d480721bec5000100804fa5000cf0801e08049e100903c805c7b96d4019e3e4e2000220800445058fa480480328d4002a080004308003fd094c3900300800a8518a4e8828e2c4834003c0800fef009864801a080005908000a30e83f10040611fd000c654732c00140800ce500a82c806a080009708002b3081a69001a0c3cac00120823b250010f0801e,
  0x9ed8000ae081f75d0000ac802e08021dd000d0880440800a6f0388c0802a1c2f5c00a60801ea1062ca08032082216b000104801803634c0036cd3d20007203916c015c08019db00931c80d0075aec007eae295800ba0800d8b01c05c80320800c8903011080227b3984000802edcc005a0b683d10000088078080149909a56880e251258c0032080146b2bef708108194f20004208042c500739c80540804bf7000d3c81020800de500a4b0808a09364c007e080d9ff0001a080e20812d73000294802a080060707c878801408402000ee0800e75118f1480fe08013370fda08818a5a4d7c0086080023b013888804c08005cf00dfb0801e03d53c0054ddfd84012208039fb02ec5880ac0245d000560802db300ea7481a20801ec1000ba08324281358002608009f700490c80362f96200046b786c400240803055042c8480688efc0c00180963a3f00001c8006,
  0x80016f060400808a9ad78c00544e02fc03f0027f740022080022301aa60806003a7a00018a676d0004405f698001c08019ed033db0802a080153700cb4c80020b00ee100000880400805a9d000ee880c05d199800320746e405be082cbf90001b880120800bfb002f24804608000c131d3888006080654b00186c802608009716be190801c01aa18004401ae10004c2cca48005a08005990071c48080082be6b00036480340800aa918b7fc815e08054a900d1008004050ad8000c080198101536080081b45b000169e361c004a0800c7306d85080400801fff0019b0803c06b3e8001e0a9258500000c802a08004cd011aa8808ad8db0c006e0800b990029c88090d8b97800280800115080015b043de905100800bb90049688138080175d08860880c0085da87000048803e0801ebb00f91c800a0b3d7800323209a40036085c089000068800c20e360004008003057ab3208050,
  0x80042d0664b8800a08dcfc007a0801a5100b870804608031090010ec80a208032f902352080d808003c7004290809e08024c500086c806002431c003c0830ce50000748060080413f0078dc804817323c003a0800fef067368802a0892c27000024807e24256800420800b8d002eec80740e045c009a3995e8018e0800b034f372c81961be280005c5d3fb8005e10f56c022e080a1e30004508386080e76100133c80061bce480018248d38002808002651a11f880080801ca30015c880100a9ae800c2080cd9300187c80d0080a52b001284800201ccc0004c06e53800061f9584001201bee800380800655641c18804204466c00221d0ac001620801a2f05a864817a0800fd91231f88020080006b1159888016192dec00300801d410167dc800202814800044b2310001e080101f00512480140833e630000f480420803653000908800a3da034001a,
  0x23f500066080011b01663c80060808c3b001d78802e0800dab00804c81020b0cb8005a08039010004d4820006e0cc005a0814ad3000a3080064d150c000c08008bf0021c4804e083da0300005080120800de5044294803408030fd002184803208f3e0007c0800755008358806c083b3c500009080800800905a0c5d0825c62b1e803fc22f4a00026080026900895c8012080153d00181080660fe23400100290dc006e08004430368d88016080952700030c80448cd0ec00227a217000020800b1b00eb6c8018080357d000b0c80e2081c4630016c8811608032f3001c1c80120802267001a68801ccbb4d000180b76c0003804ceb0005e190bfc00aa1256c00024ad99c8000adc2ccc001e029e98008408161e70001e0802a0803983002d2480e63f088001ea08002393353dc83c80fd69c007608002bd2c1db0801408157a9001208802a080095906980c801e,
  0x8004b1072b34801808006bb0041ac809208163f7000dd0806c02daa801240cfb1000e4080004f075c18816807cff800a2a69d1c02f42979e4002c0d7b4c00301b64fc001e08004d5be4c4880060803029003d84809608040250045e080040805e21004db8807a172f7c01323695c0000c34c828008211da44001208099cb001e008018062b50006e25c7b40036080033500a3b88022191184019208009ad05c0a0804a080103f02987c801601b8a0004a0837d63000044805e4c07d001e0034ef00066080eacb000a8c805c0d9ad4001e080016706e0b0807e080078b005d1c833a02ade0027608023ef001d7c8032080085f014ad080547513e8003c466eb000040803e63002ce8808a080094345d47c80020371f0000c080152b0028b8801203bf5c001643ef4800ba08003fb06b36481100afff4000a080aa15002e808008,
  0x80068391a9b080120804807005804800c0eff9c00040800409050cac8044a56314006c0801b3b00157c856208004930030a880020d78fc001c080033530f12c805416514400a20805125021240800606f48c001408004b11e8444802a71e348004c2841600048080033b09f33080120655bc0056084768d00034080041927f8007808004c12ba5c88006273ec400ec01d7f400c03f5e0400461dc7d800a810501800260ed37400b44f459c00240801ae300428c80720800301006a8886540819aef000980807808090c50007f080100811f2d000b10809e0aa534003c0800eed0096d48010080665b0070748002080067901551880281ca9580012080904301092c80baa3653000540806d61010fc880320838aeb000734800a08009a36b40308048080312700b40080b62cff84017e0821905000a08801a061d8c000c01c4a400ee08001cd80a7508036,
  0x4e7e8001611fc940012160e48008c3c5d800030031e20028e0800d7901d24c803c0803571001fc4801e080570b00583080282c13000146080271702a1348052080c22f003450802acb1b7c002445324c002a0805afd00162080421b2f0401080805dc70006e4835c0802eb1000b84804208025cf002050801005c790002408009590107e88062080475d03a1fc80042f4e7c0002080518007e1b704c003a0800595189828800c08005270629d08002080e33900397c80840c26b5100000480100800c95131dfc84f8080927d00219c80a208000b32674508014089d58003c022a3000040f3c480024a37d00001468ced800babc398c007604c87800020801a2f004a24801615e1a8003e080ed110003c481c0080242901a4cc803e08023950547f08078080215f003fa080d00cd2c00020080e7fb001f00800408121b1002dd8800275547c00d2,
  0x8650ab0002548060b4f17c00ee0802e93001ff880020802fab00760c801608004fd003b5880063f6264000e0e3d20003a027b64003c098db4002c6923d4003a0803e6501e3a880920923cc015a572df00018d562a0004a08062a500e06c800a080015b0382f8800c20cca003780811a23000450842c46cd28005c01ada000480c851000720800833001ccc809c080e61500302c8022080078b042210805a024534002a066cd800180b6268001208019a301edec800208011a7013e5080360806a6900947c800a08000df080035b0558f10018080010f0cdfe080089ef4d0000c080187d000d28801e255d4c004e0800481372da0803008010a5443c00804208002e708004a900bce500f0080ca4001808018df1e28cc802a0801c190f54388028085368008c0804483053ed0802208013071562ac804401c364001e01d758018c08006070d5d30803c080159b0079e88018,
  0x15d1600046080383300096c8038080440902536480904cefc4001802b10c0052080062fd37f70800c080b9f900934880d208013eb0a845c80080259f4006c01f514000c4905ac008e08015670011e880307bf9a800080802af10686d8801608099af0001a4800c081250500015c803e37307800d8753848034c080044f0d0da083c60800029080011b091b55017c1e2864005e5189a0008601a0ec000682e3b800040802485022440807208050290003cc8026057a30000408093430045a8800e06df3c00220822d110004c880500800779005d8880300802f09000fc8804002e038000e08015053348ec8046080015b1d8500801406695800a60273cc001e080263f02af908012080040f05154c800808010b1003ebc801c02d9cc0342575460003237796c03e40800a7f00293c820a01a0e0003a4762140024080059504feb4801a0834ea700005080ae,
  0x8001190800529014ab5006e0802bcd000f288082d45a1c005001c8f4000a080007109fc90802a08004090d64c48008056b6c0036141340006008000fb011080800a0800d550b3394806e08006a101bfd0802a9190ac0064028eb40050541bdc016626a7c800180808c5d00e74882b80803dab0155b8819408000f10ba440803a03f864001a08004095de8d8802a0802195030c64801c0800b03317de480201bcc04014a080de41004df8807c01bfc0000e080d8cd0006bc802208001075b34a0805c08107d1003878805a032ffc00cc081def1000c3480dc0800097080010d02af550024a4c814000e0803afd000c40809008012c1091b20800c0800d0f00405880940809a4f00036080240e7468000608006a106927c8012ca234800560807c9300037482da6f09d8020c08004b11b75d08294080b4770002c880c6082b76500008c803408046cf0024e480060801d41000918804808040eb00ecb8800c0a7ca00020,
  0x8038e100a08080062901cc00a8025d4c001e147408002608004cd01e2e480220da838000e0804115000394800a050418000203ada4000c04cb64000c08008dd057e74803a0800301043c808008080092508d950801c1ce138010a08223e7000c6480960807dbd0047c8805e080108700a8b4808c08000e3039934800c01a7d4006638894000529457ec02e2080060d261cd881c2080087107f2b4827c080051b24ca4480c07970ac00de0800fef006120806e1ef16c000c07c1540006080019928bc2080b40801e4f0b1aa8805424bf90000a0800bcb4bae6c806243d008004e0801a69032a8c807608006830027f0803808001c107d0c08030472460001609222c0074080a7fb0003d48012080421f000998805a08034d30004fc81a802b20c023001bb14000c053294001e0800277053f90804209db34000a0800dc90fe088803c0809a750005a0801e,
  0xfd05c0096080019900e53880720215dc0044080220f03d62480840806e3b0185bc82c2c3087000086da20000544184980030080a153000cf8809008025310023a88144427090004802abc00072977f8c00120839d8003c081784b001dc080ca08070cf000b348044038404008e080008b0800293058a59005a08959d700002480080801da500a2d4802e08007eb0086b88018083210d000228802a3ad034000601a1a801f8080037300541880ae0813b1100023485040a0a34003e23dc880004,
]

theorem S0 : RSFrame.seg 52999740000000 52999740997534 0x410400000110500114000114100000414410014410104104414004510004514004514510504514504114514114505505515550115551114114554504154505155155144415555154514145550555545555150555105104544554551550155450554514145115554114555115500551545514514555405545555511115510544545504514455514555055555514504155555054554115515455155555145555555510555555555515155551545555545155554145555115155545555555555155555545555545115155555555555154555555545554545555555555505155555545555545155555145555555155555555155555555555145555555155555545555555555555555555555545555545545555155555545555555555555555155555555555555555555555555515555555145155555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999739991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52999740000000 52999741000000 52999740997534 0x410400000110500114000114100000414410014410104104414004510004514004514510504514504114514114505505515550115551114114554504154505155155144415555154514145550555545555150555105104544554551550155450554514145115554114555115500551545514514555405545555511115510544545504514455514555055555514504155555054554115515455155555145555555510555555555515155551545555545155554145555115155545555555555155555545555545115155555555555154555555545554545555555555505155555545555545155555145555555155555555155555555555145555555155555545555555555555555555555545555545545555155555545555555555555555155555555555555555555555555515555555145155555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999740 * 1000000 ≤ n → n < 52999741 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999740000000 52999739991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999740 <= b) (hhi : b < 52999741) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999740 52999741 RSData.cov b hb hlo hhi
