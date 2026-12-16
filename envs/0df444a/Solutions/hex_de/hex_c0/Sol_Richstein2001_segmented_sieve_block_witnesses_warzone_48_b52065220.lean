-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065220
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:13.136483+00:00
-- url     : https://prove2.me/submissions/3e246fea-043f-4b65-b157-88257f52aeb8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065220. Every even n in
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
  0x80042d156504804208009a3a59c90807a28e20c001c01a7840012083cc2f00006080660905b7700003c802007318c002e32e788004208004450419ac800e0f8f38000c08641ad000140802208051b9033ffc8024033c0c001e022a88000c080009d0316e0800c08107950011e8801e12cef40024080160f001d4c803c080008301e21c801e082790b0000f0804e0800a7f095784803e08015110ab29880161ea41c003c0802d7100167481b602e248036ece689403880803e77012384807e0803c7100ab0080aa038ddc0016699d80002a08008cb01616480062fa5a0001808225c5001470802a340b3c00560829567000190801e3dccdc00541e9bfc00061cf70000a20737ec003c4f05340066080036d0046a88010020b98000808049550007888054080011502066080100289800024080429101e3d8805a13f6a400aa08002b3060550959c,
  0x802c8100f43880206d2988000608237970000a48046031950000e801e4400ac0267840030080028d008cf48002080074b4b7e88808a9d492c004608000a71aff888002086ace10000f4809418119400b60243a0005408001331f7788803c027640001608094e7006b94806608073c9004e1880800804ec100840880047dacc0004a151e94008808088610051e481b86a3d9c00e4811b6406a008002e33051cc8002063a60000408017410015d880240805f77000a5080aa01e80c001606915000440807bfd000b18800c0890b0002a08030e504bd54804c08042dd0168b4804a0808cdd004630802e02e55400122684d0000203d1bc0028080028706183c8012218808002a08004eb107bec80a20800097080017b023521006203faac00224703e80128080037702a328806c0800b9301c0d0856408022030e00788234080045d3736c0808408014b1000e088082,
  0x354ec002e0800e7d027960800eb58c8c00343f59ac001808063b300026480060801a4d08ec2080300809145002ac0801ed73e74000c01f32c004a080103f001a08813804cd38005a08024790117c480580800d7911d3e4806001c0bc018e08039a1001a9881fe0ce2540010080e2570039fc802a08000590800151077bc9000c08003f514a4e0802483a25800180801237013668806e022e1400acbec1f4000e8e2ef8002808037a90004988020080023300b158803a0800ef900867c802408003c7b3708480a8082ed1d00024c801e080007f03ee8080605e7ac000aa0800373080051100d10d007e0802795004cf08012a8530c002844cde4000614511000060e631c00743c8d04002208034630009a8801208001e7021e3480c050cf7c001401cbac001e08048470026b0820208366e30000848606040560005c0800ec305b35880466952740080081d7bb00008c800a,
  0x8007b50ced40800a0269f40006bd7aa0002a08000df0113dc807808000ad0273e480320800199012ea8802a0828af3000a3480600800053152c6c8066080296f001ce8804e559a0c00e208f74800360800737476ebc8006dbda40002608000c11ed7d480700806dcd0071f480080807d8f0061c4812a0ca35003cc76d628029008004b10b2c888070100003b7a14088120709d2800d2080463300d08c8002080016f08008f500acd100181aff0000060f4984007c08000a3080017f02ebcd00383b752c001e06095000042f79d8007408003050114e080120800167052dbc807208012af01067880480800fa300126880220794f4002c0e9f2c00160800067048000808a32b71c005a0808c390128588066080045d0036cc80ae0825efb0001b0814608002e308002f50053cd00883f4f44004a0492e0009c0d6e98014e0df68c0096088cbab00006080e6080349700d90c80d2020a70035a,
  0x8001f71035f881060800e87135c6c80fe0b1e6002b80b251000240801f670011a880d0229ed80098080089b00750880581afe98000e080112d002b64801c05b6bc008a78a800001a08053e900127c800a08eac0b00004880240801525003570805008001250629308070080008308002dd0353d10006032b44005a08021c10150f080c245b6e402b0080003d03d4dc80b608afe0008408018fd0c4258809a081325b000774800208a96e50000a0800c1b4ad8001e673934002ea15d70005a08312bb0003cc802a346188001201a034001801aa0c0024080b3ed00aa1c8018080010706414c802a0801bd901ad188038083c763000208801201d0d4005e14b188006608021a10a50e4813e05793000920cdb5c016c169a3402d6082ddd500013880c008000b508001cf075a09003208b48402740942ef7000024805c08000c708008270143fd00160800565c9d0988020080078d949d68806c,
  0x81e84b00008880a006343800240794100038c119c00022080102b03621c806008005d18601b4801e08000a735b380800c075c48004e05c6ac002c088ad2b00005c803006f80c0034080006108000ad38efa501640934f4001208007c396cac0823e174384060c0813447000f3c800c0a37ac001e073e4800060801f51003e7c801408151bd00031c801e0800dc9074d688016080800f0014dc806e08012370078a080480800c730054d0801e265ff4000aa12f8000bac9d2e4002a083c3cb000348800e08000d3080033d06a51d002208092cb0030a88018080605301a7788020080085d013d1880543748c000521b1e6c009804300400de01b430004ca257d80036080357b008004804408da1f500007c8060080008b59956c8010080006508002570290650024080ab0b00030c815808ffa9f00004c831c05a294003207d4b000180801a2103c0808004080007f189198801839d8d80050,
  0x240c9c000808080ad00715c80120a48ec90000088004080069d08af00800c505068006c080031303d9b080060800d4f2801dc80060250380030037d88002408013ff000cf0803c080064908098880f20386bc01080af5f4016e3dfb5805e806df48015a080327b008f94801e0807a9300a3c8807808007cd06df988020080074538b058800c08008f901dc00802a080995300104c804c0800655011814803e25f928001c080062b82e7e0802a08035bf000624802a08008cb015138802c0800373007d20800a0893eb100002480740800463004d548108029e840010080008b02bddc800675127800260804fd90008b4800a0ad448008608082f900f544800a9ce2c8004e080074f16013481f8093be8900000c81d60b9450002408059ff000668801206715c02ac024944006c08009ef09a1b4812c0f7814019e0815d57001840802e080db67000b7c802a7fb510001a03280400d2,
  0x800815501aa480bc249ac4001e0b88e800047c8ea0000808016250f13108022055734000606810000a208002dd03468c81860800a996aee7080020803a6d0006c485d608021e903a300800631d0ec003602db0800340389a0001401dd58002a59b1d4008a080028344d5908070080059f064470804e01fbe400121ab6b0001808082cf0002408014080170f001c58813e03a9e40064a6485c000c590b2c00661dac300068080da8d004720800689bfc4001008018e5002cc4808c079234005e08008ef2c8860806e0c37fc001c046ca4009208014331ff6d88072baa984030a0800869856dd083320800617004d8480c407e084000801ef94021008003fb08005c900620d009403bf94002a05b6f8002c080a71500ae80800a081981f0000cc8152356008001e15b90c0016082998f0002a08006080ae4d003534800c,
  0x2dd0000640200e8030008015c500b5688174ab84f001f20803d6f05d534828a01db7800640267f00008080d3550003808018022f30000a035544003e01ad40009c0800b15104ca88004d3008000260ba53c00602845dc004c09536a700000c801842d80c007408021b30030148024081903d000bcc80d635b770002c08033070042c88034080002b080048b070cb10002784ebc00280801d7d02133c802a08000a7c9d1e8801408005f30068c080302d5ba000d208000ad08000df0474f500780806e9300c85c8406b3a0c000ba22fcbc001aa7124801320800c730047a4801e0819ba3001888801e08012bf002d8c800a0804f7b00313880ea085f95f00006c80300804679010854803802b6b4024a0803b7100093080ce0801733003a0c800408005a7284f34800e8bf190001e0803d2d016dec8034080049d00693c8008080384b0024bc8060329314000608075b9000d70800a,
  0x80006b2ce804826a08002830201a081a8027bd000b00647500132086dc9100010c800445462c00980801a35000eec805aa5cee0016c0206580056080010f03ab74806c08001f374393c805208000ef0b20208012080ecc3001ca48014080904f005d1c802a08006cd012e8080162ec3440006081bb51000198803c0d9770000e08934400c008221400b84c7fc4000e08092c500099880a808318f70001b8800408036f70085b0804e15351c00e4347e5c01c4576a1c04e001e94c0012081116d000b8080040825b9b0000a8803c08004eb01350080480596d00024080006b1c9f08803e080481d001b8c804c080127301adcc806e041e580016083c9f500012c800e080b10700725080960c6ac4003a08028810868b0804e0c068400180801aab048edc811c08019330058648048081181b00328c800c01fab40094081cf0f000dd4800808030cb04c3f480280800641009534800e,
  0x827fe30002f4801a080002b080004f1fd23100364123f4003c08a454002e08001a502d5708018670aa0000c02de88008a0803347001f5c80ba080008b6780c080360804ea101dab480f616ed68004a0812acd00432480169e30b8000e081147f00385c80724ee188009636c9c4059208000b3097b788050056738005e08b71c000e0f5c20000c5608b80006101abc00780802b3100b054800a058cc800483589f8009e019e74000c08045f70041fc804208054e9016c70804c03e6b80054080091d0d1850801a09e36c000a5f68f800720820665000e348050730afc0052080b8c7001c2080300f3e4000ea2da314008008048590048bc801c0801bef023b4480600d460400320a7930000a0801349003c9c803208005db0b34588076080028316e924808a080009d2f1a9880722a8cdc004a080029508006a300986100c40584880092,
  0x803983041834801c080266f00ee14801e444df800060bedf4001808013c300993c80722f85a800560824d3f000e5c800605570000460249cc003803d414005e08022bd001488806826bca800100800029207ca8803808296d100011880460801dd70056f48012080020b42e0b8800e2b48cc006a091128f0000188036080d97300036c805637b7900004080971500af68801a13c08400a0a2f354003c08021d7008f4c801870ce6c000c0c5e740006080017f2071c88066080018dbec1dc8056080079d1110108034156a08004e08001c118723c8114d03e6c03e6b47d9800a849b08802ac08000c71ab390804e417e24005216ea50002c08003c7008a588084073af0001c080e705000138802a0800e1d00495c80300803a1300b3f480180aa0f1d00000c80742e6384003401e8ac0008080e0030001dc800408007db06086480d20800655008f888042,
  0x807a2d005e1c819c1c0df4008605f890025602be8402881b2cf4004808022850012e4803e085c1ef0000f880ae0208e40018d50db4000ca90b4c003c55af2c0004425bec005a4bb3d0002408022ed0031c880261a6024002a080ab190053688018138908001e1ceefc005401e9ac00060d8ad800dc08007379082508108080009d07dd60803808013370dc4f080060b785c00a60800e27013f38802c0819cb10013008088022a1000200800bfb0074b0800c0d13980022080018d07da0c80c08df39c003208000972819f0800c20a4880016080010f18456c80120de3180008054088004e478144001e0809a4b0009a08096080b2a9008774801e081bae7000f9880100ab2880026803e4c001e5964d000ac081b205000e28811608066c500a81c80d20e8a78039041696803de048dcc0060,
  0x283740080080122300194c8028080025f07fc8c80260aafc800dc085b06f0001e08104657548001c081f0d50002a0800e080111501b67c800c08120f5002dac801e080014b080015d030b310046060924003604fab8003c080052f074c4080200802f29000a0080122819bc0070080e593000ce4803c08011f500c9cc800c8e78d4002a0800d8b0023b8809008030bf043218803208234d1000814863008002bd1ec7f483460804d05000ac8803c24a1d000020811ec9001ed4802a0f410800780800bf50b9818800a08001bb069b3480442b052c000a0266e80060080156b01789880240587d000080acde00084080019908004c7010b69004608008272e989c801a4294d800340803e8103f3f0801208b296d0000b4805408004fd26277c8008080055702177c802803a0bc002608000fb0424288022081925900009c80140344ec00280801723035094803c0800301021eac805a03cb70024c08016eb004d888092,
  0x80026508002cf03f9850006130668006e02f7f400100801241001f5c8032a07588008a0800167080020908e9fd008201a2e0004208002d7022584807e08040a9000ae080bc080067f017ac8810c080164501ea508012080b7d300108c807a080033702901880581c01b80002103f24009072fc440040080325d000e7c842e0803379020ea881ce0abf2c000a203b6800324a1dac00120204d000661367440084085e129000044808a0802db50aba18802808000b502aaf8802a06d0140032080377f0039a0808215ed3c00260d5c50003a080047f00b9348006080cc0d00153080440599180010089c2e10000488018081f4630000a8801e08000e901106480480801aff002dfc80300aaa2400383946c4005e5723a000782d4170000c01be28030008014b100457884700af138001014adf80056080cd09002314806403fd2c00145148ac0004,
  0x804c5500303880ae0aceec05881b019c00220814467002c288024134640006886c6b0002e15cdbc004408002e30165dc801c3064d4001e09ad580066024e34001e0805abb002970802a08012b90f7d7c80500800251062164802e08001eb050dc08134081230b0013a8809008085a50009b881360f7c8c00240804df90007d4805a0800a1f00b610803e080059513615480b405e31c0012057f9800041dfac000260800af301b544800408007790024848006080078b0b3e2080120241a4000c08000493465fc8068080671f01003c80b208000d3080014b3f5f11004e0e24dc01e2a51f30013e0801b9d0edd6481c208a782500005080c0056a70000adb104400a808000e9024e6480300aa25c000c051b94006c321b04001836bb74003c0801229240e4c803e0829a71000548803a0858469000144834a032b10000602b124000c06d0040154,
  0xb1f5c00040800e090fc6b4804208016f9270f48801e06f3fc003c080079f00393c800e8ed998000a1f9a340002080008b01bbc0802204371c000e08038470004a0802e0801763003abc8026023278003a080005303da7c80120828ec50003608060080004f080015b0a43a1006c01bf1800120263f4005a08017f5105f90800c01fb18007a080013d07ea648004086a0d30000248024080025702ef5c8008d1f5dc00160b3328001e044db4001a0e59e800fa0810e49002bd481262738e800786f460801b6080320905f28c82be08002f5021030800808001855b9c00803008009a3758d2081740dca180088080015d206e6881ee0800449011d4c8006089540001609e64c00260800fb3017d0880426d6ed400220800dab048480800e036d04000c0800c890050fc800a06b988004a0800be1008e6480340803749015234800c08022f70ee02c8012080000b168f00c0a4,
  0xb33e4000a080029504c42880020ddd1c000a0801499017a90804808004ff047ee08014058ac8001c0800c0700eac0807e0800fa70057fc801405acc4002a021638003a0800e8f00be74802a27c180001e0800a9f4890cc800c0806781008f0480061912e000b608001190800185052185000a05622000301f95c000661c0c14001e080095f0036d8801e06ccb4015e32d34000e40309e80180080dccf003268801608008cb2fccdc8050080210d03d1b480580ed444015e08121b10002c0840808005cbb944f080880a15e0002a08005f301aa6c803c1899b4000608f478004a08001d301e3dc8010cb21dc007208002c500945080c60a797c00180802e250082bc80083dcfc4002422c88c001e092c5f9000020802e080285b038a2480ae08006d902f7a880667bb934002c20135c004c0805f7b0008ac807a080a5cb003bf880760937a5f00003c802c,
  0x1b3f8005408077f9007000801e0802ec10004fc8088081589300042c80bc08045c700140c803a08004a3008fe8800e080588d0020d48006152de0003a080763d000a2c802c081fd21000f7c804208005e7010ab0804662a24c00840801bd701101c802a08002cf080074b008719006e08020ef001894800a0802531027648809e08e1a79000014800c871ed4006c18589402a017895402440802f6f04772480420800b89750c008054081192f00013880200804609045a78804608016d313b894802c0801aab0018a4800a08001c108002a501332100380801f8501caf08010b7d590006c0800329514338809ca52b80005008005b302bc6080468cd504001e251d48000e533ffc000608005fb35fff081e608253db00008c80fc10b94400480a6a8c0064080010199a31480260379a8001c09759000201bb17000f608214550000f4841a0800d850ac43081c808001b708002ef01832100040f37680006080ebd500384c8038,
  0x8204a100008880765ac69c00bc0802c69001694819005ba7c004a684ad0022203064c04e00802fdb00089c805e180000b9246f0803008015971f7f708014080480b0004d8804e0800cb90e428480f608000e3044cc0800a08063f5005a9c801e08004fd006690800808006df08008bf002aa1008808058c7008190802a421a94003c08002ef03dbe480181118c4002c080036d00836c808e0bb260004e075b1c00ae025c08002a0800f7f0129b48038a5fa6400ea08099cd0001d08132080096b0cdeec8018080023908004c701262d000601d470003a0804d8100045c8048080801d00378c805a200000508000952c8c69003c175980001225ab8c004208000e9033bb885b808007e1003b288050c8bb6800060800b6f62ae54c02e08345b30001e0800c0236580038089d92b000038804213c31c0018080e16d003884804008090250006e4809c153bc402be0a6950005008006651cab10805208018430011ac8002,
  0x8011d7003064802a44286800400822f37000468807e01d49c0030080079f650e2c802a08025ab000768800e2077ac002404c73c002e08000131243c8800c080042502c19080300801e25008bb080300804283000630801e19077c000e080065b0054e880a8ca68b80048080089f236af88010020bc8006e0f177400600800449021554807e0fb680008208011e737c404802627101000240805e7300ff6880242efae0001e080159103729482260800e0916bd68867a04535c0016082e625000168800c080210d00d320805a14e49400320362d8002a0abab4009682611800580849c3f000318802408009ef006b70803e3ee1bc002808023c5083d24805018fc040004080109307686c801208011ef0b4be880381387780016080e7fb001f2c800eaf850000280414f000080f9be0002e17b50c0042a11b40006201bc8c002a,
  0x1cdcc00284f0ca4000814ecb400e21827d8000e08059f30022e480600352e400d008000830778d4813e10001b7008070802aa56114001a0801051052678804c293f7000f608005fbb1bd54802c0809ef9008b0c80180e1ac400420f6448005408761e3000170802232f364001a08065ad006aa881ae080b98d001d0483e008001a3022394808e08000e5029d0080320802ba30a5c34800a0861bfd000198804e08009ad0026ac80800badb9f00000480c40800565009654803208006d3053300803c161e180046081023d00114c801e076bc0000807edd00012530494004608000434cd100c054126a68005008001d3080026903b18901201101c8007e09cbbcf00001c8022ab1f380012434b44002a080094f0294c0804e0ab39c000c0a0ad5d00000c80240800aab0084b48032080095534906080280804b25006d5080aa08002573ed82486f4343284006606d7b8003e,
  0x8005b300efe8803288e724005e679488001e019f5c000608031ed000990800806ef2000ba0801df519ba4c805e080025f0350d080b61d10a400120a732000122b6b8c001208038ff002df88010084e6c5000048800e080103f01eb9c811a0801bd900a52880b254e0dc00aa08008333fcf70866001e5f000040801d211b1068801208003fd08dc5480120802fd1001fe0802a5d36cc00500823773000134807e16e7d0007008008bf047c708050113050001208003a10743b480180800cc7010ab4800a3558a800b4080031305f220805011464001600e2f8000180a9cb0001e080108701f314801a08145490025608004080a09d001a88801a0ae91c007e080033d006388800c080015100ee30802e21caa400ea080076d252de0804e080015d01575c801408078e5001d7480ac0800fbb0a4334823008001f7015484840c08007610c6b1c800c0800955005a3c800e16ac180006,
  0x8015f7002b608088337dd00012b7860400301078a401041f5af40022080035f00db0080860805e2d0025ac81e6081039900030882ac32ac50010608000890fc51c81a408008f900542480540922a400bc08013d510f4cc808815957c001e08015670d65908018baa9e000300d1880002611665c002408000c1030ab480360800ad9031e80805a0800a5700b6b480667e77000034080069d180138802a331e6c001e0804e9b017dd88008bc6c48007008003ad30df988008423f08006605d314000a08000ad29c05880443e69200012265f0c001c080cbc30009548024080199704a16c80560800b2d028eb080048fcce801be0bee4c000c080458f041c9c82384ff254000ec89468063c18c1d0004e0801ea1000bec800402a4740006061b00000208054f7001fcc80a00805b970048e4801e080017f018d80802008005cb0156408034,
  0x8004c7005f60807c08000c54515d8809c16b51001860801a05001b9c810a93f3500354892b58000608ef9c00162d89d00008080089f0393e08064080132d006588805402ded0003e1b266c0004093b47f00000c80200801d21012d0482c44dd25400600acf9c010e080349d0024e88010080328d002f58800c1e5d9000780208e001383cb2b000961dc7cc000606718800260d69cc000408002f5026d9c803c346dc4002407755c000e0800c5b889df8803c252950006a08058f1023c048072080551b00ab4881dc3ec020005ecd9374025416d59c02b808047dd000d3c808808002a596a17c803c080035b0077c4803e037a98005a0803a5100639480a211b2d0001c047f8800c00832a110000d880180d35d800a2080411100ad348018264e94001a66c74000183125f0000408005290036788014,
  0xb9ed0001008000973aad90806c08002b302c868803c0803191000540800208001af057ddc800a08010f101c368803c08000535a609080860800c0b0028c480ea08003375383f0804c0800cf10087488072081222700039c80e0080220311805481320802e7f000a3080be3399b4012e041488003a80034c001808030ef02346c8002080159102147080640807b3b006168802c080451300167080d808083330128208006080015102e0548046080018521aae8811c0802e0105cc5084180823f1500012080808c82a00016080295d0079bc808a080016102922080da0198a401e40802d3b070c5c809e03f0980046185c7c001808005c9136e0c801e08003130283508042080eacb00128480300b0a6c002c1fe3c40012080095f010e5080a80862ce9000040803c080068301e178800608409d300019c800411f58c002a08000a708002f50221a10096084e487000294804408097d9004244811a41e768005208002f90083dc806008012b92fa30c801a,
  0x61b6c001a0801da5000800801e0af43c00040cb7e400560800871003af080a808000df03dc40801008000e302532080069a1cac0044c4e1240012080118d01aba8812608003fd02e42480a80802ecd0a1b7c8012085778003408007450a9a40802a08100b700266480360800003d800008036080028101029c80060805437004cf8806008000df34f0388050080065b0c97d8829a0801517080e94832801df64000601987800080878c11000038801c0800ce504cb30801e0bfd24004a788680011e080024100a3d480f21312600052080002b10ee348006080038f00b4f080140800bdd002ff8801608096fd0038dc813425da8c00040485c400803482d400460ddb20000808000293fe5d080a06e86b0006e0e160400900802113091cdc807c08054350316ec803c08011d10215c48158d7b114024608111b30008d8816c08002e30800305028591004222b9e4001a08029ab0008488054,
  0x8005ab019168803a08002ef03dc7480425c2d10003219ed9c002829613c00bc1409bc00a008004197624148114076af4001a081f5c10002c8801808003fd0917988006ae51740028351f3c00243c3e9400980801369001b7c801608006a104072880ce4a75a4005e080037100a0e0827627a8b4015803c6d400180801b3701fa5c8024080cc1d00013480061c2200001201fef400ee0800053210c0080680803e33031570809c0800259023a28801e033bbc000436a62c003008020a10eee9c80600801445029fac805603bd8800640801c2d001020806c080eb6100088880200802c7703b4c8801c38c790003e0800d0301a894803a048ba007040800f9500a558809a080762d0196d4801a0edb30000a08af6c0066bf0e500012086ea4007a08007cf0184488028080015d0c2cb8809008308c300010880a899c9a8000c3154e00036,
  0x270dbc014008009ad0105048082080204700249080eac249cc00b40800119080017f1b4a1d00e658e638003c658db00058c336c0003c080135d004d88808025e60800520813c43000414804e1af9280002080028d3320cc800623e378000c0806db700032081747f01d800e447f4500058a11d80003e02ca74016008001b7049d948012080043f08005db003661006c10063800545e0f2001b6080919d003e1c82fa08001c1407c40802008018b915d900803c0800fad00c2c880420800cc700166c80f4081ba07000aa48008c8f4dc00100800f6b08835c8002183f580034080003b0c5880804202b04401ce4444e0004e059ff4003808033f1004864805a080024b008ae0803008007cd00ea40803a0800101080017f02b23d004e0894175000030803208048010004f4821c0821deb0005248216089608005892fdd8026408006fb9946508020080235100595080226c0b340002,
  0x8324a7000654801e08002f9010d888030080e80100010880245f3b20001e08003fd004284800e07b4b8005e080cd490001d4801ab0f218002a0a20bc018a31c170050402fd480228122118000c0800265007a408048081a903000b70806808005930aaf6080cc08011c5004508800c01c210004e0802069007afc806c482ccc001c57e6f40084167934002a080015100b2f88002cccde400060962a80018059cd800183b5208005a053384000a0804b0b003870806608004490273e4801e3cccd800140801e4f00424080120800397006b9c8036396c7000b40860ed500012880120363bc01660b7708022808000710624a8804a030bfc00120806317000350805a08001910a9c9c801e09344b300002080de080a223001e7c80647e6fcc00c6080003d0b9f108014022198008a0800419003c64807208550f70001d08108080d32b005de08016,
  0x2c9f0805bcbaf270004a0253c40060092fa4001e080292307738080220842817000084800632feb00002080355105fd8c8052080025f279438801e215d6c0038080010f013ed4803c08008f90d05d4805a2435b00004124cf80030080d577000858800608001df0130a481ee085d25d00022080160801d71013dc48006154de800200263f80012080259f005e24804608001cf08dd38802c2b816000460266dc001e0800cf72f3778802cd25a40002810000c50a521080de08056ff01a07c80020800d0f0027d080580804645001e00805a61eb9402880801faf09b04c8368080074f0cbc3c80de080040f0a18f0804e080009d058084805408005810057c48012089e5cd000038800a080139f0686f480420863bd500003080b008003730135508054080f44b002a3880482f3758004e081807d00118c801090f32400384e0b9c001c09417c00660b7a98007a080230b003d9c8058,
  0x237240014080038f1c08ec80a00803dcf00192c8042082a3df000060803c5ef6f8001ab549e4000a0920a000082e381000300801c81002d50804e0800f4d07747480880801b6b0047dc808008254c006a08064f7002010805cd4fcd8009630875c0034093c67500000c8012177b40003c1b0fa800360209ac001e0800a93005ca0801e757f44000608008e90134e8800e08008cb001e348252069ad802b604dba4001208008050026e8804a08016c3001fe4804c08000bf01ea14800c08007cd005d9c80bc080004721325c810e080d28b004d3081180800373159780823a0803335002ea4808c0800c2f52349c800a5a01e0002a04bffc003e5774b00022080206507a8ec807e32c9d000080583c0004608003df046344800212c8b0001808011a7138500803cabb2780004436680004e0815e5100065480541f54ec005608075a7000b908084,
  0x1542d4006001ffac001e0800b9b00153880180537880034083f40008c0800de5001978800a0800ed1688b0c80e4080052f003414804a0683d80006081466b00058480040800a8b024564803e080051b1d72f880060803209004894804808177950011ec806a080008901f21880020801e25010c0c805471e16c0010080746b0035ac807a0801ebb003f3882e6080f89f00078c83da080127100188880ae10559c007c01ec9c00b0080430f0008748010058c8c002a080010f8880308008d23d40002a092ecc000a0804133000a38805c08025430138a0803a263fac00303703d4025a08005ad003808801c08000590385e0804426dcc8001008153b9000b8880380457b8001619497c000c0800209113a6c86e0419ecc00180d1b940018036464002a0800751003a10802405d098001c080275f009c308002bd96c400be0805df101a310805404aa18004e,
  0x8cfc6b000058821a0829a402400800a7504d3c4801a080016105f1b0800a0f9edc001a58cca8000464a40000080800ae5634db0801608008e904a27480320801f1b011420804003b160005008008cb0022c0801e120b5c00280216b400360802485003fa8809203357400a20524e000040800251047d78809208040eb00d21480184fee1400420c530000de080013d0270dc816816003c029aaba9c00096080cc59007444801e0800c6100150880160800a3901ce6c803e2106d0003a080022d0080348002383a08001c0b29800030080010f32a720808c080060d0a58f880166075fc003e104de0001008005d515b7c0805a0871915000024805c080a0ab00cbfc81060801fff063408815608004a30a7d6c821c6c48cc00ba0808e690013b0806248a16c004c2bddb40402024db0004a08001b101a0d4803608008f9815e3080040801079001c68801a,
  0x5ca72c009604c5c0007a0f6df4000603aac000120802acd00088c802a080818000a1c578c0020080737f000f94802e092d78005c08000fb03322080480807a1b001a508010a84fb0002c090478900005880240826293000070800a080173302594480249414cc00320835c770000b08012149c9c04d80802cff014cdc80f808012df00a7bc801c02c73c002a080019128b90080260307f4005e91e258001e0800c9536279c802a08001851f3b1880140b90c0004c08004cf8765b881d60753dc00d008009eb65bd4c80500812dc10000c48036080803f0008b08030355610000c08044530007d88010080528102c2f8800e4472ec0076080031d08003a100573100260c69f4003420466c00980800d8700326c80ca0807c37001b1883060a2f8400ea08001bb01ae38802608104e70004c4803a080007103f3a880180800a99026988801408000e9045f40804c0c94f80038,
  0x802dd30021b88004940530001e0800c5f00144c801e0800151189c48800c182100006c0800b2d00b538800608656f5000024800204de180040b20fc8001e2cc6f400ba4985b800b408778000085daa50007808131570006808024080017508002cf050f39000a080589700726c8126080095f02f11880d40800a9914b090806408001bb051d388054080c64f000540823a0804bbf000fcc8452026548003408000ad0552c0801a0848b51000044802a080800b0013d8804618000172b8414803e20c870002427e1c8004208feac007e081b713001fb88028080003508003f5068179000e01ee3c00360803ad501e59080100803071003810808c08052bb000568806a08010f30026ac806849b46c0040080dccf000114800c0800cf11fcc14804e150c00000e01b4dc002eaa7f4800a40a72c0002e0801ebb00ccb48060080004f080006716598505f40eadd4024e080247f08236080224191240078,
  0x1feac00222ddb48003e0800df3002cd480580800bc3010e9c808006737c005408001b100f70c815a01f2c0007a34e814003c0ff5ec02a402ac0c01d0080513501036481900802975000a2c802608005d100550080580809a1b008c7080060808663001d048026138c2800340800257a52310800808066b5007d808124080094300790880180800c0b030af880900801c27007c6880d401b340014808012fd001230800c16f4580032080b2b7000ff48006099ae8002a0806887015cdc803012f4e40036084723100003880282ad7b800aa08000e908001b704e6dd007208d4f4d00008080040756a800120800907001dc4812005e7340024da07840006080004308000e9065f410030bca1200068082808b00083082920800cbb06ad4c83c2080122302ca98815607561c00422474f800520800293192ccc8006054eb8003e08002590431fc80761e55e0004a0800d3d0030c480ba,
  0x80205f00200c80700800d0f147684800c08003e52d110480560d9150006603a5ac000a0805d6700fff0801e08002e32b77e4801808ead3d00002480322b4c20003c080292100ecf8800a66ddf40024080159106fdec801824ff8400180a007fd00000c801467a4dc007c081c267000714801e0800871048510803e093b973000034804608013eb01cf08c078ab40f8001419b1f000062a3ba40066024538006c0801997000c80803c063538025801f888009a33ff9c01040800eb9002444823e3a6c20026c08066c50084e8808208007133d2dbc810e081f7db000fd880980b18c8004077eed8003c161b80000e080064d1dd9ec80b808092990005ac80480fc3e400080283cc00580800257a532dc804899840c0042081f7cb001110801862c2200026110fbc00360800bb714a65880f00800b0300fdb8805808089230002e881380800445039df8800e,
  0x5c958004269918c001208070c3004b30800e11438c001e06f14800160bfd3c00ba8829a80026080753d014224801e01a71000ca0345e4002008002d70a732c800607681000100801867014f708042c9fedc000c083177d00018c803e11c518001e08023ef042f74802812f9b400064d0b20005008003d10076c08094080014b209ad8801e080094302b9a484d008014bd04270c839a0807d39002bf880c6060dec00c8212d34003008100c300029c800402c9c400080ad5840046080a4c300016880080802345008c488010080baa1002a48805a09507b700000c801e3b15e8001a0861439000104800c080472f0007f4803a0801b6b1442b8800e08051f5001bc4804e08019a3000d1080760a439400200b63740012080016f59f380800a05885400020a5b071000008800c080d829005590807c55bd9806dabc62e402aa08007eb303ab0800e,
  0x185ee0000e0800bcb003b8c80120753a0003c0833ff5000118805e0804a87000aec812608017f50218a080ae08023330102b48020cc736c00220800a7b0464408032080150b2714fc8042055ce8002804f9c8007e08004fd20c7cc80aa1af2e8003608194990002148046080524500054081a001a180025c0226f8000808001eb08004bd008dc9000629931400d24a3e58001601d9ac0026083d99f000350809c42f0e8007656ec5c00f60800d85008580805602707c0018041b64013613fc3800aa0409940040080024108004eb01655500c068b05c000e080a05b0001d8801808013af002e88803c08003e5095d2080d826771000106408f0006c11e548001a0a05ac00160801565008a48804eadc2ec001e27924000b408292b50000a880ce080c37f001f6c826a08013c314b31880d008080f500043881380562c8011008a79570000988280,
  0x93178000408000c7080012510d4f1000601b144006004e96c00020899cd9000020800a2febb40062024ce80040080010108003ad032779001408000a7080016f0398e1001c0806fa3000378808001d8a800a2080041900a32480100800bb902c85c801e080d8e9000198804212caec05be080898100040883420801a7d000b6480360825bd30000d880500263d8005ab2408c002ec70428002a08daa4002c478d9c00363c4d90000a08006f14a0fdc802409dd94009e7b38f80006a67fbc0016080c88d0030c080320803d430095ec80122588c8000c0800043159e6080044a18b8005008000d3080010701d5a9002e0801edd01bb34806208000c702c438800c03e6c0005208004e156efbc8038644d34009608007eb41a800808403f0e800fa0800b1501395c80e4259e840122082f3390002d884e413dfd0000e0800455053d64802808008ad06ffb480680800fef00464c800a,
  0x800a81010554805008005f3004aec81600399fc0032080457700e06882b00804205001428800c080187d0247e0801e044d24003e4011c8005a01dcd4007e032398014201acc4007a1ab3c0001c08027e3001b188044080002b074e00800a08668c90001a48036084db19000180808c080064900d50880460815a9100168c801a1176c800460804e3d0005dc8062529bc800ac080010786f100803c0800e3b0633a88084085f035000180800808a58bd0000508054081be17000478809c080056508005ab0075d100961331fc068410a294004c08112a500095480bc01ea9c0010910944001a050e18003a08299cf0006fc803037196400260801855005408804c080101f3fdbc0801e080394d000ad4803c0807b17000aa480ea08005bf016998800e08011a50074b4802808047a50007a4800608008f5056dc08054080044500e2c8805a0801b7f02ec2c8020082385d0002148030cec15c004c08045c70005c4801a,
  0x120f1800a80804613024b88804e078a8c00540acc4400928a24100166081d1bb00072c80a208001fdb9f460800272256c002a0808ddf001c7880122f480c002e0800d55047238805408002f900b160801204d9f4007202239800c61b2f64009209e2d800ba26397400d208cdedf00007085440802069001ea8800208000ad03038c806a0800d2b365f108014081b9bb0002f8800a081921300099c804e02242800781a89c8000e080036d005434801e0aa210000666a82c003c0803e1d0037c4808e080013903cc308120a3fd700078080050300cc0080540800d3f011358801a1005c40036080ef630004a880460836bc90000e4804e080006d0800617029c71004801d70000480807bd3004d70823089845000a00318f000cc06505800021b3f8c0048080cdc10048ec81560834b2b000178806c0800301024ca0808208051c102b9d480f6dbd590002a,
  0x80745d00259880ec075da0011a080283d0066c4806c095f5c300001480124ae9900034b77a28000c08118c9000c90801e01aab40024081302b000f24800c0e86d40096080024b024b5880360802afb00150c85a80801d3f007f04814a08170410024c8802e549a44006e0939a0005208000e308ddec800802460401a84cb5c40024080d34300537c802a080061128c4408014585b38003c551fe0001824e35000883c50a0003073f800000208005d10792ac806c0800b57013bac80a00807be900519c800223596000a003af2000aa0806371025d14800408077b900ed0c801e02b1e8002c08000f108006ad0145310196081d9ef00014480420800011130b00819e0801421001ee4819a08054f7000cb0825e0800aed06622480fc080033d00833c80a6145e30001a95122400126b0f78002403b7b0000454bbf8006c2d6270002cd74ea80028,
  0x800ffb0724d48086076cd8003a0286140020104e3c003a1d71500074080321702baa88022080028d04ec2480f21da5e0009a5f891401ee0b791000ee08c2e5500003c80200800b03001634800608cd08002208020ef0ac794803e080242900464880220800f470069e48372080008b0378c080c6080652100624c81381dbc44008a0801025001b908002081384700035c80280800fbb04bc6c801e6ea1e0006e1804840034080384b005b4480320800709497a08804e027a4c001e0803fdd001ea08018080108749e910802209491a1000024802055d32c001808059b1008ac4819808001c103a604801e04cb10007608014e3274fd4824e02564800d6085c2ed0001bc801417a244029208112e5001ad08048080004308000a3039241001e08004a302e14c8146080431f0013888048080125f0013b8805a2cfdc4005808000c7ac6aac802a08001f3941bb0800805df200084ca09280070,
  0x8c4c14006a08002a502ad50804e1409dc00c20804e2b001210800a14c3ac000682fe300018080027708dc00818e14632401da03167005d621b4ec00420ed100003a0801ce1003dd4800c01df1c000e485e780010080046999b11880140824ffd0000d080b80cea60000e080e67500034c802eac71a800682f0098007802e2f8006608027a7071c54801c080033d00f3248012079a4000480800c73018ff08060085501f000030801e0891597000024807e0803e7700055880120800b3f25a76c802039460c010210c13002500405f0016e0801597002094832c080059500727c806408000bfd5d61480740efe940022080555100c16880380cfc08001608001fd9db69c805008002ef22e64c800a5427480014080c03b004b508054039628001c07ef30001a08415d90000c4800a0484c8002a06bbd4002c103244004c,
  0x115bb4001802a2f400140476d4004e08001070249288004081e87d00066080e699d2c407b615e82800dc08239170000908060080082906d8908006439644000e0802eeb0008c8801e0812f2b0005a480308bfe6400280855e1d00006c801202ed88004a08ffec000a0445b00012508b3c000801f3c4003429c93400501441c400160dbaf8000e0e3f7400420804289000ff880a6052cec00200804a4100b74c807e155d800066080158f02a74c80160803e4100646880c0100548008ca7b5d001547b6dc8019a08006b901243c81eac0fcc0025808000e308001370268b102040811881000348806608007cfbcc16c80080839d610003ac8016044b800032d15c0c003c0809f3b001dcc804e33b0a8001e904f0c001c08025810358bc801a08024df0036a0801c08010210015d8806e31da7c003c080bd1700016c8048,
  0x81e8ff000c0c82c408008ad0a6b6c808037c23400e20803833021450807408197830000c880460802a9700099c804a08001f32bad9880421f843400164d2b1802f0080788500290880121fb1c400101a14d4001a0801faf011560801043b0c0008008069830007c0807e0302cc00b80806dcf00045c813aa0a9e000060767fc00220733b0001408012df001358803a8cd624011605a968002e0809ebf000414804408062dd002624800a080baf100165080e66c7e64002a0802c410185f08076080187f079bcc8098080300d001ccc84de05b33800540801091033e108024086712700007881d60807aa500a294801c0a1ba40032080022303736080a650259c007808016bd2a0d5c803208016e1019b8080a8032f30003c11ff48001e080285d008e348016080128f00e2b0804e080013d04c83c8002088444b0000b0801e074c44005a0805281002d40809002f8600082,
  0x41f228040075475800ba02120400600811baf00120c802c080002b08234c80f0043564004e08001e703f2b0803008002870bb030800a081a9ab000b7c8030024b34007a0800ae70b7638800408000950edf608018085d7510000308086324604002408014990074bc8244129204003809f50c004c0800bf50689ac800e0756100064091aea50000488014081eac90006808018095d70016825a680001e0c7f003000004832a035b30002a08012970036748004cfc33c0006d7be78003c080064d71511080c2b0173c026a0800971003008800a081aa710001d4801e9b0958001e08974170000cc80240800653cfe1cc801e088e7990000d8804808001a5066be88002bb5334000acb0400001e084075d00005480027a89c0008208027c503de54801408050d5001a3c80240803bd100148c80be033450001e084b9430000b4801808011f509260481a4100001d3ae3548030,
  0x5dbb380044455560006634fb64052608284db000078806230f88c000a337290000e0802ce902a43480100801021000dec80cc3304a4002a0801cc915efe8804e03b16c00b008009eb006e5c800c13a9d4002a04412001743688e800940800355034bf080fc0917b8007208022f70129fc80486e95ec00080cb6169000004800610f918004208038d5044aac801c06d14c003ed2a37000340383e804ec191910005608047ed002b7c801682dc28002c031ee00030080040f0077c0803c03ee5800584faf88005a0801c3d000ce4806e090e9800302eb998009a130cbc0006096c23500001880d2080039705655c800e0777f800280800a3149e1c8803e259f4c0090022c4c0004080c383009b34808c147b8c00061ad050000c080014b08f9a8808a0804ee900403c807213c4800084,
  0x5445802da0800e590807548152054ad003ca01f4c4008c01afd4000608000b30800101023519002e190ac40008084b14000a08789c700019880063941340086ab73a00024080661d0003388054946cf0000a1bafd40038080062b01fe748060027f8c0006261560001808014b119d230802e0802a2f0cd4c480720805a11021ab080441876e8007e0667fc00100802bf90027fc80440801ca300092c8028058434001a01cc40005a030cec020a01efc8019806bc780006080050b00c554801c098f95900000c803208eafc10000208010080006b039180801a056b84001c082419300089480060800a3d005088801ebd5eec006608005ab05af0080c00818ee9000180803e08004e137a594809a069f3000480bcac0004a0800071080009d0f1ef500643ab2c400420814d410001e0801802f6d0000815b5a000120800c950016e480ca,
  0x2647a4008401b834003216bf3800a608012b901a784800208005290871d8802a08009f70fe0d4802e06bf580026045674000608000b30a33d080121f9f34002431204c00667355c8002a02404c007e080080544132880101881d8002c24c3d000420800dcd004cac80060d4800000c187ef80030149f38013e08556750000ec826e080d727000e1081f218cb0402c00805fa1000b148030076f84001e0802a6b0031108022080099b57306c80560800137080036d0196410082080222100092480a8284f64002081e9e4004e0840df5000310801008a5bfb000030801a080030114c0e48036080038f0a3a30802406db280028080119b0025f8805c0800dab0e900080100803ba70017a0800608003f5003ef4800e08002e30139d8802a080334100f80c80580706ec001e08006df009318801a5a610c004c2a97d4014a080635f005b68802c080c7390004c0803c,
  0x80b6b3000c48800602d33c004a026f3800121c5d7c0048081681d0003bc81d44256bc00fc08159b3000c04802895f46c00380805d0b003d3c801005be9c00560962f80022080020b007b9c804a0804f6d022e5080e208008a50192b4805a0801acf004c9880723a0fa4000c0800577c098c4809608032090013b080d42b0858002e0801169000f84800e80a13000460800dd5016d7c80240800e8f006564802a08115f9000348803c09afb001ca08000df080016101348d00d80814651000b3c801c0820851000234802a080854f0057c080a405582800b80768a800840289800008080c17b006df080be4a3cf401501dc3040048021bc403fc05e434004a080bb5b0008c88042048a9400400800bb900420c800e3cb5d800a20800841030a34803401bec4002646e1a000b22a7ee4000c080078d1cb11480a89a24a400681ca2540118,
  0x47024000a0275e8042e0f86bc02e0020cc4007a227ed8000a0f306c001e06b9580002088ad7b00005c80720800f53005830804608000e5080015b04a97d021cb55e4c00480800d1f00189c803e0801aa71544e080242f561800340800b15005910802008145cf002290805a56509c00165c5a1000188d7aa00014624448001e084e409000034800c0805fd500152c800c080792b010904800cd8d9540028080be5d0012cc802608002a12c36188100080b80f006e8880200800dfd03a958801208091610045948390080144507b82c8478080093500eafc804e1f3bd800320799cc002808096d100615c8056080374f002428801008001cf5218f88024080003b27fd8080980bd050001e0800277080070900c5a5003c080bac00b2080002934d898802c0805ed90015a08004056268001407a9f0000c03063800340801271001bf08044020eb80028080080fbbe5b88048,
  0x771f00026080872b00021483a20897e0015a086ccbf0001bc8036080016708001f705748100061d31cc000605bba8003c080b629002c1080120804dcf017c94808408006a1009b648014080207d023f3c80180800c830055348004096e94001a08255f1000430805879848000240448980098080b6e1001e2881f808002934c25f880221b18fc00a202391000f008001b702cb5080aa0631dc00e40800c2f781024814e095208001e0800ffd002c04803208004430191d8802802c86802cc01d8f00060091b68500001080060eeda4001c080da050028ec800e082a47f00059080349e1cd8001e08014b701e1d480ea06fb8800c2db196c00ca08003f10042c080b007f120003408012311bc378804e5985e4004408152470000ac801e0b77d800d6080061f002fc480020679b8006a212d8400260801cb5004eb880060805a1300b89480280661bc0050,
  0x83a7fb00035c801202cd28003c610f70007e0871e690000bc80120828f6100007080840801ddb000fe8805808001390160c8803e70ee5c00880804b1f0003fc8098080a723002c8c811e0809d310013e080ce080b3e30001c48006080038b080042501641900545ace30031601fa64004e082fd5b000138826a080476f005c9480bc40670c00ba0801ad502e80880549ddba0007c032d180042803dfc001408017f30c9c4c800a087978001e87d11c001a6d16d80004082d1ff000330804a0856f1b000034800a080f1550053b8829008001cd08003cb00f309008408000351ecda080580800095031e308002080006107e89c801c3c993c0006080556300a5a880380800a6f0151a8800c08035ef02b06080d263e14401ce032fe000ea230e94004608021e502b080805a08002b32b0704801808000c508001c901aed5005a080d315000198800607edbc005a0800d3f00b4a88098061a08001608016550130a4804e,
  0x80020b08004d500803d005a08b1680460080999b0002e880428cd6b401dcb3b294022e083cf0003c0801591001738805e01f674004e08040b1000960806c08016d3000df88066080b66f003a5c805a080015b0263b8802a0800821003b94803008001b7009ccc800e2a85d8007c0800c5f002e80800e0bd9640066176e18003c08034a50012a08010158100002c0800fa7441ef880100836373000078802c029d500036083bac00280803ea100140480724d6010013e0800e9b000f3c81b22b14b0001208001df01f7bc80a2080114700c8688040071bf806a4082bccf000080802e080017501578c801ac0959000041a2758000808001bb02fee8803a080068501197c801e174378000201cb940028080bb6d000f6c80020819dd70000b0807e080083301de0c8016080258d01648880300820491000078801e08026d5002f1c803e08006cd6153d0809608006d9003cd4800c01f5ac0060,
  0x8009a91319dc8020082ec40046267d200032080018507d12c800a096f7800140800761089bc0800c0a1c680046080181d07ccd4803e081ad0700112080540809cfd000bc880be08002c5014784802a0800329009588801250982c002a08002cf022dd0807a0822cd900007c8012080312d0239d8802a165dac0010080a2b30002dc806608000df01e078804ad4630c005851a9d4051c080046908be0c8062117cc803b208015f700a074801e0813d15000108801248846c001a5f5220001808018c707421080527b10a4003003edfc001404d194001c035c64002a08001c903a7e880486be188001e080092b001fd48038080059f0099ac800a45e688000294132c003a0ff870000c045cd8005c01a7e0005e08002e37cfb848050080526100050c80905c94ac0096081b9190004188006080145909781c801e2bf270003408023b101b8288026,
  0x820a3b000ea8802e01c1f4001a04fec8001c336c90002608054410009c4801e593698006c1ab1f0000a0800db705064c800ecae1a0008203842400421af2f800181705080104080229d003320813ed1ca0400409eb17c003045147c003e483368004c08027350040b080960801d4b01953c82d826101c02829a4930028208003f5003c048048c50804003070dd1c001c59edf40050144e0c0064080086905c5bc802003dc7c00160807d4500ae90803c0800ffd0396a88050080760300153880a80803d3f0005088064149220001211e914004a0802851051e98800a67d40c001208000c1043110804808006cd34182080060800be10192e4802a363c00002403352800060c936c0006080088315dce08048080006708003c70684f1010a080db230003c4871262bcf8004a080063d09c40c80280800167016fec8024,
  0x8003f54341f0804408002d711fff8801817bf58001098479800480804705002e98807a080089f0572cc8072080085f007c9081c60801777000cfc81349fceb40036290fb00004086ee070000d8800e04a4f4008408010c90d9894802e088c34b000078812659922c00a83efe14004e08000ef01ce308020080cfa90008508028086437b0000c0803e0e7ed400400535bc00901d010c020008d6ac0010080050b024f5482b26b59e000261bd09c0024083d8ef0000a4802408001b7080025100894500ea08089cf004b70801007afd000a80800061080018d074e81007e08010b1021ce4804408006bb0151fc80c6085a1ed00005080ca080127d004e3c80080208b4005445307c009a08011e700a470801e080001d08b1ac803802fd4c000a080025f24e9d08024091ed800320800abd003cdc801608001850800511011809004e0809851002c4c803e19e040005a2a806c02680802ea3062f6482a2,
  0x803eef000c2080066fb74c0022040c50003c6a3908008a08015250be5248084080e9b90011c4803070d4fc00a20945d801d40800f67009a5083ae08205ab00098480e41fb534030008004450800821004b3d00663f0e400008037190002a084e85f00028480124ff678001e08000c5080055d02e52d003c0800a7500ee0c80128aa2e0001e20b4d400040800557005664805008000890348a4801e0806f9b000340801008001a3a6722080240800b4700c43880260bda9400100923f40036080153d03d38080268a55840054082674f000844802408015830c088c80ae19b2d800a0080085300ec288254080006108001af175c010030080197918c7a0809c02eef80006080015d019514804e81314001ce0ead9402e2080074f155aa0805e3d3c8c005a081e4e500033080660801d5300c804802408001f700dfd4806c083f2cb0002dc802a0802395088d10800c0287e8009c2b6e600018,
  0x329580066081b149000b7c80e604f790004e08005f300df3c80ac080006708001018358250212ba94d800ea033814009a080067900dbf080f60f6f3c0074030a840034080062b003d7480320809a8b008ff080340800be9005ce881700d4338004c019d1000f20806c9b002fe481605157b400204a2654002805cc1c0038081f4990010f4800c8d641c0012c18950000408040db0010f8805a0820db5000174803c086514100015c807208453a100004880b00627f8001c02202001be4719c403b80801e95011454800808018d1001d0c808407b0d4006c0212d40196d63f380008080082706846880344658a0003006d1400026078e7400cc0cd5d400ae080134f00dd00800428d32800260800b650999bc801c34b06c000e08004eb108688802e077184004a1117e8004c1a73f00036087f8d10001448002,
  0x2493c0078080e2790009248048080050371bb6c804e0816ae3000ac8803e0f2054000cc161fc000612fef800b80b15880018472788003ed8c19c00840808be100025c8012080003bac1de0801601f29c003e080b2ff000d7880129fdf3c00066c218800c408001010a7e8080bc08044db005c98806a08049e7002c7c803203da30006a0801d3901731c820c081023d00058483e20fab6000a8326130002005c870003c0805ced0032f88034144210000608512150000b4800208ae815000020808a7ed89400181812c4003a08008835f74c88042090384000208000836618e080460b2e6c00c2080279b0056508042c82904007629a5a000720802c09006024802a0809151000888801e08008bf001b8480320801ebb11ef78805e08000bf08006ad0127ed005a57616800c803de98000a080026b1a934c8086a4f60800de0204340022,
  0x3bda80012084575d0000fc806012954c00300802e6f000804800609121800060804b07000c0c814a4f4ce8000e259984001808005154003348058080d5fb0047048264501c9c0308080958f00030480220800bcb068850800c0242b8006e08000f1080044f00febd42da0548e80012080150b364f14800c0acdac00180585e4003e20ff80000404a688002c08028df00092080cc441e080052227cc4008035705c0034080b6470055448026488090002a080ef6b000aac8058081ee110001748032080183b1f94a8805a01baac001c2a0d8c0012080534b015408803e0339dc002a0806e9f0018c8803006a9780018080025108e3a8800a0858fff0001748018238cbc00600e5d34029408097b700324c863221be48003008004d5121c88800a0800a3d00663c80980802173000f1480480801a890795ac8024082d16f00005c802e08002f95644508006,
  0x6c2adc012c080146b000d848340080048b00d6a481f404f57c00601e1f94000a080009d03102080540814bff000138803008003017d011880080804a41003b18802e08093c70005f480061d15a000960801ebb0157d4800801cae40024089c46d00001c801c080020b080058f0094a50038080469d006d0c801008062ad000bac81be02d0c8003408000ad1b6ab080020803037004b2c802208068090014b8807a080135d13711c80d612a0c801500800b57201e5880b6194d2c00d20802c23014798843e09adb4000c04414c00040816cdf0000fc808c35d754001c08002bd00824480608fa60c0048080017f04a5748102080b9ad0010988006023874005a08020c300448880aa080048b0a115c806a0800371031a108014135088002a08091990003c481aa078f20000617e784000a0800137036cc0806c0800c5b0c9a08802408019810160e08024085f67d000228802408006850350708014080871700a1688028,
  0x80040908007c30046c1016208004bd4f7aac809c08069bb00b624801208004e10954e08010356a00005c080493d016be8800408004ff48f3c0801a08006bb01e85c800a5c91a8005a0d677c001208c41d700006080662e58c400720803775001e90807e485724001e0e026800020869551000094800a148fe0003008000c702094081220802bbd0010f4843203717802e808051e300095880840801c4f033a40801608a009d0000e48030080010d8191ec809808271310001248028080015d052aac80060806607000ee8800c080011506531080c016d9d0004801ad00001a080033700b1bc8022080092f00586880620e4314001608124cf000498805008005a70042388022080009701b3fc80180800bc3007c2c80200802911015074808a08026cb0f3d30800608008f900b83c8036080249b005a888006080127d00fe5c809032c05400a0c2bb24006606ca80012608000d3016e9c8054082ab2d0008f481a4080191b2655cc8008,
  0x80153702923c802e289320001408005e70246c8802408002c522ec508012a057dc00180800503006794800c080030505e19c80580849e40032080064701dad0822c08004550416e8800c080004704ac4080980d3850000c08064800460800a31004a7c812c99f0e401d60801a17008768803011cc4800425b777c00165fcd780050c6cf2800d208000c105b93c80fc0300f401d808006cd008b5c809e08dc837000010804659ce740042088ee7900006080360800257033f24801a30ce800028081878d000090802086ba50000a08352f90006cc80a4089bf8d000044804055505400420800bb900969081d03abe90006a5a5304052202224800500800fd15579c88052080201b002bd480080804e0b000be480060800611526c5880120c2810b000004801609f3be5000018802408005bf02ce2080180801d7102f55080ea0df62c005c080438b012a34801601ebe8005c,
  0x859ca100008881020800bb75d104c82081265c400e091cb2c0346024138002408009ef032ee080020c6f34006408020470acc74805a082a9850001e08050049fc0004e083e399000074803402916c0008080f6dd00047c8022090f913000018801a0800823006f4c80a0098866900000c8006a08888005008314d10001788024080582d000c808108080363b005ad082709178d000c4131cb80044046580007609699c00f8080cbff004ec4816016a454001808000c7be0074804208004e100ed30809602f5bc00f0080016701be7c81d00800977026fcc800a0800e4b00b430801a0815c0d0002bc800c08d866d00002c804c16eb7c0024095a23100000c801e080107b01d7d880d203c3b400620563e0002a25e53c0006c538c0001c081cb730001c8811c0800869048770805a180afc000c025dd4033a08000a3043ad080eaa170b400780293040068,
  0x80b3e100015080f80800e1739152081ea08045d900a17c80206e4b0c000a0800fa3005148807a08022a30006bc802e221d480002352d8c00161f4868003208003fb02179c800603d1a8000c27bb100028021960005047d2c00066462d9400280802a97017cf4801e0927b370000188018dbff7800980daa9800780ece2801b043904800521bad3405d2023c9000580803413061a4080060800fd300152480500853443000374804611db2800a237887c003208039af0004608034081c54f00040880240623d00006080ae8f0067ec8006308fb8003225a15c000a0800025080018d1b8461006608003df59e35c8038080b9a100022c80780801f01064f4c80280acefe700000c80243465b4001208359c30000a880260801d7b012cdc802218000253721088086080010d034c6c802a080a22f004a38812a01973400c02cae34001280fa9000a4,
  0x818c7f0006d8804e08010510ad5d4804a7515680028084ff9f0000a8803808002ef16f05880188ef808006a080022d04f07480260378580046080012502706c806e080467b016bb088b03cf0900032aa2fb4004e0806553000eb0801e224c14005a080019100dca08012150f14002a0800301007f588022a9091400440801639272d5c80100801dd7018fcc80246700bc003c02c85c0012080044f003af8808c60c400001c08033d3000bb8801e08008a52538fc801208058a3003468803808020ab008668801c082159f00024080b0386fe000f608004eb18c04c808a23de60007808012410017f0810c0a507800da08b533100001c83d005ea1c0038080204d02784480704255ec0024640f5c003e080042d1dfdd0805a233aac002808007730870b4800e2dc2f0003020b4b0006c8634b800340273f000060802acd00183c803e080849500228880ac,
  0xbd2e9c002408024290008cc80c40898b01000024801a45c13000c009b3b0005207b7440056039b20077a173164000408009fd03ae0c800608000fb0bb248801296d5e400120800071027c908020080db3b005090800c05a08800041c4b5000868a796c003a080070900537080080805f7b0003a080ac08000a75dc25880123a48ec00420a04a0005608013f3002e54802a080094d0036e080b21eefc400029b7fe8004c01a520007e080026513998c80180800cb945dc8c802c472414001c0800ce32f0094800c128bd400380805e8b00cc1c80c00801d1b00251c8226080122b0c7830849408016750c74a8804c9d9e90003208130cf0000f4800c2121f40058080052f00660c8020080fd6d001b4481a40e63fc004e2314400022080325901cd64802a039f7800180801c3d1a80f8800c229f20000c9e06b8002008069c100dcb88058,
  0x42396c00c802cd74017e08049030097e0844c0800a7b3e79e8803c08001cd0234b080180801d530302e080280800ceb06e5b08024079608003608007c900a7c480d20808acd001c088102080038f0089f480200801ca50018d4803a080014b213b4080ce080467f00a124800c17bf4c0058080026505d744806013da84004408040a3017e4c804e377558000c2357e0008a416464001c080036d004e6c802a080011b02904080209da50000a2094f7c0024019eec00a809520c0510081b9c10000c48180081d107000fac804004cecc007e123558000c0801d950093308078120480006c064f38009601dbd4000608002dd007bf0805a66cad40018034cbc003e080028d0839f080702081d0001203d194001208022850010f8800601b384000608001b70101d0803e7c396400127b1b5000840800107080042d02042900160233640044,
  0x800abd4c95fc803212fe6000349da3b8001208001df06944480260ab06800660801b2f18307c808408050c9004d848040040ddc0006020ec80012080027700da1c801e4318f800840800b2300c3c0806e080068527fa8480a6062a4800182d694800b0032cf8000a17972400f20b45900198074720001208020ff000c7c8604055bb400380803029000544801e14baf8002408005153a82c0806608061f1001f1c80b208001670273308090080443f0015f080080800da30027e08024041ae800460800fd1366b648024080694f0034ec8054080025f75891c8018095ae40002023d38001012c9d800c2081b9f70016848010093c9c003669fe28006c0800a9302dc6080ec080022d060c3880363286dc00660806c5b0005b0801008012290011d08036080002f125334809e080230b00baf881060c5ebc0072748ae8007a0e9854001c,
  0x8015c500230c800c080346307d08c8052081144900012080b60800bcb1ff10c801c0800e7501baec805c01d39c00cc08138a700092c806406452400540800edb0339fc80060303f000608a9c3000309425d00038080195b0048208010475d4000aa27260c05080877aa700009c818608004271be370800208003f50062248082605b68003c0800551025290804a080006b0df72c801008006b957ab5480440805f9500163c8042080018508003df02a4d100ca083a54005004d044000c1562fc00b4c451240012080007f04c478809033f0c800180a9f51500000880a6080011b08004250424d5002c05ca0400a2202880003a080016708001cd00b2bd001e080063d037350808cb83888069a080017b0175748014080351700295c801608000a3080028108877100143604e800dc04ddf0011c08028ed0015588028080c6230054a880361dcf94003e0804e3d02f260801c174fd8000e08002bd00916c8064,
  0x980a2b000018810a03e984002e080d8ad000858808680d85400840aaadc0094adfcac01b2087a405000038802e08019ab0009e480380800f4f00b85480224f37e800920833c1d00061c80406387b4007804e18c011a085d40002008002c508002cf014e010006046e040070081b6d300099c82640473dc017a0806e8100160881400800b23024338804636b8d4002a2134080002080059900c914801008032b300882c80200835eeb0002a4800ac63a8000a8082187d000690804801dca000d408019971675b8801e01dbcc004e0ec4e000b208002870b778c802008003cb0056bc808a080337f00048880d2055ba4003a01ba5001400819f390015d080f408050fb02434880302968c8035642a9f4003c0800e591282e48060100001126f87c8180045bec006408631030000848042080092f0cded88012080050b122a0c804a080754d002de0800a0600240038,
  0xb9644008a1bda200010329f400006080032b135ce4804e0800bdd009e88811a20d15c018208006cd012520800a08008dd082d34826c031984000abf8920005a08003370306248026080033508006ad004a2100100801ff3002f40803cb22fd8007e08003010078b480189f375c000e080b0bf00a100805e0a185c005a080f49900045080380bd5200016089c4c00660804897010c68804802c928001808000590a48c8800e0be37c00a27d28980082709a9400263f4c7800120806377026264801208005e704f0d0808e08079b7002ae480181e7a340060081cdc3000b048020080007108007f7033a1d002e0800e5904ebb880a205ad5c003c080033d0e4804802a08010fd007908803c080009701df40802a01d9f4000608000bf0139208002080042711a3c48046083167900093080303f0ed00186061c7400480a07640014794ee4003006aedc0052,
  0x800a2102af18801a080004734cd7480369493d8003c13ebf000120ffd34001608002e70d63e0806216ed4c004008012df001bfc803c092b66300000c802c333aac005a14b738003608040bd0105d4801e0801f9d01495080b408090250031b8802401bc4000548641780024a8b4d00084080009d0232588046088715d00003c80f00800b895db0c480144fd24c001808005bf0b9ee480ba051950001e0801b9100328c858c0808fe100605480aa043558002a08ae9c001e080038b1522d88010690fd80038b5e4b8000a361b2400120850923000090802a0800265079b0c806e21022001da08000e902c69c80b4d976ec0064025eb4001e08001753255c080360723fc0012182e5000443c83d800400a603800740625400010089d16f000060801a08029ab019dfc800408002bd00ed9c80ae080085900a2d880a437d9c00426,
  0x296dbc0618082add500007c82460810f69001720802212c48c008c04978400400bbac4002408416b90002ac8024080030515bea4805a080013d00f780803e04570c00ac0800c5f040e3c808c080001d44522c8040484f440078a69b240002961720000a04db5c000ccc4b84001e089cb800620800fad0036ec801223287000e8080005321a2008036a7981400060801021006e2880080a17580022019ac4001e1d7fa8000c5fcfa0005a051cb40030082766b0002ac80480800d010213fc80262aaf7000a608103bb00372c824003e1e4040e08003770c9be880ba0c965401da48f96000260557bc000c0b7694001001aae40014080af2b0030c4809608008ad002a988048080033708007450057f9001e080051702e4b480341c69a40008080bcf3008df4807806b2c40054080352d00271c808a9bf9a80028,
  0x8009d9403dac804476417400600800eb101793c804602d090002a0800c7300396c803e08004fd9b338080582802300026aa5e3400c008003fd116da4803a0801bd1008010801e5aa05c0036080269b021dc8821001dbc80012080c9d9009054871606aa38002a567914002408015b51c0d2c800a08001c1086cb88078080250101cbd8800256df04001c08041f3031fec80120f4db800200800ce5006ab8801c01cb00000605e32c002406336c001227df3800560800137012a648022088c49d00004880aa1afcec000c0a4ca4001801a72c00460801e6d020e50803608000ad035bd48038809584007808022e509695c801c54291c00980a2004009c1a37f4001204df200010080006b1dab408030100002f4e1b60807808238fd00099080088f67e000a80803d1b00269080280896400002099b740018388ec40018,
  0x8009ef25806c800e6e30f800340801c8d011ca0801e0803109060aec806809442c001603b628006c0800065080016102c371002c0588980048080146b001c588022370c2c00060802be7091f68806008008ad002aa88306080cf6500015c81fa0edc38028c08019a309c8408002b1eac40024080006d0a82b4807802e324003427740400f283c8580036d179ec002808aea9900005480de080a6c90003c0803208057c5015acc80340800ec300aac4801a08003050509c080721b98d4001c41c79c002a08005e774da508020087c999000110804e0806139012ab480ee08653800620800685002c14826805964c00540804c210079bc80420802a8b001278801e080010d037d1c805a0800a31001e1881a0080003d08002510c951902f808001df06ec58802c080bd610001a080a00459600038044ed000e8d55d600050085c831000040802408003e50316488034080771b0002d08020a677b00016,
  0x80220f0570e48068080004f2d52c4803610000a303977080a0020c70015e04f03c00f60805437000338823a082b81f000a9c841a080048b6f4840801c08008150612a8805a094117300000c80200801877025534800a02ad80003004a3a000484c7a9000420805273000384804e08029e3006e10800c123b58006204c63c00100814ed5000dbc8056097dd910000288012110614009a0804ded0009f08006090d6650000248024083c28300006c802c08006c500eb04812406ac5c0012284ce8000cc402c0003008002650073e0802a094d04006e01ff9002ac1d5348013201da7402da08000f12538c0801408000c50377a88004049fb0000608004a30f12848126080357d000558800805af980034080072700a5c0806e207eb40064086d3e700018c806008018670417e480680807685019a2480e206ca9800d4080037701642080420802b970101a4803408000bf080059f0273e500a8,
  0x137838008c089210001c08041f90005e88006239d0c000e714910002883f8800018080a5d9008c70803808003291f8620801008020110015c0807406c7780076ae1bb4004a08002c543f868806a0809037000864805a0800bdd87db30800c224fe800260c2864007e05f6b000180838e6d000040804008004e100594080920800c5f492ac480463e4570005c0820dbb0014c8807c0f4aa000080312d0000c3eb9180088047fb8004407e020004008000b308003130a2ba10014080277309c628801c08023e306cfc0818804b350013c309108038a0c4ca40272dac140001c136d5800200804f25010748802a026744004e080b687000208806c506f000028080022d5212b080020e7f04002808003fb6922ec80320804a1d000de880522538b4000608df16b000018803608006bb038d3c800608000e9798750803208014b70180048070,
  0x800139080021d0b0019003c08046d50006e0805e0800aab01d64c801808001fd00a83c803608000ef6c77e8800c0802d4d007a7080120de114001208154d9000528804a0804a41008a4c80401c0a7c00540801115002c1c80080804633000cbc801204d48800520edfe4005001e0dc000a781c20003003a080001a71a61c006a081d81f00007880c60950dd900000c814002f69c03d0080878f00acec803603042002120802a6b007714800a0803259080ce880202a19a8001e0c4874004608002392f436080200809c490009208034080064dccaab8800808066eb00036880be175cbc003c707694002462b35c003c08585130000e4801a1800011ccd180801e0805d950003ec800a080139f076170803060f3f0002633582400ea080122b08b610801c0e36b800620803edb00869c803a080002b08001191f3a41002a032dfc003208037f1014a2884f808000b518194882da081aa5b0011c4804e,
  0x2457c00a8098bbc0002026b1001fe06c8cc029209429001ee84f5cc00107632cc01da2c1a80009c7e1b7800361d688c0020080eab9000364802e08000530800139082141000805c6f0009a080061f04f44c801202c8f80044cbe930000408005111863788044c32bc0004e08250330000a4802e080041b0e5278801408c7f81000020802e04ce3c025a521f90003008064c10091f080481fd1e000460800a9700483c82a64313b8039208003f500533c80420809c35001720803c0803e29000c0880300301180016080036d0332ac80309103a40018080240b02f55c806208032ed000b688004080263b0723c0801a076d54002801ba440008080071f002c3c8040100002b53aa74806e080b80f000890806408001c91a6ad8803821495801120806719018f3c80c811441c079e101de800301afab800580437280020,
  0xb6ac40010080041926997c80360801b65001c5080080800935235180803019c8a00052081213f0038ac809617f31000268feea400360689a8008203720c026a5c4fc000ba0800137628764805a01d0b800b608002ddc8baa48282091b08700003880280824157000468802008577bb000158807e87a12c001c08018ad18ad34800208002ab608060805208000c1043074809808b048f00001c82a6023a40004e27d6ac00301e30dc004c02e6d4002423283c008414144402008c77f40004080d6d900015c82fc08007eb0786c4803a02bf9800080320d8005e0353c4001e064da0005acbde7c004e080026900c7b08030200370002409f077d000018801a0801619019fb480940800907001c2c800e02b7b000060210c40064c13044000ca2f33c00300805cdd01c404803608000b502071880563304e40034,
  0x17937000600806bbd020970848e079744001e04b7d800280800ab5004398801a08023ad052c9c804608149b7000f7880360800407010efc8026035170003c082dd49000538813e0801e950972ac83005e79ec000a080b71d00049880680823603000088809408003d7080057700555100540800ef9285a08803008e7e800300801e3d02d8e880020800e7507efdc800c0800f2502c7bc804c0e84f4007a943f60007607a27400504e34dc000a0800481003fc080360a5e78d00000c8074033b6c00b20805189004b18800e10ecdc00ba056258005e0a256400020a7469f000008802e08185530000b480200814999000b8c80d203f2a80156080013d01975c819608000830800355032fa101ac08047b100657882d00d0ce8001008150910000a880900853cd5000138803e08036f70562fc80229c0f48003c0805e13000270821808008db003200800408006fb8afe88801223313c0008940da40054,
  0x2be164021c0800eb906efd480240444c40022d569a800420801597000b4c801e08016e5156528800894c8680070080083300bf88801e0805ddd00ad9480360232e000f2080640301679c801808007bb02261c83700ad52c005008353710002248012082ab1d000068800a26d27c00123338d0001e35fbec005c0800ab502c494800a3aaad80104912aa000e20800b65ae876c8254083c0dd00010c808a1f102000e808017ff0602108078080c253004fe0803694f374001873338c002a0800acf0026108164080ed11005e888096020d64017e1c2480002013a6c000ccd44de800700bdd080044078440000c2be1e8014e0801f4b00a95c80e003a51c001004074c000624fae0000823c0f0002203d584003002aef4008a33b5680024082c99900021080685ba740000408002cf080035b0094f900b4,
  0x80029301b1d0801808040df02c20080d808003e5007750801e0e510c00220802a0106fb70802a2433fc004e08001bb0932a0802a01b6b4000608066d100078080781295d0002a6bd42c0012a63c68006813d01803ac0dfd100362080132d000d84802a114b98001c4187a0004808002dd01695080080800089045100800ad26e64008a080521500073881f441b1b000220800409026a9c80200801a03001034801808afc40028035c0400480802b7b010af4804804188c00320809e3b0002388010021978003e0ed74c001c092a687000024800e0801b83083c08802a158134004e0829105000b98801c3237f0000c0803bff031db8805608050d5003f1c80606301f401f008003b908006bb008dcd003008aaec00c039851401ce0b2ad002721c5424000c080065300529480c0080187f0071ec804208002ab008990802e0a43f8500000c802c,
  0x800a9f156804802a5eb1e000200800409080051b007ba1010c080323500502880de0800b03003834821260c1e80016285abc007408011d100f2448012093318d00001080400b5b90018808098f9000ca0834c548628014405178000260804639001784800a0800d13001fe08032026f8400720803f7d0081288054080d5000160801e0b001f2c800c08001b10599f4803e080018d06b51080400809017012870811c051758004602ee0c00f00828f4f0001d48032128d9800601365f8002e06ffe4003608001cd00ace0802a086f4510000b4803e026ff0000c080872f009c0880360800cfb067e2c8018098aa40006080008b067af0801806afa000660800d4f00397c80ba0801933011da0849008009f52cbec080780866727000030812208044a1006d3c804802e34c008e080160700162080bc080015d015bf8804608002810109148078080076d1a5824805c12e35c0028085f31700006c801a,
  0x2369ac007a08000e301d6f080be1e9f9c00cc16fca400423daa1800849dd79001e6284e2c00205a8534009a3438f0001204853400023174880012083a3b7000094802a08002090b66b080580fd74000440a5e38000c08006f14a35a0802e08010390053c480920800d8b001a60811e169d4c0014080049d006284832828d72400c80685b4006410689c0036080137b3b9628806208da0bf000064806475984c004e080016f0b7d80805c084e433000118802aacc1e4005a0ee9c002560806809000384815e15ebb8001608043330178ec80240abfe4700000c800208012b90177a08066d72a84004e082e8f7000398808e03189c01880809eb3000194804c08842cf00012c816a0358600064029118011008014cb0234c8804608000f1033264806e080121d0016f0802808001b7053040804208007eb058c8c8080080694f002a148064,
  0x8002810381a8800c14fe80001e7a594400921000047319d2080ae0805ae5006184800a0960ec10000308014c8cd58003035441800e801eeb8002a080114700260480eca8468401da08008a50045c880d01fe82800060d413c0068052bbc001012d254001482a594001603abd8005447eda000ec15e52800480802263002b2880d012982800c608001070df374820c083f17500049480700b6004001e0800265046788800e01b99400963459b000280ff480003c08d418300001880320800bb70057f480fa080183b00a53083cc0801169001e788096298164003e08001eb009b9080064d02e4000a741570005ac2f514002a0802a5f019fc8805c08010690013f0803413c4b8000e080e575002654801e74b4f000640802d1f000df880140806ceb000260803602e85c000a08cd60005c0814ebb000b988022,
  0x80074b00de9080545c37d8008008005ad00a6b880160800b8d04e4748006aac2500014085aa5b0001e880783592b801fe080028300f31480ac08cbcc900003c80020802f4b0106c080be99845400140273c400ca08022e502602880083d0fd8001608402f500006c80901e4f44002401f3a40398080ac9d000bbc8178080050364fd34801e03f40800500803fe9020198801c0800b03002d30800203677c005a0803feb01a4c8808e13f26c000c58d5ec00082000a4003a08009c702ae40809607f04400da0800ffd005ce0802a0800b29019d5c8168080043f04c48c803c08002dd021c1480d608000ad01ea38800e33accc011e08136210000c0804aa07654006a08008cb009f18802408000a307959080c80800139080015d06f681003c080abf1000a78801c0802581000ed0802a180000578d494809e08002d705b3408088080286102e41080f80fdc4003ee06bd9c001a080ba2b002510804c,
  0x8011ef00236481ee4dc63001f80db3e0001e052b0400100802e570004d4801a13abf0000a08003ad0f05dc806809da0c000a08070c30001f88054080c0b5000150804a0802531000cdc813e080010f011c608306080031300515c80360b5cd8002e0800283005e5c80060800bdd1f02c0805c0bdd4800285c96b80024080bea9001c50803c0801b4115c738807e0803445072c6c806008007e10032dc8018a5252c000618df8000440808c8100321880480802e7f00bc488142206d6c007e08018eb015288837a5783a400e80800049149b8c80141575ac001e080018500d34080f008005d10150e0812c4fae4802e2080cb29003f6480108cadbc001835973c002a0804751049020800208e328500002c800a0801139088c68802a062784004e41e278003e0fca7c003608154fd000890807808049e702e2408034080003d1a15588054058ad0005a08010f30089348036,
  0x96928500000c80560411b806301f91980028080033b010908802c080aed1008140804c9d4538000e08021dd0053248010c19704000608009490745e080aec839c4015e0804b0700491881b60805cf90006bc8024083686900004480040803c5300429c804261ace800060803ee7043adc8078080c1e100216c800e19dd500018080e1710037c0801c0806ebd006978802a094961b00000c802006ba4c00180ee9c400040801795033984803018a8e400aa08002f5057aa8832e04a2bc001803303c00320801f51092b1880340800a3146bdb0800c08044ad005328801a28c9ac006a08011e72c7cf080180202e0004a08011c51f9e448064080169f013a9480e6147a180466081002b0001ec802c0801709001034804e022fd80022296c64001a08000ad080013d4ef20100163da2bc00080a495c00a20802605001d80800a0867e1d0000cc802413062c00c00800119012444803c,
  0x80004f04c0e080985ac7d0001c080026508002ab0415c9003e086599900002c801c0800115426d8c819e081d8a50006a881b212c3f400ca01a6d0006608000c704533c814c111554000a53b51800140b42f0000608263e10008fc80a808010f30021dc8010028a1c00301c0794008c0806e7b005fa480a2035a08000605053c008410cdfc00ba081fddb00007080340318a803200802f4d04a0d8801e0800269006874800408005c9017a9c802c08011a7030a04800437f464005c224e4c0010080010705841c80a261306801b00800fb5239f2880c801f3a8020e0b393400020ae3cb50000088006031c84000c2b215400360801949008618801c080f4af00015080380b44000064080010708004cf015ac90074913a90000a0801337000f54801a0801319002cd880580800c0b00b028805a29bd7c001e4f9ba8000608008a5046584803808005cf02f7c4807c,
  0x800d8d001fb88054080042701d6c0805a041644003608114c50002208006080085d082c84802208031030037b0805c0a3598006c03ddc0000cd23d180018080079d0063f8801e080078b03020c806006d8bc0058083d6db0002ac81280814855000404813c0800d0100189c805009ca41f00001480124ec1c0003c026888000c08005ab00a19085bcca5bb800069f8c340008080031d0504d480c436558c0050591ae4006a0800e5d0020a0802408002c5024a688048080109326e3f8805a0800b110132b480080800aed006bbc8054080004f07e47c80645652b400380696f4001248000027f3b88c0041456c801ce08000d315ff2481f488c09c001810eb8c002a08003f500b810801808016ed000bc0801c0824ec90000d8805c08071950002b08004080096b166338810404084000a20800167524eb4801c032a9c0146080136d021bc881fc0800eb9415ec0800c08086390077588024,
  0x2354d0002a0b66f4001a538298003a035754002023f924004e07aca80022052d0401824b08b000222fde340014205394002e080028311dc788020080091d038338830c03467003ca08002412a150c80bc08003df0041248018148b2c003a08000bf0da340806808019c700a85080a8080e449005de0804e08021fb090f4c80045255f40072080510d00b268802a080102103e88c8030490824002a08001a33b9430c03e080101f002f2c80640941b4700002480145671fc003c0899f9500002c804208064c70035f8809c66a3d0000408187b70000d8803e085ecd9000064803c08004d50262dc807c0812bbd00422480084456ac002e08000b5080016f01d2b100060992e8d0000248036080015179cf0881bc08007db002460811a08012473c228c81a4055914024008003b9016a94800c08ed3400080987fd300001480b213e8e8006e0900a4000a0800a2107a0888020,
  0x809a1b0076f4807804e52c000a08000b504fb18803808007730892b88006084ec0b00015480a26cf8f800ca0b0c6400e00802abb089fb4856850a63c0008080025905af8c803011896400a208003d73ebd90806408004636edb8880540800b9b16e5a0800e3794b4000603404800dc0801a7d01368080b40819be90001f8801e080ac37007dc4806e08004ff016c00801c080017500d7e880020841dad0000948004318ffc009808020630603ec806c0829dcd0004b480480800d810d56c4805e08d9f25000018808c0800035998f50810c08007f79a4718803044aa98008601b5d4005e080b8270002708078081b5bd00012081a0159ca0025608052190009cc81aa080079d055020803c080024116cae8803c0805827002cd0801416650800880509e8001a138d3c0030080a49b001d5c803c505a2c006608026dd0834a0800a1037f400085ab3fc0022a3e67800420800bb901686c8162,
  0x8000e5984d74800c080078d0089f4804e0457e00098080240500115080d202eb8c015a0800af100a608801a0803b210009d480060800d130ccf88825c08016f700a9e081220802263005e7c80a808016250056d4816e08064c900aa90801e0623440016080010f0103388036081577b000a7480540800277039c848006306c4800600805683011238804431dba0008208000e50113c480500d24b4000a08095390013f88038081d2fd000148802408d62eb00005080ae081cfb500018480b208016e101d610800608020470ee4c48006bb04880014080e8a50001d0807e20b55c00ca0808a850004e084ce08004270ad4fc80140857f7d00005c804201c6e8002808003d70105d8807e5b6d7c0152080040f01e718800a080071300939c820a08182470000c0803c08002c503f078800802b618007008033cb052668804211f724002c0801b7f07e44c80240800455007ae48046080017f50ae8880140f0c80004e2829d4003c,
  0x8026dd00ac8c8206085a0590000288036080083f100e74803001c76c001e0800c110250c080460801c8d06e61c8032080089b01f6f08012080914f006d24814805ab6400185f71ec007e080316d05f310834e0eeac400720800a81016b30803208000d3024b7480360801acf18f0a080242847f8003c080e9a10002208006034c1c00b208000a30930f0810a17bce4005a0800eef0801c88034080475d032dc0808a0c6594013a08019a3001d0880701a1768001408105430003d0806a080025900e4848014117b8c0070cab7a400560800959543ab881f01152a801141b3960000241177c002a3b7898003a04c494000208092c300b29080241190680304082c71f000180815e089d34004e082537b000f28801c316c500068060a60000c08000c702b0d88004b1ba00003204a11c00600801c3d010e04808807137c01f4080303b0012348028,
  0xc4459800020805e69001acc8124081a8c011608016130124308214b3a108003c0800d1301d9d080120800f7f00ce7c8026084fe950001c0804222e20c010e4befe000220800dff00108c806808001f3080048b011b6d002a080373f0061b88004086c535000030806e090474100001c8070080006db0700c807a187d80001e0806c67000afc80160c08b8003008124690003d880300801e2b00a488802a0853b55000234801e3d23d8008c4c3df0006008002690130308168080041902b960807c35e398004e080020b021ad4819a08005e70071988202825edc04ac08008f500bbe48052023688001204329c001e09f94800120dbb94001a0800c250167e0808838bad0000c4731480002080676f00047c80188bc0c40022080023b0fbd00802a02142c000e080092b05b570807208013370121cc8094080161b00119481440800fa70261548026312d90001c080050900b1a88192,
  0x801c55080ab880940298b00002080560b0097e4800609643b3000020802a0293240066080078d54248080e202292c0036080a46900c150802a0822f9900006c804e0bd4e0003e0803f3b0006dc804e01b48800e89a3ab8005a4e8d84002c1455040054098e3c004e14e858004e05effc000605a680005a0a249c00280800a39684d8c818c08022030bcc6481da5f5cb000d80800029080002b0f3c01026a0803bff02112c82666d9d600030080084100e600803a08045ad000c84801444ede40010080033d1464fc806c082a6ef0001d48048080226700069c8068080268305275c80240800065080018d025fb500940681fc001a0806d2b00393880040bdd2000140202a8001204b154001e0800ec3002918807608444e3000144805c4490bc028c48765c008c08000bf0128d4805a08010af0e5eb0802a0805ea50003f4803a08230f90004988038081286b0003b88028,
  0x511980033e647ccc000c242264008208ddcab000078808008014bd230c98805a26c23403d808007eb080e54807001f32c0060080c92f003ffc803606b74800140474d0004c0805a9d0091c8800e0d3fe400223264a800540810d630005d0808008000df080037306991100520807cdb00117c80420804ec102620880327ee684022801aedc004e13e5c80034107070002a08000fb00e99480120800035046398806c0801da5008280800e080259f002f0c802e0800191074808802a080008b080009d06d7f500620807f870033b080d805ac4000060804a8f000424802208001e708003ad019e3100ba02f45400aa3fd838007c0669f000140b415800400807f79001ed8810e08058030009e4800c08058bd00371480263ab6980024080005308000e5a631c1004c066fa800a804fa58019e08103cd0036fc847605eb10004608000a70319bc800e08003c700d388800c088d42b000050800c,
  0x2fa1b4000a0805453007d58805a039a7400240800e950058ec804a080079f004e0880a008000e501951880ea0800c3109deb48008079c84002a0800185080036d0171410048a32250001e0a0bd4007c1e84b4019e1314c000d80873f0000e023ac400340814fe70003b480380803457001f7c80580804e5300125480020803103061cd8805a062f0c00a80287240010080028d02229c806845c6340010044f040044080a91b0001c4800c7a39d400426757f0004e0b70fa9000004802a087dc0015408069c10060188014080041b00db108306080251300064481c00800f4700e18480320803f3d025a008034b08d28002408002e31747b08018080030123c160804a080b03f0023a480fa09b0b800500800d21017c4880c4080b07d000270801e082458300078c8012080085d343cb080080801499001400801e0812ff500350c805e557298000603fda4006e08001bb080045500992100d0,
  0xd3b730004603945c0014080094f08c9d48076148d10002607b12400280864bad00003c806807d72c000408022ed02cafc80020395f8000408e3dd1000030806c41db58004e08003b910c76480661cfb9001520e8db400667b22a0026808005cf00dd70803608001673db8048006036078000208016330348dc808208055390002d0806e08000b5739a2480d0080260b0005f4800624dde80248179fc800108e7388002603331400060801aa71f6c4080246ea448009a0817beb0000cc811a0803a670013b080a429fae800100802f09001248802c0ab790003a6fd35c007a08001c902b6b880e2cf3ce4004a0804409004b7080180ce1e0002e02a4d4004e0e2548003808001370e456882460800e7103799c80a809bd64005201bcd80036c7c3a404681309bc001e08028f7000d80801a0847a5b0003f48078,
  0x8006a303ea70826e0800dc900102c803208005f3008cf085d0043ab0007c0800355220a588060629ce80036080616f00048c801406b2cc00ac0808e51000864801a2076280030080174101dba8802a08012b300a8d4801809d0c400060801597003278806408009ef0bd7e0802a3541440026080033b01f4008016024ffc000208005a7917570802ec3db9c0066ab4218006e13319c001e532150000a0806fe9009b0480200807807004b5c809c0812f17000104803601c1180076080017f011ed48050027a1c0024080063db24564818c0803c97001c54825e55073003cc0982a8001272ef8400c004c624002a053d20005e08000c77b94bc8024080003d043e6c80c208043cf000458804c08000ef02f040806090c18000122138dc000c0801aff000ce480a85137d4005416d4b40006a6cec0003801dcf00012080199900186480de,
  0x80019915ba6c818e08034e1016910808408913c90000c8800c04b7f0000a0801979005f9480080800db7131e4c8142080089b0035b8807a1a491400b208033ad078db080300803edb005910805c047cd8003004977800d6080c509000e3480ae0800125011c7081c80806d3100252081e608000df06edfc800e0ccf28006c111820000c0807f430005a880540801297005c20801003258003ba080009d08001a50c25a5006003d38c00066ee74000020807525001eac806a080087102a888800e080654b01f154806c080775d0004c4803c993e14005402dee4002e6b73a80008080029300cb0880240806db1002c20809008010a339a28080700800049080010f051ae10014254248000c081428b0000e0803c1651a800944e5ac000de025d040012070620006c0800cbb00193880200800f07016e688054075860001223fdec002a07103800780cf27800464972a4000e,
  0x801d710113b8803c0beb00000808000110fe29080822ac984008012f4cc004608043e100cea0802a4f8594000e7b0b50013c080006b080016f057919004a082d59500013c80060915c8003c080581500046080520806c7700360c80620801145034a0880ee0840e8f0000cc8162d388b801b68254ec019a08003fb00764880eabc996c001208006c5012a40804e0804a4500058c81ce0a4fd13000008803408000a70800265028da100680930a95000010802208019fd03a7f4807808542b100009c8020082fa4100025c804c08008f50a1e14804422aa5c003c0842e6300009480223b9d0000f60801885160464801e58b9d8005a08017d5062a6c803808005cb0057ac80363ada28007020c7180054db48c002b22c061c017a080006708003f50d012900300802ce300ca08801252d52c01762367680066082be2500007c81a8269d6c00921cdb4800060548e4000c0d13140094,
  0x3a5eac00060801367106f98804a0804d9b00a27480580706d400f208110930031f0813c01fd2800a40c45b00012080136d008b4c80b2cbad0800540800097181e00800c080148d1cdd78804e08175f300072c802013109c00180808c3b000b3c8016120570002008053ef005d1082282d7fa0020808fd8bb00003082040802d65014c58809e15ca0400340800049047694806201c06000a008294a9000060807a07ad1400129f91480004080020900b4c08096080166f00167480442fb8a40048081bfb500027480160803e63002bb080860fd5f4005e08000d308001390133c900600683b800060867dff000024801a02f9180066083177500004c8030183e54005a080082300674880300218f80034081544f0001e080901f9740009e09244c065a0488300036bdfddc000a0803cd1001050809e0805c39020d8c802843efcc00300802b7b00798c8036,
  0x8002655a9038803604b0ac0022a32498008614d0440010080e5a300078c801e080042d019260807808bd6bf00009080f617e26c02ca0491d00050080028d08006d90058d1000a05082c004a0800cfb028978806408003a9004260805c0801ae3001e88807e38093c00be01c11002be0800293080041b00597d0014091beef000044804e080044901a9f080360804f6d0322cc801e08623cb0000588094080760001ad362f400c4081e8bf000114810e07a3e800600804b3100106880aa32887c04b408004491f56848008080715f00524c800a080f1750008b8800808004fd051b08809a6bb74c002608006230235b880067b05b4001606a4a0004a083248500021480420803d1f005ed88084080510d007a00815c075a5800d608002b301434c8026080808d003a30804c08002bd26b188803c0204c001ee27100c003a04dfd0001e70784400320817a1d001e5080120803a670227148004,
  0x80092f0123e4803c33bf04003c0832fa70000548110749cbc0052080153d1420c880b6030f1c004c0800955a30d7c820a080058f25fb00829c1ddd28003a03c81c000c12a50c0026080010108005ad010f7100be081497b0000fc808ca11c8c007e2f70200072080159711200c8024187de400f60198e8006408005d1059880802a02e164008c0e267c022806f74c000408002c5005d54808c08177350000d4802e30b0580006b04474008a08006077253e8802408004a90aeae080601b4fe000de08002b306780c84700801d7b0142ac800a0a5b10003eba2f8400345327c4003e0800c61007cd080182b7f6000280800529a931d0810a3a5904002e0ae420002a1b8184001a086108000c7c5880000a080055131bc6c80024929f8002a08035e700b00c80400a3884d00000c8018080013308001c10c186d00c016b48c0056,
  0x800f6707b6d8803e023d7c008a0805363000e3880ac080bf33002a60807a08008f90041bc803c05f32400c440644c015208064f70226a882b806b858004e09ce5c001e080013d02e10080a2080e34d00046c805e080138700cf00806608002c50dd52c800c08012370a3fbc805a0b020800024c60540006080045d013bc8812c080073700b900832e0800137080017501941d003c9491dc00e008034f100efb4800a08000fb0140588024056850007e10fcd400960803215090df8802601b0c400240323a400221b9210000c081a5510001688002559b44004602e75800aa08016ed001c1c82221aff3001d8080353b0184208012080af8b008cc4802c080144529515c81c20800d031dc06081f008052970018c080140800b575a095880886f4ea800240800d01564b4080180800d8b001a70804e0800dab004b6c80080a20e290000148036283a7800240810f3300163080960801741011404801c,
  0x800125011d8c801c06b00400d8084194500048c80740e9d2c000402919c00ecaa2bac010629ec38002403b46001b8084f1bf0002508498081ef130012408030885f200016080224b00dfec806008001372ef55480500800c9d0059ec80227259d000a80800be90081c0806e08006cd00319480ba080caed001730815008e8b0003609bfec002205aae00024081576d0001c8801e7a331c00021e6dd8006408001cf08005570143710050080039700d430801e038194000a4dd5a0000808011a1009e50800a086c6d100011480603b7d440006088b1530000f080200632f003520800dc946deec81aa080c9eb001638802a080001f4c476c802a08000b51cea5080080804997000500806c0801df901b89880fa08009c702cf9480fc080005907fa94807a080151702d7488006082d6670000ec806033a60400600801e0b010edc804e6195a00070046140000c0f2a180030,
  0x8001370417a08010072600006c026d78002a0806e3b0149c48020084704005222a0d000da1714b400060801bd7070b508016081443500173480309abe1c001809573750000248002080218506de50801208006b9534d84801c08002dd0596648008080075105c8fc804c081a69b000cb4803008015371cbf5480121343b80096085c8c00e00be40c0162080dda1000428812608059170281b482dc0808329003784849801985c001c32df3c0042d0d178001e1b4fec00240bebcc00020871ef10000408046029cc40006020268006008006b9002358800808011ab000e18801c08018132585a0805a2e6f44001808004450df02c804a226df800f6022bac00ea1f5a8801240800a6f002ee0800ca18548004e080030500bc34803008023a70021b4805008001cd0144a4806a0808e0100e2c88008080029506a538800608013ed057e0c800a08002771797488002,
  0x80310304345c80f002ff2c00c404317c014415edcc00063c21f000b00800b7b0232d0801c0804bbb00b6b8813a0277ac02e005b404003e0287a800348638e0000817bf10000c08000b3080010706c0690082112f5c00240804be302198480140800a6346e49c802e08001bb022788806c029f10001230ac14003e0802581003190813808000b503a180803605f7dc03060f5e58015c0801c2b0027b0805208001b708001c900897d009608000350fa980801208000a3080062301674d005a032e3800442a88a0004c1274b800c60801ab100219c804e0801afb027f6080b6703da400fc0801f9103340c80a808259e1000ff480580800bb70033cc80320801697000b18801c99bbe0007861c5f0003c03d818001a08229eb0010848036080010d0e65e8804808007e11c26b8818408003f10045c085541b1748000c080009d05cc008028034b90005403f6180074,
  0x80364f02c898801408009c7023240805e08006ad4af8d480140842ba100041c803a08001b1018df8800c080dc390010b0801408021af04e388805a0800685040364806ac3d92002d20801e1705431c804008004a90092c480386346c4007008000dfc136a480660800977011fa080180800269016c50800c0800611005988802c278fc00010023460000e08d256f00001c801c0803611014bbc8044c7d1d4003cdbb5dc000c5671f403a09c22140078080f21d002db4808c080238312703c800c699794006c08001d351cb24803c149fec004807e2ec003a080001f093a8080801e548000ba120f8c00d204475802c20689ac004e080233300de18807808002ef005748800e08005c9002974803c082c61d0000ac802a08446bd0000b0800a0802fab00098480128f0148002a0804e0b02b97480a801cecc000202c6900046080022d0de204809e08006bb23d33880e8080236b01e3188176,
  0x1b6d60020e0800f290f59f4803008001df08002330a5ad50066207cd80006084092700003c806e051130005208004a3c2dfb481380804e9b021c848038079004005e21df500102081201d002dfc802601b9e0013608007cf00eb14800e03872800580420a80006080172710f2e4803208005d10146788078080058f00d5b880469e99dc009c03804c0248a4fa1c001608024cb00151880180800125017508801a080b17900b7348018270b0c00240800d7900d64c80723ba38803a82b437800fc164b4000b208000c5415cbc8018082ca73000084806c84ff9c0006080b7a900028880140800241023da0801608570ef00003c800ec1cb880150d30978001c08002f9005d00812e0e2edc00ee0830c490001c8805008004bda5c9e880c47c3b60004204e354000e0a7c0000a008574001280800779bac61084f601a6940020049114002e,
  0xa491dc00ba0801c8b00a520802a080100f3ddeac80f008018070edb5c8046080014b6c67e0802c08015f7001a088010080373f01f428801208051b901148480b408277cd000084801a0bfc38005e08582df000234802c08098c300418482140800e4b39fffc801208087cb002bc88030049ea800480800cbb001e18803eb998dc025608003f1048c3080265c696c001c061434002a08380ed0000788032080023908ac14801806ef0c00a655bb58000e01a5940268080002508001b70724d50048080100307b3b4803e08a61d10000408130080a1870008a080c208000e54ea25c803a08024cd03ee6880200803a03006598801209cff400120800d0f055b208004080035b01e7c8805c058b2000d60802a010149ac81a00940059000034804608009719e23c8802c1effd0014e080e0f9002fdc828a76ca20005a6dbc7c001c080871700021c80b608db18008406e540001008000ef017520801e055e9c0062,
  0x3bafb0001c080adf9000888809c0800119183900809c08001150198488030080059901654880062d7ee4001a08700a9000118802a0800bf513a6448012770dd0004008009c7051ab0806e0800b5703e854803c3ee1ec00760802f29018b708008080030500cda0801c1cec78001a07cb44002808004ff01209c80320aedc0001e0a9154007608fbd1700001880140801c3d007c9080b20808047001be480300806697000e94826c08010510029ec824057a6cc022008037070173ac80380807b9b0016f4807808002c5045dac8046080c71b0004f880cc3951f000020800ec3008da48004080010116f35c8006080035f02fd78802005e6e800580ea858002608010e735815c805a086789d000058806a085d6ef00005480c2080658d000970806002e7300088046aa00036042bc4004e08033d3009a9880840857377000030802c0819f7f000d2881e008002ab00b9f8819203d1bc004008090070005948260,
  0xa1c70008602708c0004080245f03e5d480b40802803001bcc804a8725a0000a0800fb5003114805608006c5043a608022134844001a080094f01563880d20800c8301b11c80160802f6f003c78800c3d74c0005c019798006c069850010e08887150000f484186f26c401340facc403420522f8003c71ea00000c0811a3d0002788022757f5c0048b2de140008080275500223c802e080048b310de8806e8ed084000a0822a710013f880561c66b4001c0d3fd40006080b855005958801808001bb0453d8800c5c7d80006c080575f0005b8805626998400400805aa100222c8068080169701bab4803a0a0938006c08013d51a3fa081dc0805c7d003f58801c080084100213080120800b7b1baa94805a080624b002058804e05ca240002080bd410080488028961ab80030d1437801400232b8057a0802479052d64800808046b1007a9c802a,
  0x80015d23226080082d0cb0000408024dd03850880302aa878002687a304006605807000a80802f7d009e80800629b934000618d238000a0801e3d001554800c035c9401a4081b619000174822e08013f911c44881b611da740002080004f12d838800c08005fb018f708006080021d0080ec802408004193835b480100327e400f2080041b26f918802408206630000708028080368b000de0808c5eac380024080636701034080180801a6b0015b08010080b795000450801acc7bbc0016093290d000030809e0809a7f006bbc80ea0bb700004208038a70037b4801c06c24c00060800db70084d8804a01b4e400cc080143b0023cc80f60819ecb0003e083c608001c100f314801c929634008c6a215400a625a748033808003597a62e8802a305a4c0006324448000401a520005008056ff012c808004080e84b000b5880484a34180036080023300a2cc8006,
  0x80e22b0004f48010080010706159c801e0813caf00028880181e8ec80008940ef8001c08000670356408018080049d0058b080080801723010400801c0862df50001c88032080010f08001a303a695006008780bb00019c806c0807195011104801002192400140800ab500f1b480dc2a542400f00800e8f0035f48014080986f000a1c80660813aed00011880720806e45002adc8040219f3c00248e673400260865000084221f1800fa086386300009c818208000c55c1700812a080691701a04c807e05eef003120d1ed4000c080c0370006fc80b403a19401e6080aee5003540811a080152b0029f48014094aa31000014800a28000030800083b98d91004408044290005188060080571f0074f8801247cbb4008e081684300028880363889440014b8bdc40024080089f001b74801e2ddd5000240800d0101dee8801208002d704e0bc804806b6fc004e3a2358011a039724001218d0c00070,
  0x1e5a0000e0e7dac000a0801b23000db08074080226308d92880280800c2f026a4880144550b0002aa32034001e472f0000340825d93000b58802c080101f00344080420bc36c0010080076d005604806e031c4000b208011e703272481c4a234c4002a0810f070003808100024d8003b0080064d05d5608048080422f0009d080100647d00206080f23b0006ac80a00800175413f4c80540da904000613797000327992f4004208030bf0307d8800a0f1ddc0032a1e1f0004008007cf005fd08092080156501706c803608013f31d44008034081c277000348806e0197e400b408029c303ab74801608001b1080027700e2390026080028d08008ef00724d00460801c13045510802666ce8c0004d46bd400260800a49054650806408092c3001c9880f20363d400103368f400f6462ca8018e080048b00aebc82460800407133af0803a08025bd00174c82e2277f680002,
  0x80c8d50019d0801262c32c000a0fbb680042081637500033c80866fbfc8004c08004fd0104d080b008001b7080074b00b7110010b4cb70004a0826ab900010c802e080021d9df6208030080010f032040801a0801d7b005f6c84c0080038f05e1dc806e066670000a34ca4c005473a874005a08004c100894080a40809ce900b908801e577c9c0172116a7803b0080154100270880520c2fdc00121bff9000200ca9100006c2f90c0012080169f0c3040802212432c0044930d6400a85ba9fc00243e542400060800455005a5080186bd3a0005e0809d970025a4803c0801ac900e8a4800608000130bf0a0801208721c700006c803e165040003a21275400d208091f3000468800c08005034451d0800809238000300802a5f0069a0805e123f3c008a7d7ab0023008659f90001708622091674004e593fd00018080014b0672608060,
  0x14bdd4000608a4b750000588030c7131800640816ed7000150806608005e701a2a48026080051b00eab8802e954654005ab68638003e5125fc014e03d9b001b208086b3000d3c80060801697003c40831c024e2800a4080fb1b0001c080040800e6b2c64a8801e83cde40020080878f0002e480b8552b4c002c0801543005aac80ac119f04007a0fc118001c01b7b00018080038f1d4b408012632a0c00020802501002a688096080b5fd000dc4805a0eb238000a08005b33d383c813402267c029e08001991b2580804402a878005e091a3400600cd08c003e156a0000ba0802fb300258480341bb37c000e0800a67002c18805a9dd4a4002808003f1080071f0062c50006080015d106788802a08001b1062d9c819a080cf07008c90807e080006d1eacac811a08000530c9f40828c08a5af1000018801206e514001410cfac000c080014b08001cd124cdd002a,
  0xf2cd000080cb66000300800a8561a2c08024080aa170007488078080326f0539d88022220b84009608042d30004988204080274d014010809c08007cdab9618805008a80b500002882ca0804289000b3c817a080025105cf5080420220b40096080016708001910bc781004608002872ec6bc809c028eb401340b4a7c00642aaeb4002608019ed001f40803402c478002008007d30020c88010080b587008ef8808625477c0046080042d8f586080360800ddb0137c4802a0801e4f0009608072d1315400aa0928ab9000038803a08031390012e4813e0800137039be884b8080e5570001788018080009508000f1083919003008002b300ad988040953da8008c08007130e76a0802805649000740b2138000a0832b0300056480320800e35003d90805e2332a400263be9b8001c5952900270274e9000068a1efc0050cbabec00d208004c7026fc0801c404e68000e080832d0032848024,
  0x8014bd009124800a21d56000c8046bd00010b7d230006c0802f450004c880202946f80012080b9dd0001fc815c6bd79400d0080f18d0003b4818608046c900c39084640a297ad000008800c0912b8b000010803a2929ec000c0a6e8bf00000c80421cd9a0001e08017950a0104801e080018500ab188062546d6400420806ac100b660802813eab0002c13b358025e0801e2b004eec801209c2499000008804c0804bad009000807e01b6e400aa08030df0616d080181ead80002208123710001148024081156f002a848054080089f00ac74807e081309f002310804a080c6cd000364803405c7fc0024080680300099c8032cab4580136080023912bb8c8180080164500aa1c84520801d71133d78821a5204dc001a0800c0b01b770806c080183700d8e8801208e9e610000648040032b8c001803095400660800251080055d014d4900360801c73007b9c80084807540024190e5c0022,
  0x80022d00f9ec80f40e901c004e0800097080027708c5b100440a82780118080406d00e718803606fabc000608008690bbbc0804e4e1fbc002008005a718a8948036080010d080014b28a63900280802c9f02af7880c803fd58008208000ef080023b01308d021c9f1b84000eb2ba4000160800f31007314807a0802be705eb20812a0bcbec02de080090583a670809c08276f7000118800c36d240012408000491caf58804e0805cdd02b1f480380803dc10003a4802a0963975000028808e5ae16c000608000fb0317d0800c080e189000f78800863e1980024dba280019e0800851002cd4805a11539000d808000e5035da080ae0ae814001e025ca8004807fa0800340804a0f005b5080060991d4003840a2ac0040080049305471480c808034af00970c805e0803517001b48806c08006d3015f9080c84c8ce0010607a91c006208020fb000b90801c07a8f80014080110b00ff70801e,
  0x80032915466085504aa8400050517ba00010080602f0004808006080089b020d24801e0badf80036a87f2c0014027c140018029f14003a080001d141900835c08000e501fb0880700803ae5009c78802610372c006608009f508e0f080520800abd028b84801408020c31504fc8012a2bba0000a2d105c00080983a1f000014809a080b3930050588024080089f0099c080080c38f00082080e035000b9480ce08012df0029f080880800be111d000802608008210d6a8c8022080090715bd308026080032b1ad31c80840800e27001064803008010af0876048058080cd5b0034ec83203f5114005e080018d34f4d081520805ced002c9c80340800313065c1c801a08090b9000e50802e080025710c38c80b40831c870003e4803c08006a30066cc801e08068d10024788018084a1850001f8800e080474b00147480c0199d0c00047e078c0074080847700110c800a083a97f0000a8803816be08001803029800ba,
  0x103a4002b80800043b05b90807205019c023c0806661004bdc80e479943c0054081192f0018ac80280803413001bb48032c3bad000a207348c0046080026502538080420f6144004801c6d40014043bf4001e5f3cd8001c080538f02337080324d141c007c030d14005408003130139bc801e08000ad080062f025a1100e6190d3c00900800b573e101480a208001d307bda082ce01ec8401e2cfa7000058a57290000610000470425ac805036b5e40016080080f0025f880502b2ed800280800e59078ca8801e0576fc003c08002ab023154812e080017f080052700a7c90030120ea8030632b88c0022030b58004a08003df08004e1009dc5001641f0b8000e0800dc705432c80040801709025ee4802a08002f5107a90801a0a79cc0034080011b1fdd3c802441be6c008408006fb00963c803c0801741014514800808bfa890000348048a07e540156,
  0x8004cf002f50809c08002dd01b8f8800a06d734001803ecf400a804c4dc004a05d8b001260e4a7c007c0803b53002ff4803208010873afb68800a1b44f40002080015d02a05080280801999002c40807808e07eb00003080080a3b40002a0f00bc00ae0802965001850800a0bc94c02000706ac010e06f9a0016c62e6f801d65b435403d80805c090017748016080817f001680807895367000182b28a0001206e46c0008083f85f00006480040315b4004e08004c1004c3880204b3fc80064648d800008080b3a500551080101968f0001a33305c00d608002f9040b90802c0801b551e48288028080187100424880140800305009b20814255e39c00380800e5d00b824802a04635800240a5e50002202a5ac00d20800407708c7881040800ed1076ba0807e73736c0004080018d7cb96c807e087cceb00006080f0,
  0x10c974031a41a128004c08eb9fd000060801ad10fb40018071f5400403bd78c0002080540d00077880781e5f0800540800a4956912080340800e752041f880020851799000184803c06adb4007008b0d6b00006c8536080026b0436f0800a476ff4001808fcbb300002480481e84fc00183ac404003c21da1c00020806c1900041080dc850cc800c2080065501a7a48004080024b15d05c80680ba5fc007808004a3027dfc80121521880016083afc300036c800608002a576ac1080960802ba50c6f24801a08172d5001a5080d0049350005c1788e800c60d04d40046082add5000180803e5952c40030080157d04bcf4804e08de93700002880760fe64c00960800c9d00ce10815e082e59b00021480a06e708404500800d690017dc802a08003f500cc00807e080592100b0048036a81e78004408256c7000070805208001af05a26480320815113000158806c,
  0x4d09800100800c95059658802c01fe20002ac7775c0022080060d0055688032042bd4005808020630041ac80440810a4100544c8034c729cc00240bb2b4000c0800b93001dc480b62977a800060a0214002a04b98801d80802ae300076880662af54c014a0894e7700001884ec035a30003008013d90058508008400240001e0268f400300802597003d9c80041357d4005c080289f0847f48090d68cf400460e18b80002099434700001480720803ebd031c708018b4d5a0000c0800a130c81b8802a76db9c0006080093502201880540810f5b001480808e080061f00441c8024080db310032dc8002d7d0f8004e0800493133d1480ee72f660024e039dac0006080064107068880281240c8001a0801ca3016cc4800a080006b964920803e19de24009608001d304f0a880ba1f6aec00280805281001a94809008dfef70000248114,
  0x8012fd003704806c097bed3000014804e043eb0000c08008ad01ec5880fa080eac7000b7c801801ae44004208299830000f0800c232ba8006c080001708000df17fe81007a0800c9576aa8c80240b8aa910000048022080594b015c008012177ce4001417bed4005208000e330f81080080800a972bf700805a25957c00546c72ec00b408190f70005a48396068b70043e27e2e4000a2f8980000c0804e0b00043880981e6d1800100aadd8002a01a4b4001403d4b400360c9ad000581cb18000145dfc08004c080051100e340803e57946400644a4ad400143ebc6400189378dc003a084b10003c4d7a98002a0840df500027c8012080069d8067c0803008002bd006ae08072081b22d0000e480cc12b21401c203dda0039e080091d0f4f7c8112369600039208003fd10dffc800c0800e2f00b59c801c81867c001a,
  0x80232f04c344800608001df0588a880721bf54c001e081297f0001f88042589e8401aa08173830000c080b408001c900dfc880360a8ce4003e12e350000a0800551009204800e0811eab0040c080060828ad1000064800c0870d21000074802406970c0064222594000208bfd800162c5e24015ea6d6e002bc090ab27000018814a0800b65008ea48042080031d00abf0800e2301dc001e080279500180880240800515045670804008009e3011b5080022631c4003008137c9000c8c803c17b94c00460800bc3a47198807e080574d0004d4826c080085300359c82340816b0d000c7c80480829561000094801c0801c9900879c808402882400360822bbf000090801a080008936fc74801804235c008807ed8c0030080738500d8fc8012080658d000ca88098092468013808001eb03aee883ee08950ed00003c8144c2d87c003608480070002b8807e080b07b004a3480366b31c0000e,
  0x810111000344800604e190004c08010870100f880240881d000f8080042d032420801008260cb00024080900805975000a20803608006f102ef5c8008080007f080028701ed3500160802f5700154880200808ba90047a880100802fd10006188014080a83b00019081486a01a0000e08013bb02705c801c08013ff1807a48068269d7c014a08002ab00ebb8827a21114c003c22b3cc00c20ff1d8011402329000f603827c010801e9dc0010080094d010a3480420805123011fd0816a0803e05001244804801d7340054080279d0057a480360815b0b002f7880100800f47117108804208338b900084c80120804121005bb0806608006c5004134805401df7c000c083bcdd0000b48002033620001208009e300170c804608000c7016ad08048080016100cba0801e080678500101480140812173000d1c811e29bec002d60802c4101353c82c60803bad023a9880d8297598004808643ff000038801c18000074258b08066,
  0x870eec001c08006f73735b48042127f380074087fca3000050809a156bc40026080922f0004908006080349d019b1c802422628c012c054644004608619eb000228820408005771e2df080de1a91b40012080009508001156ef19101b008003df008130836c033228003c8ee600002091244000480800da3004850804c0b6c58002c360d40004264f8dc004811a4f400700800d0300561c803e08003d1065cf08036080033b029654800a07a1f0002488f278001408006f7c7f12080720805029004c3c8010020e1400120800d810dc3c880260811291000c44803c4a1104002a252b200024080009704dc08801008011c50021a8803208003df0149d48054067424002e0800eb9097830886a5849dc0014167aac000a080062b04dc40802a0800805643674802a0809f91003288802a0802db30106d480140805ad30013f4800a08003fb005e688012044cc40014,
  0x45645400d008001f3078384800e02ed20004601b11400260f0ff800281d1af8004e08003fd01da9c806c080001d0d002c80d401b5bc0004080cbb300014487520806b0500067080726ecc44002e080094300213080060808ba3000cfc803808006c5090ed4807808005db1bff1c80c60825bdd000068803c089875300004080106ed8a000145b8c8800047783b0002a080191502dd5c802639f4d0001893b5a0006a0427740006080020bd13f4080140803347006ed8804c080092b3d1580800c091f0ed000018801e085228f0001bc800c0802d890175ec8036080041b4f47d88036080bdd100060c806034625400f00f43ec003e0800199102b60803a0801fb50014348054046c7402d85e6c94005801efe40176080222b002ac880ee0800e0900d14c8012080134f023e6880960a2bb9300000c80201f6fe400584be3f400840804d2f0078b4803e0801f1b0031588012,
  0x4818c00e6080048105e760802803c5d0002c0b8ec800301758b80034080010d1c6770807a0d4c54030c0808cf30002cc804008001370b3f648050080214100895480480817a3b00017c801622c908005a919fa40050030cd40030084663d0001f4835208125cb0004b0819e1817dc0030081eab10004d4800c08001a50800709010ac5002c0800d030171ac80cc05048c007e0810f57001b5080660801d41001e1480340aaceef00000c803e04bee0002804e810000e01c6e400340803cf1003b4c8014080177b09ce14802a08e126f00001080601a8bb00046852894007a08005cb008750801e01f2d400ee0841a0b0000d884a0080276d000b78802a0800ed50256cc80d8209a04017208013d501f590800c020ce80002080147103ba2c807e518d08002a08081af00101c80840863bdb0000bc8006155d10001c080164f09bef880860802665001a0c805808046e5049ee48020,
  0x80037707a338804008507b90000a88066093ef40008166f54002e0c0cf0001e08012fd02388c8006042f1800120815869000f6c8144295df4021208040430045c880dc080881b00252081e6080128f00a1948006b11248004408095b100b08080ac1844b80080062c68001644ee0c005403cc0c002c0830b2100010c802a0eab380024080032b0f0820800a30008400c01ce0240008019ba40168080a93700420480ea6bc198016e080015b06c85480280f0ce40054021c5400c208007bbd1774080ca0801ab100b25c80c8080169f00d08481540803d7300738c802a080154900cd208032085bf3900002c80060b86d00010071d30001e89f514008a081125500024082c401c458003eda3bf4002e080eb61003ea0801e01d34c001836df5c007e9f8718007403a3d0007c08ffacf000018803605034c0060,
  0x30cfc00c601a8080066083d7a1000084817c08049630074fc804e0827ad5000358803a08055fd0004ec804a946de0001e1c98340088080047f034a94803208005930e21308034d06de8001208291590000b4801e213e28005a080241900198c80080800161016654801001f314003c0800185307e6c800e03c8500018080003b061ac080a608007e13c1ecc800e08000c70910a8808e0804a410017f4809208003f10340a884d808054b3000348808a08001c91b21548036080002b08000b50cf67900200dc13800ee08000c708000f1034f8d00060800ae74128c080386007100024180000708000979ef409001c080351d05fbb0803608000ad0800623034765004446765c00a00409d40002db543800240da0500016080391d06156c806c23c94c00020800f471f4ac880b208002e79a14e4801e080577d00a8d8800c081bbb7000690808c01b238033c0800dcd00ba808060080245f000c4080c4080476f00fca8803c08002b3053340802c,
  0xf03280040035358000e02b5bc0006036c8000161fbef4000808028bb002f7480280802bfd00096c80241a2d34001e08088910018f080569318a4001c08000e91a3514802a0800cbb011328803c1fa7c0009e080158300407c80ca080425b002850806e0820dc022e03002803a20809b9f00145c8040459d8c001a081505f0005c08022cd7b440042347ef8000208047290003d480580806cf5001bfc800c0803833000b0481700807be90008b48060080eb0900614c801c29b85400020800269149950803008221590008f0807028f350007459e6d800d02532d800d801c5a80006080044500bacc805c1c7bdc0034069c54008008ab3c00103e361c00060805449003d80806e0803419007304804002fa84007e0819007000c4886020800bfb15c004801e0809883001f28800c09f830b000010801e0575240054080042d026864804c,
  0x2e6bdc00940806fd700063c80ced917d000160a3ee4000c080023303adc4801a08006cd095e2880648a5550001a080094d0036948088081a7d30000b480300802ae302d78c806e03a0d0001e08007f70b0254802a08001f70c602080b408005bf01f3d8801c0801145001500801868c1f0004208013d500753c803603b9a004c4080f2330008d882c40d2230005a0cf7c4003cc7d51c001e08201670000c8801e02dc44001cd1064c001a2bd8c00058076cb00048080011b02cb8080e008041110004c0800608055b10046048004495114001e740af000180800101080085d00e3410024080044997b6a8800c026ca00014082285b0003e8805a08000e50800115045cf5005e080010f0320b880149f40a0005ea08d4401bc10758c041a0964b8700001883680802f4501175880360805123000fbc80060800685041c508018080040f080044f00de410084042a1800b467a6b00054,
  0x1fd7c00385c26e400220620d0000c08023dd000d98806c08002a508005d5009f01000c07be580026080b5af00269c804c09f1d400785e728c009608a3d29000018804a082899f000134809cae7ef404185a0bc400ba0f74580068047a880384082b055000b60800c3668c800a68cbf2c0026263150000a13668c002a080015d16dc58804809520e7000018800208181810000ac8040168cb4003808005e7019504801e187dc8006c0801eef003dd0803a080450500da34800e37c72000540841f290001888018080061f07658880341f0560005417944800360803b2d004ecc801a03eb2800341f3650003c080232f00511881881700c80382319c8c004875c744003c080472302a72c8188475cf402160e86a000826a7a9c00026edea8000a080150b164bbc80203d0c1c000a08007eb116550803e,
  0x8011ab009ec48078039b0400d201dfb8017c08076db00584080f6080555b03352c801ec983a80154379dd000aa08123fb003a34810c0804a0f01ea5c81800fb15400142800fc0096080332f02ebb08030080a2830005f0800a0800935005c1c80201a3624000a0896595000018801e1ed9ec00b63001400018080a22300bc908010084dfd100039080380806f2f000280803a08008410197048042319338003c08000df055290807223475c00ce082274b0001f08270080008b080031d057f51006a08002810486e4805a080045509c9a8800611bc8c008a87055800a40c1540000a88dcac00f20809c9d001f88816e03dd2404300999b7f000024800608001250c4f80800208000a701a374802a080153d1416288046d658ac00260800ed12f43b0800486095800b40233a0005408a7951000018800e2f050400242d441400340807c1b00030c80026ffa4800e2,
  0x3987b0003a080b3810004ec801408006d3046f3c801c08001bb08001cf01d36500180804f070003cc804808003b301ad5480860805f5d0191b084d437718800d02e2528004408045310134c0804605715c004e0800bc3001f9880060800b6f002e8c801e079a7000b40d756801e808016450576f8823808000fb0c2f8880145bfb80001208a636900001c80180800fe90865ac801c01e99c0048080152900213c800c02a2dc0032080ee63000128803a9249b4000808006411c4a448018080055704915c800a0600600036080018d019c1480780806ca9000fe480aa0801cf900103081d81926c001e00800047080017b07cb0101ee0dcf7c00240800ed500277480760d58d000023a2dac001888b0d4000408023530567e480201385bc007601d868006608011810727a480140800871001c348016580f6800500b2b23500000880c6053b9c0072691fa8004208e5f9d0000648004,
  0x8758630000a0819808001750f69d080c001cb1001de08442a3000204818273a150004662eb9c009001f86c001820eadc0014046f240046277da0002a080006702ae4c803026a9fc001407840c003c081d773000284808801b9e4002003efe4000c08014bd00577c8046080146f0edbb88048080044f242478809008033cb009bb8804208006cd11048480423d2660002a080127d102f248030080116f0015cc801e1e0a500030082996b0005708020082bb5500023080660802291005cd4806c08000c1080017f07ced500ac0800a8101d5a4803e08000c727452880d808008e108aea882b6132f84022a8d03f803ea503d04008e2268d8000608001611c47cc8090080026501d6f4807a08111ad002fd8800a092ea40012080016f01ec6080200967600064074d4800120215040042081183d000d50800e0280ac004e0800029098968806603a934001e,
  0x4015f40006080698300b690806a0a7bd40158092037900004481260a030000a2566d14012684f070007802a380005808011ef001230802601999c000a080227f01a31080124043dc002c08002ab06968c80122cba50000a2926ec0048042a5c002a03f528002c04cd8000340801c2d0038b8802a045b04004e08001b10153d8819e679dc4002413ceb4017a0800dd500567081a608000ef080011b0341fd003437785c00f60b445003a2080025103e60480320831b3b00006880220800d21004a94803801fe5c002a08003d1006220807813b91000480800b7b0050e080580fed3000f00d2c30003c080b66300214880e008001b101a13880368260c4000608001c1014860803c1f5e08003a086054b000084808a080507100942080a81f8f9000020802add0131148012081aaf7000128801803cbd800780a533801d4,
  0x800425053584802208000e901f18880ba0800443006c0c801e0c1f9800146d7860000a080013d011ae480080800d3d00254c803ccdcb440036019b28006c081bfe3000140805a080c10900431c803ac9f1c8003e084b1b100017c801c553a7c005470b684008c04e3440066c99ae8030a02136c014603e54800d6937c440422080013d012778805a95322400220800ddb0e0df080141a7e48000408003010073e0800e0800a7b0057ec802808130b700033c8044078794001e18c770000c0802b8d000748801c080135d00d7a08050564a00001c15a038003208085eb0142dc800a0802ec1010d708002024d24001801ec14004c08001338daf2c802003faf4008e080385700e208803808000950509d8804608000b5013ac4801408009ef001aa4807008002bd0194f4808c0801aa706813482e00802b9700f11481322e61b80072024b4c0014,
  0x356a0001e080077312eb2c802c032084009604e860004c080bb970001c88024080063d07a88080125f8e0c00020800dd54a219880040526b0089408036610394388008080029500e3c8800c0812371001100801c0801c8b00085880b60dce1400c408000e5032fdc800241f650001609b787700000c802602565800642a29100014081ce970004e8808e404de4002c0800c7702c5848006172a48002e2c004c0018080059900455480321d6b58001c025140000c2c5f68001a0803f59000b54803c07d104002808090370003848020080a97f000d4c80120800a3109f6c880ac042c90001e05b0bc00560820a65000268807e08002d76e9c6c800ad814e8001808012290139f8800e08068b1000b74804e08027b30066d08052080467f001c14825e080a04f0001b0820008005810800611003a71002a03dc3c008e02694000cc08006df138d6880a40800b1b00bf608012,
  0x88633b000038810e17599c03900807b010066bc81d80c8e44006e531eb000e4105b08002a1173ac001055482c00b4088fec001a0803d6f000c988004092d241000030806608000adc3f7bc80180407ac005a0804bbb000600807808019a900b8508122081057f00061c800a0817ea900028880140802737007570801010000171d475080121097dc00020ba428008226b1dc00080802359002b4c82280ae75400280aed440252080004704707080a4084e0c700006881320802d1f00300480d608013430189a880980803af3026c7880280803acd031038805a085ffe300003c8018080050b260a9c80422814f0013a08e4ecf00005c80b408107cb0011148040080628d0090cc80200802f4d00a384801c0803e410064bc8054255c8400aa08ffb7b000020804e024734007802adb40126579938003a06d31400600801b830c594c800e085f28d000088803a5f94840012,
  0x800061279ea0808ab5d18400121137a8002608000ad182944801e0802c170306a0807c1204c80060080d84d000378807e08004c100815480120683280078506868003c080159b147a2080020822aed00025c80420819cff0002088084099b2ff00001080840829a07000278807e081af9b00051480cc082d61100005c82ac081f4ef0002548430080033701854c8008083358f0004e48010602574004412f0f400166315180030080175d007f98801e422e2c00420842b801b008001250344b8806e0811aa1000a3c800c08012d1249b0c80160800d8d02f178801e9aaae40062047c08004608016131d882480601b810c000e0800c07004c30801e0feb04005208000e908002410c38d100da03bc840064080327b0047dc800608009897fa838801a0851e330000748022138090003208068e100056c800a0800dd300da8880200a5d48004608009e30206ac812008097cd00912c801a8160e80090,
  0x13d1c000180236100054182aa800320801ca50f05ec802e022728003808017090368a8811a0808a8500721c81a2080003508000bf2a1d4103e60a1e54011a1aeb40002813a9700020075070001e080521300799c803408038c5068cac8036cffae000420801cc9177084804e0800577003a8080481073700068809720000608003779967fc80242b8ff40058080021d85bc6c80320b0f7800180800c771aa3e880824d23ec00ba18e970005408016e1143a78801a0800eef00f79c80520671100048080157f0bee00804e080148d02e9148062a0ec2000242b415800040802fdb0774f08018060a2000ec080044f066ba88066080111500bd4c801e08000a3080061f01a2c1001e0800dd3437bdc8166080037701009883e0080017f02019881a2083c6610002ac80fe0b1758001c080afcf000f00800808020c306e4d0803c3b02e800040803d4300b3d0804408015170a47688004,
  0x800a39004520802e01b9cc000c818ed4000c28b444001808000c503893480b00800a99b8cf64811e08005db0083b883ea0801091001c2c818666d6f80060023658003655608c0002080058f06c9888012080e071007064804e304378003c080006104a24080661543cc0034c9a32c00d208076b5007b1880c20800239080038f00de5d0018080071f015b14805a080438d000980802e081ebe100018c805a557af0003c080ab5b006ac880480bc3b800680433a800dc082c5d9000060801a0f97cc00940800e9b1c770c8002c11d80002a041ac4002a08410810001888010080064d72283880aa0801e1300148c80c0098829300001c8574080135d01155c803c080011908001851dd90d0084080009d08001f704142500123948a8000e08014a1027c348006b0c990000c30fbd80018138278002e092874006807abb4009ad2682800f20800bf5002ef480be0800dab22a80880b4,
  0x2f2b00012083c37300048c800208204bb00084880580c6fd8002408006cd0104d0804e0b84c400d22175900102080312d00d23c8050699e0c001208052ff005e58800a08096a900246c801a0978e00030080002f95d7c0802a080e9a100012481aa08003051c761880160838f330003e483fe32b990001e01baf40024080e9950002bc8076080115f02a600813a8a4b2c015c0914431000014805a4b55a00018080119b001af0802808001150fb460806c08100510003d8806008005e7020bf8802408004a900774080383cf410007c0800c4102ac4880902e3248004808001f306e7a8802a080022d0fd44c8012b73090003008000672d9bd08128362080003c157c8800d0080a2c50002288008080001d0800455127f290004080539500f030807e080013308001b701539d00ae5d85c80074817e5000f4080738d0009a880c2451724004203be600072cc68b4006616fc100108,
  0x8004094af4688258480998003a6fdbb400447a15b40066080007114d070801c37852800380801d7500c59880580825e4900022880240800b294f3bf0801859e560008408000950800199320b3900180800b110467e880ec081b6710012d0824a080019132940c80081c9694002808003ad0076bc801a01e29800401527d800506161f800060873873000034801c020b8c00060579d8002c080a6d50042a081d812add00038080368b05258080ee0803d850008c480240800761003324848e08012af0166c080360812ea50003c4802408554cb000154805a064bb8005a06f004000a,
]

theorem S0 : RSFrame.seg 52065220000000 52065220998392 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104510501555004114541400454410454414515555540055554414414555554550515154515514515514510555555555555511555554555555555515555555555555455555555455555555555555515451555555511555555555555555555515555555555555555555555551555555555555515555555555555555555555555555555555554551555555515555555555555555555555455555551455555554555555555515555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065219991808 0x0 D0 7628 = true := by decide +kernel

theorem F : RSFrame.finOK 52065220000000 52065221000000 52065220998392 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004510410104510501555004114541400454410454414515555540055554414414555554550515154515514515514510555555555555511555554555555555515555555555555455555555455555555555555515451555555511555555555555555555515555555555555555555555551555555555555515555555555555555555555555555555555554551555555515555555555555555555555455555551455555554555555555515555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065220 * 1000000 ≤ n → n < 52065221 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065220000000 52065219991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065220 <= b) (hhi : b < 52065221) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065220 52065221 RSData.cov b hb hlo hhi
