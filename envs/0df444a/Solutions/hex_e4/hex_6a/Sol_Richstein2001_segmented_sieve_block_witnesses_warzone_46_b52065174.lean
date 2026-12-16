-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065174
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:35:02.790672+00:00
-- url     : https://prove2.me/submissions/7c3d0036-39b0-441d-992f-9cd1e9e68f0e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065174. Every even n in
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
  0x80029500e618801608006490a6ee480140807f4b003eec806a08002810959708062076cfc000a0800ffd00b3288056122824002e0801b31041550809008000b304cd70814608000a71118a4857a0805d4f003a50801208013690124bc804e080031d1f0350802c0804b0b007d18801209c27510000148046494e68006e10949c009a080116f046008807203b43c00540288e400840808bfd007b548044086965b0000bc802a03ca58000a40d484000e0abe75700000880180229180024080dde9000b808090080078b00ac60800a080390100075c802012d98400581c8e1c006e08054d101268080b208163d900038480540800a9900f80480320800d130025f0801808006f100d9608048083f4c7000050801c08036b9002748801408002ab176230802401e0b8000a080031300579c8044080166d0023ec801c080006d0715d4803e0804327034c7880c63c986c0040080303700f1d48054080adf90014ac802097f61c1636,
  0x843903000038800a080017500a83c801e0800e3b01b2288002080127d0d4b34802a0800025080003d7ba8a10030080eb6300064080ccc4e42800a80801b05000968807602f9f400f805a8ec054c6da99c0064080011b0103a4801a591398005e0800a6706855c801816905c003e08001df097900800c0cdce800465e2e1c00120ad4a8000c1f0320003e08005a7007d6c80403c77dc001e04435800f00557b8009008045530005588084080fd19000660806208002d7291f14804c036bac005008558f50000c4800a4768b0002096e0b0001e0800c891b380c801e08006472b9dc8807017902802100be84801d4080128f16a430820c3f97e80390080356f000ab8801885bd7800160804a87000d5c803ec356200034ba1068003621b6c40060461f4c001e01fa10001408021730049188004304920003e254a040066,
  0x85ecd90000dc8004555d8c000e0808dcb0088288016080024b0800283045a750002080019964bad8805a080085336eadc8030080678500dad480823aad90008a04565400060800a61004e30806e40d824001c0801ba7001c74804208f5c800f008eb180050080047f03d59880e2a079dc004a0801e170ac100805e086d54006608009ef00871880560807e9d0119cc826e03e79000142d3d28002aa7a6bc004008a54d9000024818018231c023a080109d004c80802463f6180074080016700f610809608b144000a080576d001f50800e0a93f40052101fd0003008011630c6a50801408008050025b8800c138170016602bb0c015e7bb1b8001607deec00200347d400a80800823001f048036080229d00700080d00801e25001b60800c033e880078080151101d38880388e38e8019e0802c3903264480280800269013584800608002ab195c308044,
  0xbb0ce00006082315f00014480ea0c1ec0004a08024df00089c8006080899b0005e0802e0801a5100771c801a080652f0083908030951f700172023afc02ea08029750184b8801e0802f4b000ca4801e080019902b100804608003e5030c24802c0802f05000814823e08028810062a0812c08000c526edb88020219478001808f198006603226c00180803347001894801c0801421002a9c8008080706300251c801c0803c35018684805a0f74e800841a2f2000320810fa3000e7480520342480030c974580002112c3c008e2a24a8001a080f60500125c801808003a12aa8c48036080eec1000218800c5b6df000300821c610003b0801008020ff028290808a080074b34d2ec819a08084ef0002488214080384100084080140848cfd000128801e7841740036072f7000400800dbd01ec90806208012cd00fcbc80a8041614052008004cf003ad4804402d54400066ede380006,
  0x267fc023a08004b1015dc8805641448400660248500016080004308001a31832ad00620802e790b2c6080108f79c0000e094dc250000348048080002f845254801c01d01c00080803a630042a4803a080124100d7e8800e08000df080010f39881d001e082180006c0761d800120803e330004fc802e172c980006aec84c00b60802b4f0026908016a325c4008a1150b0000608021b5000b1c803e0b9848003c08018770075d0800c080a0fd005158806c0804b4300118080c608011810022dc80822e113000ec319f18003601eea4000c08003a901203480a808005bf61b07c802a08022e5000af0812c08000253081f882700800ae7127b5881fc08000a3041340800c0829d1d000108808608043f900113c802208008ef005cb8808a0800be10e00c480120217e0007e01e57c00360349080018082c56900010880080803e230592b8806c01a06000880800053352470803c0851cc700004881bc,
  0x8029a10055208020081084300202080584b34b0007a81e3e40028039aa403a21fc308005053e6580024100004f14c8008076080073704a0ac80063d7e68001e0802777019d1c824008002a104176c80b60801bd700a8a082bc081351d001de880080800f7f00e308801e8983ac003608013450010d08004022548000208000c7080052f021dcd003608002a508002f500c9e9005a0800c83008744810807309c00061d489800240a1860002a0809fa3007dec800a5472d80002219484001c080010d185d0c80025b1ee8006008008e9015838802a0807fcd000a7c80fc0802f4d08b78c806c1992ac00160852a800064561a400021b3bc8003008014e700309880401d191800ce42953c019008004691114bc804e08007b501ae2080540ab048001a04f78c00100c7d7c000e9094180082080d7ad0010ec8098080014b012d5480460800d4f0365888306,
  0x9cc3c003808006ad058bd48010c5b05c00440d504c00820b6028004a092e19b00002c80420801079003440800407a9e80014028250001c36ba780036182d540006265f20004808007db00c6f0803e0803d1f00bbf480040801c99116454800c0802f110452f4808c0800df3001a5480760800757010350800e080037329ccbc86dc03d38c0182055ec800468f8ac40060080103d0bd18c806e1dd8f000720827c550000d4809601e9e00054084e71f0003c8800408028d907b870802a13779c000e4985800040080017f0978008050576fe0000a94dde40062295b58000a08089d100030c800208003b931d0b080640801ec100100880080a41c80064198b1000120801a050067a48018ca611c000808018e50896d4800a0803109002508800208008cb19f42c803008eb6d50000148004086a8eb000054805603fac0003c0b2a480034,
  0x8015c50576d880500852f80042340ad400720800c0b3db310800a0803dab019c5c804203e2c8014a05c8d4015c022d34013803d2e4001e08030d700bee0807e0814ce7000294805cd9fbc4005808014d5110ea480861cfe700090025610000408204bf001188801aa423b4001810972c00d213a6800028085e900048080fe6900012080560849c8500008c807c0805d9500d20c81dc7502ec01b008248c015408117130000fc81c4b394ec007c5dc8c40002293ee800280800281409728800e064f5400d60800277080049d011a610036324fb4006c080a81d00362481880220cc00880801a6b00606c800608079f70154b0801a0801039004f4c803a7a7b580018081d9dd000978801406a3300010080d7bd000db0803808020c509ed208024080010d080015b09d289025c05d7e0004203f69c00da238078041a08006a30600ec80a0,
  0x8001e7007800802a56760c00500c64a6d000004802818891c005a082de05000978840e08001156e5f14807a1aaf58005a03bc8c0060030dc40072049460000a0802ba50065ac80020804bbb000e4880a60f6e64001e08041ef002d0080c60805afd003984813208060bb00a710829c037858000c3065c000540fada8004c08000b5039480804e080006118d4648056080a6f1002b18802808003a9080055d0075d9000e080566b0092bc809411b7dc0032131b40000c08011e7003fb8811a0801e4f0009bc8036063658005a080006103038c813c080b85500413480b0080074b13e64c801622d9100074082f4d7000098804296e44c00b86739440144080058f0881dc804e080004905d39080022a77fc00a808004ff056194803c0b8c7c032808008bd046efc8146386c7800460800b470324cc802c0801319025b1480166709f8000e081720700021480100801145008f348012,
  0x8029f30229d88234ad09c0052e0854eef000044804013da2400d20800665005c40803e08001c1464e94804c0800fa30133bc80361e9e400072c940ec0024080007f0491dc8006034878008a28a7cc00200803325005d5c80220800dff007650805a0801e0700999c800e080044f026c20800a080015bc0b5a480aa0800c5f0077a8802208016a90508a4800608007c330d9f880060800097080015d052075002cb7eefc000c0800cc7005b7c80b4080358100044c801e02870803a2080b0bf000adc806401b4a4000c217134009c0804c150306e4801e02f0100072080bd190096cc8048080073700cb94801e100000bab6c00803008006410064e080200fd120000a080091d08919c80800807b9b00533c80121b88e8008a08128a500115c800a080116f041700829056c56000b8158eb0000e080009d029ce480103e29bc002c3f7414006c44870c002a6f6650002a12f2cc002e,
  0x807ded004c408052ac2d2c0012084711100007880fc0803d1b00180080a21e233401260aa8b00014ce112802700807f3100176880de9a2a34004c0812235000fb480968907d80018032388016208000c50a4a8480560805917002a68801c08005bf0800607004411001ac206cc004c406efc00780fbdb400380801acf0031c4801e02d028004804eb7800a601fbfc023c3476b4000a01dc40003c0800011080001f1b7e49005a08046e500281480b40801981001e3c803e099371700001084840800313c3f4c8806e0bfbb40048ae608c0028081101d00021c800e0808aa3007f10804008000a708002c502fe5100540802773008e98802a2f1bf4009c080157f015edc800c14520c000802acec00cca9b7f40058341dfc004241afa8002008004a3026728802a08004190130e4800a080970d010b00806649cc2c00320811c3b0007908024171b780030,
  0x1bffc005c081e35300011c801e082b9c30004e8805a081e69700012480cc96acdc000c0d5d5400dc082eccd0001a480a4033d84001008004c700a1f48008d26524002e0810e530004f880242ef590004408016af00bf7883c0082c3d100083880040800ad91f48e08530080006b08000e5094481001c185fb8002c080023b7349508028043fe0001a08088a5001b348010342654003c5a7f2c00600c8dfc004a0831271000080801008011e7020b2080321c7a64000c41248c00281d382c0024097e0c000633abc000c808006410d1a5080960448fc0054080421f000afc80240801c9903305c800a082cecd000a80800e06152c0082080015b020820807a0800565122c4480d2364c78002a0e078c000c080830b00027480040806a7b014d9c80600b92a4006c06e0ac006c1e6a2c005c0a6ed40028080042d1216a480300802a65013e0c815e,
  0x8006f10028c88068043df8005a0800fb500343c803a063b400014080e40b0024988046474abc01980806011000474842608001a508002ab03df51000808042c5005c80801e0800ae5198ebc8004080722f01662c80186713640032080030517c098800a5907b4001e080792500037880560236e4007e0801c27000af0800c1337680012300d5400540c923c0004080497300696c803e08009052fc8a8808a061f34009a42750001141196b800140800d210012b0800c29dbc8001e092234004e083d82b0004c080161d44bc002c080a9d9000224804e0804639011b6080b20800335005e748098c981ec004804b16c0090081a0a100011c803c0800ab50e3e3c803c08008ef034dbc800a2e228800de080025f006c0c83fe1377e0017e0d8eac01520802593032200806008019490227c0805e0805d310006b4801a081228f0000d0804068ddb000140800b8d001b288046,
  0x7853b4009c079cfc0246080029568df68801208000b308001cd036a2500160caed8000c049c20000608049e701ae1480120809b63001410800c0741a8002a1b1164002403b10c005402b4dc001a0800251065de080ac08001e704bac8805a08003290068c480080f3a3c000c080003d0a774c8072080074b044518800a47772c006c2d75b40006c3d410002c080e31100096880060b083c000412228c00120807fcf00690080840800b89497ef88212ad2b6404ea08000d303de0080620850a5b0002d4806a08eda4b0000188042080049351965480080c122c00640823135000264802a0800175080031302d8e90002083570700034c80280592bc0012080215f003fc0800e241034004208069c5002c6080820a22c4000e01c880003c4a6978013601de2c015827d1cc003408010510f443480320623e0007208014b10396f4803a32bfc80288,
  0x51daf4005419fc5c000808021b30920cc800caccacc002e0806511009ff0802a080015d01a16c8026058c3000040753180024080024b0d0680801e0800f4f002cac800e0522c8006008006a301b53880160806571000a8c800c0808b0700257480b6b8b128002e9050c401fe1000e00020081069f00146087ec08002e3151a08801230256c001608000b507eb5880200efe88001245f2a4001208dd62900001080640801b310029288014080068529678080220c593400480913a400360877c2d0000c080181845f000080800067080016f373c010004beb7f80026021e9c00d00800ad927845480300afcec000220bef80016080eec007e08001a501ed80801a0800815481a1480220a22b80078275298000c0800089080009d13dd01000e4a4dc4004208005cb00e42080b208051e300204c806e037ba0001e06d9e4013808013ff0a157c85f4,
  0x206d08001e0c8d4c006a49738800560802c8102966c803c0801a89001ff4808208367010004b080ae02213402fc0629cc001e08065a50038c0802208013f32843ac802408003fd01ce848092080023b133e1080060806b230007e480a208f4261000040803401ac88051c615ea0000c25594800240806c970003c0808608209cf00013c8024080551b000604800a08080cb00ac08802a0805bc90091d4805025e104003c0810b1300239c800604d420001669fec40012080138b00c630804a0801387003b54804c0804d830096cc80242eb1140042083f86900034880020800ffd0201c48012055eb000120801d2300c3c480480802a83001d9c80580807e2f0059ac811c061c6c001c01b7ec01b2067bb8007e0beeec06c008287470000ac80100be5fc000608000f108001d30354310012095c6400a201a47800680800ed1003fc8801ec140b4001e08162c70010a08022,
  0x8002230800265008571000c02db9800d0080013308005e70150190020266f98000c032de00072080a129000674802e0800dbd01c6e08030080006d08000a30bb5010002080e8eb00012480a6b7ce10004a823dfc009a0806467001998804808007ed2115d880263774dc0046030a80000c03bf88001433e140001c0800c830b0aa880320554fc002e08027a70b0a7880560835cc50001cc809a081e90d000288804e4970ac001e0800493022e9080c6080021d1303bc80484a18c401e004ffbc01380800b2d3eace4843e08289db0000788008080188f0014a880060802eb10947e4803022b29c00100802185052a348056160d8000121bdabc00160800133080017b00d951004408046e500ddd88088032bf8021c08000834775a080b60800d6900445c800a0800a75003a208002080a97f0016048016080305b001050800e08579df00005c804216f9d00024396fe8005a6fa61c008a103000003c,
  0x837ead0001cc803008103a300010c8046083a187000360801801de500078149340002001eb00001005e1a0001e080591700882c80140800161080017f0fe72d00340802983000954807804247400240801655001f5c80020347d8000a08108110008ac800e11db7800b208002d7005934801e080862f0048d8803c08006d32781f0800c277ea802ac0769e0020a05913c00bc080238f002a7480ea023240032a080006b080026505953d008e5fcf700038080064103e8a080300800095081680801e08000c10ecf0c80282abba4003801db3400100801da701dd6c8012080c4d3002640801e0c6a74006620de8800329c0914002a7d21800024030f28009a2c2a64001e8d8d780222080042dc37e9c817c04f30400d60801ebb04a76080120800611b0ac84802c040c84002e08008710ae498800808011a5007bc8802a0807a65001c3483b4211d240246,
  0x753210002a0801f9900c6cc8030080099b03fe7c80420802d65000738800e0806863003b2c800a02b0c8000812ab8800400800c8900f2b8802c02a9a0001eb38ccc0082080040f0053a0803c080a0bd00121880844d742002fc4e593804d406d600003076bfa0000408406e5000288800201eae4003a0800137577f20801259cff4012008035dd084dbc802a0d5318000214653c00600bc3157000004804c08000a32e76648006c7fb00002a0837f3d0005c480508aded4001c08004070a7634802608021b5002e88800c0fbf90000c08009490026d8806a08147070001bc8024080741500429c800e0800d1f0cb0e080461dfb2c002c08046c703ced4801e0805a4d00e50080a008004cf075fc080ce0808bf7010c54841a0805047001c308480080065b0a5f50801808007ed0113c0801c08001cd9ea258800838439800300841880016081294300189c801e080242902da508032,
  0x1d8440078b3388c008c4fcb4400ea07b0b0004c04a26800681171d80022304374003e080049d0185388058080454903a938811408033b9000c90829a08001b111d21c803e0802627004180802a0806859000eb48012080050900e1b8801608005db19d6ac8054b3790c002a0fbd600020080af4f0002e08070080d4e7002dc0801a0800067080009711cead0012287318005a3e965c004c08013ed043fd481c840f95c0522041778001808000e36b9178803208002f9668e0c807e08007090d1318808a04affc000c49dd5c004e56b07000060807e610048ec800608029a7002048802e0801433027ccc80681a517400580a9cbcf00000c80081478140012080107b019da880100825865000138803608bf43d000054800e3e3ea0013208001b70efee4809004f054023a0a112d300000880a20834e4d000094807c1b4704015808001f300b3e4803a63fd08000c,
  0x800125080018501c3b100420261fc0018058ddc00140584a40082080010f169fb0803c08008f93186a88002368c9c01660d5ca8015e0801df5002a5c806a0802bcd0048d8801408020b10006d080a84acfc000fa72327c003e080138100869080125a908c0082195b8800142aad8000127efe14005403924401b608063b300038882c2085766d00009c80240801bbf004104806e0b4ee000100800edb0142808072623dfc0012587478000808001f39f47c88078bd8558000c0801613006020803c08575950002d8802e04d6f4002a08013070092b88018100001f549a3880260ccb6c026208004cd003be8801a080b43d00137c8034d7948400200cb688f00000480a808012b9064b2c80160ebb6000080804b850005508372080501d00eb04800a081f787000f188002080089b572e3c8010080094300828c802c0823cb10000a4801c080078d034284800c17aabc0060,
  0x197338003408010a303a7a08032261524008a08b20b7000068802a1a944c00300800f4d0f7f04800c080011b0800313025c250004080148d001224804e8931d8005001b74802bc05892000b608358910000d4802208010c90b4db080560f6ed400f00801181001c4c823a08671d1000110800a08623cf000024827e08003594e166080120f30ac00040890acd000054800616e3d800360800c9100d284801a08c07a900002880125c96b4015408357400900808aa3000594805a0821c6d00010880060802d9d000684800c088aa0300012c802a0800239025a108032080134900212c81cc0e141401e8080075500d91c803a0800d010189908020080b27b0028f0803c4337a8002a9e7f5c000603d1d8001608026290850d4802609d060011e098c4f700000c804e1e9cd803da0809e330004f48090b3aae4002408155890011a48016102fc0006c863b38002a0800ce30670d48012,
  0x80038f099660803e8a5074004e082040d00057881c201d52404000801e49001c7480080800665175d3c8010024474011a55d52000120df92c000c0801693074f04800c0a10c7100000c80120802ec300bec8803201a48c002808b9e8b00003c802a07afa00056146d1c00c45bbaec002c080568d006a3c800416422c0008080191501cbec80a80806f650014748006082f5910003a0805401e448006a0800eed01bdec803009b84400240800959003b6482b8080178d004df480e4080047fd6ca34801a60a73000ae08073e700ee4c805a0a9840001208006df0f7274801808012fd193924801c0a3e8400140819495000554801e080008308002a50c479100640800b030050e881aa080380b000804812c45644400320800e9b169b888022080024b00dfa4808c080874700728c80241be23c000c0805e21005f14801608154b50001b08080693a70003013e8b000100807e41000e7080a4,
  0x80337f000e3484201d7cb4000608007274e6210805608001e70096148022080033701ab2080380d331000340803edb008e688096080730300840c803e080decd000160801e080702700415c809603b3d800120c875c010208030d7045bf0810c080051711cdd88270050178001462297000240800d2d064228801608001f75c05bc800e6f0160004208008a5019244803005518c0024d00b44004608218390005888006075fe4004408001fd01103c80ca11670002840aeb98002e0808ef70062348020080015b072c4c800c0800fef00113c8054049d74002e08001c1065ac080245b8858000807e2c80088080018500bef8801eb9a6fc00385b6ea40040080db2300087c804a084a47d00003881386d256800400803db5008568800891fa38030a08019fd00dd7c80260485c8003c0800d8b024dc080049884b8000608001339b2d04804208007454ad2588024,
  0xede40001208001b70b439c800287f7a801300bf3e8000e097b34000a0800c2f7b7008806608006d902097c804802d48c003eadd110007eba6634001608007c30064f88056487064002208005bf0ef4788048c3790800720800e5700cc0c805c04a1dc000a2ab4a80102147744000205f050001c0800be102a5e8801e08001c90aa484802c08026830475e480060800089082378805408549b300017081b4080077901444885b4ac2d000196080451300093c80263df8c8001217951c00ac080580302657480080ba61c000a0fab1800321eccec000a08001c99a7310803c080010d012318800e0cd4e400dc08104450000fc8038b104cc004608008530493688062100018501627c80220948600066080b5df001c448056080cd930001b8803a2a377400485b6fbc0002635c20005a080024b00fc64803a08005ad20c35881ce,
  0x800821028f2c802a0d9590002c7e500801ea0802cef05d11480680af1e401f208003fb01b4908028022b00000e0809017001b5c804c081082f00012c804a0947d800281d500800920800c2f4405fc8174080c9cb0001fc8012080009d095f38805e0800fb500ebd480083e38c4002a0805a2f002158804013e3d800061cee64004208022ed000d98804e08051a3016524818008e953d00006c819a080080f79ec6880421a1ed4011205ce5000ce97638402aa0804bdf0005a080fe0804faf0125548006b3b8e80058098dd8003607ebc4003e031f00000a08009f700174c8014080045d08d484801c08003c70d21ec80086a4104001c01fcec00024a27c0005808207cd0000908006251ea4008008005fb05deec805203e5e0008606f31400de0803067005078823a08000bf238da4827a080a30100675081d614de3c00d206f4600010,
  0x800083041dd480220d7040001a0360c4005406037c00180809931004a44802219eb700020080b17f00143080180800c830d7680800c2a69f80034080042500fc00804414a6b800ee37ef6c038008007270070dc80300800599002f14801e0efe000030085016b0000a080041b8fb8000e0489bc0004027b7c000c951b34006c0800bc3022adc8020872eac003608044450030b880b408005776fcbf0809c0626a801441b2ef0033605d584001803d2ec000405ac9c000608003f5363c00801a08026c3006694800a080003d08002cf0b8c69002a0800d210a0c2c803008000e5080018d00fb7d000c027fe4001e08a9dc500009080ba06b4b4007a080238f00b6f88352080d103002184802c077be40018098764300001c80880800da30063e48042ba565801880801127016fe880460806ebd00069c80205a3e8c003c7abf1c00428b86700016,
  0x24878003ac77964007a0328f00012081e761000c1c806454450c0084080177b02d2f481b6cb4b7000b6080445101ca14800a08a7a5f00009080085f104000be080d565000ec4807aa6e43000ac0801d6908a588837e089d51d00006c825a0802e3f07ee78803608001b101120480180802da901083480400800cb5073854802608007370029e08004080018dd8e9e8802c08003d706a28080180803d03000ad0802a0767bc001e08000890a4d40802808a87b7000030801408010fd0016e8801e72862c002e08000e5201750801408004810329d8802a080035b0052ac8052085230000e0aaf5c01ae080014b04a778809626fbbc000c080011504e0fc80800c9b24005e0800a93192df8803c080102b001da081b0080006b080035f03b941012c08098b9000a68844a08004e101e39c80a8085774500003c8002ae5300005202607c000826372c002408005cb0031648006029198005e032484005c,
  0xb84b2f000004801c5bb92400420802597001ae8800c0855f2b0000f0802c081374b002a38801e7a761c013c080010108002d7059575037a05c7b000480803835002b0081180803229060ff080ec73869801086c64d8001216f0940022b88180001204df4c001e081fe490004e080600834d0900072080ec0800d3f003ad880060802a7301a98c818403e61c002c0c27e65000004808e08000e302910080064b87b4000c080013d018714801e08116f500042080565ca5a401a4088dba1000134812c0801327002da4829e0f07680236225f44006450e89c0014023d140024a3dbe400160802135083a48800c0fc8d000d808003a101c9808084577f980008084a6590000c880540804045000740801c0801bd9009d9880260d172c0028080033503915c80500805a290161d48076080006b080011b0d6aa1002a3a3644003002edf4001e080ba1700111080027aee64002a,
  0x802543000910803608012c1001da4801e08009a3194b4882620eb61400865e6cd8019224d5c400285090c4001408003010051a4801c08030d1083934805a0db27002482e7c8002b2080629f003244815401cb0c006008000597e78b480322569f000062d3ff40028732eac006ca67334000c080c9e300075c800808004930cdf9c8058080267b000924804a028bd000d8080061701720080940826e69000378800c0800655006540804419e5680040082a2ad00076880aa08002953ddb24804808001f301146481f013fa4c051c01c0bc000608017f50d725080560801d95003494800c01b22c0006080010787ca60804813abf0002a44038c003c3cc6c4001e15a228000616bc5c0010080296f022c5c80620de8d800940805d55004fb0812e78811c001c0800acf010b6c800e0e8880002208001af0d52ac804a0a4507b00000880a2,
  0x8005b302afe4807a0800aa901e880802e080f7510009fc80aa08006a3085c10811808001d308007bb00ac21011408000b5035da8801e0833817000264809c08005ad738f0c80c602a138000601cadc007e7a44500002b66024005808001398edd0c802c08085db00098c8006069848009a08350990000e4800803e264004e0808e9100750880340800029080032b06fc31006c428cb8005a08003c700e04c80f224532000dc08037a90013988002273d54005441a75400ae0800a7b8b92e081e001b6e000a80802ce1001bd0803c080078d14a1b8801c3c822000e621ccec00c0080346900295481e00ca06c0112080669b0009308018080d159000cc0802c0800a8b0055b8803a0800b0334d6f4801e0801b23000ca8804e080d59700032480cc080919900237c807a2ffc9000a602ff94002a0239d0003e08da82100004c802208010fd221250809c01d0e800060839ffb00012c803601a8800038,
  0x619e0000e080363b011cb4802e122c58000e08005b3004f9480463e9e80000e080833500194c8054180c4c0034080034702dcb480500681bc001c08254bf00027c812ebc72e0007e4d32940034081da5f00024c803808004fd080080500461d006039d81c00280802ba308412c826018d9ac00160801e2500ba3085ee080121f190464800c2372f4000608a08830000f0803206d22c00664e1ea0000a080042d0152f480302a18cc0020080a5d300084480160803d1f0624c0803808046810007d0803005cc9000480801ee3009ce0803c02efb8001c0804633020c70802008071830036108052061e6c00380249f4006420bd34002a08000170e31c0804406c9b8018608057ef003ae4802a04a0d800160891e5900002480140c4270b0000048010037584001e080079d0496f8804206933c00600804c7300819c8062080234510b5e0815608005c91246fc8280,
  0x5f943000060801ddb000ef4805404884c0114032c4c00a258ad9000c808029a1063380812a08234c10000fc803c080059928a88c80480800a574bb96480140e32c4069003a264001c08004193673a4801437adf400340800a3929232c803c0808d7100030c80026c1e6800168049b40060054894003ebe47d0002a0b3bf4006a08016090ec568804408005d1371080807008000611ea6e080e02aaa600018080014b1bdfd0801808329ef00008081908d5820003c087f1ff0000a8800608033b90022bc80320806157003de880220800851001ee480a223a5d0005a64a97c008604d4d000de080671300436c8082032eb001a6048b2403b20800737002340803e0d118c00c008001bb06c544800a08012af0cf8d0800609548cb00000c806e0849c3f00003880c02ebe6800ac08016c31ef63080140801b31001328801606033c006001b594001e,
  0xd224c00260805029000dd8800a080038f02418c8410954c7c00345d31ec001a0800277021fe8800c080155f02ffb0803c805ec80012373994004622d7d800261dc87c015a15e388010a0809bcb00835481260805713003178820e0800029074d2480080800647063f8c8010092fa8d000024801a08a67710000c880c60816bcd0003a480520815bff002e6880140800a8507675080169aacdc001e073308000c080177700c4b0809208007f70aa08c801608024790b0e808134374c18001c405120002c02b418000a0800199026244807e062718009c08001b70183c083aa0806fb501366c831808002b30800445005c0d001032c9f400620800bc3008998808808008334ef5888024080041b19cf80801e08000130c3c6c805408006b900225c8054086446b0001bc801a0800151019840808a084512500005c800c1045c400180803d7300c46c80180388540058080170f0432248012080220307dd608018,
  0x800337851e70803c08355310000c8804e45f2fc007c08036f7001884803e4f68c801f00806d2700b74882420801c5505d51482f20251a0010a09235c002e080008b08001a30bedd10008036fa0000a08019db01920c802008646970000748004080078d0437dc8006048c780026080da51003a64802e08031db000630802408034810005e880300976bb50000188020082ccd5000088800401f5600132a46b44015c2097b4002a080d2c7005670809c08016b502e7e8800e0800443110fb4803601d75000180803dc900d4c0806a08000e509378c8042032b080026080025103b4a480280801949005afc802a48e2c800860873ed70000348024032a7c015a080150b0e99d080b4080003d08000a305935901b618b55c02300801db700098c80540802d4900455c806408003350358748032080019902e08880340800053097200801e080013708001610dc555007408023a70d73d480280801b310032dc8012039108000c02ba700036,
  0x4fc44400822abf5802583dd1180026080079f728f448018081916b000184801e031dc0006a08012df0a968c8030080bb3d001ee480c8080266f002e64804008006c50020dc8024082e7230001ec80380802cb300154c805abbaed0009a080018d00df2c81a4080103906287481c40e8bac0148080025700f93c80780367d400d4080018501fa2c808e082bdc90000d88134216ce00084d0b0f800125a83a4000c0803d1b00043c801ea3f4e0002a08016d900a42c80120e33a8001608062ff008934805a0807e670104e8806004b8e800de080059902d77483a809246c036c0800b4706189c800608005cf0b84e8806808004b1657aa8805a282484000608008ad0023c8806607e29c0006aad59000ae08007bb388d8c80420800611855710804c08001bb023718802408002dd007cb0800265781400be124a7000200815ad900031080ee03855c00d208098c30003f08080,
  0x81a43d00091480100a4d3c00560e3260000c084348f000538800c08df1000221f24a401640802eb7035e548022c45c60003e03febc01985460bc02f208016a91dc670804e080020b37b234800245e990000aa3a76c00c60817ae90002d0803690f444003208012b3012e0080040800607089ef880020802af1016c9c803616002800540815d490000e0803c15d47803664e35840016080010dbcd9f080d217e92c006c54d3ec001808185b7000204803024183c000246f5e000464746b400121e5190000e0810505000a84809c080061100c5e4821408001d302946c80bc0809ef90063c4808208010af0017e880d4080091d00623080be0827719000114801e0800c2f0050b8800c4a9040003c0803d2d002838802408002390a1b80803e1d493400a808583fd0001cc81ea0807d3f0005a0800e08014750059e4801c08003ad01b2348056080a39700806081da,
  0x251270076e24424400160800c4101a8688002080d96f0002cc804c49a82c0002082156f0003b8801e08083dd001994800a08004634b6e888012080041b020f1c801e0801633004128800c083dcaf0004808044080014b0269f8809a1392240092080c541000320809008008a5023980802e0803ae10004ec801e08103210046c880960802597061b0c804e0df56000240800f4300d3f880804e053800e4041a5000b4080035b044ae881c2082d32b00015480280f5c1c004e19ea98002a17cf64002a1ddf9000084c0180003008a4ed3000020811e0c52d402fc0800c31002504806a0806f3d01b768801208001cd00d1dc8006082063b0000d8801a081d3cf00197c801c08000a3080040f02634d008c08010bb00caac80060290d800160816f2d0001a48012080c5a7000858801a0def5c002e08168d10008e8800c1bb2e0020408743cb00019881380800ab5013f3881f213b4440066080249b0006188026,
  0x2c8a98006c080023903db40802409bc09d0000088054acbc70003c08007c9003608802a0800925013f7c800608032d101cef8828025a6e8000c049fe000840809af3000d68804406c5f000481e04c0001c080011b413238800c08f0100018080061f02e44080141b9c3800540801cf3000d10802408009072e63b88004080df550058e080629a5c0400645303f4006e0278f8003a34215c028a08957490000b0812408015f7002d78817408000d323f40082220800de70112d48176081dae30004d08012081196b0004248034081c4a700024c803e27c6e80024b55b8000303e0720002a083414000c181ae4003a08003a9202ec0802a8cd7440078108d1400120994080002ad8fc40046081784b000be88020027c3800d8ca0a0800780830ebf0000c8803a0800b510e12dc820a0800161017160803604b48c001441b56400ae,
  0x80059505dee080720801979095d2c8088059bec003c080079d00d104801e0801ef7001cf881400802011002db881ce0805a4d001e14800a0803d9d017778805c256690002806d08000500d172002c4027bc8002a02ad4c018c0801e4d003b4481620f56c8012c080033b005210801606e10c001808111970025a48006080c179000138803c0b30d00012080118302904c803001dcf400180808bd5002a9c801a0549e800760862477000024800c080a9d900882c80300800c9d0011f4803e27daf8008a0c06ec0016083b080168080002f13d41881a6080113900577c8052081764b0000a8801a0afd84001c0801eef008f7c8054079c8c00020800443016ab085a4050568009008008a50151688044044de00034080269b002028802008b79800400800af10024a880541bca500008516bc0000ac4be7c001e31a5b0000e080c07f003b8c801e,
  0x9971800042000003895400801e09e25c0014080161501063480100298a4000608000e3030e708018029ac0000c08000df010158810e08001cf03e9f48072080136d2212c880ea08001af057c0c819408064c1005b0c800602a4a0004c0801efd0010f880083767c8006a08033c106c864805c0802dc7007f1c80360df780000a17dd5c004a080080f3aac188048080f779002af880960259f4004e08035e70069808022082aaa900006c809c3325440042080017f9d758080ce03c62c04d82ed484006e7a0dc800340800665009ff080320a5524007808000e9080038b011ee500280801d3902e524809c0de87c001802b2cc005c08051e3001dbc80fa08019490f388880ba86bf8c00980323bc004808046a9003784800a02cc70008c0801433037e288058080016100adb88008082a227000118805e512db4006808004a9006674805e0800a97740910803208378d10004948006,
  0xcd18a400780800a6f03633c8072105d200024080006b080016731e5590006080b91500990c80081b39ac00880a99d0500000c800e6e4190002a69bb6c001201a998001e364634007c080099b004a34866658ac2801760879c67000034805a08c46800240ae470000408028c1000d688050172108000a05c694003c0803379047eec8024080122b06af2c807a8006800016080c8ed0009cc801a080015d00e420805225332c00200207bc00940259d40012085ac830000f0800c0c89b8004245fc0c003e0820a25000398807808ec88010c083c473000090800208000535aa244806c024524001816777400940804b770111fc804408028df03a984802407f37c002439ae2c020a08108ad00049082100800ae7032b90811a086483700020c82a00800a13025d5c8058080043f070c8c801208005bf745ba8802a08032f300153c80260800185036a888030,
  0x12b954002aa2ab98000a080955f0001a48036082924f00064880e456cc700056081be1500046483a849f024002e2f7ee8003225662400280821d33001284801e080041b0458588002027bd403541a956c01b6080013d0800251085811003a083db590000b4805033ecbc001e080041902954080b44053f8000a08003fd44cba4801e0800407024b5880482ffa48000cce02e0001a080082903c2e4801608163810027008044080058f08006790051b9000a08bf740030b43774003646492800420800035432f5480e0080006b2d098c850aa640c000280800dc7008730801e268c74004e080280d006b58805a0802db3012a5c801e08009a39839888086082bd470006dc807e080ac570008208004161b980078050538004e0801a5103aca4805c0853c40028080c6b90003e480322421e0007608261cd00027c802608002e30147588022082d725000aa480301f74240048,
  0x82dc19000700802a2b8544002802cf7c011c080067915bac483524d178000b601d114005a88fea000483b7b50001208024a10248ec8018080011508001af03647d00060800b3f0d813080220800f670094ec8030252ef400aaa239f8013612047401e20806be100152880600802c77000848801c2371b0000c08004cf0045d880122e986c006055ab74008609dcd8f0000088082080440b000b4c81be08073df000428802e47d204000871386c002e83b2000026080059f0b6884801602d978004a080341b035b348054080004308b604826e8eb330001a0800481020d8c824c6bd34c00f41c80b4004e021a20010208014710f12e481580838bf7000134804c080a97f0007a4801a0804a87000da0801c080015b080020904b289005a080305903b64c80502174840006727078014e0b1984000602e7a0006e08004d505432c802808000b308002e7035bd50014,
  0x8843ad000024807e080184900c600800e08002f9055ae480300800517078c94815c04016c0016c080a002de0a0abc0058087ea97000084803c076f14001e0810a830001808038733790000c08004cd003bd8802a0828097000a6c803a093d500014080346d000f2880be080da8d0005dc83ea0dd4d8011408001df07ed50800e145594002e37bee8005a080d24700482480380ad5f40030080df4b00734c806c3657f40004080363500be4480563c3e08015408002e30104a0800235ee9403580800c5f036684800eafd350002a1847e4000a0803eb9007db880062141ac002008001370e3aec802e08204fb000180801808000a308001a50d74310008080035f020440801e0202c4003c36d06c000c08020b1005944804e08017090d356880540802a010022d08054080035500b8b8803c0297d0000c08000530e8a08800c0802635028d60807e03aa44002a2b8e500048,
  0x9a61400020305a80006a9f61c0180080115f04159480420800aa9006a48800408006233a5f008024080f233000108801a05a97c0364039e1c00aa18755800c4084282700006082fc5a8a08009cb1c370009018a7500088359b800020275240003437f698003008002d7007f08801802d1f8000808006cd003cb880120803a51000c94807c48039c000617ba10006c0804b0d02f748800c0802f4b007da080080b479000904b7e10005808001e7650040806cd89c48038008035770409a8821608189c1001024814e04f32001f40ade95d00000880ca080005315a0ec80080805539000784800a08026690c6600801208012b50afcbc803202636800661287f4006c01e85c000a0288c0003c080094d006c488030077b38003e080001f1a66fc803cc54a7c0046029838024c080016f069c90800e0801aff01003480dc,
  0x47abc00be0a7e50002404ada8001e080260f00092480c60801feb000d8080380fe81000100800745101850803c0800be101b73880aa080429702f60c807c080006708007c90223d5036e135cb0004287964c046c08001192e647c80180818a2b0002048078056c6400260802527001a08803c080031d03d5d080700800503002cd080420714e4003c0800b150321cc802a080009503cf60800216320400ae0800277010480808411f3c800160978d8700000c801a0801a3500986880060b9a5c0010080aca900416480140806d990139ac802aab8590006c305c780012080947b0037f480420800611034c70814a080f7f100028480040818f550001ec816e246bb8022a0803571002e0c81ea08001f703bcd081ee04279c004e042d88008ab8d024007008045ef003e1c801ebff928000818a4d8001608006cd12d284806c4d6cac0084087bf6d00012c802007654c0058,
  0x815a210008c8804e03bfa4003002b304004839b35c00760800565af25d0800808504550000808016db3bac00020805aef0130f0805a085d8a700002c80240830e2700032c800408001cf03fef480140800107080020b0a790d003c08003ad049fc480300eba3c00126feb4800160a1c340084099055300000c80260800d4f0011088018084618300014880183e5c4800100800133099708801a0800925279b24802880f7b4000e080085d00bfc880103ee338002c08c4d00004080051700dde8807e0800a97053ff48068687c14007e08000890800115030dc1002e080345700290480140802c930012ac80400800761b6bc74828a1c6748005a080b2150008cc85100c5fe40156037e98001602e7640030081357d00018c8012080003b32c8c880440800bcf005630804808000ad060d60800408000890332b88024080001108003fd11c3d1002a089bdd7000054801427c8bc002e080285b0c5118804a08000e50800101021225000c,
  0x3f490002808008e111fe20801e687804000e023c680034080002b08002395a5221005408097d3007fc88074080139f01c6f08082558e6400960802fd1004aa081ca0b290403ee08008f5256bf08164082148017a0fdbdc00120807e9b002f308022080120d01d70c805418c74400180801549007af4802a0919e000380804e5f0068b0801c080017f00937880240802fed0742b0806e430804007605d4380008cf12280028080070901a47880625796ac0036029fc800060372ac00d646e8a000240819dab00226880320c7054007c01fd04006608005fb100ad080c6087f3cf00006c801a080082900a5d08208080012502b320864e083337d00057c80620807a2700cf80801806a6f0000a08000c71190dc80060b35b0000e08000df08001a50ba9f50010b1b55c004e082894b0000a8800c080132709aec080d24684bc000808006b913193c8028080019100b9ac801a,
  0x17f79c000e0800dfd017290808a270efc001e080001d13d300801c080096b175878800c080037300a9b080800803fbf001030807e0800dc7026464844a0804a5d042620809606637400b20400b0001e08002cf50553c80ae0800dbd0112c8805a105da4001a0536b000f40800af150221880240848a000120800d2d03a824803e0801231127b4080180802e79000a90805408064030005688028080069d00f4c8802a0284c4001408003054a54fc8028080023900684c8018080c88f002ba480362abfd0001e0800b8900858c8084082625100029480320800fd9035408802808158b1001158810208033eb00096c8014080cf5f005aa48070080166f1452e480c808024cb00178480ca08029050027488026a4612c00cc08005d5028c54851a080005908005db05901100264c576c00107c920c00300800d0313c32c814a080007f0429308002080155f073eac80280599f4001208041f90040688002080880300097c801801a3e4005a,
  0x8006fb0e6d88801207554400044745ac004a080024101d638805e08004450bdb348044093ba39000014807c106d1c000e0803d1f0015d080720d1ddc002a081f7cb001078801c0504c000260505b400520dbf3000483e9c400030024ba000960c4ee4019204fd70014a02181c0132032c58002a0806b5f00035483448b65740010080004708000839a0a7d004a0883873000128807c0801bd71b0bd08042080008908000d309267d00b4080013705b29c802402e23c001a08002d717dab8801e226ba4000c080124100424c801e1521f8006a08023090014ac800208041b70107c0800c0ab758005a08beec002808003fd07e33c816811cea4003e0a4af4900000880420800745002abc80a201c870005a08327bb0000ac807825f1e4001608ba40001a080823101291c803608002a50165e080540809caf000428800601fdd4000a0c94080036,
  0x807e29001824802a3baaf8001401f9700028080031d0163e080c00809f43000a208072082066300039c8054a1691c00060e76d8004219e33c00f808006ad22b0a4805a25e0a0003a03645c003008053ef00987c801428888c011a1c43f0044a080443b000eb4802a08001d300d40881c2c9e8fc00e40d05f4000c0800301012c14801c0804ed7007e9c801e080c7f90032d0802a0801fb501719c800c2771c4000c0e2d6400c60800ac10424e0804e21fb4c000e01a308003a5fbc74000208001cf00a33080464b2ed4001808004b108817c80207a26dc00040808c5d001f8c80a4080a39f00040c80280800b03a2c2c4801e0abbb800c80804f0901b428804c59157000560805297008d2c80640818b650001a4803c0800139472b9c867a04339000401f25d00044072218003c080087125e4f080282d4b00001e085071f00030c803e,
  0x8001fd007f94800c0801ff3025ba480060805da30038788060949d08000a08005031a631c803602c8c8002a06a3ec000860896c0028033a14002a074c7000180802a8304fbc08018038f10017435095802a009637804d00802ec300be48803004a1980078080034706aa988010039888000e3bcc6c0042114c38000c0800101012520806c07c1f8000a22122c000c1df31c001808005d1316d7c80060800b89927de080321fbcec0012393688002a08dd9ed000064801e080020b080035f01af69008238313c00542417f40086065ab0001603fcb4004808010b1042774802608027170023c8800408000250f570080681a7730023401cb6802f440ca20027c075398013e23426c004e0801139133a30803616d7a400b20bd000005a080028d1966ec8012d96188001837a0e80006,
  0x2af57000420800b2d002e2c80682303a40064080058109be8c80c204f270000a081102d000fcc8020080181d115c248058080023900ce4c8018080e68f00224480e40800313004ca480260800425029a9880e2126804011408000ef01faf485de132140005a080b599001264801c08004250252248012080dd9b002370802a080039791026c80186a3fa4002608fe8b1000020806ac53304008c08005f30063dc803c0356d400ae11c020004648dfa4006206b5d00070080359902c31080d405033800360801b7f0047748006080020b00d990807c08008cb0621188048080095f00232880c8080028d36fd58810e08000d321fee4811801f20c000e08018b300a130801801cae0000a080830b0001ec807e080443f0005d0801209231c00300802807001b6c80800d6a0c0154080021d05052c81101961e402280800161047d94813c08006410ec67c805c090bbff000014804e08000c70128788066,
  0x804783000e7080d4019c18013e025b0402761b78a00016d5fbf4001a080015d0a8e8080362e9304000a0def00007422b5c80016080111501a76c809c1b1d34004808008c3c199a48066032b380114080cea700015082ae080337302045c825e32b6a8000a2da974001809d925700000c80142e8914000a030b58001428abf0004c01c45800320800ae701ec94801c0a70c4000608002a501d6d0801e0804be3002dcc800e557c480004080b38100045080380453e00004080e749001008800cd7fac000608d10800212080299b00071c81d808001a5041e5c80120799c8004858e4f8000840b1b80018354a18004c08010a501b8a080440719480046dbbc34004808005c9419f4c805404d24400060800449681ac880b6972ca4006c086bb2700008c804608001c900ade88048c5d918000c,
  0x805a1702c69080580ae300001a26059c002a12b588008a08002870138a4804c081bb830001448014080036d13d8fc80245d69d40054081c67f001a9c802260b25000740e192800a8a359c8015cda3180016605e97400180cbcac001208049ab004920804e08c7fc000c03bb8c003c08009e321780c801807e864009c21d4dc00a42b3c7c00820802e9d00888081a40800047080004f032d1900fe01982c00360800125080530800608065110003f48006075fb800042f7c300060aa5530001218e43c008a0800f7f1ff1588098022468002a0800dd3012dc48058080085d1968cc810a0801a7d000ef0801608742e500003c805c06be24001c05148c04b85a0d3c0066080047f89825880280887aa3000078801208002231a4d2c801a069070003c080016f080042d00a0b9003a0801feb007f5c808a08359830002d080ae080029513fe248012,
  0x4a6a401000576e401460800043060670802e08000c795a72c803099ed54002a0801597022ce08096081dd590010a480e6080099b00197880d0080062b003558808c116d10031c8bd08800620804bad016a5c805a0800185602b40801c0801f4b01984880263571340034080486b022e0c80300806fd300150c8084a01ff4000e1a3ad0002e08001f714dc3c800e0800ceb128f088006080015d00e20480122511c800160801ba70039e48044080041b050fd48016080031d47dc18801e08002a1695b2c8084057354004e08173ed00142880c26f3b44023808000bf1b6dd4808c0804bd90007348028080021d0800295026ff5005c0804813005494805e511ba8001833a63800ec033290057c6dd528000a080089b1c7bec802008011e7001c9480180800eed005614804809671c003a495150002408018770084d880082e8fb8002e08279e5000abc8042080563300889880060e8314000e,
  0x8003f501507080101229100012d211f400507b70e401f801a0bc0402082ebe30000b8806a08002a100aee4803c0410ac0026080062b02362080a80806c73000230802832c940000c080009d08001af2261290066080169700de2480e4130d34015c0801271011364802604477000065fddc400220800f5327bc4080240292680008313568007e057614018605486000900800133080015b0a73c101720809ce30041c480068efb90000e080258100163c85b20800059085d90804608011630bf3c4803606af9800060730140008496724002475be340012080017b080021d07fb11004219e91c004636fe40002a0808e8d0005dc80120ca4280006081aa110003e480420802287004998805c3ada800066080037702599c801c0ac0ec0026080285d04c13080821b617400207b097c0006080b915003e60802208052c300045c80601a8b5401d0,
  0x24a68003e0d2f0400dc32b83c006219f5a000220802c57019b0c803608054df000ab0825406d61802b2080501d01c004801c08003cb008ba48012080e25b00016880ae0ac254001e0800713027f30803c08003df05a1088050080175d00f998811e34f4f401e80802e3700070c803608016cf0012e08012053b240004080100f00537c80080ba5965000004805a4b3950005a6164b4008e08670a9000060805408007cf0035888042080224b0016a48060080570100846c800804105c000a8736300024164ef8003008289910000d8801e0322a400260800bfb039b208070100001f08000475cc701013802d8d0008a081c0c900033c80620802e1904c1a88048080178d011bd880ca0d10f40072150d50003601cfec009608027b9009d6881f2080050b08005ad003ffd010808010a3000f8480380808b570084bc802a23eae0000c204f88001207262c00060802b550012388024,
  0x9afbe400e41363bc0002152b280024080014b0831d080480374800078cd0b10006a1f308c00cc07de4401320807cf7001bc0817408000a708000e50a552901c206767400780807159001f2c8026080417700126880480804e79000f28801e08004d5084db480540804c7900036480100802c41000654805008034ff0006a480301e0f2c0064081231900015c8020095632900001480220800e5904c788802601b3f4001e03be9000120801c090166fc804812ed7400060804c070006b08024080083304dbd8800a38b764000e080678000c0800a9375526081bc09a16802bc08002f90439b0826c08113db00168881140801223016b70801c080007f08007e1024fd9001e0800ffd0078cc805c080010d02a2ec802a0998f0001cccf1c800189df338003c080017b03c09080680802597008b408054059de800e2087a4490000548002080105100f9108058a16460003e080157d003d7c8046,
  0x2290c800120b71d402120ab01005940800d0301e4d8816c08055a9001a108128080005309920080300602e00004080268101ea088032080933b002dac8006080230b0afb88806629b15c001808037ab00c59c8004cf5874005a0800eb904aa30800609fec4004e08002f9011bf8803008001b7030a9880780801d7114b6f8805c08021a10f04c080100803833015ba0800e0e1c4c009401b06c001808180e500023480f60a26c0001818cb7001222ceb7c051c08043b50003a481481c299c00c006fc9c000c08004c70034a480120801acf041a48806e03a07c0058089f5c500003c802a081824d0003a880c60801db30031ec806836a7ec00780807b5f0006948006080050b0037f0801222dad400160800151ae3e4080bc0800b5705e9d8805208001cd008ebc8026080268f000e088040080135d000be880080806e890002a880ac080008302e89080da1d482c00821c432802ca,
  0x80b2c3002bb48070501e64005c0802195000c4c80700829ef100057c80060803c43009fd8802601a4bc001e08000c164204081366902c4000c095cf400180aa43c004e110070008008010250aefb082b60878b2d00005480c8083c8f90000d485080801bd90646ec8006316e18000208040a30008fc803c252934001c08008590020ac803808018350050fc802408021c10012ac800a080011b17ffe8805420871000260614e4008a4790500052032dcc00440800067080014b165fbd0070080a5770009fc80560e5dc8001004cd28003c0800049094c80806208181db00083c800616ef70004202a07400400805761013df4803c22b66c0036080153d01225880260801afb0d549480667145b0003c080006b042b388006080546d0299848024080909d000c748094080092f19c2548080031eac00d014286c0002080684d0003e880120975dc000cd11a3c0022,
  0x8000c108000e919bc0100480825f1f0003f0800e080c83f00028480640801d3f000bc4801874dc9c00020801a87226478803a080109d00df2c800203aea0017a033454002804305c001e08000711b7aa0804e0840b1100030c80080800f2904fb7c800408b7d7f00006c802a0d6488000e082112d00019c81ea292848009602f49c00380804609000434806008001d308001fd034185001808006f100349c8072027fb800160800dfd02dec480a2080086900a248812ec2a5bc00e20801f0f0cfbe881ca02011c0064080199700360c803605c220003c080085102ac788042126c3c002c06fe8400a20843e01000098803007c1a8001c02b6b000a80800a1f0040e0800c080dc7500016880200360b801000ad71803da0fa04c00a8044c240034091f321000024801a0808b93007a0880340ab9c0008008013370305c0800a45101400120801223064b4881140800b113b47e0804a,
  0x30c1c0016080040f009a68801e14309400380d6fc4001808011810837a4804008046c700036c802a060c48002c0800b15002b9080640800599838398827c080010f10365081ce0802b4b01dd248260080431f03bd1c816008000bf080016f14a9b500560833ac9000088800a080353301bc0c80b0d32fc4002e080048108005db008e09007a080032900d7d48034aaebfc003804b794007804225c001c0805fa1001b2480f6064e48006208002f50ac8748030147134003c0804a2300060480120802f41000cc880400cd908005c089764f00004080120cd7eff00000480340800cfb174444809008022a3095f1c802c01f7cc001e08011d1134000804c0800511010b78800e05402c005807f13400261a07d0001609bf64000208109630045a0803c08004bd00894880160801d7d00414c8092080022300f89880d20804511011b348180211eec01f22736b000ee0815bed00030c82f01abfc4000a,
  0x80b4e300183c805415e82c002a08001a50985808008083e70002a0232e400940800829017db4806808018d9002f74803033a964007c2bb9540026517d80005a07070c006008f44ad00001c818c082ce49000194832e0841359000408838408004d5005a3080060800293013584804208001390800269078001001e0800db70156e480b60810edd002338801e0800d55288ac4801e08e6600024a2ecc800280842f5f000048804202400c002408029030060cc80180201b400305c760c008a080074fbef758800e4a639c000460150c00140808df50002d480cc0ce08c004e22b578003088ae1802e803b00800be076f740074b99d64056a1096f0003a76aeec005c080044521ea4c80180800ab56346fc80a0344304003c081db1500018c8060096178300000c8024080316d068934801e03a72800180803d79000468804e1485b40014,
  0x80026500fe70804a0802d430197a4801e080f5b70018a0800404a2c8003e0803d3300a754800414388c00240805ddd000dec80e60801c7300a0c080367bc2fc000408016e1020e5c80800810691000884805e080524b00e550853a086010f000084816404570c000a0811f050006c0800c080063d15be68803e02c65c00fc3ddc3c004e0818ceb00047880ac03c0c001d40801edd0754c8803008027b3003228800e080ad65000374802e080080f092f40805c080095f001af8801208000fb262f64803c0801597011a948064080392f0599ac80260800503122eb8800a08003295467d48014080157f000cac805208047170115f881220800949122cbc81600800a93d4210483840d65fc0026080035500bc208012080092309ff04800a080205f069498816a080b6b10057bc801c080928d001a1c801e1b4920000e27aedc019608020c503b59880680800f67001828802808000e97ade58803e0803aa500064c800a103d88001a026354007c,
  0x808041009d88814408005e7004390818a0800a39009b348042080062325b58880029735ec003a08037c9033d808020095240002a6dae1c004e0840f3f000050801e08001bb0caa6c8034081a083000174800812631c003008003fb0800493004aa5001008013c309b3f4800e0801cf3011b0080f0089e4950000e080ae08c8c4026408092c300db1c82380808a77000774802008001cf00890c8010146c3400180801acf0f291c801a03d108001c08013270214b0807a262a3c0036449b10004201becc00220800641017a78809657e88c001814658c007e933c9000626ccb1400a00809a550056dc80ec050efc00520800a7570d190802c04f47800464b446405d82c275c0154080663b0083f4802608010e7023b28803c02e850001e60107c00be08000c1019788801403bff0004208006fb020614802e08004b10053708020211610006a080003508006cd04bc0d0006,
  0x411900008031fc00018080095900c3d08078742820004853c7100058080152535a720808408018e5000cd8812802d898000c080422f014150804e08025970047cc8070097d94060e080068311ed18810014b2d800140615b000280e0460006001c9e000140801f91000788804222d29c00128a8ab000460801d7114bb2480e6082a145000c98803c044780002e2e6f8c001808004cd080092b003775000c39fc9c004e080b3ed0051c0811008011a700b72080823e1ffc00020819513001588809c0800097047660800a01b78c00ec0802b6f00a73c804208000e5d14c5080a00800ce30834f080c6db2904002a2d717000021cddac003008000c705f4ec8046080009d2c466080b60dce2c013c22b78c0498346e8400060804b250029408008080188501b290800608006cd074b7c80360cc1e8006a080154102fc04808a0e1150005c,
  0x8000610987cc801261c7a0020601a734007208004b112f230804608248e1001044804402651c004e0382c0000a08000490c597c81ee0adad002d01c6d90004e6099dc0010a4f1e40078080016708002cf00ec95000208015c1005f0080160e5554000808003fb0351c4803008002230186ec80900800d79030ecc800a0800de73098708030080f7090000f0802a08001f7054e7c80207ada4c0022080103f012ac8802a08207a90006cc801410000df0265348106191b50000c08032f9080b08805a01d034000e081cb9b0002c880160804bad001b6c805a08001e701ace880a208006b908e71c80fc0227ac0146080158f023960837c01c3380240031428002a49bb64004a1dfa80007c0800049080009d0510d90024129fc0003845e89000dc35a5e800140802cb30a78f0801291322c0072049028003a0800251064adc80a40800527007d54801803c7240016,
  0x8010c943254080546f07c80038bb87b8002898317800a4082e8710002b08132080285b00a7fc828e03667001740e4cc800120806859016bbc805e032538000608723b500009c8060080094d00228c801e080087135b4408044bde1b800060804273000904806608008e9009920800a025e5400480800c910019d48006080254f0041d080364ef8ac000801cd54005408150df0023ec82380623ac00da08006071e81388082b573f4021215e8c0016c08001c1147c18811408003b900bf4080a2080181d001344800208021c10092488030080c27d0018c880a2080393d031c9c802e08077410006188002230aac0052697e300014d454a8009408001d3011a008038080310300049080ba08001a3019814804c0292d4001208015650d2ba0808607d41c001ea193d8001c08011f500186080c208004a30045dc837e0663e0000408005990240788006080138102ee9c8024,
  0x80011b025940805e03b694002c62b57c000a080017b3e57b8800608003353e91b4803808010850058fc823a875b1800183603b80198b948780058080edc500061880267cf6cc00040600fc0048535554005a080052918d38081b808012df275ff0834808029f30ac880800a020d2400240800fd31f59b4803c080363508091c80085245b400be226020002a28107c0020080aa39003614802e0801f49008eb0802a0805c4700030c8018080045d0229a480420804c7f00ca08801208008e929982c803c45507c006e080204d0145708034080232f056bf88194083e7d90002208010080001d080006b0b7c01016a088da400160800e71055b0080120994fe900000c8078050f7c0008665684002a08153d100078882740b23e0002008016970433608012080002931261c801650a7b0009208fb3f500004c803408000891634c480480f31d4001e035f88009c547c800060,
  0x8005150142808012a461b4002a9276d800140ddae0001608065a100974481b008000e301158c801203105000200a1330004e0541340042080642b004c7080ca0806ceb007d64815c0800419063cfc801a9dc990004c080030108006830056b9000c0800233022620804e0800da3003b4c804a08008bd00cd3080180800aa911e9c0803c0e8bc801388aa59802be0800dab0033d480580800fef0b04b4806c080024100c384803208019ed043750803660aba400d80832f9f00037c80100203f4001a080002961c880802207f59c00540803c29042ce481ce08098a70019c8805c0844f7700004080e242735c00b608000ef00ebf08016080534500063c803803ebf4000cda564c009008016a903afe480d0080de9d0051b480c8080c49900085484364930e000b4080402b000708805408000bf08001d303c451001a067f0c001e08332ab0000a0802a6f323c006aa16088004808502b50001688014,
  0x800d2b0144288054680770001623d984006e08d788000420088000360804021019cd48024bda7dc005c08011c3007c2480d00808b930002c4823c0358040112084d83f00040880305f1dc800320d117c00420800da30015708018080148d302920803a1d1f3c00860862a3d0001a0827c08f65f30000288040080d2b30015d880bc080042703817080a0082d3b300039082400800f17006ab08078209640002a080189b187cd48026087f07900002080b8080618b011430800215f394001208025ab0191c880b2080004f08d32480303f8c94002a0808047005730802a348cfc00080804c2d00166c800c16180c026a0800107032960800ab2cdac002a4669f80032082735b00022480fab260200024080735b007a2880200802d61001298803607d56c003a0b809800560e191c01a4081489f00038c84b408015370014c480020364780010083c263000078803c,
  0x800db7001980802a08002dd00b13c800e8fc3b0004c131ec800080803607001d48817808000b5081018805c70d8c002100800529019de081d208002091c343481fa172618001c0800611006b70801a092e3401c8080036d1fa98c808201cbd800360f257400180802ce900123c80180802923005784809628b2100008080031d01720080a20f19840010a6f3d40050065df4014e1d36a000420804e0b000dec80740a8bb4001e080038b026dc8800a2cf70c0080080836f011074808206a62000484f2930015808004fd23f420806008065f30189e0853a1c36dc008a08678cb000028801c448aa000060800a97562704801e6833b800440808cad005cf0804e285154000a08004a30148208020080963d010a60806408005290067c880300803c650106088012030abc002008dd1f1000014803408000c508000e3047e5d008c0e7a9400fa1084e00074,
  0x808af50002b4804803c95c001208005bf003a6080520801a030072848068080223904ac84801608000530819c0807a0823be7000cd4800a08d81e1000018802608021b502182c8016080035974bec0802a080208900075c802608001af0431e08028080001f0b3c70800808002ab0053c0801c0808885007ba8803605343c003e091a54b0000208186080074b166cc4805e080018d08f08880cc0801a050fb1c083860c0a3c043623b1e8008ca0eb900006a7e69c009a655710007a08252c002e08001377a4ae08062080031d18af6c802e080810d006f00806008000e52c93408018080086906c090801a01a0a400120800a9301dd988046081e257000624800cc8472c0014080128f01afa4801831891c002e0803f0b0005a0801808020290056d080440993880012080357d00049c801e0808245004e98813807b008004c08001eb028d4080fe0844c4500019c803a0802395000c30816ad9306c0084845f24003a,
  0x8b5c5b0000a8801208003058e83fc80300869cf70000248014080083f00286c802e08001eb00e8b08026080008b11a26c800a0801afb00b43080240804c67000fd8803607436400ce080e0b9000b60807e5541ac00b408000bf1365a4813c02d3fc005a080114700285082e40805abb001dd882020802e97024c3c8252080031d004fe0800c083f03d00052880080800bcf0216f8801608001f3d0212c80080804b0d001bc4803402556c0018270aa4002c0801591005f448054082c1170001348096084bee1000068804607b54c00420e6ad8001a18a0fc00400af8b400741dcda400ee0944700050028070003ab31dd40062040a08033608013910c6bec80640800b3f001cd4846e18b628001e0800e1708a09c800608000c53e5bc080320839aaf00008c800a1c73e80048083730f0001088056080023b03530c80480bb51c00dc06057c0048083321700078c801e081394f0026888032,
  0x8026c9052f08803003eec8000c080013342f900803074a1e0009039588000660e958c005a23e20000180801f0f01605080201333f0003609b968300001c80420800869002c60806408004e12181a88020cbec58029203305400b4080158f1383b484449d2cfc006008000c70ef3f480140872a910001b4805404d96c006c0820627000dac802203fb58001a083f85d00042480160c73c800620a290400660d91a8000c0895ff3000070807c0800c8300e9b8800c08011d7106bc0802c137578001e080399b00a4d4800a0805e2d0054488038080006b03c0c88034b664c0000805b310044408009f50f5ff882102834f801f80800a63038f38802408009492b48f08094080009708000c501861900240821b7b00012080d80f0a50003c0806b5f000bb880620ec4f400101b537c0008080c34700444480100812f4f0002f4806e08093c70001d880460899d330000248072,
  0xb392f00018080a03300b4808096ab93440028080040f0243cc800601beb8002a080587b02ad2c8042081b9c500072080a408065e3000d1880580c262800f06e31d8001408c5a0081a095ae65000024800e179050000c063178001c11e9800024080085f18d3f88026c5f26c004608110410017a0801a0802195003a54802a0800c77096a2880160a218c001208072d70036d880262912d4004008001a50d86b480266bbd90003c080103d012638801208004bd023a1c800611f7c8002408009ef00a28080400800185396000804e31de8c0026092ab8000c0801d4b008500806407ca28005008005f30180e8801208006fd08a91c82dc021434039603949000a0beb450029c732b68007803d86800480d15d80012080014b05554480280800509b0d3cc809008fff4003e083c6eb000058803a0804603000504803008063c501728c801e,
  0x2fb94c007004a22c002008016d900361c808a08005a7092d38800c0813cc90001c0807601f5cc00a808187f700165c836208000c5013b40823a130ffc00060801b9d0a5dc080a0197d00004e3cd20c001841208c000c9be8cc002c08136ab000224800c0803e23000604805e08002f5080033b004ef1014401fa58003cceea1000200800ed1017b1080a81e1d20002842867000380251e00072088a937000034802e08000fb1387e0803808005990063b0806c0a48d80034085617d0000f08008080020b054fa080543722980016184d3400600f4074007802fd3c0104081b49d000154814208395390001b0846a08003770e1404829208000650c8c5880180803fd300bc888018030fd8001a08021350049e4805e0822855000b288020345508002a08031db00703c80487aab54006a08004cf015bd0801e080047f00d584800c0800a973f2664801a0805413000b78800c,
  0x800557012a68807e04fddc00c2060508019e0bb9df500000482f4029c2400401505ac003c0949a4004e080fe27000870803209f15d900001480ca344118001e0286ec003208001fd03dac880ba02869c000c080110b141fa4801c0801c55000e34801e7b4b180006ab6b04002417891400a2080010d0219c08012a550640012526218001405c2700004080016120bd5880382aa778011808000ad0923b882d20800095ad3914807809cc5c000a08000a7052080800c080028746c4288032080047f0267f480300805d19002e04802805058c002062a7e401540800971025b3c816a543a78020808053f300046880180814549000738802a08011c5002c4c800c06d5540008081980b000104805a408b980028080127105b0688002023f540016080a0b5000198806c03f5d0009c080083f0b28d881824fe1b400760800b1b05500880ce,
  0x80b23f007b4881162b8c44008408050e30010cc812c084939d00044c812c080087103364482160362c8003008728270000988024083c6890001f0800408008f91c6188801e08211a90011ac802408019c700237c801a080803f000d308040db5fd00072080bcab0002f480d2080009d0466c882ea02fc5c001008016c30658a48092532870013608003fd00af8c802a0808021000e70801208020b1000dd4806201bab80010081be80024080004914eb00803e0801139059a5c803c09eeac003a080007f01fba8803616ce9c0054081725b000aec814402829c02a802ccb4003c0806db7000994802424311c00060801a7d0b9260800607c40c00cc081bc3700028c8168085afef00007c825e080169f0100908034080296504c998802608008e90023b48004b1861c0006042888003c16e9f0002c08038dd053bb880100803ee70043f8805408027550024f0803608058b5000a5c8006d04d180018,
  0x80745d0040f88186271b0c003c080e81900041480aa08776c50000208078080010d08003ad011c9100780800067080007f04610100de0804c67004d6c8112080032b0052e08030080019109ad4082a60801e25040524806808002518ca52c8012292b8000120968d4004816b9ec00280a854a300000c802402e59c007808010a500ab8480e0080b53f003b8c803a080035f00d890800e2615cc00640696fc00c2080033504809881180f7db800f008089f50004c8800218554c00360dfbe8015c08099cb0034f0803a08010a3000fb481bc0801e07000c9c83b60830cfb0003c8803a0802065004eb4803cb6f8bc0002081480f0019d880ae282c04001008017cb020e8c8024080061f0c330c80b608000d3080015d01b179001c71dcc00050086e1190000a080121394d40088a535f4001a05fa2800900806d0d004ac8800a0800935002664804408174290001c4802808098f50029c4805a4bd038002a08009d903090c807e,
  0xd412400380800d8551361c8022080078d0add4880147b9e300016080121f07992c804a08002bd4fc910801608011a53e0cc4804404cf0c002a8c697800f00809faf0011f8812461e9600488080fc65001570801c096528000c01a4c00120081a55b00168080840800607080067f005059000c0804d2902dea08024100068000c0801ddb001800801a12797c004208000c1043e9880e20813e3100030c80200803f79001754800a24abf0009c0880c8008c0810c4b004fa080a60801cf30eb11c80320329f0006a081918d00189c802601f690001e080038f18d87480cc080754d000304808a080181d002a08804e080dee300038c80a00800f4700cd2c80d403a1ec030c095afd300001480be045330003c08006112307a88138080762101a028804e08001a51730f480800800119010f9480220226380024080003508000b336b70100380810279002ed080300b0c900076080001f08002817512b500363385c80090,
  0x81b36b0000a0802208df24004e08005d1760740808008004430508c080221e6ccc000e0ed0e000220cf6240084086a11d000024857608010bb0020288002080443b000854801e080146f02cca8801c0802c23003d5080300802c69069c3080680806ccb0160008024590fd8003c08001eb00dac08028080083355a910803e08039cd00480480a8760a0c00fa35b29000e00581f000d60b9cf4003e080cb6300020880d208068390002e48084096c4c00166a5d50000808053e90005e080160800a1f00c48c8092080161304d5d08066080058f00ceec804835ea3c0004087beef0000e48054080044901e3e4844008f41c02740815091000c54800e0ab58000302b5f20004608004190051cc80200822a27000b6c802e0808951007308808408013eb000c3080320803dc104e41c809403df5c00aa0806a4b01127080220b65ec005608004bd30e8608088080afcf005f108008080f5b1004c00800a,
  0x132f04016c459aec00f808040eb0007fc82647899c40030083239900064480580821893000d5c808a0837c01000060803608002a10216fc817008008ef024e3c82d40801877035e14801a08002f50748d8801e02d0dc001208034970018288022149b74000801f6e4000c0800e8700172c800a0800167025098804206ad6400486efe7400020a288000480805873001690802e0a5a8c00c808007451255ac80168aa2d8001e080cc4003c0fcc0c00260800acf10d1c880184e1bf8006c0802383000a3080e8080051b055800804204ddb402e28f9478001e0800ac10f98f480c25e439800ac080095f03b5e0800e7c0994022c61aa9c00320800af12c2d08827642045400b20806e75011a188044080157d05f4b080285816a0003e0289fc000a081c9af0003f0803c080ae610002b8800c98c5800074587cf80030825d18000c,
  0x469434002cd6cde4003a0800de50c2640805618f53c000a051000001808011f50297f08024080024b9d4f288018022248009c0801a51001aa0802c08002a11fd918803010aa6800ac080042d643ef0806e080178d00197c800a01f7a0001e080f7f10024e480b60803f59000c2881180801127007e488116085b4bf0000f4802e0801163010bc080e686633c005a080235901ba4080360807361000fac82aa2f2f800288084fb2900003080120800aab0a116c811c37d2e400309f5674004c0801633000e04800c080020b080024b01a25d002016238c000a08002870800617009451001208018e501791c8044080d66100296c8018085144002a61b080010c0a2618013e0ab39c00784d547c004829655c003e6b93f0004e0b4b440006081f1f90003c880600ddca80006b2a76400b4084c2dd0002bc80640800f9500b7fc80f808067e500056c8036080136700cd10804e,
  0x512874001e261fa8000c080134f00e9108032080e58500014c803006b9bc008208016552f6b68805008d8f8009c0d123000c0080ec7b0036b08438080a9eb00ad2083660800eef58d3748160080035900516c80066a0308001ea5027c002a6cfc78001e081267d003084800c08007ed06d494807e080005381c5588036080074f86901c800210040800186f2198004014596800428119bc0002c0b840003608003cb00499c80180802a13009b5c80d2cbd080001008002ab08002e70238e100248257f8005a0a512c0030080031d14fc4c8006081fc190001c88008080715f003b68800608007f701972480ac081e97700155480021b1180001c0f3228004a0c8314004c080612d00d584803c02171401a60802aeb000e08827440335003140a23b801ae08046df00138c80ce07177000602aba70002a08000d3080078d017255003a12f408001e,
  0x8210eb0011c0806c0800ffd2e0e288030081193f001198804c080011b00dbf0802408000e34df6e8801e0907a4001e05a0f0000c0813cbb0001f8807e0801ab90f2964800e34640000420805cbf0029ec802408379cd000544801c038f1c00060800af302acf080c80800fbb0516e080f40801931190a88809203106c00287b729c00060810c67000198804e0800dc9008604804e08009250bf7c0802a0800c89037efc802402670c0032188b40002e0800c9d00177c80120800e2723de408042080007f08002e30412150024021aa4002408026ef0965dc8054906c0c00740800577007724804e08000c502600083421bb60c00f60800d8b002890828c087d2c9000078823408001df1eddd080080832987000200803008030a9009ce080040800017350a78801e14871c008a1f690800022625a4003a08115550003908042125d0c006608000592d70808014081e779000d48805807da18001408738c7000080805e,
  0x9c031500001c80d008001fd05d53482a6444d68011408001f3080020b02e1a1000e03920c0048b0aa7c0054080e4e9000404805408029a7010214808808002a502387483c808845ed00001c80340800dab2c9ed4816e080040f01824080620e8fdc002a029a68002816cc6800080816123000aa88018436ce80010080043f022788800208065a5000334805e0800295014e088044080045d042ad0803c9c3c58003408009430a78b080680800757038b0080160843903000474804a01bd4001d20c77f4003e0222a0000c0804ecd002fc880180b2fb0d000008802e081698d0000e480d885875c001eb68410005008000c58c857080b8080260b00228082a89b741003780801b6b0020c08012080028700d3048012080e4550015c88066080460300094c801e0aab90003a0867b89000114801e3420c00036480f5400f60958daf000018803c0a5f90003608020ab00bc0480300811f8900279c80f2,
  0x8007cd3e570880180802a25003f8880104bb4480056082d1b10004c480785a940c002a14ac38000c0801835083d2080240e4728003608003ad87390480360bb48000eabd682c02b00ec5a400263aff000070080021d080065500ea61005a2a17dc00121a4d08003208002a5385304802214e260000c08010f12972b88044080556f003a00813216cb7c00fc080040900ebb4801c67e96c000208abd8004608000a30202ec8054104b5c004e2952d800840961b7b000030831e30c7ec00200b6a0400cc2cb634023e046e0001560811abb00060c800e0804cf100ab88802807abf800b4080110b2be48080420800257080027700eba500060802ccb004bf08002033bd400120804fa900a0288058080009502bed8807408015c1001a5080360803b1b000484802a0dcff0001c08006c5271548805c08006bb6222808012a1fef4000621c790004e,
  0x809c650004ec81f80809c7f0002f480265221c0006a08003a1128f4c80ea080025f00e65881d4bfcf700140033ef0007c04b288003869674800cc08054110132d0800609667c0048080031300af94816e71da48007c0802777072f0080323b475400244d6ac4005a306b6000fa0801c190020dc8056080e22b007100801e0803235006ecc803c080016f08008f500c605006a187ba80032080227502989c80d0080015b0abd2c801e08023c5001e18802008005d10078288004080075505e410801e0808cb100d68c804a5533600156080615b00b75c80660918880186203c3c0118086e53900005481980804be300b87482ba08001370679e8802a08010f3055e4c8004080e58b0026c4804e0872edd00009080ba0bf9f4001e080092305ac608014339998000a081bd3f0000cc800e0e6ae8001c0805cc90278d0803208000652fd1cc80520800bcb181e78806230190c02f2080230301fe6081f4,
  0x35f8b00020080207d001f308060ae83f0003419d748005606d0dc0004080037726112c801a08231010000808010080025784c4e0804e043f5c000809c98c00580800d0f273cfc805608022670a040880120801ec10c0e248024049eec001e6f5110004c0803afd00af68806208038e30006948084086f8ff00019c802254cd980056081b8930006c4804602e290008c62feb800c408004d5145d7081800800e17197010833e0366f4000a217f2000c8081526500031080b80501600020be14a003062bd8f4003a0800c7700a0e080140804c610035a880300800419003b38805a14b7d4002a0802479006ad0801c08a3180018080a8d7005268800631527c0036080010708003ad042931001a4e4954000c080022d038fb4804c0800c83007bcc800e080050359d0108046080284900150c80b0069f94007202b96000fa316a4c003c080220f01e1d4815c,
  0xc177803040cedc0004208001af080028d02d75d004a080067f0b654880ca0803dc10003cc803801a3ec010c687a74001439ad5c00342961fc00200585a4002808176cb000b1c8030080010d014ab48002080bcd50001e88046080136718330c804e11c6a000540802d1d04d5688014206470002216566c00060800eb1059dc0802601b50c005803cb0400f80807c9300e89c80ba1272a001d40811a7900035885c8080772d00022880300b4f78002c0806b23003dd0804c3ce268001e1d68d40020080188f0053bc809c096a340024081ec7f000214802e080307d04a100803608072c7003e7c8054085044d00018c800208002f900f8988028080e287001f68800c080006b050b8080260caa44005e5bca880014081b20f0016f08024081d8e700165880540802335010a20801c08035d5000858800808025f70b60a8816805ec18000408018b30039c081fe080210d00087c853a,
  0x801091003480800c626a48003c0801127001ad0802618356c00301615cc002a08030fb001630801829fe40008808009f702e1d0801807158000240805fe701939880484e8898000c08174eb000930801a0842e3b000064801e02daa000903e6e00014e025644002a080004f0800305036331008a0e5f44002a0800f17033e2880ae0d6af400682a5fa4007c3da4cc000813112c001e080065b0495e88040482388002c094fc0500002080e208904c0380080020b0933dc816008018b9002c0480a2be83d800681d8ce800420800641b1d35480282fa4bc000e0800751611858807cc6bca000320557a4004c0f320400480da82c001e1000017431688800e0588ac006a0dc48800e408fe20000ed9cc34001c0807063003cb480a417c1dc00a801b1dc00c60821f5300039880fc080c3650028d081d4,
  0x3f7c800320243ec002a07b3b0002408028130088e8802214796c00320288e0003408106550013988132080013d0ee9bc808045244c0024093854003c08053230129d481f008005cb197bd4841408049b500bb5c802608007c9006100801208003b37d1bbc80b4354a1c00042fe1f4004a080b0cb0076b88016080aeb90004ec803e08000f10404b0804602cbd4000604b4f80002d48fb400489b38fc000a2fec5000560801b6b0014e4803c5462b400244f64fc01120802c09041160800606eff400620aa03000060879a5300005c800aa60bf000c2027634000c2be08c005a300aa0001898beb0005a44f57c00a60fc0f000500803e0900caf0800616ec3400180398d40072080064d0800905002e11011208bd7c90000248150080074b0051e48176080004908000598c7881021c973a98034808011e70132e8801c,
  0x800bb9016b308024019d88003c0812f79000bd0808c080052f052d68803c03eb0000541fda080022080364f007164801204cb300084024ee8000610f524000e080011b080032b0455c1053a080b04b000ab4802208020ab000a08801e4d6a6c000608068ef0003c08084607cf8002a0988d400740808c5d00161c8064457af4000808004a901ecc48072432d4002a60396ac00780800e270206fc80122eb7a0002277ad8c005a08008e1003018802a093cbd900000c802c08009850017b48006db16100022453bf4003208000bf08ca6880040801ab1003f008056115c84002808001f70102e48036080015108002ab067e790012080009d0ad19c80b4080008b08000bf1734b501da02614801b611bc74004e4f8d500078080066533d1a080de1f48740080080075100bfcc8064080035508004cf00477d0138195b64013e08057e5025e90806e2c17940030074fe40016,
  0x1673680052080035500447c80aa080629b00c2808024a87e38001ea8ee7c0012080177b006868809608004eb00b26c801608001c10a2a80802c7b7cb80010100000b7cc6f8801406b120005a71f00c004608056330097e080320803f4100042480d208001a3008ea88034080bfcf0005d08038080132700ac40801804f7300024080d181005038800c08027b30027b0800a02a24c00bc080060737e1f4804c0b0ed4002c0800053080021d0364c5002e281118000e02efdc002803b304011c080020b080028700fa7d039608a4a8007c08004cf0039908128080dc270008c082a60adfcc0004080d0ab001d94809c0800a7b2c346c80246d413c0036082d47b0006008032085207f000074802208c882b000048802a08168ef00011480080801ecb03698c801637c1b800ae080023902bbfc801e01ba5000560805cf900074c806408036e90212f480060816b7d0002d0801229eaac001a02d6f80004,
  0x5164c00006080871f00d03480120802c35005830802a08001b707540480280802e97025b84806c20ace40038082baa50000c4803001ea2400129adc6000549457b800062592ac002a0352e801c008bc6805d00800493034b18819e080047f0ea6cc80661d4f300038083e00007c06dea800086e4c88004c024ba0000e31de3c006008000a708001df0443e5001e0801073053de8804808006a30fe03880783b0678000c080640300047080060839011000124801e08002e71e31e88018080036d008a08801c0800295006900802a08008cb037ecc8026080004312b7e0800408003cb0a91b8809205675c002a021760006c08004cf006518800c08004632b8bf080060805d13018c6480844597dc00e80801da5001104847a08ed58005c0800ec30bd56080120866eb7000044801e1cfd0000480800e8f146630805a0800a936dc61c8048439774002a0804ffd0028e88030,
  0x8c9b14007a080a5c50092a880a21b6b8c003a1d02b0009c0800c5b12fe28814026175801d20802c2f0249e481440801945002f4c84940800a5706629c8028022ca4002c9fc7f4000a01f788009e937d3c000c343a84000614714800dc080001714a2d080200808ba3000490800c05504800b836748800240836061000600803604ef6c001810000298af0cc80a808016e101593c8012b10ff000840800c070018d8805c08001150598708006747fa400660800c2f00f4d8800cdae2400006080dde7000b5c801008175c004e0835980020083773b00017882261ec9e40756080ed2f004d40800210d4740018080013928cc1c8022080181d03ea78801a0c49ac0010080074b00ef7c806202c410000608003b905cd748022133aa0004881477000420733d4001e0809df1009510800e0bc71ad000004804e080ae2b000d28800c,
  0x291c000b00da72001ae0791dc007a752c900016cb2e6c00060fee38002408019310efaf080140800dc94e510880c6085024004808022db048a6480a00200c4043808153fd001d34810a080079f0591288034080011b119160807aab20440022029e38009c080022d5f24108006080047f006cfc806808000831c9d24802408023bf02031480160803e290007e0805008095390005c0802e1824e400143cb13400360d1170001e080050b00551c80521859d00116080475d0008ec808a4f79f0021608007cd08f39c85e20809581009ec0800a08334c000c01a37c00081543fc00b808000a3062d3c800e080063d102158800a2249640066488898003c080002b0c4860800c2f57b80044021e8000300d83e000342be558001863a9f8001e08059b3000ccc806c15ae5400020801615036410805a3a0a240010,
  0x5e4e6c000408005ad2dd644804e09c051f00001880620985d4700001481980868f770000ec810808018490155b4801cd46c6400f8081f3130000d482500801aff0010a4849408004fd0b31ec800c038894002801a6c40018027aa40002051f6800520802dc5001e5480200801f6706a49c80280818d4500039c800606010800080833161000818802e08004ff01542c80142e42fc009a080062b025380801e0833ebf00008480780805149000534806e0803fe9000ba881b4080aa71000b70800e78459400062b6e3800a8377de8001e02c8cc00e23983b8012e02b78c00f008000e30800107063efd04b408008f902d2ac80320d9f1000241524f80004080185511ba40801a12f3f400c00800df300b564802e31d9d00018355e00005a0800a81097c2c80a8085c6fb00003c800c0802173006684802a080e5000260805e13000644801c9db3540048080031d15f1d4801e,
  0x805315000434801e0800b6f004e5880b208041bd006a2c809064542c004208001010800125107f710002a00a5c00460801ca3001140806c08000bf0172c880440811e6f0007a08028297bd000c0579630002a08035ef004974808c0fd6b4000a080008905c5b0800c0649c8006c085829700006080780804fb700903080c00801391013710805a534ccc00689354bc00060805e4900d0a08024092cadb000028806408032a700069080a808000e59c54c086bc082ca13000088804e0800455007684801e0800a99a14b90803607a4440010080cac3001dc4801e080366d03793880721c2c0c00080a3ce400700800b1100f96c806c0802f0b001ac48026080059f00875080041c0068000e512bb4005208003050090d88002080546d0016f4806c0800f6b005dd480120eb828000c4855d000400800f1737a2b0806e06f0bc0054080535d00ff1c800a1f3428000c02b020001e0b9c1c0014,
  0x81dc6f00021480ca08000e9080021d04225903de08001991d082c80b44d7a2c042c0833dff0001148080080049d019a14800a18e3b8007808023dd002c8880260825b01000c2c802e080116301f230803802cce00064326bf8002c04c3c0002e1c670400020801e89114260800c107e4800100dc3980014080a31f005f00808e0800ad900270c800212ad20002e0800161079a04800c245eec00606c5f1c000c9c53c4001e5b13280002080015d00eb6c802a054200005408c068005a5509dc001e0800a671454c8808208283a3000d2c800c59db340050080044500b5cc8022b08248001a0808b5d00652c805a0801273025580816808007c900d9308198078380027c080582d0027b8812c080063d00517083060806f61013e748034094b240012080033704a02880060800047080006d03eba500447d473c001608004190acbd880263bbabc001c02ea7c0020,
  0x4c1e401d80aa5a4009c08fa3c00200777a4001e089ff89000028804e0858c2500004c8010080169f004e6c8012078d6800480342480006cd6cd4003608005990041d0807e0800a75024f54800e9b5be8002ebdebec00020848c07000088800a08036d101f1ac800684bec80006080550700036c800e08018fd000df0804242428c0088084630f0003fc80320808f23003188800a08000590492b4804e07003800420711b401d0457c64032408003c70175248420081374b00136c801e080037105d880804c18fbe800420801b250177b4804a3dd0f0001808005f301a4e080228bd1b4001a3615e800604b48e8007e126614001c056334004a186920002a03955c002e64a190000808e93c50000208028080501d000750801e0801c4f0108e4802a08000fb0d02008030080089b0109e0802408001f300feb880241c40d00002,
  0x80024b031a1080123c167400020801f0105a7a880280808d9b007d2880a801bb280002b3d4f400a89f656c00060800eb10024088028080032b38c448807808000bf1ddd38804e109b9c005606dde000644bc5e8002c17654000300801169003b6080a0047d6000d4063c2807b40800c9500963080c20808b0900f82c800c080a29100413c801e08001f30095d8801c08002398c3b80801803c930001e0802a89092f4c800608018b3016d588024444840004403c87800660802719019ea4801e02c110000a0806ef3000204805601d6500022080011505eeb4803008009435c03ac80060801837080c4080180800c07001650800cdb7f08001421a730005e080044f00b0dc80020802ecd00e6f0804e07aac4010e080011526c55880700800e7d2dd278803e08015cd014ccc808202482802540a2c5dd0000108390410230007808001af24e140802a08005934697b480a8,
  0x8000e9045f58800a08000ef59625c81dc0910b4004e074710059a04d95c004e500e6001c2082e2c70006f4802808000536e0244801e087eeed0000f0801808040f90061e08036082533d0008dc80360815b0b0000d880740808447015e60800a05949c002a06a518001201ef5400480803e8100245480260801c2d00e1888004080148d00ff30805050fbd000101e04500042087e22300009c801210a7d800b408009250908a08006080038f00528c8086080077941dc98803408001bb04b420803208093f70002d4804e8b8e60002e086886f00006c8018086874019a08007e121c760807e43a26c06a608023a7084378803c08001cd7df8208002059014002e5d8dc0006e9f48d40054080993b0016ac801636b3d000f60a053c004a9a2910004237283c00220801945241ab8801e0800bfb0021cc801a148958001e08031c300143c803a08006fd810918800c,
  0x80041951dc8c808c01bcdc01840800dff00caa480ce080032b29a2688048027718001e08287fb00044c800a389c5800a8080051b0049f880845696400140080ecad00014080040800503006fd880e008007370aa018805a0802ee70018f4801004ca340062c207200034080006d08003b902f179002c080048b0060a0806a0800125080013718dfd5007408003fb03055c8018cd95a400040a35b400200815a69002d64809008007612e6aec80dc08005819a496480447ce4ac003a08062ff000348800c08133d9000900800c08013f3009b588096080013d010c7480789cbacc04ce08352c100063082de08ea679000044802a903760001e080062b004fc4801604f1e80002226954004e08044a504b968805808002a5017958800c0844e7500051080d40800aed0b355880121327cc0028080431f00072c801ad5e900005208019310558fc8066080169722b2108150080031303db908038893380007c0805e0702b0688038,
  0x80032b0225d8800e0804f0901108480300802a9700e824802808000bf1752fc80920827575000218802476141000940857dbd00004883200b3aacf000008800630f4dc008e08012313058e080020800449005a448052080080f14f38880445adfd0000602bb8c00244693ac00600800655015644804e02560000360496dc001608102df002898803c3fbbb0000e08052a5000b0c803c03d73c006a09cb28005a0ae9b400388a5e6c046808216f500011c80161704a80012084861f000084803e17004800460738840002080094903a378801c08000bf04b000801e0310ec003608005656c4428803620f8d400660800a3d589da0803c042108005c02a9b000240801dd7005ae8809c0894211000070807202738c01bc0820a190000f4810012c84c01380808fef009114805c2412340028469cec00f009b6dc002a08006850033d8805a,
  0x2e7574002002e424005e5caba0002408008410757f880180800095080016101cd59000c0805d05003930801e5aba54004831a61c00080800ef90179bc801e0801247192148805206411c008c080df2b002e3481c041c1fc002c08006d30e4cf48094133e3c02048e374c044608001fd00eb58809408000ef06aa40806608021e5058f2c800212e9b0005e0835ce7000204803c24a92c001a025e08000608000d3013f4c802204f758001a080e329001e14800a08003df02eb3080aa0818b27000334800c08f1140006124e58002ed258bc009097ee04003e080002b128e00808a080091dbd8cfc80a008539d100008482a80423bc002248ffd8003c07faa0001408018370497a8804ea3ee2c010c01e2340372080041903b6a080360965727000024800808065ad0003a48118081dd61000894801e08102fd00265880440ab590001c080a49b000af88048,
  0x800bf50018ec80121a152000d211036c0064080667d000864800208345000183f6ac00054080011902bb5880ca080051702100c80dad20a1002d07c4f30007c3f47280006458604002008002f56bbb74800c0800f17114d3c801e08001c9080055101a049001c024ea0001e18089400540800a3d18bea480120800eb9015198852a035d94002207a4c001080802e1902af908002080105100199c8028482cc40072586098003e093a32f00001480120802335004328806405d0f0005008045d901a350808206591c003c08b376b000024800c08005c90704f480023a5998001c0803bcb00d7a080140bd8a80012080363103c25c8024080ca25000934803c08007b505cc54832417c32c004c08c304064412f394003408088ed0017ac800e148ce8001e39c1c40024080005308000e510aeb500a01de9bc0032580000277db48c04e04e9dc0004,
  0x5a7ef4003c0814aa9000e748190080199700119483a408052db00065c82dc063b5c000a0873c55000048804a08010b100cb9c80e8080010d013344800208494c9000290807808025f708c2c0803021c6e0003c3ce948000408011d70f312080125aa614001e08242cb000300819808008bd067c5080500833a570007d080160800427080048b004b85004208000fb0800101092581002c08007d3152858801c03f3900032092e999000014803a126168000208000a7026ffc80b2081c46f000210800e0812e390013dc804208029f30b88708108672100012c08001df50eb58862e0802a6d04361480382e2304002a080010f05f198802e0665ac000602eaa000140713d8001c1443c0001208003f15e21bc803c70a9040032100000b155cc080280800c7305d930802a0b067c00b60800ddb066650803a0800ed52aa70480a8080035f01f7ac809e08002410d073080482a562000a208abb4500001c806028016c000c,
  0x1f3d4c003802636c009008008ad01dffc80220800313008910802a02ea94001e081d20f000a80801a48f364004608000a308007550297c1005c080085d018bd8808a97976c001e03f77800120bcc84002a0800083080033704c7c1009405b00800aed2c8040150080c0b50007a480b608433db0000508012080fa07002c84800675758000180801763006e308016c75eac001845db5400a808047290116dc80b60bf0c802381705c80066536dcc001a08010f11b104880820801a350654b480cc0800fd9001d3480140cde0400f60a6dd8003c6d1d2000d00c840001f40673880016080076115c2dc805408306cb000084815c08557e300006c804e6e37f0004a0812a5b00073480180801e1700624480240f237400420713e00016083a1350000cc802008032b7001b74800408004fd08006790030b500060808eb10073e0800e0819f7500023c801664f84800aa,
  0x8001850184f080a608041650027fc800e9857c8005a080422300343c800c0d258c0036080009701895080820800c25004a648014ad254401480800287012c5480b008019db007d54836c08007bb026824808808027b3025044800206a5c8000a1f22c4003c2d84fc00b408143fb00024c80300802a650161ac804419c03400222eac88005c0803d79005dd08244664ed80006c0a29c015e0801915001400805808000b309e8b0801803afe00032c45014001c0832437000744800206ff80001c080002f080056508bd59005c758d5000ba1f0544002a08b009b0000288022080f21b003b1c809c080232f000f3c801452dbcc009401f104009803cc9400480801d87005be4807840684c023201af2801140802c4106144080140801d99068308800c080003b1239808012b119e40156080011b11363083de081090d002704804c222a5c002a2511d80012,
  0x8034ff05c9d080187c4280002a080094d17b1f480060800c415620208008080063d10aa70801e0850dd100005c8052080035f7ff8f080fe0668e40118081a85700089481fa0800dab0680b0855e028444000408000df2800a4802413788c00180424bc000204727000520800e57068c9480085e930400160800097080017f036ff140200645d000cc0808675000ec8803cbdcbe001fe02d764004608225730000d8802408000b534e510807e35019c003cbd07a4000e05d7c000420802f27012d54802a0800f5314d0f8803a08008db00201c801e08000e9184ea8800c080184d022b6080420801ec500c7a48014082e76900004c820808011c501d0ac84b00800eb90016ec803808554c002808048a103542480140803f79003ca4808812ce4c0020b9987c00120818683001e288004080003d179820806c0802383000ee880784e076800a827c1080246084cb73000114804401f3240012,
  0x36d8f00098a8310000300804dd7003160805837e1b0016801a2e000c20800a3135a704833608004bd77c470838e0800a7f0371ac80c808007eb1db984803a0480900038080092b00b1208054080316d0023488012ce36b4000a08001b1080083f00c6c1005a1867bc00b608101230003a0803a0800089080009d3c66e500260964a0001e742ff400280e139c00200800ec31d81fc80ae08005e7211918800a07985400620e936000dc0804c4b00040880080802987000a2880340800d1f1ea170803c052fc8009608073e700113481b611fb2002ac0801c2d0110b884be0818edb00032c803c080154100de64802a08000e308000e5581601001c0802203000d0880140803eb90004a0800ad44c9c00320804a8901ebf8808e08002ab08003f500e935000e080175d0062508040080188f0017108090080004f080035b05661100200800755006050806c0803b450006c8802a25eb240006080e1250001b8803602540c0028437eec0036,
  0x941f2900002082883ff5f000de0800a1f04e614804c0b5e3c0012080127d00217880180822cc900037880200802a65003ec8801008000df080023906d6c9002c90f71000221be154007209140cb0000188038084fc75000128808e7becc4001808000a36dc9748012085ff8006c0748b00048157f80000607d6ac000c2694cc00e0080674500110c8054267bb400fc084c96f00010482f2080035f021978801e5c11a4004408072f5004424802a18fe00001208011e7002dbc80b205c7d80012082aa2700075c84c80269ac009e944d28005eb4351c0056ab7ca0007008004eb08b8c080020805e0d001474801c080403f005e2c803c07ff8c00d40b9a6490000048012078440002408023450d31d88018080033d016538802a08100fd00055c80126c4690008408012b5020c78800a021dd400080800a9f002974800a47f550001412b0c8001c,
  0x8032f90008588048080127306547880e00b4d1af000008801c0803607003d808060080010f08001c1142ec101b0080254b00f960803e08013af01a08c81a20855f6d0001e082f012b5c0001e0807a2300209c804623b128000c0835a970002a0801a26c08c0016081f6ab0004808006041bec003c02a7440036082d365000150800628548c00320800517d71a6080600927a000100801e4900ec4080260800b293cc62c80781d209402bc359fdc01e2081118300368880160d1a3c0002d278b800cc080016101c0008042083bc2d0002cc813e062b00038a460f040010082060f000204801e08559eb000270804e0800959014874800608015cd003b5880140b69c00024080b4bf000278801820ee980052c61614000c87645c00d40805d05000e8c800a7232d00014036d280018025498005204142400840814ee50025a4803c080824f0001bc802a08002e30a4d008050,
  0x8000a74f2d28805a08027ef04c5ac8034083cce30003cc81286d8f1c00ae08011ab0032e080b80802351026730817c080305500f99880065b0bc4001808ffdcd00002c802e0800095080010d138ea10006080a5df00594c82e80d908c00c208000c71e24808024080015d00b9088004093cf000540bd04800128a0ffc002006cf04005a0802cdb000790804c082bee3000a6881280804627005b58805e4b264c003c06aac4025409427e100002c81182d18b400600800d034a912480d40801f85006a24804694e9a8001e0f17040038080039713888480880823a40014080796700058480420805cd7000be0822e084e8d70000d48034cf6804005c49385c00660a6508004c08002590e22c0800808052150009d0804008003cb003a5080e60c9ccff000004803a023910003c233a48005033e9d800cc42dcc0019808017ff010790800a080298300b73c80a20b69580018,
  0x80024b008fa4804c03ca8c010e08000890c2010804808293bd000060812802de5000d201e6440088080002f080003d14f7cd019412b4740004080568d02ffc480c0024d440024080327b0067d4800e0835797000058802401ea00005a080386f00085c805e080015b02b710802608a98730000d48030032b5400181d0c8404ec082b35100028480b208080bd004ab8802612643400283f4d640008b927b4004c0801bef011d6c8036080058f005d78812808136f9001088801e019f6c004c9fed54002a05cd90003808200470006a0804808037f700fb9081c6083adad0002dc80780803a1304c1ac80ce080059320325880460801511038c34800801cacc007208022bd000e6880709f3bb800900803bc3004b48816208037490012b480f00800ef901a754829c02687c000c3da1d400100bc25c0032096ec00036080146f0010e4801e080e833000458802a4adebc004e,
  0x62c2b0000c08004691464a8808c0800071080068302e961003c027d780018c730b80046080045d44f634807e084a59d00009081b60800b2911579483fe024898004e084e8ab00003480163cf6c000a408021d7036208803c01fc00000a08362150000548090080132d01641c803006ec1c0054081539100126c803c08547df00024c804408049ab002aa4803006e65400848e403c0048030de4016c27ad64016a080017f08eb2080be081065100038480480806fcb0003cc806008036cd0110c48104080175d01959480605ce1840054034ab400f02b7f6c009a57e1f000ec071428009a1bc53401aa0805e2100bfd0801a080640900032c801206fa7801180257580014749a400030080018d0b3ba0800a02cd6c00440805c2900c7cc800a080149f02a8d080e01d4bf000be5508cc02f402dcb4001a4d9288004e4226d4000c,
  0x8c6b9300003c800e080065b010d00801e644f5c00460cc7980092080091d018254802208016f70295508140039bf003308c2fd0003c07f828001e3c7c4c00160804681002eb08020019e7000042a61c8009608008bf00dc44800614a4500012091824005a080189d004938801409f770b000010800608005a71793cc80d86b822c001808969f700007480a208280130000a0807c455c880050669448000a06d0d4004208000c1a68ab080360800b1501848c805a08022a30027f0800611e55400360800d1f001c3880960802969007a048012080037329e128841009a82801f2080266509595c80824ceb400008093e50000408000b504aef880429facec00329a99c000e21c29fc0062080ae49000628803c0800a130100c0825e0907d0d00001c80107496dc00080bf428b000004802e08005d1d22e9880060fd98c0006080095f55c2608048,
  0x8000b50d8c0080d8080006d0e55f081bc080018d033d088008147c8800120284b4001003252c0042080001d08001cd0d7a01009e0801bbf02cecc800c080c98f00904c803609554000400804ea10093c0802a085e65b00003c800e080421900db7080060801181006784800a1311900032080dcf90002e4802a136328001238babc008208001c1da8950808ccc224800360800b29005c5480460800d2d008c40813250c2ec002a080b6590001c880800801ae3032f78817208e0bc01f41bc5ec00d20c1ef8008a052cfc005a091099900001080e8620e8001e8654670006418c048003610b36c0020080277f0041bc801805e60c002e88b33000300822dc50010b080780800c253d7e208098c595700004583878002a07b87c004a1be9c00186080094d01c7e4800a08005a70ae66080a8043050002a0802ccb0092ac80c2109448026e,
  0x80029502f0b88038080f233000ab880580802ce1025158804e1300ec002c088a14000a082b1f50000908038080325d00b2c08040080067f007140802687b7bc00e20803fad020430809c03655800300840a53000228808016afa8005808007bb18f288850c080154300b450829819f4a00056080013d1409248030080134902e9c4805e080163301cd88803c083d47b00042080060806065004a9480360800f4758a56880086a30880018058c58000403bca0000e4d38e400284ed05c000c10000173efe5c804a080c0d90074f880222dc834002004712c002e0800fad005a7880181c37580030035e68003e080028308f7c48036080028d0185f080d206797c00060801517017f8080721b0a54003608001fd703210804602d36c0048ccf4ec004e02bc68036201cf4c004076dde4004e08000a3057828808408066890017108038080040f005f208310,
  0x1764b400f0080259d103a1c8050080f7e7000b24805408001f3080026902e27d0028100000708000e3b58295004a4268e0004e0808329002224808e1c8ca8006c080134f03b1f0803008c4705000090802a0801d39005fdc80a403ba440004036b04069c038b44001213d550001409be6b30000088054080de610001a0806c06b0080018067768004e08002773cce8c811e025200003c080a3210022688084080004708004550f708100140b98e800960800059034e04807c08043f9000c3c801a08000c7062200805a08000fb04342c8016349560000208017bf0604cc801c080010d12c96c806e080016100b0088010082707d0003d88006080157d037494801e080035fa4c8e080120e702400ba0807597000c78808c0369b00018080006739cac08222081140b000434808e0803b450005a0800811de9003ea080016189112480ae01a7e0011e08188750013748002080010d019de0808a08037f3029734800c0801cf90008cc802e,
  0x8006d943a80081c009bb8001b8081f13b0000b08048b96680003408066b9002ec8800c08011470a8000800620808c01e008002a103a85480844311b403c208001c16576c8802408196430000a080180802fd100751080181b910000040d03f8006e08005fb00e0fc806c0807897000b54800a0805213023cd08012372fcc005a0804d95000cd8800c0c33c0003e0801b9d02e9ac803c05ac14011e2550f000fe0808d3700049480161143a8012808022db0007a880de08001cd015b3c804e08002d7039940800408092c300eb38805408024671181d0805402d8b8014c080017b01eb30809608020c500712480400814c450033b4802c0a286c00285d9e4c02f00803e2f000f7c813e01db60002e556b5400240800f250a25c48006083b5430000f0811c037738006c4f802001f0981000009003d9e000480d5e10002c080191500a94880668098640040,
  0x8000c51a4960830e0b9344006cca4b6c00360800af33cb6008040080464300be8080140238a800820807e79011a0c80ce8a75e800ee5a94bc001a080ad5d0015f8801e0bcac87000004808403d75c003426f604007405d3640136b615580032080b9470015c482282ad1a400220344d0008608020e3000e5c800a0801499029af0802a0832c890000b4800c08007f701356c800c080023902265c8060036984007a08239590000b8804201d28400343b667c001403a82c007c08000ef0315e480420801de1020e68827e080065b0025048004081666d000eac80020745c000ba04928c001e22ea70008a0c589b1000004807289a8a8004e0800bc300ae4c806408003ad00954c8014cf1f3400220800295016ab8804e96da1c00f20a3414f000008819808002510086c8810c08000e504b7808002af6ce400c608ae101000050801c21f3a8005c,
  0x36acc0010080188500e6c48086091ab0003c080011b0800409014729007c0800139014d60808c0808b1300233882fa0eb70c0082023f70001e0808d5f00042c801e01cd580030809da80012080b13100756c805a0804a8101c7a0805408007450fda58806e08001f30159bc801c0800511bcbb6c800c0808759002784800676ae80008a080946700330c80b00801f010140e4811e08000a3080010d027511017009275ad000010800c080279d00bab8803408005d5892950804417d38800302694e8002a0822021000ba4803408183a90015fc80b43b9a6c0006080e22b0001c8807809927070000188060080bd8f0006488042b3d4a4000c06aa34000808c10400220e24e800ae666d5c00907edb840134ac097c007608c103700001880060256a4006203e458000c08007f700bb008154080458f00ea4880ba0313bc005a0c8730000805222000cc08647510001288094,
  0x1729cc008e08007c30ade08801e17729400120807d59000948809202fc3c006417f61c0198065a2401d6080002965ee40833a08009eb03be748218080069d00e7dc8072080006b0416c8801805c128002408058ff02e34080f407baf80008080027702e748801202905c002ebc8b78001a0856e1b0000648036080043f04c1c8800408003e565e0e080060800b5d7f872c802408001b70617c4803e256310004c06b86800240800455214a70803c08001c1080036d00f0d9003c11cb8000060805d5b000a8c817008c875900001c80c40aa124009208009fd1330a880d6080cd1500831c800ed2fee0007008006b9aa6f40814415aae8018e27834403120800347080058f00a3b900840d6d30004608006cd00c06c80a2080a4ff005ca0801a038a8c001005811c0050096e3df00002c803a35bab800847c2690008c0909c8003c0801cb70a9960801c5465b80056,
  0x801aad009f9c80de04a47800a805ad98000c08047c3005130802a0dde7401700801b310f7c0c81f6060b70029c561718002a0807cf700586c801801dc6c004c0f4df4003c082bd8900017480424cd100000c08436d5000108800203ea74001208ee669000040800a0ea87c0024080c145001e6c801a295ff0004ca54b78002c0802d1d0073c08012053dc4001202460800340800b2302f3d0804208642e500002480e00804091002eac80e20800223024ca8801a08013ff014a7c803c91d36c00948cf1b4004e1aaf1800543990f001be080015b080017f018ac50054092074005e057cf000b42e46e8028406706000581800005cd1010808c102e0800040957f0002408b539100007880140800089080035501bee1001e6b506c000c0800b8923f95c809408190210000b480d405fe6c002e4ec420005a01aea40014,
  0x88ee8019208952d90000648030263cec007c330b7c00120800035080009d0e71f90054080ebd5004440803809d5d0005a53d07c002a4bf7d8004604670400840334d4004e080481d001c08806008c4c4f0000188056055d54002408005cf028064800a0800c5f013830801e2f358c0066080179f0015d880de08c06f50000548042080009508000c101a299002008038b70307e880a802fa580022144e040030080002f08005fb084f8500de08003e50544388012082a677000444810a0397a0018c7ee8a801f2066c5c001c0800935006f54801206d2a8002a0800b1b0139d4802a080c3cb004fe0805630085c00de08001b105016881181063c8002c1030d00028083522b0000608012080a231000dbc8006033e1000060759b4000671d6a800320803055007904805e0800047042fa882ba08052930064ac80060800fb5001048802454dc700028086464b0000608006,
  0x80044f00c628803c8497600036036e9c008801ee34034254462002b839e6100038080001108000bf1ce1c100180804be9000d108040080009d080013d027e11003e67e79c001e0800b0301a158803a3826d400b603e698001c0800eef36684080e0080055d0d078080060b870ad00000480061389380010086538000e0800d8745b824801805ec3c003c090f19b00001c80100239ac000808003a911fa74802a080029304c300825c241e78003c08043690023d0800c0237a800020827b290001e480c60a6d3800b8080010f04cb48813408023c5000ad0812408005030118f8800e2f2ea4000c0800167034b5c808208210670000f0800e08066890081ac80e4088e2c038a09fb1cd000008800622cb7c00100800265080034702259d001e6a1fd0002a021774006609f090001808981af000060804808001df137310804808007e149230080060850c6900006c800e071d3803a8,
  0x80099b83a094801e1bf23000340802f2700052881160d162c01aa0849b5300005880f00b0896b000008813208098a70003ac804660bd7800200802a5f052ca8805808006471b4158801208335ab00005480600802ab900690c804e694c38001a0dd2b4003408001fd00e40c802008301ed0003c480a009d456900000c803e0807e2b000c70816859036000102000005d7dd80800c0807361000c4880122dae9c00fc0c6b94004e080545f017430804879596000146122f800340800e3b0210f080260802da1000e4480be0805bfd009eb88042080008302b404800e6e442801ae0801163004a948012080004f18b2f880480801345064c98805c082ee85000520814826a5d00132080e2430000fc813a0c635800ac08000bf08001990f6ba10008080197906adf080a2081d8610016f4800605bf40005a13110400961c4da00070080011b036a8080300815e590005a080de0808f69009b048138080477101299c806e,
  0x1784d800481a235800600800649002af8801208008db018cac802a371d1000702052f0000c8ec33800060800115089ae4808409ccab700000c801208024d90963c080500285a000720800955271904806c080022d08004cd006615021c0b735e900000485dc0801051016eec800a0801f910125a0800c0bec380006a0332c00a4510a4c006a27cae0000eb053cc00be0800de5383208801a05413c004608026f5000ac8805455d2e0003c0800d0f003168804a08047a501195c806608017f300ca58801e08087c00340ff39c00080803a31069ba480340ddcdc002406753c007a081533b001a90800a36c5f4003c02565c00c008028ed0dcbb480ba081396f00171081384c2480000808001d3010f70804608036e3021744806e4cb6380040082782f0002e8813414c62000040c8da8007208000c7b0b89c82c0036ab4000a080046300d860801a,
  0x2903800de0371cc003c1eca1c003608007570108c8818a080049d017c4c802004eaac00a80c31015000004813008003714e4644800208008ef2e780080280800b1504011080d83eb20002d8065dd0015073ec5001140806c5b00863880700803455005cb881a0047588002a080773500088480ca062b80000c041d180008037a4800160800925011ed4801a024838000a080011b01de5c804e1000251025668818603c0fc000cd767fc0032080024100ab40807207df5c0010080018d080036d02c9ad0036080042500d770801e246a5c03b007f5a4004601f968002402cca0001e4e6654004a0f295000364577ec002a08057a10013f0800a348e1c01b8263f3c01a26a6188004e08012290409d480cc098ea2900002480d80803daf003bc480020806a3d000620802a0db6d4001c08000a308002b302d96d003e05cac80030,
  0x814e0d000230800a08008ad00a35c801e767a00002a0c7fd4009208005090551388070080094f44446882000977d803f00801d95004c1881e408008590ea000803008001b708002cf03042100200800cc7035420802410000496e2508810e6ea794000a0306d80030080340101bd68806e08004e1110f74800a0801ead00f13880020806f3d000cbc803a0800ed52b0e60800c0800b47001428801e67f4940002080166d007bb8801c0874b0006e08000e9080013901a375002203a350007408008c300b5b880120801025002f24803c080020b007f54805208451c700043881f2034974018c08007cf00cc6c80720852831000318806008036ad000c7880260fbce400a235520800280ac9f8037a0ac394003c080359900104c8030c326cc001202c498000408000c708002411692f10038a82e60003c09314800720fd7740060126e0c00160240a8002401adf0000c8724180008,
  0x8011451b7320801e080e09f0007ec8026027898000607170401083f4304003a602c2800541535a0000e47ddb40022020a0000080800427080055d0052310028059e20007a04bd9c00121b4c48000ccb5b7000060802f270004e480d60328680024907ad000140240f8006408001cd152580804a080cbc3000454806c0800e35002bfc804e1918b80024080dee300077080ee0804ac301491c809208064a30006108016080003d03a23cc00c080025901104c800610bd20003652b60c003ca726bc006208007db0444088360080fe57005ab881b6080dd150002ec824608014e70c9080803a08012cd07c4f4801a06893800100800bb9030258806c08062210003608008137f9000365a101c00b8080c22f000edc803c08006832916e4813a0805e730036c880b408000f12ca9a08010080040f08004ff00d6810054ce2698001e15b6dc000608003134ae9508020,
  0x20bb0014008002e328de708220080a6e7000990804e09be74007208068170006f0808a04682400380801cf90012c480162b74600014080210d00f66880300761a8001e29929c0004080044f72e244808c0802681000a0c803a080207702b9f88050029e7800dc080011508ddb080e621b5c4001808006d90926d480600801b8300b82480ac08000656e89d480f09b1bf4027809f7ac002409585a30000148046086a0eb0000788140080014b08234881ae0800aab00b4b48032347ee801a80800371051648800e5b853c0042648518004c16dcd0003c5c2f38001208000710499a480380800455db71148076080468d018d68804254f30c000e04c988000c21b000013e081d5270012f4800608001bb4836f880101f615800800811827000698803c01bc2000060dedac00700800a7b00d23c80260800565045568802808021590c583880fc085512d0001e08720,
  0x802e1f0528008030155ee000540331c80002080085900f4048054044d140018a5ad6c004208049e100446880048d4d100002843274004c0806187024dec808c08079250001f4801808004a95cd4e4802e08006490ece508068c3c98000100804f7b004ce0801403ba38001c0802b27001200802c01d24800ac081b4f1001830801e081e61f0000cc803050a5c4024e08001eb7864b882aa08f5fed0000248212095e60037686b5b4002608da19d0000388028917da8005c5b4320003c112da80022069ffc001e080cbe9003a3880140908aaf000040800a080775900e64c8024080616f00954c800c11d5c4000601c740006e080b91d00302c800a0929e4b000030800c3c7f080032080585b00274c800c0813c0f00063480fa08006a33cd57881ca08007eb06d40c805a406000006608011450034248196732078015808009fd01cce880100800f47009a6880b4,
  0x41b29400247207ac00880b2224000e1e9ae8003c24e660004c080004f08001f7097ed9001e0800595761fac801208e188001a080b0150008b4800c36a7cc000a08004271f9b1880180800239463b18806c1d310000380b8b100016a2e5a401ce0419b8010a1078dc020208001253b6df0845e0801acf00b20c80de0800595037918804208135e9001b2c802454a5ac0028080bb9100237c8036080ba6100255080b00803d33000530802e01e0b400020801475004cd0800a08080f50003b4801e78fc6000062aff54005086667400040805341004044801408079ab002d7c8030080166f019e4c8076080100f029e988068d35aa8002e8f99940042080243d009be880560801fe70006f4803a082136b000108804a0cfd0c0066117e08011808b7bdb0000a880c60803d2d00042c812e10b6d000e41ed678059e09a8e400260ab1600070,
  0x30a30c002208002090974b880240e778000202b08400058034a70000c08006116ab828802c080006502b720800a0811b81001fd4801e09edf0001a6c8914003c0809f2300d534807202b94001aa080490d001144800408008e11d553c805415321c001808004bd020b44804e0811e5d0000f0800c724248029c1ed8e003e8080052f004fb080b4d536a80002389a9400421e93200060051a600028080006746f950801e08099f100786c801e0800acf50c6888012977f4c00920805c09001df080100c3cf000180fd7400048059b50002c080089f009568801e0802f6f0024148018067d44000c0800977001b94802a1730800064910d88014078a328015a1d625c018608005ab1c0c68814c08000e30c2f60831e0800773003704816c6cd56c004411eb94000c08f56e700005c8034081743700108c8042080071f0279c0807a,
  0x801709002acc806009474c0018080484700093c801e681a20000c08182ed0007f88048505728004e081b9dd0000b4805a08002ef05e4e8804a08022730664ac800408009775d1b9c800e09105cf0000108030819bb0003008003fd2c01d080180fc380002e084ce4005409565fb0000248114b2101c042e037058000a0a7e44021e080017502b9a8812c080010f2b4ad08034082b9690001f881400f5c98000601f0b40018081d869000d3c801c080011501f11c8002080403f00c25080a8080035f00abe08028080254f013470802c021838002e0d1de4002a08005d50032e880120f8c6400901ec5f4000608002e70138a88054c55590006e08025070057ac804697c1e8012c152790015221d45c001c08001af74304c80680226f4004c080002f08003df18360d0026080f2b9000100834008000fb029b80813a0801ecb1004bc807607782001040800709916a488006,
  0x805b25001558800c1d77d0006408002f50480788026080036d21cd9c8010033b34001a0800119074828801c08003a100423080122a24fc002c0f32ec00ae08043bd048da88034301830004408a9e23000068804808079690022d88046080429100111c81e23fda48046027a8180044035fc0004e081abe5000314800a10df70003ed332a40138081a5a50000ac800a81b6d0004e08002690125ac803e08050770066b880120802a4f000884803408024d910f6ec8098b4db5c002208179fb0005b880c808024b504b128801e09d85c002e3a20900096080286705787c80386c0c1400f07b631c003408054410036cc8006080029500ab6080660800a1f0dc53c80120825c4b00015080020291bc062e90c6f0001a07aee400f4099114003812e674003408001fd03d19480021102e80034086f56f000150804208008270157d48020168e3c0010,
  0x7953c000825b95c00840810bb30002a4809a155a6000c80595f00046044eec06f018d0a400cc0806fe3002cdc806820668c000602dd90001e10169c001608011c50260e8803208001fd0800679007d3d00363e8d18001c0801723050e8080440803167013d08807673416c00b6080a2bb000be080481b06b0002a0800427003ea4801003b754002008847f9000094803c53c96c002a123830001808029ed0717208018147bb00030080187f0091f0801e073b2c003a1331a0000c0800b1b06e898802685557400ca08016b513c338832c0800b110237b082daa2602401beabb4a0004608007eb096b4c800c080025915ec94806e08022910678e0804808013d5001490804c33a93800b0080017b065288807c080006108000b32ffca1000c080f0670043f88012058f14004a0804b13000470807e0ad12c000c080055d006554801ece0680000c,
  0x800a99022dcc80be080c9d9002fa080560de814006c0800fbb001ae480180802bfd0032fc81ba081dcc500013882900800851001f1880720818af90004e4803c96a864006a08000251105088018080116300b86880186eb788005c0801a210ed0d08034080032b153fa8805003890800060800d0f005c54800c04df6c0082133620000808024f5017f30804008882a300003080a20800511008244802c08152c00a61cd62801e601b51c06540800b8d004ac480b40800ed10ab05480140b6d14001608009a90aa298800608016eb02fdfc80200800eb9004574802a094ae87000038802a1e2dec005e08002e7608f28809690cc54001a057778004024ec8800142171c00048080f8b7000370800a2ce6ec000e08196d5000f80801836b570002808000950800107063001000e080095f288d0c80a20800df33cad6080780805461001210801e043ab4003605b858000c08002590737308022,
  0x8dbb3f00001480469bd138004e01f50c000604c110000e0a07d400c0082387b0002e4800a08009c70030c0803608005e708006ad00456d0012044fd000260233fc000a080009508000fb67e03100a4851548002e21717c008c080b6a5003afc800a08002bd11c100804808071fb000630804210e7a4009c080067902c2d4801a08001cd44d6808030080238f02d3e08040026e20004810a610003c0803923000c4880420815f6b00021c80d4080074f09dcac80c403585c00c20291e000b408410fb00003880fc080026b0bec008064081bd9d0010088026b489cc003c0804b31001994810e07754802fe0b6c0400546339e400441104f4000a3c22380084629550002a1181ac004e08000ad6c29a08038612df0000608001b70175dc802e080007f021228800c0807f3d0006f080cebfb8d400480904ac002808038e100819c8066187d580386,
  0x1870a401262bc4b800780807de900343883f6069d440038a5259c0024080b4dd00017c80720800b65195880806a08197870007448116271a8000a201e17c000c0800c77004a6c80120800925002300800a08094e1000654801408000bf09257c80b2081483100012080aa0800bcf04e6dc813824d2f4000a0800e7101c188801e0c4be40008080125f001ffc80ea0808bfd0003c8802a197f54019008002f500f51c8038080035b087514803408000fb080011b027bc5000817aa0c001608001f7248b20801250132400c8082c5cf0004c4828c08204070000fc803808024dd02e22c80280801faf02f31c80382b94e40040030234000608001fd104958800808034f1007478806608001f3023a1c804008022a301260c808608005e702f6508276161bb4003a11d0f000c6080fb7d001d7c808c7fc07c006a0b1d08003c08000df08001070cb9a1003609476d700000c808c88fa740492080259d004348802a,
  0x7e950000a08008f95ea40c800e14b660003602e54400180802ccf000fa4801c080001f08000efd20b7d0036080ded70034e0818215d4fc0016a795b0003e902fe4024cb881cc0016046a1000125c5d1c00480800cbb008334801a91eb78002808008f500c55881c208019fd02277c8032080045d0527b0806408005db041d48806e06a52c00521447f802540825b9b00016082ac1441d8016e0bb5807000004801e0801c19002b90803c08009c7162bf8800ac54084002a26dbd0003022f7d0007e05d414001ec3d398009208f6a73000014800c0800c61019e5c805a0804c73000458808e08006d30faefc808a0800bcb00400880480801b4f0d9de8801a03406c0034150744005a0762d8006208007739f66f4807c097050d00000c8054097109100002480140856f7b00004c808e0800e2f0068108018087060003808051df0025308070080d6a500015080c6,
  0x808261010cc8801e0d5d14001e0800e95002910803e08063e900b23c801e08022390c8a9880360801a2f0a49b480220803b71001368805010000bf03f038802808005654080d8801a0803b2301bca4804608002f97cac888042080317300a98c8024047e14004830dc44018603afb004160bb194d000004802a0863a0700005084d80803d37045d80800e080b263000af4802216992000200800935011c60802a4274140012097928004008010bb06a548801e08a9c5d000054800e08231d3000070801e08b76c001608b9a7f000078802a0397a400025cca500064080101f006ee8803808021fb0126388082023ab4002a708fc0006e082cdf50002a4802eae1b7802d60ee6bc0026080006d26b4f0802a0baab4005a0801d0905054880280338b800180800c5f012558801814b5a80008126538001e45fd6c0036288760009619f27406ca08013371ec2a08008,
  0x8001a308d198806008000651211e880620ae094004808042dd00c464801e084148b0000688064080026923e8f0800e080c4f700014c80360c5708000aaae734000223741000e4080016f031778804c080077907d5b080aa0a886c04f6080169701a5b08020080374902927080180800f6b35284080b20803383081fcc809e080018d2531e08004124128005a080124100233480421e0960004408005bf2eb278800690f4040022127d28002c080fd55002c3080061afdf4000a08005cb024c90803809160530000208024080c4730057f8801e0813633000e748022080157f082e7880140813c750031308010080139f29b710803208004cf039d3c805a0827d390001b88028083658014c0800d790245b0812a08656ed0000b4824208039bf0036e8833a068874030c4aea7c00260800409052d608012080033d051fa48072b309c8000608006f1018d1c800ac366a8001239732c000e080cb05000cc88028,
  0x80004f080006d063ce101180800d2b03417080025884c4001007aebc001808004cf01b6b4805a6640f8003227820400580804c93000f3c80503f68e4009a04440001220804c55029294838a0852c80030088f58002818ee38005a0886b3100011480487196ac011a08002d70d0c808098221fb000760a4ba400563b2d6800700800727ba9438803e2ae44c001e12c520000c029fd8009608d11a700001c810e09c440018674c72c0060080183b00f6a4800a0800347005460807a08000f10106cc801c08006d300927c8030080f3d700084c8024080052700c30c809e0811c770001d080d84bed2000280800b6501b510802a0800ceb0dc26c800e031d20007608056ad000354802a206b20047c0a2e48006a080a1c3005c34803c46d9f400320816d7100017880d67730c4000c08005d10236ac805408001bb08001df09084d01b01ed7640012,
  0x80043f004d7080b401a9b800080309b8003c05c6600070080240500084080080380b0004c01eb580234080005902bb90803ca152a8004808018b30f46688014080013908002e708720100cc01c558004208008a509d9b4818610580800120803623002f2c803a0800d87005640802a080cdc10025d4804e08000b508000df042db100d208000c708002e306d345010e03f1b0003208066e300305c801608075b9015f00800c12571800bc080c64100097080961518ac00b410d89c02da08003a14789088092080876b00072480160801231009df8800808020ed003448802e043e84003208019ab00170880400800a131fc5a8816803acf80212035d1c0010080a87d00033c809012e3f40038081c9c90017ec809450d7d40056085e8eb00025080640800c890e61a8801808095e9000dc880662c99f40050080222101777c8006180000b488e60c040080017b08006c50095a10074184fe8017aa64c2c0192,
  0x1ccf800620a6e3400420800e8f06c230801016eed0003c08005db145308802c2b07c00046027774003c10866c0074080047f08007eb0037050012080042d5709b08070080e6c5003ff08024021f48005a080017fc2112c8086bd15f8011e08011150030848206057880010608140330001a4815601d23802c40c684000c00800cb95e6a40802a71520c00380800e2f23b694804e0dcde0000601af3c003c1a63fc005a96d92800301a8c4800160800abd00228c8014022fdc0036080139f09a4a8802208070ed000204800c0803bcb010f5c806208010a500279880ca0804faf012f9c82180802ba903019c816809658ef00001480d0081082f002b8c802a4c5ea0000e0866e4d0000f4800a05a51001760800fa10d7cec802e0800eb9002bf88038081862500011880340803a6d002d308050080006d080007f046a3100e45f7d7802a6058e6400520800f3104d5088054,
  0x803071002af0802423d288003204832c001e5ac3f800061c0384001c90ad64001e0812fcd001ed8801408008bf006be0803c5689b800109e47f80068036c08008a287f44013e0846efd0001e881f0080089f0c0588861208018fd017f7c80540829f110002048014210134002e08011394127e8801a25b2fc00240f3b9c000c030ae400280fcd2c000c89f1cc0012257b38001a3f69f40004080036d080038b014035007e0800137b770e08050036bc0003c0a51e9100000880ca560d9c0008bc416c00a208000110ffaa080180813537000610801208004a3455314801208001e70216388030328618000a080051500eafc808c080616f000cec801608025cf0ad7f081ee05f624004e0741e8074e080b5ff0002dc80061acdf00048080002571d1808020080254f00c2c08034054dc80056083bf750000dc801c0842e090001d4807e,
  0x18fb30003c0831ead000058804604ee0402a80801357006724804202d8980198080062b0195e8807205cb3c040e526d180070080148d000af880125bdc04004e0ae07800423ec904005413506c002c0bcc22d000004803a080010f353e50800208072770014cc8058848064003032b4ac00060800137209bb080141cb2a800180ce228007c08007c300cea08026080179f1154cc800a1392000050080152b015c208022080358f01a0dc807207e5e80020a6c9a8012408014a10676508008080079f003b60808e31e414007425c49c0028080114700323480020801709003db88028095178002a0803eef000a2c8048080062f079bb4816e0801ee319516887d4080ad5d001a10801a08003c7108de4802ab48698000608044530072ac804c08003f5006f0c80800801bf700c14c8030128054000a080103f0019508032098224001c1bf6b40072,
  0x91d46700003c800e0830871000130803c2b3ac8005408003b908009eb003e91003602e8a400a20800133025ea080ee092979f00000c81f208004cd012de0815c0800fa300172880066c7d4c0038080a98b0063c4803608be2f10000408078965d500030081de1f0000b0803c048e08001c655a400044208b98008408001a308001bb112791004e07d234026e38614800845fdf300008a78fa00030080f80b00484080ac0801795252df8820a08007270153cc82dc08017e1275724804a08231a30004a88042091ed4005a08008bd002270804cbcce38009801c3d8001e0800af1084884800c05a7b4000408006b901c7c480d20f5a48000c07a0d0005a0800d6906bdb480320204b8003c08005ad03c0a0801203fd6c0022092f28000c0397200068b15c9000780717e0003c080010d0768c8803c0800641878fb080284499a000320800257041d148006,
  0x4dcbc0054113c2c043801ccc40010080083f048324803201d260000a080187100225c801214d6a8001e09874c900000c8050066ba4003003c62c0016274440004810000657616d08012080152b0049a480fc22fb54003208174070019708006043454002a61451000ca083a6210003e48222aec5b80228033ca8004e,
]

theorem S0 : RSFrame.seg 52065174000000 52065174997250 0x410400000110500114000514500000514510114410114104000414510014410104104000504114004014514104400504014110004510000410414510114404110100110414514114410014500510114514110410004504510504500110414404504510400010110004414504510100114110414514000500110514110414514500400114410104014400504110514414004414541144110515154455555155415555555555555555555555551551555155555515555515554555514555555551555555555555555554551555555155555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555515555555551555555555555555555555555555555455555555555551555555555554555551555555555555555555555555555455555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065173991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52065174000000 52065175000000 52065174997250 0x410400000110500114000514500000514510114410114104000414510014410104104000504114004014514104400504014110004510000410414510114404110100110414514114410014500510114514110410004504510504500110414404504510400010110004414504510100114110414514000500110514110414514500400114410104014400504110514414004414541144110515154455555155415555555555555555555555551551555155555515555515554555514555555551555555555555555554551555555155555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555515555555551555555555555555555555555555555455555555555551555555555554555551555555555555555555555555555455555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065174 * 1000000 ≤ n → n < 52065175 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065174000000 52065173991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065174 <= b) (hhi : b < 52065175) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065174 52065175 RSData.cov b hb hlo hhi
