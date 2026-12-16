-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999721
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:59.298571+00:00
-- url     : https://prove2.me/submissions/fb64d171-341d-4b75-b2d2-24473dbf88b9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999721. Every even n in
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
  0x803599016ef4801e08002f9d101c8803c297610001808c638f000020804004b2a0008608209290001fc826e0802b13091bd88008587af8004208001393106e4811a08006f737703080a81ad0a0000a05147400aa08010a3000ea880640803b5900dcb0802c12dca800b2080d1030004ec800c0801669083f648030a9f2cc000e0843bb50003e0803a30122400060805e210026a0803608002e7331d1c8006080017b00a5a8801808018b90019388080080001d080016710f749024c0397a00228027b5002ca08e72c00900de5ec005408009350043ac802e05cbc800020802d49001964803a181860002a08060370013ec80320804219036bc88078080392f01713880700803af3001758801a24e264000a30a65000500493700064080139f0028388066086492b00012c80121e6be8002a1e846c0018080134905268c80620803f4100caf08028080026900b520803008000a3080010d5a30c11564,
  0x64e924007408062dd007b8c800610a2c0002234bef4005a0888c4f0000488078080001d2fd9a88072080002b079bcc8032080078d007150813202bb34012c0817c1500027484b0080dfc700533c80462371f8002c23b19000180808c5d0011208070080f925005100801208024b500110480121d67a8003008009ad0603a8802408005e72e575080b008000d3bc5b10801c08000950800115106759002a080210d09252c803003135c0014b5dddc00100232140060080025705e95c8008080a75700093480a25ecd3800a008000710421088084080215f10c6208030081411f0030c080620804bdf005084801e0800ceb2c39c0807e0800b6f0018448088330c0c022a203f200150042a400058125c10008408222cd000168800c0a7370021c132138000601c89c0002132248004e0501c4002ecf76b00204409ea801940eab80004c0245b80032,
  0x8018c70023c4801a7496180016080012503ccfc800608ea3f5000030800e080151103fa94804c081d2010000e4803212f1b80070419358000e1f9e64004c0804b490178a4803e025c5800a8080002908002412ba18900ca06696c01520809f8f00140080300d3520007e89062c00c412f084008c0801537222824809a08007550050708008080195b07d0c0800a759534000c0802ac503221480120800df30034b0802608145bd00107c80040649bc009c07d51401a6080598900038884bc08036af0400a0807c08042dd002da880380801b55000c38809c08026c300118080181c65d000640800251080032b02455900080809c2b00d9d8802a16defc006a08008db0ba9f0800c08004c10148f8808a08032ad0042cc80a20800209a230608048080074f00bb50806c21e0e80056080244d003d3c804c3e706c00a8081f10f0000cc803030ac14004a5064b000121a1484000a080017b05dd388042,
  0x1076dc0032080008309fa28803a0cf594008c080211302e7fc817208004cd08004fd006109003021d21800f033d48800320800971002cbc8070080229f00227480f809fa940246a9a8a8024408004c70136508014936f9801081f214800c6206be4003c080d4dd00030480340800a1300264c801e08031390293d0801a0801e07000adc800c08001f70b2c0c8046089b08001a08034af0068d480ba08043a903acd0801c7f54c8006c2709c0001408007610151588076080025f00717c8042094cf8001401c280005808010a3002e5080240800c41008b9880782defb8000608003f1308ab48014084e9dd0002a4803a08004491ada50811a080586d00618c806008887530000b484d003cf1c00ca08001516bf7a880b00e850800540801aff000a4080060800e0905bf04807808028bb0025e4801808017e10811c4805a08001a30277a080041925e80146081387f0000c480d6080017f08002330874e10042,
  0x8054350106a4804401dbb4000c08f974002e503e680042c23e44000e055d38009c0b2210027408159ad0001c8811a2dc7d40006080018d0a6f68801e0f963c0014080045508007f7004c55000a038310001233fccc001408adae500009480060800d2d003ed8806c2ae7400094080341301b0a880540801ebb004890808608239e90000c4803642f77803720814f1500020c802e080097702bdb8800c080263b04afa08038080135700697080fa38f2a4015801eefc01c817260c000c135844001e0800dff09c56880ac1d0850004e0858a3500003c80140321a40016080005308000df2ba0a10008080c0650014f0800a39b37c00325a3cc80034d8c5100012509b140080023d4c00060800329056fc0804008002ef349440803608006d9408da480080805b1f00305c8076080142f00e20880b609cd2400040a617c001a080011905ba908052,
  0x308400048424c50001e0802a8b0b819480ce0836bab00012880a008012b3307f388060080c71b0033d8803c0801e2b00792081d608002a10483f48004070f2c001a0800713006008800609558f90000148012040ce800c4105e4000da03c1dc03660800d6900c74080849b5cd800be1495a4004e1613a000660582e40032080076d808b10806007d8700058080073700dc808006080032900c99c801a028dc0000a08002d701e3fc804808018b301c6d4807e0805957001da0809077e080007e0800ae50037a4803e081895f0002f880cc08b14550000b0805a0814c9b000dcc803c08011a1063bfc801c08005bf37473c8066089988d0000c080500800f25037360803a0803029005724802608018f5034c6080a0080006b1559a08030080789500fe40804808018710013b080ea08018c1043f2c808c0bad3e3000004800a01a5b000620807b01000cac84d80d407c001e65a600002a10763400e4,
  0x20fb04009a03204000d804f1700270151f5000240348a800f0d5ca38001a02665c004c2cf40c0062181dd8006602dcbc002a063c88001c0800d3d4d03a080200800511003e20801e08036ad0005fc8012082f731000500802802e770012e3a21c402b0028b54002a08000f131bde080122b974c017c01afa400526a97a000420800e9500a704801a08005e7005a68805a229b2c009608000e9080020b09c099006c0807ead0003d0800a080096b002bec806c0800859a0404c802a6bbad00138080040700fcc0801a35f87c00ca08000650320b880921d3714003608001b10b47b880480800e750f14a88046080052fa13eec80800800359121b4c828608005cb0663c08236034aa40046745128007808004c7003e28802608005a7a5473c807e08002cf0431908070026bb0002c9b7d5800180bdc08002831ea68000c,
  0xce03d000260804c33001c7c812a08000a70800199024bd1010408012310055288076c6f954002a0e1ac8003048c408000e0807e41002ccc8060082a17b0000c4808e33a590007a080d1c001e032260004206db4400ca01a298000808077e9000c88801009817290000188072080011900cfb480b40806ac100089487220803d73011708803a0800fef064d4c80200800269025e5c805a0803be30546e0802408029ab00b1f8802a059474009c19fc540016490020001408002cf028118805208008210034ec8030343884000c082b765000054801208021f112121880269f1964005268a8580084036840001e08030a9029b5c8092058720009c08005d105258880300807b1d00d2b88052080327b000eac800e0802e250041f8811e11802c0056084ee00094080001d182e98800e0800883001b7c804608007e10045f080300dbc90002a03984c00de08001377aa3608176,
  0x504c4001c0244ec00ce48d7b00378080490d000f20806c0800329309b9882d4080b141007aa0806c080125f034c08800c08016ed01407080bc080386f020c788030cdc2880070080739300b5f8801e3bbf7400420800557011ad8800608052c900513c80241d4b4c0062082dd0d0006208018080022d0c4df08030170ed001240802287002bf8802ac07d7c003006918c009601b768001e0800257006d2c80080800617002f44801c080914500a524800208199f3000460802201f524003608008595a9c308018080202d004980806e080725500d18c802a0801d7b00a610802408192470001b880340f13e000aa80f93c00a208028f700807880540288e000780a02b0007c034068003e0b96d401ae0304e001b810507001c808009250ba4a080580a9a70001e2c72c4000e08019a9001718804608009a901191c800608000ef532b0080a4080d6430017688034,
  0x181b80000c080478903432881066591e4002a6e52780068097358001801da08000601a3a400ae833260001608003c73193448078080139119b92480440800b8d29f80c800608335570000b0807008004d502c1f080c617ee9c04aa026a90001e080022d080024b033f8500240598d40066046e600014592d38001292e174003c03bf5c00060a6250001c0802467068fe8802a0224c4002c096aac01240802bf301296c820a082bee3000ab080b6080102b000fac8006cc3f0800120428b4001e0800511003c888052080004308003f1069d5d004e2f70180018bd13c80008080163901407880120226fc0024b620cc00240800af10185748066067ad8020e08008e10049bc807e08009770043e08014080039725de28800a0803c29009c9c80ae03844800020801ae304efd4803c08d465f000014804643d64000260803bc3008b048048,
  0x801273000f18808431c3e000602b7be0000c053988006c08000bf1ce030804e08008c30031a4803e080adff003ea8812608001eb0e03a4803a021978006c3b5380003040e120000c0802eeb080fe8800c081cab30000908008673ae000841fb488004808007610136d882580eaff8047e080025f01578c8062080094f0aa798801c7c1fa0000c0805413000f488078a41138005abefe8400a20800d5500d1a08008027e50009608007e100275c807e08004e10d8e3880061149f4002801b1740038080086907858c805e0363600018055470005c0f8368003c08043eb00ed808118100b3000140821b9b0003e8801e0802ab901a23480160808cab002340808408dd2bd0000188036080187723d03c850408016f70d2a5c802612b0380094c6a35000a2080035f0800883005fdd00e0bf0a4c004e070730004c0818b570003d8800673470c0086,
  0x801c2d00520882c05e4e880036d96c940040a18e3c003008001510ae4d4801e08015291fd790802a13de14008c08049e7009b0c80760807af9008598803e0e228c006008491c000a02d468004a080095917b4748030b6b8a401c00801669003fb4815e0803497011d8880248f9b9000580800eef001140801a086c74013c357a74001224cbd0001a08001cd009d24804608943000060801a2f05e98c80b40ff39c00080826f65000df480be080015d00cb10804e7b05340410080118301dac4800a19a820000e1499a400820237c0006c0803059025218801e3c5e5c0050030b6c001e0802d3b0014308028080038b04b4808002084ed6900007c808a0b0c25f00000881c808033d300f368816e1d463401c8594674001e080010f02c830801606c6fc000810a1bc004e0801b831ff418804008029a7043c68804e080128f002274802a,
  0x3c25800540bbf500030083a1210000908012080024b00a1048050081bc55000d8480402b3c2c002421c21c00f84cca1402940804d410014ec808e083b9290000f080300800827008670807e100005915aca480181ec4bc000e2153c8001cdbbeb0002a080413b00c6248042832e780002100010d030ee4801614d288005a05c4fc0104aab75400948e10340018080001f0daed4c0b42a3774007e0800a7f0861f080bc0d9cb800180801931028b08801e0804a39000ea48034080094902ce448030020e1400c00941940032080077904438080182d6a10002208007451cd0dc8056028f60000a32025c002c26642c018c08068710070648082080011502d58880ae08005c90279b481fe08002bdacf980805c08135af00014880d009442d7000018812208000bf08f7bc8012082771b00014080d29ce5b4000a08003d73fc7088062031ebc0016,
  0x2d0dc00ac080187f0033fc809e090b50009016fa9002d03e9ed0000a08000e5011ab4808008015911ce94c800a091c747000018800608053f30284f480cc032afc00d80824e7b00018c801808013f30026dc80140817065002b24801e89d100001217eb3400220837ed9000048801e3b333400140327a400060ab298000a28f08c0014081531d00247c80d2a06e2800184a39480064d2dcb000740800a61111cc88648080113944eac8800a93843c0020080006b65cfd4800c381dcc000a0800d3d008c888048073b480044087260d000040816e080025f0800455007d750022080b6b10004e080200800287602360804668814c00420802ac5085c50801808179e300072080120800acf15891c8012080006107f4b8808c38b1c0003a26bf14007401d0d4003a0803a67004d1080ce080153d0045ac82400bf433100000480f024982400d808008a52bd5f48046,
  0x417cb4001e082652b0000608030080003d116700800e08016450016ac80180801db7000d0480821fda30005a57cc0c0144796bb402ea080036d0075e08024170858004c08155dd000b408012080197907692c801401ddec005402711c00ac1e627c00f80802ba5000acc8172032a6002000804de100466080460833640012041a3000442b8ec8000c15b570000c3c52b8005808015c11014a88050255128000a08023950020c48026080028708531880cc09b18a7000010815a0819f03000b048170087efc008ecd01400012080632f00041480b608079670039d08046080018d01971c8066319788002008052eb01f228800608004fd18b5dc801c0800ddb0058a480900507cc006e080161b00276880a079b4380030080146b10c81883b40806a690003908020080092b76cc30801206217c000cc013040018080457d000524805a080f88d0003d08006,
  0x194248000a080484702a03c801a0801a11001e70800a41db7c006008010a34f662c80300805a2f0266048032b395b800360427dc0010080096b07062c800208022ed0101f8814e7c2ec4000e08012b903fb90800a0802ec1002a5480380801a5102512480420801a170193e880a008009250375788026095a64005408009050a90b480ba080022338b40080161791840014068d1c00720800b6f0018288060080048b009308807c4f2cf0002c022f1800481457f8014e024ce4009e0800ae7005a1082fa1edd140330080e6bd004a248016b4f330003c274518006c082ba4100078080260838dd700028c80880809c2b000b94805603e1e8008e080176309d79480381b20bc004008017b900ce6480303546fc000c08004fd01ade48024080a10f0011dc800608001bb0151e0801e08009eb007be48032080021d408100801c06a5a8001e028824006e08001a566a910800a,
  0x86af210001dc80ea1d8a60003c08001a30553788082080ce4d001c448014024a1c0006b9a47000b208060650078248006080d8f500810080540802309002388800810d5d8001e08030e504487c80ca3cf5e801b824b88800c60803469000604803aca1658001a0803cdd062284802e046de8008a080055104053c811c57ea14024409f834001208003a90043808096080fa9d0052bc80320a4e700022133464003c082d205000354806e0800ed500272880285d421800e6095ffc000654d3f000460800cb301acac827089b974000608051d300430880080800c830012f8802205b0740002080856f0072208024084aeb70000c8804e1c468c000412e52c001e5d43f800500d7698003a45f11404a408001190571bc81c808013070545f4806201f9b8006c0800463cdd7508018313280002408004ff01722880220802b970005c4800e,
  0x80343708234880cc34c0c00004081d9dd000858801808025010015a8803c96cdb0003004c1d0003e0a5fec022e02820800340808a2300033080c6020454000c186aec003c080135d000c24801e0ba078001a72bef4009004e07c033410e8dc0002d4d368003c7b13a0004c080039703f4088002080368b00cd3480285e2e0400140c9c6210000048016ad5fe00054069c4800420802921064e6c80920801127054830801602af3c000808007c366f274800a080326f02b980803e1967b400460f52c8021035e00801ec160680004408940850000c8803c04d08000160800a49001b9c808008007cf05943480721613300030080120d0010d0800a0f7d340044080281300759480480ebbec00ac08001cf08b20c8032080051505e59881d201ece4008c083fb0f0001f480b801a0ac00304d30f400d4,
  0x80804100ce98805e02bd34001808001cf0085bc8006326a300048c2b1400048029790007e8811e4003208000b308001330713b1001008007c908008cb0027f100260885b2b00004480ca08002653106b081ca0926b4017e08017410018c0818e6fddb400c00800b8908597c8054080058f003bcc80340800371561d8c8158080820700383c804c080230b075b3480c008467410000cc806608000130800257102301002602345c0012080611b00113080dc08006650bf1a8802c8acf80001808004bd00443080460372b4001e915a68000208049370010f4801897d0d4001e0b6f21100000880a008022850066d8803608004b1422b2c806008000e5020ab4813e361b3000380d34c0040c08008690e20f88092066bfc014402d4b400640808c89002a0c80140803e09000dc48006080031d0efb00800c09d498003c01dc3000165cdcfc001e08005fb0a47d8806e10b394001808029110089248192,
  0x8004192ca0e880420384ac000604ecb800060800f7f259144804008655c00260809c0100dba0801c077268000264fc3c002e046278009605765400320802a13065318818025f4080024698b30013c04f4b80038868b9802d0080c7fd000668805a4692a4008a080059f48a460800408005c923a7688098080035504bb98807c08000611dd570802a0d148400300aa9b9f00000c8042024b8800186e8d28000c08030a9000870801e6ede1c006e029f68004808025d900d948800c151f70001c3463f800660814bb1000f6c80c231bfe80208080008b080024103e4d9062c0ad3c000040803a03008568803876b688002402528000100ebaa0002c08007eb02e328807e4301d4002a0802c0f001df8800a39708c002a08182150005108006080ba610008ac80805dee1c00242b5c4400125c65580048,
  0x805e3900f3bc8036082c3d1000080804c08adc470000188038085988004e580694003a080068300d1888014080e84b0017c08018d034300006080019110840c80780ce57c004608002f90216d8807ad859e4001e080a7e300cdb880460800463032724800c081b4d9001e54802408005570486fc80080c40dc007808047cb00073481c808016d9015fdc803662033001f021f3f000a801f8c0010208000435ae8bc813e08002ab01ee40810808800d100003082580805449000300803208082c70123ac8030278d140012080048b05c88880160802263050154804aa42bb800180def98002a3e6c3c001e08044bf000a28802a04869400340803bd100a584805a080723b001008808a4f3c8c00ce080f1210043e8804868918800540804a23007fc080b208008e9001c7481d402853c000207f09000167b15fc001208003ad08fa60801a0801849000efc806008033b900106c8012,
  0x803cf10344888002342b140076154ea8000e10604c007e94c990001e84bc2c007e076378006a0cd62c00204233dc0034700914018e04ebe001c00800c9100ea60811c0800d5500a32882ec088cca5000030814632dcac000408000e909636c802a081a1b9000108803c0801f0d02ddb0801808008bd013f80803214eda400c008009f5480c74802a08000b303b368804c0800655015d508006040a1c000614e5d800260860fc50000c4800c3a5fac00789a18ac001678d5a800060800761016cbc807ebed790003c08000836d5be8802cc293c0002a080228500436c809003c5d401660800a8b00ae00857008008a5168ea08162080547100a8b4804a5e1af8004e3c95740048dbf914001c02db0400141a938400121081a800040809301009630801a02f2e40018083df7300016c80120800599385a68804e,
  0x802d3b047ac48034084720900012c801e081460f000a5080268e7dc40142023460001210000295ba514803808008cb68648c801e01a2f00042081da5f000adc800408026cb00e9048036089f289000048800e28cd24002a08032e900dfa880460bcd9c004e080020934a0408002080295d00461c802e03c1e0000c7a55d8006c080020b08005c900d111004a08005570cb09c806a080169303ff48805c080a099008350804628692c00bc0a172bf00001480341b8c7c02ee080166f00f0d884b203f61c002e0241f8001e0809e47003e1c800c08006530225cc805008010b1001024801208011390046f0800c08052130017d880300b49380030083d5d300006880100800025584dd8805608034e103d3c4800c0324ac0042080091d005110805a04492c0016080001d089a30802a01bd2c006ca02fe4008cb05694001227d01800a00837e7d000048800c08004b1010d10801e1146e4004e,
  0x495c0004e91478400540819ad5000624802a50c80800320b3f6c016208020b10c4580801e0466b400a20800d0360220082a6a818ec009a046f80001a08765dd0001b4800c080155f0073648034b34ce4001ecaa9100012064c4400182d66b4003640e4b000427d796c006806aa84001608012310ff0f0800c0800a856f14288032090124b00002c80ba174e60003408026f5001338809e117494000411f1e400060860019000048802c08000df040570805208085d5000da48120080273708bc5c8030080007108003050267b5004a08001679f2918809c0dad4000280815c950000f0800e080035f00f52c8094205a4c007a0801d71003038834c08004a30523e080f002e7400032080010d34127c800406fd140006080394d04dbf8800e1a411c00528fd6d80018080399103f2588092080130d073c64801030fd2c002a0800ac1026f408056,
  0x1447b40082080008915bd60806e03cf2c001008002f9014dfc83c2122fe000060812143000dcc8016080142f0aa6b880020809581007a0c801c080b58d0005648080082ea7b00046c800a253428000cd1c040003e08005ad002bf4801005e1940078080b2bd0012b4808c083e36b0000c4837009dfd9500000c80cc089e3330000248012080e08f001680801408016970a0258803408001f7021a5080320807fc900097c8042023a080042045e440010080166d133ecc802a0805c3900c39081867aba0402a685d65800960649740026080660701f1c0801e43304c007008af5290000b480149387440018080006508000a7225b9d00060802c410017c0807608020ab002004800e080246b000a88800c0ba2e00004080006702b308807e080169f00303c8056100630008a0516c400340801e95016bfc802a08256000320800b51001624811a08003cb052838822e01c6840042913c480034,
  0x80122900181080280807f330012c0801ea44ffc00720804f8700d0e08042533b4400320800a390da278800c08003df0072e0808e2c7b04000e081d7010001a8802408895570000e0809008003f51d1980806408019a9020ad880c0175ae800080805345017738829408002d7dc360080cc09e37804f808008c301b86880280768780024080063d008160801e0800355057d14801e080402103b448801408001eb0100408018344930006a0d2a8c002a08002810159188006ba7dac000e06e8400016080cd9300249c803c08006177b3aec803c08044bd01196480540acdbe700000c80c208005b3013c2880a6d9086c003608044650027c08044080468b027808804608555c500003c80180e208c00240800fbb3d845c803c0dfb9c00a20801bd7000af8804e3442d4006c080d9eb00147c800217b600001c01ebe8005a0800b1113fa1c812e08f4bd900002880b408000b3057710800a0801db300300c802c,
  0x8015910013088056381c34016c07941c00f099b03401c2746e50022a08002e317e65482041311340072080338300df9080100800d8d005b50800e08a2e0500005c800a08003f17e54608080b5fd60002a080036d080051500e0fd00520372d80008a676a8004606801c004e1d32b00018080032b014d00803209415400240839edd000064801e0815a550007a880220803463082254808a080042d004a4080c608000115e69ec81340869e0900002c80d80801a210020fc820808052150008dc809608002ab02d660839e50ef9c00a2079ee000060800d8503ceb4802e0800c0700832880420800d2d0c5d3c801208f623b000030801a787a5400601f3c540040080016f08004d50253bd00260801d89151930802409fee05000008804602e47c00f0081bcad0010748020080045d00409c80280249b4008a080e46d005a18802c0c2320003408abf89000048802c080016f00c520801e067dbc002a,
  0x8025f700f7d0802a444e240016080058f00d5f080300c2bb00078056760014c08018fd000b488148205ae80354dbd95001fedafa54000e0800ed100690880780806b95000428800c080048b0b01d0804014469000060a63ec000c0800e570ce0c480320800de50038988064080f805004da0800601fcbc000e08001bb00f838801c0800115966900802c0813d2f00050880540800a2105b000806008000e90800161026bc10040080004708000a7076ec10014081f4d500125880160c123c004a0810445000aa8802408008f50140f0800c5e9d9800a60842eb70000fc82cc08090430011ec81140bfe3c01900800fa3001c5c8098080e767000254807816872400780f99f4008808212650015248032207bd80004a01ac0003002472000087d54f000700800dbd0726f080de080058103e43c801a42c8800018b7a910000a07512c0032080358f00fb78802e080131926b9a480d2,
  0x800fd100296c814a100808001699615c0050aa092c00100824a4b001194800c08e630900005480020809f61000fd0801008016451f5f908030082a683000b10801e990e34001a03b9e000461e2e74001e1ff0c8000601fa04001856298c0006080091d003570814a06c2dc008c084b84004608099e5007ff8808a08006470251c4800e448598002e080011b040cd4800e08000d31a3390800c389c680274080127903681082a60806475013e8481e208020690285e0802408001610ff908800c080026500f8c0800a080c437000654804a5e728800582bf878004408704470000a080160805cbf001dac80e4080038f0df584808a5fa6a8000208010bb2ac34480123b62900034080d4b1006b588078684408000e08649f30000d4804208022f7039238800c0c70a00046ce3e1400b01a67140010085525b000054802c9889e40052080eb850003488014,
  0x8000fb088118800a4823dc00426d57e0000e623ca400042698d400600803a2b001a4c800e08001a30a65a080ca15d5240050080103d1c71a4814408009a3027d64807c080492b002afc80ce1613b000d202890c0082080049317311880180801a4d04dad88032085ad9900002c802808004eb003114807202eaa0006008096fb0016e080aa080017565524c80520801fff025698816204440c010a0800d3f03b83081f611a6b4005c1927fc007e087de0d00005081121126d4000e1c39700082093978100000c800e0804a41006d7080820800b9301193480a80801da50763a480f29ee2f80078372b680006080217300164c805a031cd80010080008901b16880240800101034bc0801287dfbc0038ce88c4001e4d11d0007c04d868004282c5cc00bc2c648c034e01aaa000340804205003e5880720800e3b001d648072650b5000c2,
  0xdbba7c00280802d3b001f74804208003350186d880cc4d22f00210a7a990002a08715490000e480320800c950e8ce8802408033670026508022080028302fe8c8008080015b0e9e94801e0b2160001c080164f0011e88074080017502f480801e080337f0004cc8022248d0000180802159002370804408507fb0001b8803c22dd50008a08098dd003af4801806ffdc0462080e4cd00267880f408001af28dfa0802c20dba800701fd568004a080723b0019ac821c08000a3091b94804c080146b000f0c801202cca0000c7c9fc8001401fee0004208060cd01177480040ff1740006080095506b2388014080006508002ef055461007c16240800ba0800acf5512d480140800c7341adfc803a0803091048588800c08004bd04a1008066082001d0000fc811608041f902000881a80805efd00031880441b2cb00096083730f00011c801e28e328003a08000ad5f3a0c80c8090a4c01180800053058674800e,
  0x801567043530800808019db01b20080180828b00058082341d000d20800e08006f11eeb94811408126d700015480cc08a6f6100004480cc080002b08004190adcd5014284e388010e591ec4001e0800a3108bbf080c0080063d005010808c399328031c16f200003e36dd140048080380b00aa5c808290f690002620d0140034029de4013208001e7080038b0290e9003c08007e108b620803208f5b9d00002c80660800859080096b001db1001e080b07b000e9c8108080120d0079dc809a08127a9000630815808001b708001df01070100241ea85800882c72b8001e080071f01e68480241050cc00541e4cbc00560800db7002710802802e6800032042be4001edccb200052021d4400bc080038f013d4480300814c1d000a9480ac080116300d9bc826c14909c03ca080005908000c73510610012082fb5500018c805608018f503f2b080044f600800320871581000034800c080636700035c802a0ec678001e,
  0x100158000e0c12c85000004800a0ffa0800740800ab5047cc080340890cdf000048803c03bee000960e3cf40024092e73100000c803c081890d0000fc80560a1d28b00000880a8080612d0028a8800c9f2da002921815cc01ec0f9bc4003208000b3017080c1d40eb4a801fc0801acf002b2081760c0c940090b99f3c000a0805689034740802408000e3481c68801808aef4d000018800c45f330003608033eb004cec801a08009ef00d430800a0800bfb0050dc800e08016d3001160801c067c98003830416800480800b990157e880b4080003b1381c080f4388338001a0d8cd4000a080018d0800295016ad10080080037700ead081788663a0018e8a27a40012080014b00d16082b60802d6101524c81da07c2c0008c0a7d68002802599800960802bf300f33c80a21b01980012080df4b005acc8032071c2000040772380098081228f000d58804c,
  0x80247f0231b0800a0802f57005f3480420bf98800900890cbb000108801e080040704920c803e08008cb00b7e0804e243974003402bddc002c080685d0078ac804608df8f700001880b488089000380800059080009510f4e1018408086b300028883bc08680f50000e0801008003d718c240820616e58c000c0825ea30007548022080354100c3a88084030390000e5406a4001004c644000c0882b40104021964001643ac58005a08096ef00ae54811c130b44001008000ad01860c805608002b37c8670801e073e4c001608000bf028e78803876cc180010080009508001012d13f9005439d2f000d408385ab00011886ea330cd4007c08004fd31fc448050078ebc000a080091d00475880267729f400b40c4244006a080878501254080360800709002b448024279e7c00560805b25000d608012080bd59000944800608015830016f08046080b7c1005d6c80422c84a00024,
  0x8000e50316648018274dbc000603b768001808052b1001f88802808002230159d880188333e80002082b75100017c8022058c80000668f754007208017f50033f0803208167cf00013c804c080056500ab5481d408007b52425a480ce080015b03d7f0831c08022a30039a880b601ca24008a0800107080011902d2a9001c08046e50004e080482e1fd0001e080064749319480800808d410008b480165a3b8800a808aa94d00001880e608626c000a0a0818002a0807c6900030c817c080083f70ca74801208289910000f8802a080803f000884805221a050001e0db864001e08535630001c8805c2d80e000120804291000c04800c205bc4001c06de3c00260800acf01e46081a8a05930033e1ba3540378080fc4f00023c8006705458001602c0c4003608031190022808026052804004605c478001208fc64002a0802ba9017a908024080e705002838802c,
  0x8000431d3a00804208002ef012c3c807a08001bba04bd8802e0254dc004a0634d8002a02ec7c00dc0800199080065500e94d00600803653012cb4807208010a5044748801808002bd08003fd00cf49005608062170057148010080099b006aa48036080be8b000180811c080d34b000478802a0801a1115cc8c8528080267b0140b4800c08011e700256480242a002c0004651fcc00c008006a300eba48080080a6c100437c802e189060000c8644f80036080009505f2d4801828d54400320810ab900051880180800029aedb08800a0773dc0014081b9e300034c802e082434d00018080607ac640001835391000e008002bd0bb8d0801c3fd1580036187614019818875400ec902d34011e04fc9802ae151ea402620ed0a800480967c800e608089b30019c4802a08294c70003c88024037eb000120a3ef4002201b438005a01bc84007a08015bb00aac08006,
  0x368c1c00200808c5d0001dc80220800f7f000e588086220bc4008a083f0950002a880f00802011000c0881bca9748000dc052c08009e080ae67000274823a0826d8f0000888190080051100de78800c080f23b005ee080060803ff1000654800e0bd3c80006080018d09ba64800a0836749000258800809dc28000a08004ff0d314c801e0a060800480808e51012408801268b554007a3d5c70007604128c0132d58dc001aa039954001408041f3016814800a01f770000e080094f17c63c808a12ba80001208006fb03dc34804668001000c0080116f02367082ea080017f086d34803c09cd040046048e8801100801b65118988811a08104ed0003ec8066073808001c0800293080072700a921007e23c9ac007402625400886cd73400aa0809a75000de8800c0820400060047c00000a085f35d00027c800e08005512e411080c4080fe2f0002e88024,
  0x8098f9005ca88030080142f00119880a608077f30106a48038080139f03e59480840bb7979000004801e026d98004e09d5099000014801211c078006035f87800c4080001108001eb19d701037e1909bc0056080164f00638880b2080042d01e53481260e73a8003808011ab007d0883160800565002e74801808043a504587c803c0800509089c648038036e8c001808000df0ee67c801e717db8001208020ff0083a480280b08ec002008257db0005bc80300801273002e04801277ce7000180805e0d0002e08016081003300066c800e08daa8000a05d30c00ba0b5bf0015e03ee4c02ce0802f8300058882a6080074f5b32cc800c08018d100342c8026031178003001e638000c08001011dc770803ab85e4c002a0800c310015188062c9aeec00600801aff008bac800608008417a3848802842d4e8004e1ccdc4001e0853743000150802c080012506f118806c0988a00052,
  0x11dcc000660e0c7c002c797eac004005459400569ad570054012659002f22bc674006e080080526a1f080100800b11abcf30806e08031990004cc80160801145001e788014080041900faa0801e03fbec0070968a9c00020800b7b001840802408002c509800880340bb770002471aac800201ffd3800400ea798000608021590083048030b0a2f4008408065fb000dd480de5d28c8000c08187ab0000c08014373838004e081a5430000bc8048080ad5d004264802208b4c4d000018808c02b550008808153af003600855e08002393485c480c0c464f4005408006a1004f14807e080007106342080500800463024680801603024c003e4e17f8000a080149f00333c80081334bc00de74dde800120807f8d004aa4805801ee4c0050080a301003c8c8018081dfe100068c80360b0244d000008808e08000ef080029303a4950002465b380030,
  0x2095c0052088b74b0000f080300802683000630800e182e7c011a0ea98000420804ce100071c80220579780078046ab8005608006a301192c802a0b04e1100000880280250980098377ed803fc08034570018508012a8d334002e17f9100002039d3c005a07ad2800280800727075af8804a13f6fc002297acd000860804bdf00047c80120801025072c40805e09bebc001201ab2000300801085160080805008000b509b1e080d66d062c0170080028708002f500644d000c97c744002e0803e87043620803c0800233421008801408006fd003ac08022081893d001e0c80960809a8b003330836e296c8402bc1d736c004e0800e3b07c1a0c00808003290087b08082051c54004808003f10a6cd480080e39bc0004080590300e5d4801205af00003e058bac001208001516b3e6080360853c990000c48006080008308001d302e0b90036ae3b54005e,
  0x4d178000b61a8eac004e1b972800400800257b908c8803c01a280008c30fd8801e60806c6700104c800c0800b513ca06480161f88e800122c58e4009008005934122fc82360800329005168828205224400c00800eef01b334803a08019331b41708066080159b01293c8042080003b111de0800c0b2608000c0800c77006990800e6dedac006a08235cf0006c0801267f2e400122c422800360800f3100ab6c80120811fb30002888066080279501d364801a0801d8900269880cc080a8e50091d08022530b14001808002950a92b4800613c290002a08001195d3edc8014080015b05e574802808121e10003fc80620802363063bc0802a08044170055b4801c0bdbac01dc0801d950eabfc8144130e7c01ce08b309500002880c608000e9026f54805e0835171000210803008007796e3f70803c0800d3d3e9fb880540470d001580800557048e60816c1ff96800064ff29c0014,
  0x80446504ad54801806cd4400d40801ca5000a1c8006080dcc70006b88016050d540132c5fe0800b608f052100001480b20800581300b5881823d9dbc002e04a178003e2cda64000a08cf6b30000488042081ea9700009c80240801f5100306c818c53f28c03aa08002e3468f10802e080928701194c806c0800ef9006bf4803c080eb3f0002c4801e08003cb0a4fe8803e0807b190041a4800405393400360297780002080221b001f1c801c625dc4000808f509f000064801e080042daefa10803c08000c703c7588078059308008e080456103686480740b865400d22421e0023208002ab08003b3011e2d015c04d07c00cc08005d50494c480023a841800c62544ac0012a05fc80030273928002408016e5008410807c2ee7c8005c68c4a000160800ec30e42f4816a0800757002fe0806a48597c00026a829800485a0c88006c08006bb091ba08010,
  0x1aa108006c0801a69001350802a032eec024c0806da500bd0c81a603fea800721fc4b40042082f39900005080f0080121d1b7d308012098ad4013c11d5f400300800b9916e08480aa143860003c08003f1007708804c01aa30004a09dd54001627543000d20843aef000054800e080010d011330802e0802a6b00141c8056080783d0089f8811808001610254b880a22028fc0012080100301c2f08072081c96d0000848042081cb730019c8800e0802c9f075734812608010a3002aa08082a928dc023008337b50000ac81c809102eb00001c801c048bdc0026080477d02ba488022278acc007408001756c238481bc0a2d9c014a0305b00082080351d0019448018080319f000624800608004c71168b080ec01d998004608378410004ec800208004c1049af88012080eea3003764800a0ee6b000124d83a40006023ca0003008004a905b800803008000530409208012,
  0x805a110167b080648981b80068080033b03b5e8800608000591f33e4801808034ff000af481f050f7e401103d8f6400700882dfb00006c806e03cbc002ac750c2800de15520c00f00a0334006c0f9ddc006a348c600032273a5400040c0414000e3eb0a8000a100002f2941ec801208000ef2bb42080540800b2d0513788012080109102d5f480fc099392700000c804e08002a50800509005e81007e04a81400960802f75000a08802c080010d78080081ce2397d400580801da50025ec809630aab800240810b8300114080c854bcb0038802baa000b60805f7b0008e4801e0db98800400e1768002c21b32000fa08006f7a804ec82e4089b6400240861e1f000164802208008ef0028f88020084b76300006880244d9ef0002202454c00ec082757500008c800408001eb00aa1c80060804f19020b208078080210d03d950802608017b900119c808e,
  0x64e9c0000c5b3e7800201ce18800420800551047504801e074c48003cd8af9002d40800c5f0786d8844606d4cc00060b61b0006a831a4400260f755000062127f400100f57e4007208011c3002dc0801827f6300078acd220007a1e8e6c00660800c25032c20802a01d24c00880800115377d3c800e1f82200030080514900058080060c746c00220800151d04d308012080033d016404800e2a4670001808018b30244c08064080f2ed0001388048078618079229e82400602f71740008080a7ed0041d4801e080064113fc58800a08028070009b4803e0800727003238805413370000540c6998008228938c00120800eb9034350802c0801253004048803a32793c0012080002f08000fb939541401e08a985500003c801432477c00640800161c3d14c802a080007f354cc08056081c7ef000194803c08002090405a48066,
  0x8000590824108084031398005608006d30021dc8040203cf4003008514df00003c801e080059f004ec0804a082fd4900019c80240800ec301023480720809f3b003100805e08001eb12dc44803c08211b70000fc802c08094970002fc803a080975b000f00800c48be38004237f314006004866c014a91cfb000720f9c6c003e05735000160802cad002ebc806c18ad1c00321b5008004005b3f8006e0bc5bcf000004801208005775da2e8805212c69c01a004a7a400a0080006b080020b0d6ca5006803def4052c08095e30001d480180800c61007b3c8042080015113cea88020a4f8a8003c0800509107cf080a008002e3007e90804e080163305190c802a0e46600020028ee0001602c82c006c08000bf7b495c800c27642c0008266134002a021c2000180a0b9a500001080de18c2d4008e06c888002608059ff00fd0c803008002810278d48016,
  0x818a91000aa082ee1f4f1400520e3220002a0804d5103288c804e080009d02ba10801e08001af025eb4800c1c3d34005a08007cd158418803207e494004e32892800241c72a000c05f4ce000300812c010004c081920802fed02114c80466018f000860e380c002808006470f717c803606b4480282193b24003e532c28012a85fb9c00200b91c4003a0e9ac0033c99e6b800565498e40036ade1f00010064ef0006808184a9001c4080520800bcf002d3c801408001eb00995c80480813bd1003eb4804608006bb0620b88044080002b12f2f0802840650000a813b9300056082285500041c80460800cf700157880900800239080028d00b899027208030cb0067dc816e7141e80094084c4cf000030801485a438001e37b92c003403c8ac00480802eeb00ac5c80260800ce30026488054035c20040e0c71b0b000004803a,
  0x80122900a58c81b014d7240010210204002c1b002c001e147c28000a0804d83000504804e1797d8004e082c5a5000a2c804808000350617c4809e0899d5b000100815008078e50018e082e20800dd30082cc808a08077f300b6a8806408032d1000b408036080044f2b6c8c8014287c6c00a05a2d240024027dbc008a6a67d0001e03099c004208008bd168bd0804e09d935d00000c803808063f50027a4802a1066700040315750007e080586d001914801e11d8e800360805633007b9c807206e9b8000c0b42d00078081673f0001e0800218198400ac0801b31012b048014036cac003c06fecc001206ea40001608053e90013d4803608001cf02a3d880240801d710397208072080007f3463ec80ea9543a8007a08006830ad41480be162dc8006e078304011e08001c90088e08180a18e60000801bd30006414ed880134,
  0x80c911001320803808032cb0008f08010080277f005190802638602400220800bcb009480801208006170068c480500263a40036081f2f50005908042080862f000fdc81e00802b5501c87c815607ef20000a8327ac00320765b8001c0d5b1005a215aeac002e080055708685080184c96200026085e12f000154805e9b6058002408000493637b0804408011e7006e18803608028510c6fbc8006205cd00004080a7150060a8803803b06800ba06f844004e08045f70003f881f009a1e800480802a5f0038b8800208002d700b7a48006038878006a08016f901f3148054b0e6d4006e0800cf700e390843008000bf014cd0808610a52400b22170e000da1f79bc000a081bdf7000348801808177a7000198809009f04800020801343031934806c08101ab00520c8040051594001402e0e4001008002a5080047f00b76d00843e187c01046ad16400b4,
  0xbef8800524862dc005059879c00940357cc001e1923600042083cf4005407fc140060055f2c001201be1001b8132f20006a080041b00ac7481b20530f801740800125178640807e08011ef05b93c81b62199c80052080003b08000c51003ed0026047de80078080221b00180880360802add003e5c802e0800bb9001f50803e0802867018b8c8028d5ef1c001e084c2d70000788036080006d18cb3480080800907295c94800a08004c123fd18802605862400ee084b80b00009080cc080489b00091880fc0805e9f00d56080180800089026cd0803e0801ac9000e74828c0883c1d00005481225b2788001008037750039d880485994a8008a080015d09d55483cc080018d0d4634800801d62c0006080040f00e360804c3c1c98003ec0f50c006c08002f900a85c80280800c6d0a161c8030038cf400020820467000dc0801e08110d700010480a0768b940012,
  0x81875d000bc0804603ef4c001a03c880006a080685d019d348054033294001208005fb01332080300b7480000e861d040054080075500205c800c0800fbb01ac848018042074001e08006bb14a968803c08c7400028024b7000140800dc9001bb8800408011a10e6ac0804a0801933086734803a080008b0536888014063d30011a0807f15002974819208232c9000098845c08021e5004100808a461c2c008e08897230000f0805c080360704abe8800a081351d00011480120547e0000c03c108004e70d604004e08003c71f9e308018081cc51000c60801238502c009008020c510047c80080861d770001ac801c080ad3f001734802ad22880003e080657d0110b48006080148d0031d8814408000899430308010080011b0800593017611000c1083180030080004f0caff88032080ca5b00053c8004083eef70000e4801e080060d41c430801e1ada1400060805093000708803e0801aff049cc48132,
  0x80007108000d305c1d50030080f8f90014ec80240803cc7017b6c8030951d9c007803083c000c0228ec007c08007c9d2a0ec80020801d7d05142880783ea788004e0801a210456ec800c08070750009c480546bd96400c408000e939365480080800fd111179c81680278240010081315d00366c807201d16000602e3260006c08007f740048880600801edd006588800e181894055269474800240800eef001040801c0800511006bb88092080017b01829c800a08001f70167d0803008001bb0105f0806c560b080062c1ad1c003408003e5004efc802008083e7007754801008027170015e4802a1c0908001e0809c4d007fbc8062080089b027f9880241500b000b808011ef1741808042080f8350005f48038032d5c013808061390120dc82040810f510002cc80a602e1b80012080292300969c804818a9ec009e1f03e8001c042ea00324084863b000048820408020ff000c308008,
  0x845c010004d0808802d3c001e0080001308000ef3f2a01001e080074b0176c480fe04e4d8000acfdbb4003820425c0048081061f000164800a022e60003c04f51800f00810d3f0003a882b80800407003fa88002d508cc005430c364003608000a307ccc0801808010792eb910804845250001120800251057564802408009f73ed1bc80263050a8001e5c95fc007608009e33d13a080506f1580001e4639e4007808001e736568c8004081224d00063c801a080bd190001b8804806cb48003c0800ce30097f08052080e3c90002348258080023906cf5480723a2798002a0800935016c74804408007cf00277c80040802f0b0012e4800c080018d7532648018b53f8c003c080049d08568c805042431c00ba0808fb3001de080120800c1141821c8042080124700510882e60853e5700003c814a0800e5702d9d880080800b1501d04880f408005650073e0801427d8b8003c0801d9900f380804e,
  0x2bbcc402fe080017f2cf4c080720818b150005948036080098f00243080060805035015564801e35b158008608bdcaf00001c803408039cd00099c80260800ae7004fa8802a04be74000c0eff5c004601b93000480290a0003208002f998d4348010080290509020480129048a800e04befc8000a0807207013eb4810432c21c0094080ab7100021c802a968e20000c0800199153a98804a1f0654002e08a9a530000188062083c8b9000194804641c598011a0807133004104805ad3f9200038080010fae3670804e080138700113c8048080052708eb348148055e6c01b208000c701483080780801253187ba08012082f1f1000064802203ded8003008191ad000a3880f808047870068388048021dd8004809bdd95000008801e080010d080033d02f0a50054049b44002234b360006208011e708dcd48016183a50005a0800a2124d41c803e83c680009a08aa26900009c81be,
  0x907cc023471ffcc00124146f8007e080042d01d0bc802e08009ad0e67c08030080a8b50055e0807420ebc8000a0801aff00692480425719e00068080310900115080362764fc002e080074b005748809c086f91f00003080380805c3900032080360801d4b018cec80640903e910000248018604ee400840800bc33016148246088bf4f00004882a608010c9000fb48192131088002a08018ad004f14801e0800943007b7880080801c8109dfe8812c01f0c0007e2795e4000c08000c544afac805429ef0c0042080fa07000500803497297800380800a7b0db598802408002bd256e20800608009071add1c803008001bb021cf4801e080cc590044788090051b180034080ad65000150804a08000df04415c800a1509d80020080a0f300147880220801d39000e7c8042094200004e08002dd08008bd004fbd006608043a50070f880802607b80022142194017c0800bcb0dcbd480c6081dd610007d082ca,
  0x2c398015008318d70001b882708925f800100801df90b57e8800e08002cf02117c803a191f58002a0806647007adc8036080033b00b868801808001bb08001eb03f859001ed1bcec000cd0cfec0006043ff80020080c1e10014d8801208000c70800599020f6d0018054d9c012a08370450000908150023bb0003c08000173049c88098023168000438fa000026178fac004c08062d701410c80320de3b801182158f800d27a945400747b3c2c00465c81100104080017508004fd0209790420401fc80016bb6c7400260f8cf000300800ae50a6f3080de08052b100044c800a04f3800068042110007e01f0cc00b808000c509dd94801208a3361000060808c27e2480078123cb8011e01b8c4009608001510b7d50807e0800bdd006b4c8080057034006408003350bb1dc800c10000ef019b3c8090039c6c00c2082abbf0001d080c6,
  0x8001e7027bc4801e08000f10189a88002080078b007d3c805808011813b29a480380de704003a50b890004e0802add0043448048082368d00042c810e091698008c09657c3000010826ecaead4057e0992c80054076550000606593c005408369c002408049ab00ce54800a08006fb1739a0801810006bb003990804201a3c40008061bf4002a0802443002cd8800a080170f03a05c8026b96f48006008319db000248804c0803be100087080a8315a800014d85078008e26e8b4000c08b8205000024805608005db004318803408008ef160530801e081095d00288c8012080004f18f990800c106e18006e0544ac001c463bfc002a1871d000961fa9dc011a080082902331080266624ac0066051a28002ab80cac004cd9d064004a024f88005a080d2f1004874815408017b30058148038457f0400a00e5344013a,
  0x8000c108000d302262d001a0800aa904c0908102080018d08db24807e080059505365081140802a8302c498802a08005bf2627ec8070080023901499480060800d0f142f08800c02aab0002630f50c000a14a4b000260b875c004c0901a4004208008e90093a880c0285dc80080058778005408018eb002320806401b318001a7b3c5c03d60800cb3050d7881b00800af1bfc7488120029fe8006e08018d10019348048080058f03ec848040022104003e0543d0000a50114400620803e57001348800c080015d00c940803608001b1608a04807208004813a20b0802e08078bf000ffc806208001eb027a30809478bdd800900809bbd0006d881220f851c00d032ba4c00920800151080052700d101028ebe50bc019c035274012808002a10109dc80283bb53c000859acc4005a0d236800be28281c00140b2ec400400842ec90002dc803c08012c101608c8024,
  0x80151100594c80360540a8001202dfe4001a4bf950007c0805a11021ac88026080061164cabc814a504a8800ca85f77c0026080009701b148805408052c3001010800a02d93c001a4f3dc800b80804465005928804a08050290018348432bc02c0001608016c300e28c803202dcb0006a13158c001e1a32e0004808018c7017670805c3e1b4800b20e034c014c0800277011a6482ac0ba37c00040806e770005c48030657c3c005c08061930026bc804c0801ae3000e7c800e61ca90004cc936a8002c0801c090038c0800c08017c9039bd880040a6620005a0800a8100183c801e08006853762f08018080260f006f0080203ebf40013e0807b3b000ea48136ab016800f20800199016504801c13da0c001a08007c31016d880b8a1587800421aa87c008608003fd017cf88094080083f378660802a08009234f1c34805a623ef8002a,
  0x801ec10967f8803c080078b02a30080f209cfcf900001c82f808034970562bc806e37817000ba62589400160801319018330801e08040f9000a8c80660949c7b00001882d8088ed6f000028803408016b50a8b7080fc28cb18001e08c2d95000084806e081b72d000580801e087d1fb0000ac804208001e705c6c0805402dd78001ca412a0001a076f1c005a08092a1002f38800c05ea60004003342000420800d7900eb14801408002a5006eb4800c15265c0024080703300050c800c080160f0535ac8004023ff400060851913000078803c080016104b6908062124c7c00d2080775f0017088082020b140248080230b000d6c8502b184f00026020ec4003006ea140064b9ffdc002a08002dd0276a8809230403c002a080006505f8708012087541f0000a48024435f4c004208002c50b6a80800c08007c90124488028a5b3e8002a1947b4001e1dd85800ba,
  0x80010108001f702fed500200225f400a60800b8d0021c0802084d880002808000df080085f0157b1004e0800f952ea4b4802008104ad0018a4800a89f340000208001f308003b300c6bd007c08029ed00beec806608004070a8048803608002c500a1c48038080161301fc0c801cc12e0400560800115080062f01f829001c080040900a38080024e9fc4001057c81c002a0800c61002fb88024ce73c00018080045d019110804e0debac00780fa2e4002c0805135005f44807c0800ceb007b3c8098192bfc0384275d4400a80808acd00b45c80b8080420701374c800c08376af0000fc805a082a76d000090803c274f38003808002f90058e88180a0df38007e08002331856b480de842cb0000a03e75400660ba75000262ab3e4000a09cd50005a080146b31745480020d575800d08557f8001a082399f0002a480100802ab9029904806e09cad8004001e31800140800d0f0114208034,
  0xcc4a900046080078b17556c801a080009508001f71216f1005a082088d0008d4800c05addc00e80dbb94001e080011b5c6a78801e0a0c5c014001ad14004c02ced400320801a51076ac080b8065af001140803631000ca88258080044f0453a880a22d07d402d60fa878018601aed40018b10f9c0002080013301c76880ae08008bd006574801e0b8f90003c080e72f006488801e30e0cc007e024700001e5801d4000a08065710006f08092a6165c00660801085000ec080420bb87d5000004803408001510800185013e0d00120802f090009f0801a0b5fac006c0807dad017294801008004ff003b34800c08001610560f48032080008903b858808408045ad01b10080421392f40016080075509d170804801d7c0001a0803dc90005cc807c081bb1d000dec80026e009000ae08002c503a51c802e08005cb01bdf884f40802e9d00a2708300080004f080022d244911000a1056e40048,
  0x8000531745408024217038006e2b64ec00360825e2300095081b03d469001840800f176a82e8806808000e51151f880960800a613de86c8124081150700054c8090080031d006804802c4a695c0034080085f130284826ac12b1001f40800d85030b48801008b5fb500001880aa9a7efc000c080cf7d0032b481720809199003318802a080497300090c807a38849000b292d62400120800aed0065b8805a08f994003e08011d1004238803a2800005bda8548018080010f017724800e01d7c8003c08002dd020b4080ba0816ff9002bcc82b008000e902b0ec802660b9e00028080a4ad0020d0801403135800d01121880098c56a9800160f9d2c01220803d3f000f98821a0875ec900003c824e0801edd002cd8801261553c000a08135610007e0805008dd4e9000040801808e039f000010802e08023ad02f76c80141b54ec0046208380000c080001316e108800c4560900020,
  0x4571700030080919d0002d0801e12b844002601e1a8001e0806943000bbc808224fdc8000c080036d7c4070801e0ac7c4008008005ad07a5848010080013308001511c94950024080006104bfb4803008001b1080035f00879d002040f13c000a0840d5f00016880180dda78000e08010e700cb14827a080013d0381d88024152370002a0800c257094dc80d4080e4eb00084480600dc3f4009a33a8c0008a274d04009e6280f001740804e17011878818408015bb00318080209d634002340800f590078f8801219946c003408405b90000fc8014029354001c1566240012080046301de98801e10000255b773c803c08029d5004d94814a080041b0124808066080016108003730197dd00ce080b52d003c38811855cf680086083d193000574801002c76c00060800f0d0f3c908012082aacf000bdc8056095eea300002080780800c31001b70804c1faef80062218b3c003408dc540036,
  0x25b000014643208004208017cb003ae4801809ec0c00100811e57001d64801e2d3ee80024080464502418080501677e000cc03cc88019e080755f00fde483480805fa101478c81aa6999380024080100f089c608012080d279003334807c080052908a72c80600d66d400cc08004c72af9e480786bc90400261e43d000160800425018edc801a034c90000c08006a31acf48800a08000e308001370273e5003c0ad994001e0800305a54a108048027960000c08b5235000018801215caec003c080f01d002fac80080801e6d08311c800a08009710d57c8801e080043f0170ac802a46fe18002084a59800ba2d22c4024606d228015c08008c30f2300824c112d7800700800dfd0043f8802c0800d3d07a2f080b2036d140012080a057007d288036ac5d740044080357d00258480641c3a1c00440800509c4b4cc8046080023979b378800c080406d0066c08078,
  0xb3874063002e4c4000208ecd8000a0800fa303f804809008007f701b80480ba0800419025260808408df853000018801e0880dcb0000e4801a080da050001e8802402372000068a7c1c004e08027d10786388060028808001c356f400020b334800012102404002e035d000068154ed0000c0a5688008a0559dc00a208121eb000d40801cd2d608003008001cd0120488026470c8c00362281d00012080d4690026d4801c01e4a4004a21878000a8084170011aa4f29c004e06c8e0078a75420c00a8081e75700051c800608001af03af50803853d6800022080089b00c66c801e345c0000140803ab70600f8805e080022d03d95c80020805c89000a788004086774500003080180801f510011a0800c0f8c28001ea7b14c002673f0c0001e4d174c0034080234500b004802608018c100b1708028,
  0x45f78002008050a10043888040042d08000e0aad2c000a067d2800c808040bd00a6e880842bc400004c080018d085278803e0bd6c4015602dc4000640800e6b0256c8803090c5e800140e5190003a08004250068c4801408005db04c4b4803602a0980018080039702b6288304080064d0168f0841c08653e9000088808a080b8eb00166c80120801319023440802a0804307018e0c800a5c32080080072e78000c0801aab00dac080300802a8b000fe0802409732800300804625022be8806a087959100005480060f96d8000e82610c002a0810bbb005398800a75e07c00482482bc001e080069d0af7b88038080959b001078800a08702770000e4802c080085d00988480de1bf0500028080b10700a020802c08001070106e8802808013bb001308801406e210005a0800b65003f7c802e082ce8d0002408072350ab4008452740c00080800d01009f7c804c,
  0x801777002a1c80543666d4001c080015d08001eb03b3f50030080489b0298ec80500800ed102dbcc812420804401be2b6ce80024162490005408017270b1f98800408004490b154080140800287ce7b7880100810543003378800e075fd40070080574d02ab94804e0800095080019108e0e100200803afd0006a0808803561000a80802af10006c0807e0eb074003c0800d21022bfc801801e44400600802513096f8483f202ed980006080042d019334805208000df041c28805c08105000880800c3103c00080144d3438001c885f60004a0800ab5079084802402f64400340801ec500a794809e08004b10f49a080467f1964008c080c17b004c4c8150083d0850001e4811e027f600134083e713000058800a27f4ec002a044d9000bc146b48028608009ad013eb4819e080040f00b670802c083084d000328802a0802fa5002654802e08002e33133c8800c02fe50005c0998980058,
  0x4a4aa00088080006d08000ef05c13100021800007612524800c081956b000bd48016401478000e064ef400180809f950064e4801008003cb0076448002035228000c3c7f0000b20a7724042e080004f2a74c080cc0800779002258803a082577d00008480b0084e5ef00034480060812a5b0001288004a65e40000e08017f503e7dc803c08023c9000cac803008001d3009b8c80041d867400ba18de90000ed2cff40012081725b000770801c080052706b418806e0d035400a0084ec4300003c8282027af80002080756b000704805e080cdd3000f1880141c3510000c273ff800640f2c1000fc08001f740d56880f20a2b44001c931c5c028a05f1580124253380000e080078d0ac7a4800608041090039e880046e7a5000029b1e8c001e7ac83000040800727005cb88056038e640040080170f004dc481c22dffa80116080481301720480a8,
  0x9333bd00000c853a0800eb1196428802608083e90006dc80160806341011c1080301094700002084908b00017c8076080be15000de0803206eb34003c080c7fd0071b4803c088e940046080006b0372c0800e01d0fc0024082c5e10002848066080044323b090801601fc8c0032080161b309980802a0f091c00ea0828dad000128800a0801d7101fbcc80fc0860efb00021c800e0801273001790806408008bd12dea880300800db75e39f8809e080203303b45c823a05efd804b4417ab000a408017411acac88036080a04f001e4c802a08008f90413a880120826f870000ac8010237bdc001804be04001e03fbb8003e01b89c007e08008213cadc080040803d91002bf880060801247196f2c8030080667d0011c480020803aeb0167d880040b1cc000321a2eec007c8f060400541db32c01ce08914b3000060804e1e645c016e335b68005a0864a5d00017480143de4fc0036,
  0x80006709781881d60caa991000004804e4a87e0001c0b00b8000c0801b83023250800207a6e4004018bed400360800abd00a4a0803e0800c5f247b64804e084056d0000b8802408000e90419c080100800713aa89e080e00800c2f049220802839b8b0002a0220ec002c579184004c080013310cb24808002c4a40034080006b05715c80180800581080078d002d6d001a080079d46ff0080849a038800760800097025ddc832a1998a8013e08324a700069c805c0817b4f00015480b805769c037e081a3d1000288800c080060712b10080020808fe100043c803408071e100024c8026080b989006ea88042c921ac0016396f48002c08021d7095a4080182477b0000c193fe8000a08012530318e4803c080384700648c80080243dc001806779c00b40801b2500ca24803a08000c508000e5083a91002a02aec40020081eab100192480180800f470566d480b8080358d04d25c81c4080102100d1cc801c,
  0x59280c034e80a408025208224a100015c80060800425117a38802c08059e900683080d6083baaf00006c80681da18400ac0807c31001d7c80060800823008bb0802c569c4800060801e89011c24803608019b10036a0805a020374001c080ff9d004af4803c084ae4b00039c80660802965011e50801a16565c0066267d900012080276b00184c804e0801d5d012530804c1cfa5800180836c050004c8802041cc3801b605fdc405ec080189d0011c48018194f7c003c0800ef90b80d4800e0801d35002de0801c083fc2f000078801e08006fdc7e35480140bc084008a081197500355080d85fcec0000a2354340062080bc410001d880280909d8001208000650ca1ac803e047cd800120a0415100001480481bd994002e080059f0116b88056080478700188c80280800679221904805601b940002808002ab0110d0804408006bb003218805e034524007e0811ce3004d1085c4,
  0x4b63e8001808bafa1000058802e08011c5003fb48008366454002408079b101853c806a082e04b000060800803b5d0001e08128cb00010c802e092138d00004880060879fff000084801e080025f082ad08042080016f041064801408051df003d7c8082080121d00438080120806ddb002ff48018083067100066c80300802969001e3c80de0807cd50005708024024078000208f5f450000148046080141b0046c881b2080201d027a6480a80805e270029ec803424ae0c005608009230603108096094da405c84b32dc00e6024c98008a08ffa3900001c80224db770002a11ff7c0026040550000a05ef44001e08004cf00666080380805ae5001ab0804c080a5430074e88044175fd0001c0801b730107e880189672a800360814bff000c3c8086080092500407080061cf99c00700801549001cd4800c0f9a14009c06cd74003202bdf000a00800cb557e490803805f1200136,
  0x800c91001ce8807208010c10628dc802e080e3770017e88018080015b06ac38803808153d100011880340801f1b0069608050088304b000080812a083a55b0003fc8020d8a97c0034916b3c00060804813000528802a0c71f4012e112a98004c080002b08001d3129d51008647c20c0046046d28017608019cf00103480a608001b1c1a76080780800d8740c530839e1ea94c00960800a631d2a18804642462c001213f6380054080010719daf0817008076630016d0800a080074f0f8dcc803e08019ed0025c0806008028970224808024034b28003a08f694003803473c00220b4bd00006381d5c0056080055d06def8801008034450485588050082216300138880940bf1f0002a02349c0030080959f00105c805608455e300007081000afd7000b60803a1f03371c829408b5fff00002c802a24f14802f20803a5100068481b20809b77000760801001bcc0006008003730441008014,
  0x800b2349f9b880a2081c8c10000dc800a02b6b0004a234d9c003a0800761005088801e08028d90006e4804208000d35e5b88800208001c98b7cd48004dab5fc000808001fd00764c8076245d60001808002696cd0508006080963100030c80260219e80034080142f217b908030080096b0062d0806604fefc01d408beff900006c813207207800260801945000f4c8024080327b004504802e5d4638001402236000180802ea500a1f0811e0800139039d2c80fe08007eb0077a8844851f22800060c0684000e08059990023c080060805441003fd4801807a7a4000608108430003e880480800b15002588806a01cbb4003608baedb000048801a0bfcbfb00000480221051500062080a8d7007cc480660800e2f002aa080a80800709810d3082620800557006dec80540807de9000f6c803803eecc005a08015f7001f40803408002510130688042087118f00006c8020156364001e08000df01a8888078,
  0x96bd5b00001481900800bcf00b2d480186d1bec003c0800095080013d3294cd0030080091d006c6c80b40800905010ddc801a06c58001000850f45000180803606ede400380f0b44001c082872900090c80260803b71032960800c0804dc900a65880169ba2c4009208001cf17eeb88064063ab000e0080ff2b000a10810008002a108003770103b10158080057700a580826ad444ac000a09865800a8080009d080010f072b2901e2192f1400661c5d48009a1074fc005008009850078ec8004081543f001cec801a0a10980048080075106e708806602802400102fd054001e048ed0002a721e9c00180800067826c7480123f391800ce3dfec4009c084e49d0000348022982ad0001a080205f004444801c08d2dc00606aefcc07a00800443004844801210d96000183e4d9000060800d1300ae14804c080269b008ae48032d6b068006a0472d40026,
  0x8310e100061880364650cc000e1670000016080042500495c8032080020b260c50800c7eed68003a3000003ca15ac80541432d4007e0800089021fc080800803f0b0005c0802e02cf1c007829dd7400440800515003f048238089ca6700003c81c408005a777a9dc82f4077a2c0142080103d0172c8806e081012f000104804ecff3d0000a08001510800161013795002008faf5b0000148012066218002a0833e990008fc80760800ed101b5e8802a0806695001dc4802a0800ac1093db080023f21dc00640437640008080032bbb9924800601d078002a1890d40046089c8ed000078804e597a14000c080014b080016f011ae5003018237c001e0800f47022188801a05f39c00f6087ce1f000028803a08003f1136a1c81d00360f4038e08021af0032b880560803871000c04802a030db800782bc2580058179fb8001a08001df0bd16c8060081267f00341c802208060530003908056,
  0x8030e5002dc8800c0ea3e0004e04db340064cef61c00b48e3adc039608000b31e37f880320800fad00291480600471ac001e0800481015e9880240800511008c008012084a38d00016480180800dff0042d4808208123370014b88026035264001e080006b7c38a0801e04fc0400360372b801da080468b000b0c805e14263800560803d3f000854800411226c0042080085f04e3f08054080060d0232c8805c0800097080075702885100040a2ac8005a080302900054c802020321c0030080085300e954802a0803607015a40804008150df0000c0804e0512640044080152b0e333c801e0802803098da0803a27c0b400d2401fe805b402cd200226080b6b300600c803e080013368ae4880180801d9500a6d88040081c843000c48806608001bb0b697c800247d8780030080067921333880160833d4500018c803e0ce9b0005e078bac00140600bc00360801b6503cc40801c,
  0xb53b930000088036052dbc0084080179b007a4480ea058550009c0671d80324080121d0a2e5080b2080277f0113c4801408c920b00002c80060800e7d002068802808003d1005aa8802408663490000608024082f01b000618800c049ec0008a080d16b0004ec80e608000a708001e70c602102580827ded0007308022080aae90001d4803c09ffb4003608005cb005718803207b6f4005e34aa180042172fa40066317bf8005c08008050258e0810e0801b9d0037e48294082de3b0000ec800c080038b092d44806c082888f00007480ca0806a3701a14880120812d73000aec80ba080038f107b80803c080032b017bf8801e033fe4003c080055d01d4b480c008095b1000a1480180281ac00080801e3d001664800a23fb80000808000b505695080040b81e8000e08022310ccfd4800c0489f40012028d900082c6ebbc00240800647005ed4822e077ec80186081affb0013d4806608008272613f080ec,
  0x8006fd00b388801408004cd23d9d0805208119e70003cc80a808023f3047874811c141b5400782551cc00360e6908002a08c49cf000014832208858a100003080027dac4c00880e874c0002ddf2180024788a500022403b3c000c04d16c00145a0c5c006a08002e70430f880620b107c01180800593017904822208383530005408072050d3c010e0426c000e60809589000a84808e0801c4b0586388030080068300b688801405e9900016092acc002608005d5022fe8805e0804a030044648080082bffd0003d480362ff890004c20299800260800c73004ab48054080539f00c7648030058304000a0be5f0000803fe200114080e1ad00071880760ada6c01be0805bf301129080243fab98014408009fd00d64080220802a5500f00c803008031b1000744802c081ac1d000374800456352c004a080260b038b2880307591580018,
  0x246084001403b564002a080089f0757908094080271700c588802641cddc001e0800815026fc0800c08009350abf088016080008308000d3116ba5003608005db018270800e080300100073c80420808233007ed0805a933bbc0046080006502c07080541f33c8008408003d106060080321ff4840078082ef0f0000bc803c0fb7440010140c1c002602ccd8002ac3ac1c003a4d1f00003c08dc423000048800e080094d3a463c802818b7fc000808117ad00035c805406b63c007208000472231808196080004377d21c80e008001150604fc80e208017b900105080180804c0f00342080020800083080042503733500eac4076801540854c070002a08102080107b43a00481dc50c3a40006028a08002e08016a90023dc803c1640f4005008000491a712480580a86b403a208009f70033f0800e08011e7001f94803a08002d700906080120805387000cb4805c080023b007c9c803c08001eb0431fc800a,
  0xb2838400249b65a4004a5cbfb8008a9b149c00421eaab00004080006108002ef152029000c0786f0000e0417ac002205a210001a892ab400346c6ccc000c0803dc900117c8014021a4c00c00e8d5c00a008024cb03cbdc801a0800611019f0080469d0ddc008002ae5c01c6080ae8b0001988006080a9df001c448066032910030010a910031a0804c0701fabc808e03dec0004e080265901e96c80140b9cfeb00000480fc0804e950045d480580808c9f00168c80081e355c0018080adc3009b24800a0800061080006b4fe0010006080032907c77c803e4787d8003008151e50006688022597f8400b40800f4d00a11c82a64c0e60001a24c314000608006fd7b5320802e05256c00201740d400460803e1d000ee882f6080199317e9cc801226675802803cbe38006e0800ad9406bec80100801ac9005a8480ea0800a7f0787988036,
  0x1fe18002402cf100002080366d0095d4801c082665700012c800cc6443400300802db500201c801e36ba00007a1fed7c000a080026b060dc880960800d3f4a36dc802025c3f400e20f17e803840800b2d0030c080c008001a3051fc081aa0815f79001cec8156080134f1b684081806510c0005637b4640030643d8c00240841b8500029c806008010c900b7ac801208b670d000088805a04d414002208009fd002430802604e2b4001c28ea14001408000c501847c80220563a000620803ad5001a2c803609f6bc7000010803008021c10062f0802a0236bc004e0802eb703266080e80800935038a30806cb88c180002080911300041c80580802851000a448020ac470400780458d4000a042f00063208011a5186fdc80a2c674180010080003d697d58805008dd70b0000688006080035f01b004801808005150606ec803601cf300010081a2db0014d08006,
  0x7f0ac0036082709b000d188024082439d0001f08060053990004608001cd080037101f975000e080224b0016e8802e0800025233bd4801a2a0c38008e08003cb1e180c803e0804291005fe0804e08000c508bc9c801e11e448001608000bf037df4801414e82c00c608014e70345c880fc0fa250007cca18380096033e4c030e082ff57000050815408005b339136880180812b87003018802c080015108001f70730c100600824d07000200803c1f8118003610d21c00f423c07c00980337f40046080062b4e0858807808001a32c86f8802c10b8b000240b22505000008813026fdd80020075f0800700805c1d00a5a880980804d8d002308801c08001f306b7008042080b4bf00660c801806414c003201e038006a080c6350089c482e8080022300b424807a03adb0026a0805eaf006e9c80f6080fd9700527080780802f750033a080de0813679000974801208868d9000040807210ad340052,
  0x8043330007dc800405fe8c00420e8bf0004a08002f558ccdc80fc080011949db94800a081317b000e10803c08028d9029dd8806e02d79402ee0800161311e60815410001c1171ee88012044cf4001801fb54003c056a9c000601fda0013a080151f000b14803408002e704218c81e80801369011f3c80ba08000fb08002e304c88100a615a8fc006e0800f3102f40880060800199010ff4801ea92950001608003e5003abc80660800fa70030a8805408037f3004a708014094fa80006511874003a048348001e0801583012384803208015c5003448803a08062270107ac800e083c32900005880180805d31007d9881423afa3402942f7eac006e08003131f6b20817e02bf44032a2334f00084080063d00e1a880260804a5700700c80640abad4000c5c829c003c097d0400321dc380001e99c284005e05899800021492f400042b01f4002c,
  0x9365ec00be08003372499188146078a94001e080102b039070801005dab0002c080975100f03880180828aa100009880240816d290011c080ca0800685004d94804e0806e7700afb0800e01b2840058080010702ccf480680806fd70009d4807c08578d50002ac80187aafcc018e100015b1d64b0810608058d30002ac80b00800b514cf9f480061486b8006a1d5614034a0809cc10020f08240080098f026090804608030df00270c8048080502900056480260801795056c188024062720009407b2b800300800de700601880844bbf1000020800d010d1fe48004080045501f68c8036024648000208020330223c48036025018001001f27800327a43d400a605a8e80302080819b002f448180080296f00145c82100802e5b0019cc8010628b3c00ba0800f0b0044a08030046ec0015e080f66700014c801608013430d084880301d28a80002628f6c00280801039047bd48014,
  0x80107b020728803a0800d551634c48020914bc400480828535000224800408000650fdfec80181eb5bc003e080069d004840804c08002d70bea2880023999bc006a080008908002ab04c0b1002a08016d300155480fe0ccd00007e08002691557ac837e03c9b8007e16a9cc00d60800269013e60805087044000e24753740020082171b00016481483bf1b400721f4448008ab9e55400620800053080013903d6d100160801de103360c807a0811617004430802408054610033b880161caff4000808007cd0042f480e8080e189004a1c804266f2e8003c0800059057c00803808003b90046d08046185b2c0146055d48003a08199390007d4834a661610003408003c799b0e880961d6124004208001f303b1d8800ecbb6ac000c080673f012fbc801e0801d5d000c3880540671c0000c080002b064028801e059efc00ac0803a6702fe1480140802ea500941c80120810933001dd8802a,
  0x819acf00023080360868040028080d9a9000144801e080095f0b35f88072080003d059a3c800c145e24009e248360008e0537b40008693e14001008034ff0154ec806002c57400301d10fc01c804041c02ba0800ffd00775080420209e400e8081132700120c804411cda4002a081abe5001b8080480fd490027c251c48007e080c07d000a6c803c08018e5000c2c8004080473500135c800c08aa5c000e08001df81c4588060080163302b5e8803c032b900028964ec0004e0800727034efc811008036cd001b1c802208002096c894080180855d09000150804808002f9080700800c08008ef008fb8800c080121f05bfb0801e627594003c080012529f18480729350880324081d527000570822e08003d10069b4801802b884004a0391300034080010708004430115090008033fe8008805b99800ce1c567401688764dc016c0800d6905595c8026,
  0x8002a50080c0801c08472db000468805c03f4d0010e0817f35000d0c801c0277d400480d3c5c002a1b02280264073dd00168082e8f500030080444656f8002e18354c006e336140001e54f97c0156080b8d50011a883e80800ec3006108803c33eaf00086939f8c0012080be93007d20807008000e505e800801208008dd02fdfc800808036ad016abc804e081500d0003b08004b20c38001408024bb035b00802e4103dc002408001c902172c804a08002f50ecc788034080377f00df20802002fb6000240828ead00008880540800bcf009eb08078082239100044080fc083de5b000638843c0801741014c7080320226ac001608002e3004ec0802a08017f50522cc80d4033ea400ea0800e2f004eb0801608003fd019794803202602002a004c2e0001017508000241bc07800063f7104000c08fb6fb000054801e0800517091b48802a08057d100090c801a,
  0x1e4e0003208c0c6b00001c8046080137b00309080540803f3d0398b880060801a050081e48018335f1c009027e57400b0080856d011c0c80ca080023b7bb08880120802e010b0bd4801e08010b1559e78802c080085102338080a00800445005340803e04e6f402681399bc002a15096000300800653145140808ca11c88010808009351200888090341698003c080003b0800337054e810004080194901dd18801404fbd0002e08334130000cc8042083d3a3000090804208006c5a16364800c08007c330327c800608007e1029508802008000c565600880a00802a25003228805c08029110a709080ca083f4c05720802027000ef8817e0800d3d00396c803e08000b3080035f016e21001c0863d8b0000788018080a1ab003cd88056080659301c64c801605f5e0002076aaa0005e0821c47000cfc806608003a14de6f8808c0808bbb00b18080e4080050b01e5088004bef53000060bd9cc00560256280076080b1310007148026,
  0x1218f000020800a9304c0fc814401d89c0028186e34043498810c002e3b23b0003c0816bd30008e8807237ccbc0012443d3000080800683276c80800a08004190311dc800c39d41c0014080177704d374806ab294280002a09de400721a2210002e02b9bc019e08091330061c880ae6590940194085abb10001648156443d58007808009896c132880401818d8003201c144000c024a7c00841666e4007608001191e5f28822e080089b00c7d48180360e1c001477a81400a8b45a1400a80800acf48437c804c0208ec00500801b3b05948c805810c1ac001e195a80000c01ff98005a08009ef0039cc81ac080a59700179c821a085297500025880200825def0003b8801c0800167079d10808c080028d007dc8803c080010f08e8a081086e4e5000b40e241800c60e5ba40168080b2b700146c8016,
  0xbf6b98021008005cf00f0a8803816eb980018597ed8002a081c4930009ec8030083048d0002ec801e022258000c4a65a000301e2d800048080e1bf0007d08048080116920d9a08012080079f150af48072026a3800b405323000240cdca8000c20051000120800fb52fc164801c08e97e300005480140800355a47f44801608009eb00906080d417d718000c081a85d0020608046080188503f8dc801808196ed000114800e347168000608001f31319e480361d8db001321eb70400720806a91000ce880c608002dd04eb248012050af800de080189b000ba480280800a7bc48eac80b4081e9730001a48012085440003e0800d8104cb1c801208020ab0e6f2080540825c7b000508801c080395b049d4080a40804229038668802414bbd000160800035155364808c084fbc500027480242b1e4c003423fe74000c080015d04ad5480500800a63119ccc81aa588af00040,
  0x8001fd0a8418800a08093f7001b9c801e0800a99080f8880320c3e42b000004802408155e3001a548034080092f003f9c80020394300094dab6f80030080052f0207d880080c29180010080326f0011b88014a4ee10003c0804c0f007b68844802b4580050020968000a0800f5905c36480867e5668009a0803c6b0068ac8072127d1000980806c6500a48080e2819534000878227c000408005575c45648006080179b04ae0880140454d001440c6b180066097da4003004e16c000a0800f0b029688800c0885a3b000030805408130b7001128801a080198102bb6480042ecbe400c8080073744bdec8006042cb000420801639003fac807008001bb00941481b602454001380840571000390843e080e0d70014ac800e03000800120bee74000a069000003036156000240800059203328801a8054bc0004080653f000d8c8054080c433005c7c8066,
  0x37362c0060041f940054044e2c002011aa6c0016080050986c3a0801203f87c001e06db000068083346f0008f08024080cff7001e288022347e2c006c080010d0c945c80140800bfb0085e4801c080039700936c802a050cb8000c03d800009c052878000208034550023fc8058034404000c79542c000808018c70219448070442914002a080a64b0002b8802408002510ffff08032659bf40162080ab0500204883d0083945d000078827808a58bd00003880883796f8005c080386f043030800a0ce004009053d8ac007808000e908001252a88ed003208016070014f880240bac20005e080d3fd00513c8042081d23f0005a080141f50b8001608018b9042ec4802a08129d30001c8805008023631003a880280816fc70000a880364929e4004807d67c003c081e92f001824803208002a10800679007d51004e027ae4003c08007e1130214804002415c0002,
  0x77194011808003c726f66482e4326f44001e1ff5380024077290001216abf4002a07d848001c08001b7209a00807a08028610c146c801c08186400e6073768000408001a5027f00804408003710e13e8808e080753d00195c800201ca7800285d57480012029c1c00427192e000547ac238005608037030161248028081f2a10003b480de26f700002605f80400222dd590013208002a500d8e480de9a1550003e080bd9b000644808a0812479000640806636e05402e216963000180800713dc2400806a0800d010015cc8066196f20003808240ad000290803499bbc8002a0a06d4003830d924000c3cfe2400340808477000a2c80a808001af01b60c80264562c8030c082d300022080040708b2b4803008044c903602480300808eab00d884805a08006fd00e988807208005db004d348038019eac0028,
  0x740718007e0818ba100153c80600808e1f006984804e0800e3b21c2a08042080169300476480200801459000cbc801c2123f4004a080098900d6d0805a0506bc004c1112c400567f28680100080668b001518801e0800095038f04800c08011d70081e4802a08038d70057908008080ba65000160801040c8c00006039a74001a080e2af00028080480800b991e0d90825e08000df03d384819c0810b890004748090211cd40012d92078008c09c620003083054000e426495801e6023c1400c435963400d409f7fc013ea3840000660806dc10005d4800a02dc60003e080518f0005548028432fcc0006083426b000438800874b79800402b411800120d9d64006c097567f0000248048080001308000e9a7abad01267c34a00030080003508000fbb20381005a08351130004a4802032525c008808017330ec43c81ac0831a9b00005c8220086d9690001ec805c,
  0x2f6ac0001e080441700c3b480020f770000060809815000cf48028080f23b000a5c80480800a9f00288c8032080094d00cc1081180800139340080800e0936a29000034808a08344f3000350800c0800dfd005e18808808031c3001e78800812ed3800e855ea38004a16767403781128a403c61f6b880024242510000a0800c8905fc048042080091d052008812619a73c00740807d1d0019b48028d7571c002ad16b80000808008710ce810802202877c000eddc170004c06d0680072183654004208003cb29d270802c173668005e0809829000a2c80601279bc00020811539000118800c4adce00052081133b0004a4805ab330b8001e0801475053694808c0802e19000cd480420345d0050ad61c6c000a038748004e0835e550002dc81227e7748001e3bec0400285820fc001e0bcbe0000c080001d081fd88048,
  0x800dc7011c7c80ba191b0800f84cde8802e82ec4780294081b09d00197080a808000c701c8e08030165a00001608007f700684c800e0831a3500069880300dcb88004608009590b7f3c800608004cd00774080184778d000245ccdd8006608030a304a0c480206a850c00580801613087ce4800c91b71400660802683004b18803204078400f00b17540064080bd6b005bbc8018d60d34001802daa4007e1617c0002a31589400300fef34001e08001dfcd4e508048080004fd06ec0800c0872e03000108801e38fa3c0032080138704d6c88042080028700b7ec80340801e49000ce486da086931f0000b8806408003a9005e20803008002d708008290054c1005c08c57110000688010080855d005f2880ea080223900627c8014a705fc00d208000b5080011b1cc8b900040817a530000c0800e0c92e400120801d7b002a8080160801609025a34800808003d71a9bcc8004080010f082704807e,
  0x803f0d000868800c080050301f160805a080013d080028701748d000a07d8680078c1c5d80008080009d05be3880580800071029928803008013f30096a8802a0800047080023b051145008408032f900225c807e06a0b0009c080c3d1000ee8804408006cd003d308016234e640030326274001a7796f000180800653006800800a45af8c00060800a990025e08020080010706a720803c3860f800a02d07f8018818375801b06a98380358080004f20203880540835d05000060808a7405d40032337108000608038ff0003ec802e2856c000c6080118d0011ac813802e0bc00180801cb700249c80200550dc001208001673bf710801e18000350bd25c80040504e400780800ae50017dc8020080036d03cb24801e080adff0080008010080004308001c1215521000817abf000040803bcb000a38804408018771e85c0805408000a701b77880040800ac1009570800c0805399000f78800e081890d00089c8028,
  0x8001b71781d080e00a36f00096080319f00fa54809a2475900024092ef802de081707b00083c80a0080013901b90c800208001010363f8807208014e70045948036081aa4d001a388006a7093c005e08000970369f080b66d70cc028208001670800443015101004626b3a400b60dfa68007e080040743ea7c80640800eb95f16e48008080050906c004800608259ff0006888088411888008a01b9fc00b408000ad02a00c803208043a50005388040080069d01fb48800608137c500036c8018080fe2f004cec815c03bc7c00a86ce13c01ec0800e756f8394808a02a5e8002c080be8b0001f08064080042d1cd868800c080017b0e0370800e2df874002e08000e905dee88006080014b06f66c80c24e9fb8000a08001fd01a97c800e02ef78000c080008327b00080280800595024630803601cfa4002c080150501daac80520800f0700313880b608006411b5af480de3f332000061d1f64058e,
  0x3d01000220804513001cbc80064f3ce0004e2196e400a208003ad466c80803808414a7000230813e080010708003d7041b9d00d8080ae13001bc4812608004eb003388802a01e0dc01f8080398b0635bc80040802b310603fc807e01aaf00032080206901aa74805a03737800241737700034740628009608000430d5cfc801a0803a4b018028802808039af000df880480801d9f01b198807808002410075a8805a080062bacd33480a80efa54002408004a3012b34809c080922f001554813a08022210080e08196392a9c00140800eb10086ec80400ee11c01640800a3d2b4ef480de0ec348004c08b230001e0ad58c006e0811c5d00068880fc0800089061b2081da326c54017a0c266800582fa648008a0800ec300d3148020045e840022091888500003080120802f11001b0c8066041b80005411d6a8001a0913fbf000034804c1ef03c007a21a9180094,
  0x224aa4006a080035f006990823c12f548022608000fba1bfbc801812ed24003c08020fb0054fc80ea0851700014048da8007005f8980012080101f3e5644800608c955f000018805a0809373005a54800e2777380060054d480024305a2000ac031968001e01ee64001208005bf187ab880780803b030037c8802c0800ac1003ce081c85beeb000040800133080021d031ab9005a01ffec00362fad38002c080146f0029b080300267500070080011908002b30119710048080002f080009507bb41005a080022300e37c800808005cf3d4a2c804c08021af00f354801a08006bb068a7080c464de08008c08000fb08001f70712f103100810cb700099080e610f7b40072080135730bcc0801602c4fc006c080366d00f93c801e08004cf016380809602972400184eccb4007e096df71000018805a08a6bb500008480660332e800bc4526f0016e080222b00f0f480ae1cdf980024,
  0x818ac7000388801e08fd033000034808804583400240801da50050dc80203851ec0066041f48004c0800b3f02913080f8080267b018a0080060800db702152480780800d0f001a6c800416287c004a615ad8001c08024b5067c5080020a000c00348d70a400140800dc901fc048010080036d02e4dc808a02e2d8003608029830c42e4800802f42c00a0080035b044d54808c0805e75000f8c81ae08000bf0252d8804a0287b401ea1ba47001d60beccc01c00800d852dd914807e08010a5012078802a6bf5440020150bec000a01a70000260802e970075bc80120804dcf0032908072080b9ef001d0c81420801a210072188044080076d5280208010080032b0800529007981003c0d8eb80002196b1c00545cd9dc0018080058f005a04802208007d32056688042080002f080021d0a4dfd001e08003cb060e5880cc0814b5b000750802a0e987400560800049080011b0a50510022080023b0431648044,
  0x8004bd01267080523471fc00060800c0775dc80803009f720003c3baf780038080044500c27880a008046a90331988030295c08014a11cbd401e2ae29c0005430da08000c03098000660800bcf0b0ef48006080016101a168802e080007f135e7c8078080341b004dac8038caa60c000cb230c4011a16e6a0020e08001190800443014f6500860b15380024083475300023080480812e0b0003e08024133748006601a14401540802221000924800214c6600006080ca070002b4803c7e10c400280833b630000fc803c6af434001e4c6db8003c080463d001b6080f008000e5016b0080de4fa5ec0012080080f0d90e0808c01f598001e080052f0ce09c80360493a0000627f6ac000a0800407005040801e10c71c0024080ee090016ec805a08000493940388014080035f03de2080f0080101f00100081a21efaa4025e0800013080003d6ee801026c,
  0x8016a929def080069405ac000c08234430001ac800c080085150258c8004ce766c001808003fb0bcd0c8002c7b7d8009008006bb05b558800c080136d0073a08018080177b008d5080a6152cdc00b62c77d800e8081ad230003d8818e08669df00019c8142080226700a06881c2084c7e900005480a808089db00231c80c6090768024807e178005816cde80024080049d004b60800608385970003b48026154e68001e36011c00123b846800180818380018080357d02454880160802807088cd4805008000c108006f102964500340800f4d01b09c802405e3d40032044a080048083063100057883d209638c00040801aab1717ec805c12e88400d608002f90e527883680801c9904521880404da408004a22663c000408008f5080092300192d002a0640380006080221b05ca6c800e051aa0001e6eaecc00a01e660c0038db0ca40078080a81d0003d4802a,
  0x800bb7015d80810e1529ac009201d240000c01eb4800300b8f8800640806305000f00826c08354190000c88070080b9dd000138800c08143270003f0816408238b50002f88324021fa0006408000a30a67b88132080004903da7c800c080854b0003548006082088d0001b080022a6e6c001e040790007c04f9f800321262fc00720809deb001570801808009e300d6a0802a0800a7500c8bc802e08ff70001409fad80012083c1eb0000f4801008029d50266ac806e0800737002308805808001670a540880f008093a7005aa880ce0801669041a94814e083adad00006083c80804555023c30806601ad94000c0560b4003008486dd00007c8016bbd220003008037ab0012008030d828e000320813c7f00017c80227cafb8002c316d60007208016130095b480be08042f100714081983fbf10000208079d50020ec80a638eec0001e080001d3a78bc800e3c1958000c,
  0x8000bf0c3fa0822608033cb00d50c82782f8a240010080095503e0ac8038177fac0018080cf650015d480340a62fc003e080010d01e5c0804e080229d00067c80400805d470095ac803008030e50730bc80323ad7e0000c0804d59000518801c0db3f0000c01f45800a408002f900a01080220a6bcc0030080070914eefc80e0088f32f00007c8058054d7401b00800b990269c481401effa4000a261f7800061fc05c003208346c30001b88040203ef8008c9ea1a0009c08029ed000938833c086d5610000b080c0081352b0002308036081e5bd0008b4802208002f500a44080182874f000060caeb401320800167024de0807eb55dec00142489d4003061a8e4004809b26c004008000b318f6248006082f83100078080081dd01000b4cb36680004080007102b500802a0327840006081341d003a20800c0801d5d1205b880441766000040,
  0x4348c0010103b3c00140805a17017b24800a08001df01c1888054025e60004a01d4c400520801319039fa8805c3b0c30000a080175d027da48006080025101fd70800615159c005008002dd03edec801c0d3944002a093b28006e7d41c4006408344ad0002f48102082ab3b000270802401e3a80180223de800a8080028107b7c881da792f54046e08ce49d000018800661e7ec001e0807195014340801a354c4c009a6d9518002611da34004e023230008e8dae84001a0c8c200018080016f080028d017ad100240760a8007208016b50546ec8058080055117a1ec800e0800239018b188024080258d003c5080180341000030045aa0003c080e0170012b880300801d69015ba8806cbe655000700841ac70000f0800252f61c00660801f670091c0802801cb30004a10b84401ea08000a708000ad04fff901bc08003050addf080f8,
  0x8dd80000300b06a00030080010101c5c0811a0805c6f0012cc808a080056500a488804a08989cf0000c48072080afbb00158080c00800d81190f00809008d1da100002081a208005db00525c8002080091d0094288012055b4c005808043f9009a748078080ab01002db480020f7e70004c08034c90360188020080179b012d1880a20d18cc01601e1ac4020c58643c00a2b401b8007c113a60006c0808f5900226880da0835cad00008c803a13116000b40803dab00cac880c0080062b00b748800e10a404004e08000fb779500801608029ab00f2dc800808042dd02216c811e8d9048003e204af400be080007f02a7b0802c08197290006c8801e0236fc000a08707e30000d8801a0958ea900001480963768880456050d34014a0801ad700c0f8801c080010f1c0bf08042080020b00c3e481702b0ea4000c08054610234d4802e082e25b00061880140800fa1001e50802806e640000e,
  0x803b9b00bce0805808000fb08001010119d1000c0801c09000f188014082250001808017a50ae50080420261140022080035901b978805c086d8000de08b0e9300002c808810b6e4003c0802abb04197c80540806c550053dc81c89de5ac01be02ec88007e03ee7c00dcc9a6bc004a0800623004f40804005784001eeb9ffa4001208002590800287024f41001e0848a9100049c800a12e67000540802d3b00067880600c8c5800120851763000234801408ae3bf0000ac807e08000df0b1ec08046080065b0162e48006035778002a1316dc0066080892300076881b8037bf800540a04f0039a081a99500021c81b61eb490007a0803d1903ed14800403b73c001e0243a8000e08047dd00dcf48018080227508e6c4804608003e50122408024080061f0049f88050080017f03bd28800c49cb40008e03ad34006608001c9040e788030a5766800bc0812619000c808040,
  0x87ca4100009480960803e33005450806a22cc1400ae080260b0038a0822e2eacac01c20835ecf00078081980509d000840800a391ff7e8812036e508009c141ff0001408004070108c88072080009d4027dc807208178cd000da0802408001611464b88018083a2bb000458801208027c101fb1c80be0800b11001428800e08864b900002c80060920e0002a080072701175c802a08052ff0083c88042a191f40004025794008645ee60005a0803d7b00059c8024080138b00914c800608206fb000398800a10ad9c004a080021d99677080780d3fc000248bcdd80012082b7ab000074800404f11c0008c8981c001c08fa8cd00005480ce0cff38008208002b308002bd0058ed01be0800419080095f003cc9042c0809665002e108042080026900b974801005049c002c0a234c004e02fb18003408006a305139080121c6404001e1e867000785fb44000a20ad8ec006e,
  0x504900018080092505b740800c080007f0465788018219b58004e08011fb034d0480441fa66c03ba080404500076080ea0800b2d059d4c800c0812a2d0000dc80840800d013f84ec803a080337f00151880a8100998002408021490012608026098624004c01e60c00240800199025aac807208003cb010350803648d55400060800b9b0c5778807a7f9f7c001c0800a610243b480f208005279bc0f8800c1fe6d0009608001d354024480640801b230103d4801e080028d008880810226e40400bc628db400a00885121000024818804b67c03de01b008003a086cf0d000024802c080015d372424800a026448001a080645d00188c80360800851012848800a08015d70dc16480d20802a25001740800803bbf0000a73512c00802e580c0040080daf5000354808a0858f5500016880180803bad0014588050057478001ec695240024a287bc0082189b10007a,
  0x8c8bcf000028805a080782b00f6f4805ec29928008a080346902472c811023e8f4057c0805071011b64804c08010fd1f113c8006080023b0218b880aa080098902ecac803a080015d3693308054080c1ff0008b8801a08005950040dc804208007ed3daf5080100800095778530805a08017f500378c801e0800ef9004560808c087554700002880045de8800006851fc400669af9080012080027713f77c803c08000899f225c800e08087bb003790806c0800427004ca8803a5f832c001e5b80d8000e07d25400c6086900b00004080dc16be880006080015b00e0dc80480f06cc002a0800133124ab8818e73eefc019e447040026202037c002c0dcb74000408058df02898c805c2ba9cc00127015400064060f78001a08002b300725c81560803c4300d59880fc080011b0603e08034080170903dae880142996f00004081db21000228805626bba4001c08010e72dbf34811a,
  0x801b55001b8480060800b3f01bb4080560808f3f00526c804e08593c500003881d861d7a8017051a1d800b8080090701e498820a0802615001bfc800e1f6078004c0801c8b049ef0801a0ee62400900805a4d00ed04801c080039759ed948026080067f086d08804008007e110f45880320300a40030080065bc719fc81b40342fc019a08017b30bf8288006081193300109c80280800cb503fb7c80180800b5702ad44800208018d1002288802a02a34c001c09bc9400024a38d8001249159c00460822741000168801e080047f0e4ad480aecc831004a604dc840022080025f02bb0080502afce000de882764010c098c340018a1ed7c003e080009d08f92080100801b2510e3c0801e0811e5d000564803054734400840800bf501d8448008179eb4003c038014007808e775500005c80783d26d40136668508003e0582dc002a0800dc700bb288030,
  0x42bf5800a201f8b4005a082bf4b0006c0803e080116301cd2480120800281080035500c321003492986800060c6a5c0032080487900101880580801223000c78803c080438d0004e0802c3067480028080115f019218801e0800aed3c0e1c800605601000020802c0900060480120d9ec8002a01afa400640285b4004e03123000060802a7300114c800809cafc003c080179b03adfc806c0de10c00720800301012080802e1e1fa400440801f010047e4807c061ee4029c2fdd34002802423401bc080872b0004bc80f62cb848014cd71aa0002e080097101df6480380801d95000f3480280800dc9029c94803c0800db700fbc48008080002b0c205c803001a89c00b804a2bc00380823ced0001cc8034054b7c008c099cd4001e58af8000520801981025f5c800e08000a708000ef02eb410042354c8c00300d711c0028083724f0000548060,
  0xf30fc007a08112b1000c88801e08024d700074c80240ca2f400286c92dc00ba0800b110017a0830201cb44008a03d348011e022dac01b864b2bc005a1926f80024080611b00ea208022080d523004b0c802003c08c005808013f9000e04807a08065e3004498803c080008b045100806608000d3080029502f4c50048a75b44003a0800e350051f080306407d0003c0b8c680084082d4610006f0802a03d2e4006c02d84c02100801ba706e2448320080041902236c81360b551800d40a98b00048080f4ed0032e080dc082e20500094880120800f430b37fc8062c02380006608227b9000a1c80106716ac000e174598007602a1d4000814180c004608002dd0f88b080140ad110f00000880de080380b00fba480286450b400140800083059f2480040a26b7300000c80181b7b0c0036112d100096d4802c01a04c75c406a6,
  0x54054005408db86f00005480480828df5000084807e08000470800097898669004a0801ca300421c82ac080206300359c84920a892800160800dfd006234802604d1a00016080098526d41480020800c0b0085f0801209a4fc00160800e87004e6080f608018c1006c6c8018080040f0424d48026080006d08001cd091c59003a08063eb01626c805a032fd000421d700c006208006b9038c088082080011906eff48026080120d0184488070023268001a09aa84003c02477c0042bdfbf8007c833af000481735e000482835f00026867f7c0018080166900e8fc802408003e5007f6c81a80800abd4433648588080071f080c64803236acb80070080004f3cbc88800602f6940068023e34003c01ff9c006a0572400032065a8c000a663a98002c080013901de90804e082619d000104800a08027e3013ec0806208134ef002b1c803627e8d0000a08020c500ec948030,
  0x80020b0122048036080285b004d70800e5f479c001009b46c0060080105107de5c801a0800bf5043e40801c943878007e2b33a4000e1000067113f90803c17cf18007008038a700142883980843c610003e880300800c075ef9a8835e085190d00003c8054080591b000f9c8008020ad4001208031c7010630802207bfe4000e0815d25000250806608046030055648016074c580012080043f0c2fc4802a428220007e6e772c002c86d124002e08018d1094a10802c080013d018a4880d8087188001e24bbdc007e0c40d00126080064d033c7482fe0800805212d18802608632c001e2e13e000b2080076100297c80bc0803dbb0027148090080148d0017a481920619c0000a08006d9744e7c801a02eb580090080118d0013e880460800115080032b039f9d002c093a94700002c808e08001dfb471e8803008044a500df38805a081546f0002048048037e9c0068c51db40004,
  0xd31640006628e7800200254a8002a08009f7001f1c8012034f70001e08050ed00122c80282bbfe400202db2cc001c06cf6c00020b19df5000008800415b46000200802f0b047ea080661d327c02440e89bc028a08007e1a74e3880dc25fec0006208805401c615c450021608024cb00075c807a0801079001630800c084ab6d00003880280802dd30029e880300829717000d98800c060cf0006c0959e8000207f4e4002a84b140001e0801c8104927c803c0807957000554802e080729b000c3080e07999f00046080c641000324803208009f50b6480806c080085d07383880d05c90b800aa08002830394048066592ef80312082ec3f000184820e080034705680880300ce268005a05cd9c00380800abd02b3fc8072022040000c08022e500db2880fa0242040042080075100339080660839cc100006c800208006a10407608082,
  0x8001c908001cd00804d0054080041915194480740ed6bc000a08001671169408042080fe9f00056480320894319000028801e86e19c00a2cef5e80012080269b00100480720360d000d808006b901e32080e80800c415908b082d82ef720007008001070ae84081b642a20c00320846c61000050804008036cd007bf0808008000ad018a30800c0a77a1700000880900686d801cc01e06000060801f750103148024071ebc001e0850ac10002d0800e08005092ef0fc8012077ef00016535a4c003808019ab00a03c805e07fb78001801e3d8001a08611bf000034808a082834b00010080100801a7d0323a080601a5aa0006223bad400104fb624003e07bd4000900aa92000180805bc90008b08018537a40001cb8b258006ead62cc00e80800a1f0038ac810a031528035e636a1400265d5e40003475cc18005404bed0001e,
  0x5d2720000a0819e1d0004bc801208004c10058388056020bb400a03abfe400e60461b0041e0800827051114801e08015c5005bc8805c0800abd190700801c29aee8003c024d500030080425500d2f080440368780040068e6801560e753400c208022ed0405c880e210000c59aee6480140800f6700201480040800f5b09084c803804337c00180800469003b8480a008069df001e6c800ecebef800240801813000e80803408013f937f57880080816a9f002db88054058a60002e080189b00522c8006033bb8002611c5f4002e080082301f110800680d02400ea080930b000510830602c64c0134d78ad401de1f53c0014a1aed040006080250706dfe0806e0801ab100239c80dc0802ba30035c4800e08003d17d941080160a512c0044080a2af0002d480244ddaac001e07f0d8002e030f0c01341d9a04005a7dc240002e,
  0xb0160008439fac80008080008325e4188064830640002a08000e306f4bc807408c552500001480520a626000242745d800720b9de4000c2531940006abf090003c641b08000c01b7800006080009d16fcd480a44b8c5c000a0807dfb012d08800c08029f3003f00807e080064d990534801208019ab00a0e080500814f81000c40801008003350d9020802408000c702a3788008964f58036c0800e5700af10804c080025f034f0880360800e4b28ca3480442fd8cc005809b67c00183f0054007207c3e0003c0800607255228808408136b10001e080b4166bd8002a083a50b0004148012080001108001399bf641000206c68c0058cbc154017008116e70007cc81b4080224b0015b480e602255800060804adb000d8480160d62c00008080036d7a84b0804008008bf039f90800808000650e4c20802e026e8c005408073df0028bc800664ec300038,
  0x80024b012348805605c9d40022082b3250005b880540800191164610801a0830ce5000584803c087f63f00013480064d2078002e08004fd008fac803c0800239158d6c801e0ad868000e08048970004e4801e080227f045cd080425a55b4005e08005a7018ff08030320bb00026228cec00160808735001008802001a1b8003c08000710e2a00804c02a828003e08004cf0f40f4803c2663b4001c0800dcd0472d4804e4696e0003c5f5158003808006df00cdd880361b299c006a080481d00f0a880543910b000c2c7558c0378080dc0d0001cc82e8093842d00002c8082026f28005403e6a000180800f53002af0801208015d7066954800cbcc2a4002a05eaa00030080030501c2c0800c033078001e0c177c00260957b8b00002080523ed8f400c801a3fc00b22c6448004401bd000004080147500ab78800e080f8ab0002b4805e,
  0x1ff5c00081e46f4000c08097930047ec806c02e03c00163a2ee8001203651c00a81876bc006c01a64c005a39856800d810ced800f008000470d6e1880360292ec005c602ee400a008e58bf00003c800e080df370009b8801c080cb71003f30800686733c0048bcf64c000e080fc610003f880ee102dd4020a0801387008238817c08700d3000170814e08025e100a20c80d408030bf0266ec821a039bb800ae28b03c001e08011ef01f4408024075c48007a08010e7003e44803c6b0224005e0ca9b000440a8f880028080236b000798802408001990bedd0802a08043570097a4807a08000a301a8a8804808012fd000d88812c080019101100080a808411910001d0806c417058006c080020901f7008052141aa4000e080004f5c9b4080c4080043f4fa8f8816208141f50013448114080bdbb0001a480aa080061700827885bc08119ed001500803c,
  0x83124700023480aa023a200022032754007a024ed8008808009f700b3888020080247f0008f8822808010510019d882ee0a2b74020208f548500004880500cf188001608001331e3ad4802a09dde80012080002506ad4c805a08098c90002d0801213fbcc009004b0cc0038c59fec0016080087110b7b080080800edb006800807c0800f5b002c58806c08002ab01833080200cde70000c0a31773000008804601b69c008608005991af14080245ee80800be08050e300273c81be1ad100006c7ed798004c08000b3068df08150080032b19aaf0808a24971401fe08038d50317a080d2148fa4002c88db9c005a934510000a08051a7004f5c805c47a614000608003df014ac880520807b7700144c801e023088003807fda800542037a0008a0fabf4022e0816ee3001b1081f80800eb7001300804e290c8400180800dd31d42d48028,
  0x80004308001d305eaa5001885efc400663424a8004e08009eb39235480e43cadfc005e055ba8019a08d418500001c83241ec0f400d808002ef00a3c4806008007cd00256c801e08004631223c08028080045500cf308084080357701915880805b7228005e06a35c001a080a6030003988012080201b002ccc8004098acc00a2c2098800360800347064a04802a4d767800080800293014a58802e080090501610480240804d830006cc80261b1f58017e6645cc002a083ea31000048800c0d9f20003808086e9003bb080820813ecb000a8c83720202f8001a08016cf005e04802a08019a30064008028080bfcf0002d080c80801d9f0744a081ce080a8b5001cdc8028080097737e6fc818e080013303fcc8804691422c0018080127d0edccc800e52324000540800097080016f0239f900660806ee3000f7c8004080a9310058ec80140804b77033fec80660800b239bfc30801608020ef004b0c80060800a990dacb880d2,
  0x36f840074be13bc0330080392300521c808a432968003408152030000f080029af12c0084080980b0025c480580290dc001220000054cfb3080729a1e440036247920005408000c5080026901ea39001e283e3c002a12d8480026032f7400a806a6e4001c1e552c001e0800e1d362358800679e204001a0d3b0800161918d40012080003d08000c108329900960c858c000e061640001286e604006a0803983058f08805c032050003408017cb1dc268806e10459c03461a2d40033c095a780132080033b04a7fc80300807121004d34801e080217d001a588042c0aac4001e021df80074b52e200024080115f001b588030069b4800520ae2f400026a2b300060097061d000010802a5f68c400401589c400240800259024c848068aad64400784763540004093f840014,
  0x9efd0007e0805903008544818e73c25800100800a496bfa7880146d7a1000d60819009000444801e2c449801a60275cc00fa0804dc9009ac8801a08002dd073154801c0836347000054801e1b61800048080139f023cd080480800f3102a960800c0801073008358806203be2400480c358030000048042080099b092db080e4080b43d000db8804254201401b602d098001208028030ca544805eb50d28003608015170027cc805a2a379800860435f400160800b2d001980801e08013ff0019ec80904d0934014a080049d05f5b080ba0ad7cc02ee081466b001bc080380801a05079db080e80800dfd42c9008030080004908000f10b2b610012084a22100005480140800bcf02eba4806052ea1c00360323d800160585fc00500805a010026fc803408234c700087c80500c1f64039008048ef00adcc8012189310001c07fb4800140800427006ef08064026d18008a,
  0x800287052110801e08003710a9fd480f20800fad01691080d80800c0b01270080160b076c004808233270000cc800e0802363064fb8800a08001f72d14f4800c41841c009608057d30040b0802c65f998007e98d71c0078080103f137b1c80d0028a7c019e103b900056083f2a100013480060711f800040801247051cf0805003d2d000060b608400580344c4004208016330184508038080263f003d60806a064e240086a5a0c000a008009353a00808090036ae002dcb89548002a0805da3029fac80960f8538000208002b360fddc803a080277f000930801e09988a1000024801a041bc0000c080260f0211d8801e08137350003d480ca0808663007278806c02328000620801e4d010ae4800c0385cc0072085291b0000408060080020b29f9008030085b43f0001a080660839f1300026c800a080ad810003c0802687cb24000c062e1c00961380d001c0,
  0x1e5f60005210e99c000c04a784000803cadc00541a218400580800a751015ec8074081591100040c80220803b9b000db080320800eb1025a8c802e08001250338d08002687284004e2c9510003c0f0ae800dc08003470078c087340e46b8000608024cd00875c8004086544900009c803008404e700003c800c11deac004e09d8f0002c7bb468000420df9000420dc64400240809589007e5480020800e95319180804e24f5a4003a08019c718ae30804a35a67c006a0801dc500d5d8802a02f5bc001451278c0036036160003c0ab9b8003a051444005c0802afb043b948076080721100051080b00801c45001f108118080b303005400806608040df0026ac8036081567f0029e880fe05acdc00b4080483d00b744836677d178000609d414000408015c10e6a6c802a080072708a39080e00807a0f0011f080760800a9f004cbc805a,
  0x70c1000a008000435a06908284080014b08004b100bd5900580813c750011288032065704002a080018d08003290190c100180899b090000b08154880fc80006d39efc04ac691a540012237a600046124f74000c080083f8aa05c8012080052703d968803802e41800540801f99006380802201d1cc0006080245f024c90804208000c50139ec801e080098f03e430800e1cc09c000408026f500230480380800f250038ec803408000132a64bc8002080478303d4b0806a04b6fc011a080467f0026e880140466400208080026b50343080140800bcf1b14088054080028d0870e0803608002ef02d094806608e41802740804f85031a40807e0c2ab401460808ddf003bd88054080051773e41080040801169011628805c080003b080004374eff1002a08005bf028ae480423ad2a8004c70a160000e08075eb0048a4801e08020ed0b0038804618f0b400061f39b0000808e3c0f00002080340816baf0000a8802c,
  0x80208900d2008068080016700a45083fa082824300051c80660800f250076508060080309502a210802a0800af15f65ec8050080015d0ad4c4806008021dd125d948072144098001c080026501cb6080441548b8009a0e66c401ac44041c0012088eb8000a652ecc001ac948e0002808009a9011e5080a40495f8003c12f95000161a9ab400f20800067023540813e07286c0064080007108001150d7b2d0002144f080034080028300633080f0080d16b001ad0809e53d8b4007e08152050000e880182faf98008e08004439e19e481e0081dff5000504802c0809b8d0028f4802e08007550086588078081e707001368807208020a100d1dc804208001010ba6608042b8491c01444aa6fc007208002a5014d9080a23d1bd40050096adc0030080ab0d00385c8046189f6000201596e0001c654498000e080f7f100029c801e08021970008f080060800bcb0c6bbc802a,
  0x806fd70002408008080b4b50041908010085f24300003080420eb89c003634e120005a08007c3033d8c80e008029a700578c80e4081c1b70009c48084081dd130018dc802822f44c00de0800581080059500369100c80801105192c4080d00816a1b0002a080444116f80004839f10003608464c3000054800c080401b01be04803c02097c000e081c201000098808208020c50fb304803008009f703d04480f608072ef0043c8816208003131c6c4480140216ac004e080008908001010b8421011808034e100b4f0807a01afd4004e0800065830720803c08758e9000028818032c2b8009c38a310034c080030100d0f88018080febd0021a880140bec40004208e4fdd00001c801eddde80002e08002950086c4800e3d2f88001c08002390189f080423254f40042100002bc4b4f880240800bb900438080840808d0d007458809e0df82c000408068390006b48116089e5210000b880ee0800e090916a4800c081eb39000084808a,
  0x80024100e4b4815e080025f01936081ec9cafe8001c0800e1d0270f0825a08046f9041e3c8096088f7fd0000d0800608014d52806f4802816899c001209389c5000030803c08f91f10000188002080032b05bf54803c0992e1700001480b208083650020e880060805ddd00eba48006434b80002001cc400006038e6c006626e508024627b06c00e81ba6440006080011b1ae50080362fd84c0032080031d0057b08042085048f000154801608008cb1ecd8080aa1d6b24006008000c7113c148022081689d00037880440b5220007c0800be9002208801a08005cb00e63c80280801e4d00fa1480c659b2d80050032338003c0800167326f8082e8080738d0001f081000801271002eb0800e0804d33001204800c02819c00463966f000141e567802ee0800ae74a22948072852c380022b24514003c4183d400c0c337a400b00801f0d0010cc808a082277d000358804c,
  0x803469008c6880480806b950004488022053d6c016a0800281309b20801e9a8274004006b4fc001a080008b06f4f080342a5808002abcb1ac006e080618b000ef8806a080022308003c70201fd001442e8fc009408072c7002064802424b3f4004a080009731013880160801e0b00a014800c087ffc001208032f3001770800c064f3800604b607800020801021257984807c08019990b2e9c807408021fb0006a48094080059f33a32c803e0827c65000b908016080041900f0848152080125f0b630080dc396c78035a08031c300183c81220866683000110802406d8b8006a26721c004a75aa20005e18e484007a05d890004008017230d3ad08008080c03b002360802a0645d4001c08050350160ec81200800025157b9c809826218c0016080132d001a2880d8093648003e57755c000a080abd300808880d808002691e655880320802429027fa4809aab5370014a,
  0x1c08000200800445006c4080280804531001650801a080039703fd7c802828df3400860800d810117e080d00804c210072c08044080009706e66881482bc30800140807dbf0015808004080052907819880422a7d340020080009d069bcc803a42594000540800989476cb88042083317500005480840801f510206ac80441f52ec00220f534005e41092f800220800fad002cdc800e087c171000088804c080038f03378080060800e75378d2c80081faf4400360803749000b08801679b1ec00aa03e678006a08008f500f30c804a3be3d000ae080019108f39c803c06457400820d915800720800151336e4c8014080069d0168ac80b4065dbc007e02706800464c4364003213a1e80034450510002a51f87c00324ba468001c08000e9151f8080360800fef24f54c808a01e600002008003fb084040816e3680bc01260802ba5000f388468,
  0x1ae30003c08003e503ee78800a5cfab400180af50c008a08002d705fbe0803e08e3a3d00002c804201ae6001920820a4d000a3c81080d48cc003a0bc3e8013e080032914751c804408c5f40046080025109e238803c080004f3e0d3080020800869156bfc8064080079f008dcc8168080306703393c8110081f4dd00020c81ea0800b3f007fe0818e0801fd3000d84800c0e14f4000a080715100175880b609f8cc00243b617c00360801163000e088010080a56d0009d8806c08172e7000900801e15242400062841d800a8891c1800140802fe70082c08058bd501001d002fcf00258084566d0001c080e20801f4b01728c8090080045d00575480b0080073701700c82d40d9f5c001408138110004ac802e0802b97006bd080360801a8902df6c805a05fc10004a0823fdb000754800c0ef5240070082b375000504801e03d3c800440800c9d001360803c08000e90453088034,
  0x89e8bb000080801c1395a8003e1c3bc4011e082307b000e10814a080088300387c800208000351989c8807e080121d00502c800403c984003208005cf0372b080481355000028420ff000140800e2100ab08808849d74800800803a31007ee8804608086a500264c803cdc344c003c0800f6b00a4f480240812db500138c853a08005e79ccb40803c1a1b8800080809631000668801c09ac80003c0801f91002178802c08519d90000d0801217eabc00224a4d0800440801421010b40800601f8f40066126ad8016c08038710005d08122854174001e4114d0000a084d8d3000054801808012233b037c802008008290f01cc801c0800a81dc68b4802c0828cc90002fc80420a0f8800b410b130002e02fcdc004411b87400300eff24003a121428006008002f500d06883c8080100f0026088012080189d13865c808401c93c00340801ad704b4bc80c2,
  0x11b164001e02a840001208004c113244482249929240018080010719f9048012082d5bd0001008096080020b289f7c805a08063e9017f6080520800e2705499c808c17fa8c00240c907c00a208012230477c8835e332b1401ca080009d026848801008001851bf7f8802ca19d10005a080bf8d007fac80300802dc700797c80040813c0f000114804e08007c3015138801e1cd82c00aa080215b05f4e8802a0800a6707889c802818b48400e40289bc00f02050740114080003d045564804892c91c0032080036d5be3208030080787700a40080340802ce105be7880320b93fc0082056c70002c0814e61001c78805a081c6bb0002ec837e08001c103a0b8825808026c300ccf8802a038d74003a2aba90000c08000df0800115065839001408006a100d070801c080636700ae78805c346e80003408022730089b8809c032e20002a080df73005fdc8020439174003a0800f0b0820c8802c,
  0x800095027ac4800a0b496000080809c7f0021d0800408001a51f4c2880300800199080033b04e4f9003204755400760800f5b0072a8806e080d82b0014fc807208001c1080033701e54900a80802755066e6880280800c2500142880a86935b8000c0388b000320800209008f5c8046080e9830005a081020811b0d000954804a080455500ed88822c080013703c57080ce76893400e20806fcb000690806e0bfdec00c608002cf011608808e1eea24006e2ef450006c08158c5000218802a08039e502fbac812008246a10000bc80281766c4000c0e7d7400a4166eac00d804b0dc00e40b6d1c000a0d8e580036d375bc005a03ad58005a0801d8702d72c801208011630c99f082c6080120d00229c81240a2f0ff00000c8008788f84008404bde40010021774002a080155f0d359080fc08006ad5803988024ba9cf0000e072034004e2d11f8001c08000e503fa808042,
  0x4eeec8006803474801b4082008d000d508006080110b010be4807208018eb00c0c08060081052f000780800c08ece39000018842c0803bad03e49080e00801c4b0a19b080780800a8b0054e0803a3b6e5c00f60255000020080011b080048b0215c1004808019b5040270801cd6d23800800803379002e7880540910c3f000010800c080b4f70042288040080120d0100388054080501b037e908020080d100042428bdc01c2510c9800280807a1500025881700865aa100003880060806ca10002a4800a04b94800260ba7f4001008019ed02802c80420a7ce8001e08004b10992ac801413bb5c007e08017e1000c58802a08003b303fd0c808e6cab78007408074b10014f0801608065fb0016ec800649f398002c42cf4002c8080266f0516f0847c0802353000ae88064053790004808001f7007b6080380814d41000230805808030ef010ec0808c0801c8104d31880480807f13000488803007f44800a2,
  0x3a45000a609a17c001a08013670d0190801c0800cb5001278807a0807f3300079c81da0803c4f02033083d0080166d000bd0803808091450008c0800c0b64583000008808e02e7dc0018080014b192f3c8020039ddc00040800443041d6c80360826cbd0000d88054097f80005c08074dd001f7880100e24280084080179f186de0800210761400460804cf300105080321a225c001eabe5d0000408021b3004c98804a080010f0338e481ce08030fb00bc7881bc08002418fb34080065d4afc0022032b50005a08013573c0aa480065d2490004249c4c4001201b49800180e9e380078368dd8010e05dfe4033225faa8004608001a32fce5c815e0800e6b03e8a080180801a350bd05080300843e010002b0800a080010d027b9480264d0d5000485157e0005808005ad01f5908012231dd4001402059c004c0b295c008084f9ac0052,
  0x80d2a3004154800424069c003808009591c450480ba0800ce3001400800a08018b908181c800e08011d10019d080a808002ddc12b80802a8adb34001011268c001e080204d145050800c08000ad1a9fe8800c0567600054051168000c08037a300bd60800c080065b0066d88012080077936af74803c0800fbb39b304803201cd680064080001d0fff00800208016972b3544802e082bb9100006080843c9df8003e02b8bc001e08b059d00002080460801d5d01e1ec8078030bf4012c050e14000c01dcdc003006b0dc00920802ee70092b0818a2ee69c006008004fd01e42c81680800e6b0064d48056041ae0003a0803ee700060c824614aba0005408001b100e4a88032080800f00a72c8006080018d0376488030081bf80016127e6c0026a94830000a0804bcb0037a4804e080026b6e4d8080080314900132080019902b1a4802e080085902c790818e05c7340072,
  0x800139080022d01516900b408059f3001d708036537054000c0806d3f004fbc809004f83c007e080102100a3b080a4288da800840393a002bc040038002a0b6b8c001a0200e000d80311b0005408002f9008ab8802e100004f57c30c8006080099b59fe20801801e3300026080221b0059b480122ddfc000701345e0007470a63803ca1c32e400fe0801cc90095a88016080663b00107480120803ab706c7088006093e38300000c800c27789c002a02886000662161a40008080024b080035b00883500580810b6100012c802a0800151377040802608077b3001cac804e7c0f4800400afab800fc1ac0a0001e5d10bc0008083264d00056c80ba080119b005860800c514e88003c0804679002210800a0805345000c6c80540e98ec003837777400460800eb1096ac8806e30abc4007008035ef00324c812e080189d06a0c0827c080a3d5002008846e,
  0x5e19340036080c8290049b0803208174010024c4805e081186d0003f0800c0872b8001e080013913e7748030080047f9ecd24801208006550039a88086081500100358c804caee46c0066060eb8001a2117b4004c0801d6301fd34805408000bf01488c805ac395a000065eff4400503e0d5c0022084b03b00027080600a0e3000ea08003cb008bd4800e1a74c00010082c20004808003a9005eb080020857bdd00002c80840800af300b7bc83d0080093509aa4c80ea0a9c50002608016a91011bc804608001611d84e8808c0800fad005ae0801655e174001208004cf0e1090802a08000b3280914803c025e0c003808002cf0d415c82080808bdb0044ac825a08001c1015fb0800c32e4f8002e0805abb000a148026080041b1390f0803c085aa850001788084080049300b27080a808019450c2bc080061a49d40058081444002a0ccdb001f40ff2c8015c864190004c,
  0x80085f01fb588022b3c2bc00060800095662088802c080017b03bd20803c0cd6580040080006b03c7c8806608003ad01467c802008006f1014f24800609120a3000010809a0b86a4001e0806a0700252080aa02917400b2080028d00a57880ea0801237008fc4840a08286b700008081301810e000e606770c0030080b7a900231480120a9bb000900800ec30012b0802a08005d101581480240c065c006601c8c800a01107a8003c0800c95097050800c021738003c0802e570189008050080741b01b22080240800f31004678801c05a42000ea11f43c003c0312b400200870bfb000094806a0800511129a8080320208b4000402e17c005008004930c00f4801e0c9b3801da09956c0354336b5c0270080025f679cf480f0020854002e0800db7175d4080080f1370001808212f9000380801c080c7570009d880180800ce303058880081b45880016,
  0x8008e9098e68802a9a125c004808083b100b10c805403750c0032080374500144880b802b998008c243710003008003a1006e5088a4080429d004698800c080024b0079b080060800eed0012fc80267d969800161000a4000e08049370007708072214504001802e9ac0006159a10001602ff9400125ae52000420803775000dec800815226c001c46878c0012713d900020037eb00058080007103b1c08006370404007e0b1a0800020800a9f005aec803008000ad07c7a4800a09bdc0001208029a701b03c80a41a3cd400760800977002328c030080275f0063788036029b5c007e029ee000727a6ab4029405f37c05b40815d930007dc80ca0843565000558800e0803fdd01384c800408082090002f48020a2fc04000a080002508006490b8e61000ea96a24005201c3e00032084c1870004248040089a0c001a,
  0x805eb7008e6485a0a3b6bc0010395394018202c638002222c7f4007e080591700df0880064466dc002608182150012e08006175aec001c08003c7028a34801218b898000c080016f072ae0805a08001fd016e0c803008005e7006b1c80120815ea70010c8800e08004070068a480462a08400012080039731338c804a02304800720573ec00700ced9c00789458f400200800ab501d5cc8034421a4c003c08003df8b4b5c801804841400420800985066c00804ac9fa3400220809b1d0003d880560801b23001c1c80343ce5ec00f863041c01bc04321c006a0fec5802180800a7f95c64882d0064678002e08000e5013e84820624a2e0002a08004ff03d004800a6d07b800140d4d5000460800a634047b4800c0803c43000ef4802408096c100abe48032084694f0000408004066d68005c0802d3b00bf008010080001f08000670943e1003c,
  0x13272c000c29123400360800f4f1116c0804a080037104012c800a01af5800300f7968000c131520001a08456c50000ac8006080031d016be0800608007b500f9c480d208015c12c28b0802a0ed39400480800595065c24801209699800120800949775b148058080033b00879c804820d7bc03ae1dcc58046808007cd0170e8801e0844f2d00003c800c035e74000802a544009408265c00022b53b800300800e6b00140880460802239036324801a08035990054e8800a678114000e02f278001824fa5800660800fad004ff481780804c570034bc80020f932800340800043051a208008084075d000250801011985000200f57d0006429efc800320801639007a6c8004080107300108c80e00800f43003f2c80160805f330042908008083d2af000040804608020770079d4800c082a7e100012c800253c3f8002edac454004a08007ed002b788186,
  0x6922c00d008287b900017481e208832270000408094081124f000198800801a248007605a7d4001a080553d00213880a86747e8002e0846099000084803e0801bd10035c080d00801afb1532a081760805f470013fc802408010c92e6834802e650df0009c0ccd08009e175c6c000a08015290fe7a8800c387750002c3cc5d8004206c7b400640ee05c008a02a7c8009008004555aa90880080446d80034080127300b46080200800c610188e0801e08007c302c28481300800a21d33b2483b0b74b4400280932a3900000c808c083c17500046c8024021e8400480800071034954803c2f6f0c000a1f29a8003c080095f0cb160801802f4f00024080042d333df881108fd418004cb485500174080ac8b008778800808023c900ac48802a0801d8700256c80b408018ad000e74800a080010704f5d880c27e35e400be0836d750005b881a07fafa80052,
  0x144a200020080487900592081e616b23c003625d408008808184c700223880f8031c88055c36b5500026039eec0004284ff4002608000b3080034702cbf10070080051100fdb08012b6916c009008014cb001f5c80082beafc0046080035b2ac0f080020800329007f04800a085dd2b00004880326078d4001c0801ad71bd25480200dda5c00040874e2b0000548042080023323805080240800dd30028c880ae080028d0210cc803c0800713666ec4801487f734000a08013eb057318805008028c102afb880ba071c1400a202b36000829799a4001e08000b301c1a080020a280c001c0301a4007880fa24007808001cf02d93c802408007b510e8f4801a080032b12eba880046c84c000a40800f5b002ed881665b1724007808002a501cd04800e02fa20006008595690000a0804008015cd31a2208014080018d018f0880540803b2300683080a00449700056,
  0x8f56c0060036034003c080b8cd000b4480b40802b6d041cb480640802a9704b9cc80b408017c9183e34800c08003f501a70c803c08023b1008ebc80200dc27c004c0859e69000264812c0a867d500000c809624f58800ae08000a3080033d016e2500f808371b900008c81da0800b8d001778812c0800097c3308080b2080202704a184805a08003fd080089f0042d9006c6ffdb00018080020b85c7a0801a15a16c00300800b5739c73c80700806b87001194803c0a9d1c02420800f171ec1d080be080848b00072c80ce24860801f0b22078003c061f800012228bf4002c08003f505f59480343177cc00320800e750306588024080045d5adbb0801c06de1800360801b05005afc8008373cdc001607cef0002a080050301b024801e080083394c980804a026bfc000c08be03d000014801c14da8c0068080e6530027d480060a9840000c0812d87000118805ad67b6c00c011e7bc000a,
  0x424d48001c2565000018041df0009208006a30527b4803608000b308001bb024ec1004802717000be0808353001944801a08083b900b900802a0e39240010080ba790016a480020881f8001e37058c0040071e74003c08004079674648018812ea40032080015b6d2340800c08002a11ef028801e08017f501438480a80800f0d0234ac802a0973880004080045d0084c080c608022310a0ddc802005024c00d201c490018c080118d0015b8821c08001372e3600820208844ff000024802416308c001e08007b50c5b98805a0800eb7002b5c80bc08060df00e2e4808e11a7b000300801777008370800e1022a4003a0800059160bc080961fcaac005a020b20001208016af004e9c805001c934009005dc34015a0800509519a0880ba1cbda40050082bef1000544803cd6d64400a80803fe9000d6c80d00806db100774c801ec4b99000120251c4002c,
  0x80064100ea80802808006797cadf080b0020e30005208043bd0003fc80080800fe909f7c4804602ae1001b208003cb00493c82a4037374015003a554002403cc6c002a0482b8006c5e2db0003014f250000c08019cf007008802008006490bde38803c08000a30825e08030196040003a080183b000d2c8048080044f99b9ac815c0801d990025d4812608380830003d880e6080048b10459480060801b05005c20802a07c13c00186705040078080049d04345c808808088910074f480180800277412f5c800e611450002408011690342f8805808011f503df088008080760f0011a880f001b8c800b40803b110100408066abdcfc003a080004f46aa008122080014b00c224802a080755f01b778801c01c4d0004a133654000608001d304ae7080180803d1f01d9e08082080025f080030501aa8505e2b3cfb800540c55b001020b2a940014080044f007f0c80700800409049d648056,
  0x6c590c002e0816375000180811414b4280008068458002ec3183c00060831d810001e08012080040904082480780800377004a1c801a08001610169e8807208012cd38b2dc80e8080107b13626c82d20809a1b000340826203c6fc002a01d6880068080143b0015e880a00d36380072024f9c00148e9bec000c0b5984001c079344003208052090011d8800c0801c811a7c40801808004a3007a5080161800240044080045508005650036d5002a0801087000f2880d008032b300067880860b850010000048024833f5c00280262ec002aa13f1000ae026844001a080010f08007f70102210004081b42b000768805a1b73d4002c650614005401fd44031c08005ad16f824807e0803b2100207080142ac0f80046080064919805482e457599c009c08089c30010cc800408000a702b5cc805a08004a934ea808014080038b62cff880306040d800160349740026,
  0x9a7e14010e080004908000ef318c614116207af40498305974002431c16c001608008ad0184b080848389080008080189d130bf880340818c2b0006f0808010c0100042080013306c49c8022088db8001472ec600030080836500e74080180800ac1134e708004043f380042084f5c700024c80420800053080020b03c781006c08004270d93f880cc0803983017b5080ce08017230023a48004080160f0014ac806c0832d0b00021c802c38d3d400302763bc004c0ae68400d2080118d14bce0828e0969aab00000c83360800dab715338802408005b32184f080202be29000d0028d70000208000e3c352dc800c0802e6f00052c803008002a5012134800608009c70dbb48805a08c494000a53d2a00038080be270012b0802408006c55f6ba880308baa9800cc08009e30e4bf081fc080006b117678805a0800287005ab4800e081fddb001358802408002e7112ba080a008007511bb160800821c970005a,
  0x80b37d00029480325589d0002a08ad54b000044800c7d2ab40040612bc400540802d89000624801208003f5005f2880680807eeb0118d880ea01d1bc00180800821a397fc802a884f30009c1366b8002a080253d0029e4801c0805273001554802a080009508000d329cad900a808003290093a8809005c9e800da5cf584000c17b91c05fe0fb160006e080130d0cbac48036147dd8002808cfbff00001880b61a38cc0030086b96b00004c801007e0b4005c0800be925394c8072035f800004080539f031db880140806085000ef080409db150000808205ab0008c0808e92829c001e8c2458006c080032b0a2d508018cccba000322e21e4000a08000b508002a102d679004a08016ed043a9c80400800a7500276c808a0800347102fc080e40804d2f0148c880de2ac27c00b61afc5000160800a6758c89c80a4772dbc00180a3c2400300201340028,
  0x801fd3006174800208018eb058660804608011f500d7dc80120800925003f90807e137d84000e0616d8004008006553017e8806e080a2a90006d480060805e21000c7080160774fc0008ac141400b405c26c002a08006f7195e3880640800ab5880ef08194080094d0574a8825609cf2400d80802f4100141c803e0809497005870801208011a7000f7480100f0144009c08001c1080084100972d003208011c3013d30803ca2519800940801c33015ab080060813c7900105c806e080197910ce3880606791980012082789b00014c807c0ca82400243b9d0c001e1945680128080380b05816880363a56ac01ea571a2800060802485000e6480e003db2c0022b6e09802be6b4c240038080092500328c802a031148003a1ed50c01da080026b1a89e080680802ba506fa1080401274d001988c1ea0002a08024f50019ec8026bb4cc0001e0824a2d0000648028,
  0x986ff0009a04899c003e0804a6b00b86080180800b6f0120b0804e03caf4001208074e10014f0804608006fd003444805c08009ef003524801e08012c111ed3080a23ebb34002808000bf023cdc8006409890003e08018fd03419c802430fb3c000c08ed81b0000148054080092b03572c801e08001a3201eb08028083634d000300805608004eb0e6c6c808e0eeb180254080486b001490800a094413100000c857e08dcd4b000080806c080d5c7000688800602c4440046080692f002010802a08018351302cc807874d09c003e080074f0b971080341bb8080012095430900000c804e08136c7000ac8802c158e300096081f99f000aac801c0837b9b000144805647d7c0005a04dc440016226320000805225000a24130fc000c98753c0016242d78002602d7f400d0080006d080033d0eb53d03cc08001df05b854809e19971802340802d6506eda081cc0805f5d019ba88072,
  0x2f7b4001a0801565003ea8801803c538000421f030003c0805a8501b0d8807407dab0009a08029a1001df4802008008bf9cf02c808202c08800020811e730000d480341267ec01080234b4000e345ec0001c04936800540806c31005160805479b0d8002c0801849000d608052080de6d001ddc8152082715700006882824e97dc00a00800a99110004815c080085308892c81e20217e8003008073610058b881200deaa800d204103c006408001a50198fc80140833c59000334800a04209000449837380028080333501f9988048082daf7000078801208000650db48c801a588290001cdada0800e653461400520800713166ab8802c1967b0009a23d84c058e0801f7507380081b608001018889e4804e0d6d58005c020140003c080c1c3001a98807608002dd1281e4803287ec180004080011b1ab23080449de028000c,
  0x836aff0000fc807a058070003c08001fd08005990070a9001e0800a8506f7ac804e23ac200004080017f06bd48804408000e90d6150802801b300003208014a1026da4805a0803b9f009088801606e82c00307f25c400320802597004ad8801c080002507f5c0802a080328d00df5c8048040bcc00d808006df014b8c82be080060720463083e00800517009c108024080d6af002e48802e080011502250c800604fec000c008021d70534c080a208011690fd794803808025070990ac800c17548c0030080076133d54c802a6d684000306838a0000a0547a4005c0803a6d0005a48024089918b00001c801eb2a810002e080039740079480380809ded000ba4803c3c817400040c2a3c002c5bf2c4001e0819e8b0020508006082cd1d00022c80460e16d800a8082f5550000d88032047ecc00dc2a530402e208000e90800125058819028a5d5e1c01e00804045009d1c80364b03580046,
  0x7c8bc00072675784010001ff2c005408001a504c5b480625dc1f0000a7abd940026080158305a41080a80800d55493640805e04341c00a208005510135c08006080df2b0016bc804e080a2290005e880063bd5c400380837f250000dc80280802581013d948044395e6c006a08f400700003080da08073e500190481c20c314800420819a89000ca483847e56ec01e0080eea300014c800408010b11b737480260803d1b0022d880220711fc003c2bf68c0054ddfab4000605d5580030080701f0094c880020c4bdc0028074d6c001a080024b239740808e097536f00000c80060807ded0181088002080de59000d0c8082085e6a30000f0806c0f1c3800661631f4007a814e38002ec16c14000c08000491479cc801e95f178003c08000e307d550809608003d72fe644809e25e4d801f008f538000e080ea35000e5c80060807a4b000220805e,
  0x80028100aa14807c07f5cc007408027a7000d0c8138080421f031d148246080098924a160801c0808eeb00b9b880a808000833c8fe8800e0805afb003c4480220846241000378802a080036d059574809608021dd000e88800c0802d49023ee08006080061f01a75480061180f8001a71320c003408001a509e5a4803e059d100366a3f5dc001c06b31c004838720400a40800373014f9c8028237174000203ae800046145b54005c0854275000274801c0255e4006c06fc3c000c027aec00180511a40018af76c4002a01bc600078080046333a770804803b0a000248035f8003c3000003908ca0c0180805197000b70812808001610a71a0815622a09c00ea04352000128a975400dc54c09c006208010c101b580841e0a650c0018080103d0038c4800c0800595008d54803003d1ac00fe0800653006e20801c0801633006b588014,
  0x5f0b480124081c8d90001e0804431b718000c060a40001608372970007d4802a5d564000442c6d38001002f868004a5442ac007e0800ae703a9b88066,
]

theorem S0 : RSFrame.seg 52999721000000 52999721997656 0x410400000110500114000114100000414410014410104104000000110004010004104000545044000015550011410415411151555555555555554511554415415555555155555555551555515454555555555555545515514510551455555555555554545154511515555555555555555555515554551555555555555555555515554555555555555555554554555555555455555555555555555555115555555555555555555555555555555554555555555555555554554555555554555555555515555555554555555555555555555515555515555555554555545555415554555554555555555555554455515555555555555551555555555555555555555555555515555555555555555555555555455555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999720991808 0x0 D0 7998 = true := by decide +kernel

theorem F : RSFrame.finOK 52999721000000 52999722000000 52999721997656 0x410400000110500114000114100000414410014410104104000000110004010004104000545044000015550011410415411151555555555555554511554415415555555155555555551555515454555555555555545515514510551455555555555554545154511515555555555555555555515554551555555555555555555515554555555555555555554554555555555455555555555555555555115555555555555555555555555555555554555555555555555554554555555554555555555515555555554555555555555555555515555515555555554555545555415554555554555555555555554455515555555555555551555555555555555555555555555515555555555555555555555555455555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999721 * 1000000 ≤ n → n < 52999722 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999721000000 52999720991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999721 <= b) (hhi : b < 52999722) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999721 52999722 RSData.cov b hb hlo hhi
