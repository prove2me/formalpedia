-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065275
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:41.308507+00:00
-- url     : https://prove2.me/submissions/5fdc8dde-02e1-4b18-b22e-ccba6f5663ff

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065275. Every even n in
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
  0x801f0d0808f8808c0e0e6000242e2db8006605dae4010609f48000920a91b4019039b214002c085902700013480280807d1d0002dc800608001f3048eb8800c08003e501bb10800201b9ac000abaa39800360604d40032b7a2580090024b480454022ec00030210420040a08021fb057cbc803408060ad0006848056176d08000a0274d4000e08708b300015880ba0802c0901723c8004080092b2294c480180801f67047c1c80660825fbd000e10800255c5d400ba1e88a80016213b940026080001d098320803c34ad08002404ce200006080141b11fb8480160808923000408803c2100300042411864000e183050007e08021e90551fc8060087b8f50000348010082961500012c80480804b6d00767480440807f6300eca480043673d4004208023510026708062044794000415f0b4006002523c1606,
  0x822cc1000e24800a19e600004e08000adc6cd2c817608005f31cc778827c14e28002460800095021b2482ce056178003e08004a9003e448046d69a70002009459f7000010806a11121c000208013d5030ea8801c0800e8f058500800619b1a40044080401b0026e4801c0805b970008ac80080232ac000a01eed00006059fdc0012227760002415c6a8001e3a2abc0066084c3b10000f08002080033708005930090bd007610da60004808029030123f080980800b2d083c60807c0800a81094518835601dfbc001c0f84e400120802a4f0368a08038080440900bb10804c21b9e800de0800265039dbc812008000ef011e2c80140801b4f0f193c80400804c2d000c9c81d49a179c02242d5794002a0816789002810801c6c220800360800883001bfc800826710c001604e3f0003c0802c230bef38808c0800259008080802804c89000140614380028,
  0x3f3248005a080010705916480d2464240000a0f279c000e05ebd000460bb2840024080402500344480205ef66c0006037a9000240802aeb00213880180803871016d38803608009550295c4803408044ab00039c802c080047f64d45c8034080191b0b71ec805408002e300a8cc8006080036d04bc308036574df4011408082fd008afc80e6763bd00028080074500f000802ca4eec800880802e0304a08881ca02b85c01440e116c0046102870003c0801223346a2880023da744007e1dea9802760805675000bcc83720348580016859e24001405d184005e08007550046388002081258d0001f4800a080013708001eb051181001e08000c702538c80a808000fb10443c8038080496301d20c8022080035917dfc080063e0de4006e08123cb0009f8805e080136900eab4803645f690001408019b5003ba881360834dbd00009c80020a1738000a0800a7f34eccc8038,
  0x815a4b001bd48054a5fc040058c6537c002a080268f007b30823c04f748001c080914f006480801e080060700a2fc812e08009eb053a88803ac0b51403c61562e8019e93f6b400500b2bbc00120890aed0000288046104a3c00140800dfd01c96c803a08023dd00bdc0805c08020fb0059d880640800b5d049d40806e080a12f00292c801e080023904f3a8800c1b5d70005208000d301586480140800623027514807860a1a4004208000a702aa3080360809883000c04800a0800a13026a30803c1e1fc800240800337240db080620803d75000584800408108c7000144801a08072a3000a1080b4080060701aca88016080021d7787c48078477d2c00d20805323006c4880663635ac000204857801aa29acac01c00800aa90dd1cc847406bb4400180800bcb0e628c80ce0837c010000d080100eb350000e3f5c0c002a08000b508006fd01d3810054081e93b000958801e72f56c0042,
  0x14a4d40140021ecc001e0dcc4000242011e80018080007f080011502798900a808210590000c880b8081ad5900010880063c972c0036080062b00411080ba080071f01307481f4193cdc00b4b42f44001c08009070918b4800e0801ab90045c8803c0e728000700800bc30205e083f808013810041508016cbf7cc002a7ec090000818d1600010080003d08001512cdc0100021384540040115d34007e2b9f80000e0801a4d00338c82d00845a6900031c805e080808002a200cc4000e0800713004558801291e29c001e08009a9002018802e519ccc005408003b9bf38ec80780809023001764800c0800f0b003f6c805408254c90000e48002c4ec800016082141900138c814a01c2c000142b8ea8003a0807af500e0c4800c08005ad049d4c800208000ef039298803c081ffc10007f0803014fe300016080103f00606c80421d538000f208018a7008b0c8060,
  0x80159b002484802049f37c009618a67800ee080067fc7977c80361799a004740800b65026178810e8b21140060080019908001af0e48dd00380aa24c009c0800a9f09016480763fea78000208010c100ab2c801c08002e300f1d480aa080158f007258807008002510306d880020802e79001e1c806006920c000a0809f23009fc08020a8ac00001895ae50004e080025f006b0c80600815fa70029fc802a0800cc7003b6080180cbbd0004c0804adb0027d880cc2000003561cc0c01a08088d3005a64804e050cb0009a080022302b194800609e55003f803254000180803b5f0151f080420800b7b0055e4803a08007db037158844008004c7470b58800408005b30279f08006135ccc0068069ea400a0119ed4008a0842a0f00042081200c08a0000205d8fc00121d4098002a080051b012bd48094084a16d00003c802c08010930646948012080023300e480806a01d4cc0018,
  0x11fff4002ad987080078080011905647880022d4fdc000c0800a970023cc80a0a4b7f4007e080003583d60082845cb2980460080052f0e2fc880e00e33980028107da800b60bc05c0018380d14000a080110b00a158800858fcd8000a0801a930020ac804210000c70d9650800c080026500994880f0080041b01d35880c809626ef000028807608021dd002034802c08024dd00160c801c09bb2c002a01f12800086db02800360805a01003284802e0806e2900f96080e608061e10006a4828204e5b0006408009c7001a88803201e23c008e08009a3a4d948804403800001fe080210d0006dc82620bc040000c02cd18002c0816465000d908028801180000e048e3c00120e9fc0002a08074b7000d54800a6ae828005608004630c8c3c803408006bb7455548084198e4c00260be6900046081219f0007bc807808016d9000f3c8030,
  0x801e07002228802a03a3cc00460800101adf95880081a7c3800641008000024080015b04b2e883660800de5080ab483200804bdd0016b4809a0802b6d01fb78800208176d500076c80ae0841f6f0001a880040823bd50007b08024081fae90012a88056173f2c003a575868002c2de530002e080184300ccfc802a0847af50001e0804e03204c0014877d5c00160800503002df0801e080774b001e3c8026cd0a180064019c2000ce0233b400240801b59009524803a0800fa7485f88805008002a1008668816008003f501f428818e045f5c06f408065ff000bdc80023340a0000c034978000c025130001008125cb0000f08036858eac001e24e298003608003551ef00c8014a888f400289402e4001408027af0dc6c4803662ec3001ae02c12400140808ce30003bc800a080951700ee08801a09f8b4002a080035f21acf0801e080187d02ac4c801c,
  0x148e4404ae0aabf800f0080177708a1c8803608000ad267e948002080671900063880d011842800020ca2040024080037100c6d480be080694900b4f0802a32e44c0032985a9800c608002b38a5c8c80c08bcdb4000a0800be92c230880122d96b4012608002f904c188801208008e1add894801a059170001ebbf964005408001150f1cb48048080d6a50004f4802e080a1c50001e0828408001991a0d98805408016bd011c90805a08051a7003ae480780815a57002e6481800800fad45d7cc8340080293f004d3480181845b4002a02d528003c08003977055d080320879105000064800c316684001c167c7c004e607500003601ef9c0080249604001e08c7237000028801c8f256000240805827003288809e1000029ab341c807e44d5600034083147700034880440802c23005ed0805a43ca5c004c080013309fa14811c080061f1976a48088bb2b7c01b2,
  0x3a6f400340407f4003055ee04006089792400620800e17030e90807808032cb01c8a080100809f53000a80800ca460280086629eac007c04d46c000c01caac00720802b6902ede880360955ae900000c825408050c90356bc8072080a5f700035081ea081208b0000e48024082b14b0007d4801a08808330000a0800a0820b5b000b7c8014022d6c005a4ff51000580823687000180801a0815233000b0c803008040a300253c847a080a9390002188022080038b0113c480380803023000b14801803034c006608000a70800119040bb9002e7903ec00660801669000ae080447eb9180004080036d00ab308074080fdf3001ce88016080577d0011dc808c04355c017a150c7000222323d40012081e911001848800cc2c550003c051348000e682fe400049660240008080023b009e0c80460803f650009d8805a080230905a4ec80c001c2cc00600801b2509daf48110,
  0x800a9900c2a081380589b001fa085bbd100006480cc0842e400361a9288002a0807f3100213480b2080922f000480802a0801a0519ab2c81fe02da5000088df46000180800eb748eff080460804061001a64800c080056543499482306916dc00c4dae38c001208000430f09c0805a08003971fe3b4810a0801a6b021c08804608004430ea7ec80380e707c0048626ec400300946327000014803a0800cb90014b881c404aa100126080568300056c80900800f5300499c80fc3180bc017a868a68002e080026500d80c800608000590359d081448c38c800d80860107000168800c08019b1164280805013f9a000588adb30006c08297170007988038876d1800760802cef023d6c80a808313550000b480b608001c192f0c082460801f85026f2480f00982cef00001c81ea02f400005601cd5400120425300004022a58005022bd8800b2055e240224,
  0x777ea00026027fd401ae080bae3002358819e0a0680700000c80a8080010f09450c80a80a7a81100000c80200807a5f00076c800a0cbb3800685e63d800945c2950001403c87800163d815c000608000a308001d30c0b710020ac385000161e953400aa0801c2b0d1b708238080151f013980802a5bdd840272069a280028080015d043e18802c46fa6000240808ab5001e28801ca47f60003208014d50328c4808408010bb12cb5480a0080059f01a16c809e0ad6f801240801c811003b080da08038a7000d948036059d10007e30a85c000401cbb4003808078fb0004b4802808002c5005ff4807202cfe8001a08021c1004fac807c0801fa500609c80560802405005110803c019a38010808bf72b00003880e404d80000460801369080dcc8002085689f0000b0811805cf40003c080995300172880fc0808fe1002f1080bc0801421004528808a0bbd140052,
  0x800071269268803804a1c801a8b597b8001a080017b039a9480040803f0b04eb7c80060800107496830804a08083b100b5ac80ea266758004c44f97000e408003c72a5bc8802402610005041684c8003c080006d2890808038d9db300066080159b0200e4801e67ec38000c042610000c066628001802c828002a0d997c00847d0edc00065d22c000460801fd31795ec80840800d034e56c4800808008bf01285c809c180000d3365cc80060800e2f04e18880dc0800185080049302d1e1001e0a6dc40036080075100391881a0048698001e01f25c00b8080050954c294801a03cde80028080017b01f6f880780800161016ff8800808006530a6fd8802e080b79100942c803208002a10090c88010080016f08005270155b90008080038b00b8a880a6080491f011244800801ce5c0378080191502f1ac805e081692d000930800e0800853023ad4805e19dbf80032080c28900124c803a,
  0x97481b0000248008555d0c001208356b9000188800c08009f5022a608070080011b2f1000803c26b488004e02b1c4010e1bea90008c05ead8049e7a19d400766c7d70003e08002230094cc80a608021e903bfb880247f6080004e08002410d404c80480801079001974824816499c00cc0804973022cfc8042c1b1180004080018d08006a300fa2100c010003a1272be0800804b2b0001c39ffa8008431daf0000808000e5080016108a5c1002808096ef003ed080860803e2f004a54811486b7bc00161753500024080d2bf000408801e080013908006830198cd002499d1f400440802d43050b0c827c080b39b009fd481aa080022381f910801008013ff001b3080540800eb71fe88880b008001f3008ea8801c081fa47000270803c08002dd05f538800e0806ebd000fec80420801a1712e7f880881256580024080027707b660802a0803d430029dc80486c657c00740806f7900c29c80281fc7dc0036,
  0x8147650012fc8012d489c800721598c400020802ba90008808028080a2b30017d0802c20bfd8002e062154010e031620003808099af00785080ac080006b080024b0d645942241d399000820807e29001194802c081ba1500011c80221e93f0007a0800fa301d90c821608008bf016a50801803e7e000f601ec8c00120801337072230802e17bf2c0096044628001e8ffbd400480800175080033d010195000208005ab050038801c08004091f6bc081ca328c9c053465ef3c002a08000b502fe1080280274e0002a0257ac001e0800be904d070801206b8d40030080749b002cc48018080313900462c8024080002f08d324801408002a13a5034805e1bb2b00018022f80000601afdc0060080010708001c101be05025a0800b5702b100800a0729b4001408cd65100004c8070082063500036c800e0800e9b4ab298801032608800e602188c002e0ccd80002a,
  0xcdcb60001407b038002a08000590393148070082cf4500006c8044280b0400481cb6ac003a01fba800a23475d400660c436800082c103803cc08008cb0ac540830a08000e508001074fb42d00240800d011135d4803c08005cb027174800e362bf00006d2bf5c005e0800c7701a50880200808d800040a8e400090916b6000080800d8532bbd080480f2000001208029690023148064084128b00021c800c086dfc00c8bd1a24003a08008f501e528801e04761c0002032048004e08001d300a03c807c0800ed10120b48054080205f01596c80ae081007900042080981a09b00178080055d048300802c080161317c408835a0826a5f000a24818c0804d950002ec802a67518800540a9a200004659148002ac94dac008a080afbb00171080c20874bb100007481c0080172300ab54802a080f01700067880842da6b000380801fe7013ba0800a,
  0x800bf573c9e880422de5340030141fdc001c083ef4d0000b4802cc021d4001216c2800204033fc801c202c684005a0218c00034080042d0074b8809608000c1057a44800e0e9c9000280801d530024c0804208042d300038480080230a400520541c800180eb15800380800d010eabc8803603f934003003ae8c008e08006cd00e58080181000013bcf970800c2a6138002a080ee0f00117c805a081b33100153080980820af500010080fa0801709009fcc816808284d700008480560800115023b9080f03e4d10000c4cd918008a080b56f0005b48046b696580084080115f382b90809c0800859b200f8833613734c002008023c500675480ca08001a3080086900aa5900e6080823100084480e4157dec00667e0d1800d6080683b00a3bc802a08015490ecdd88044080543b000bf080a031a2b00014080291100b0088042322cf40012080025100bc808010,
  0x8008bd00258c80180d98fc0002c864b80060d27328001c6593a000320810d23002e3c807808009e300281c831807a0bc0226251d9000482a84c000020750dc00043c6d44001e2211780020056ba80558027fb800160800611012354806e08001370d1b00801801b9700010080079f94a430802c052e58000a07c80c002608022e50b22b88010080029301ad48805c0800c4104a7e080160800469081c0c803e0a3004700000880820801d3f0ff7a480060fa0c80036080c9b50047dc80f008002230433bc80c608000a732bd7081320a1cdc01c47759840094080cab500063c800c0be4c4005a2791b0001e0800d8d1089848102092de2f0000308438124b00000c0807051005028800e0af37c001c6c49ec009871273c006a08036af005370800c08032290379f8801a08000ad0800455048afd003c182ac4002a030b380030,
  0x800da3081cfc80440830e890000c4801040422c001a08000fb080035b04f301005a08973270000ac813208038ff0108388478081e1f10005e88044022c7000100d9a10003e0964f6f00001480040801b3100117c80080802573013a8c80520801e2f02cec880084a24a8006cbce990002a02bc84000a09396af00001880240802ff50019808024083ec530004f8801403b530010008002950d2690801e080061f163e248048065bec00060800251064ab880326ffdfc008e08003dfab9bb880322af0bc049e37ee0802a0080022389e1d880d80802173006bf880c6082f61700032c800a089c697000048805c08005d51c1330803008029c3007c30800408006a154e8f880300ecfb800080800277458708800a0801b6b01281c803c027ce4002a0806e89000348803c5be5a0006e080050b00454c800433c41400600804561000fb480187584cc001edc2270006008002f5006f90804806f9c000ba,
  0x800ce542ad4c807808a60670000b4800808010fd259564804c4aa0fc000e080cc89000b8080060801c4b0015ac8010ada804003e01a8e8007e639a9c00180800449056f74852e0803f91001550811a0800dd300fc1c803aba13080098c27ec8001c0303c0001e080025f080044f006595005c0800a8b006a7c800447826c007e0244c800d4023de000de080010d00fbe4806402e0ec000e12fe0001080323b0001c08000a3235cf88066038b8c000c080020b08005db0089f500121124100060080480700a3508038512780000625db04002a08001d300b1208066080008905f92c800408434dd000144802a080187f000d988084075150008403d93800cc0804c2d03bc108246081aeab00201c80e608004800b20807a65002d5480ae02b4b8001a14ca6400160801a210075a880489346c8007a4d14dc00a605656801ca08004cf007aa4804c,
  0x442b64002808014b7009a2c8060b9e4f400aa02e0a0003a0801e4f0b76cc800c080fee9001dac806208001eb02579084ae0800e1d001a0482d803ebcc004608033ad00a5d8801464ca50007808003c7237320808e92d0240012a021e000246b503800060761c400120818eb7000cd8805c08000c108001cf097e51001c029b68000220e07c003408000471ee9f4809808045e3000614805e08024cd000660807492eaa8016c0800a1f0ef160802c03d07800820859ec00020804e9100fe00800a3de42c00380800c314153fc82e6080072700d0b08348386d6000387d3650000c038c48000c0800829008c80803408083a7009ca880180802fdd001db8805c080107301829080220285cc003613ba80000208000bf08aa0c803603019000120c35ec00520800337020ad8801208039b3008724803e0197d8001e08001b101185480100292d4030c,
  0x1a200002a29b48c005a0803e2902d238802e080dfb7006aa4807208018c700c7f8808080796800a008017090062288218080c2a70015388330082d49300012880fa0364a400360628f800360b9b4400066ec3d000385957200010080422f00078080207adec000c41494a8004a4db22c0034050c3400260802b8d002770810eb0851c00c029ecfc011403dedc00dc3c4b3c000e0290c80010080004308000c7a3ebe900180826ba9000198804208043a904a4fc8008080098f19df6c802208b110002602b12400ac03093c00fc066c0c04d601f9d8013c0800d4f793a7080e60248140006021568001c08000619838e0801401c078002e080a5df00039c80480984cc00a866f9fc001ac52a980030243a18003c177ef00030080048b1fd33080780801f4b001ae080340802db3005598801a,
  0x6351b80012808a140006ca2f980042155f84003008002398e07b480480ed49c00120813fb7000ad080e20810c3d00051c8056075be0016c0800a7b0262f880020801c81000c44801608004550800595005a49009c0871689000060802a0804dc901b33c804e080024100bc10807a08007451c4ecc812604a3b000823a296c00380803d0d058da4800a08000e5382f988032342344000425c04400c6080f50b004110807427c30800660b1314002a08018fd0225c88094080016f9eafc081560e3a0c00261446280028045c18000e45261400c6080017b0271d084de02e5fc001802bbfc0042082757100006080de322f4400505beeec000a08001f708003cb00b311000802c9e000ca080306704824c806c2b650c001a080055d0b3cc0801008007cf027420802c080112d2b23288030082068f00035880760800841012e94802a5cec3800060816b0d00033c800e,
  0x805aa900082082700800313c0b3c0848c0812ab70003b88046087d2c00060803091014e50805008012c1003ef0801008003d1009ab08008080067f2d32c080106233a000309f12c000d2080069d00321c80240801319013b54801e05b4e80074701290006c08a7773000058800a08007c964e774807808009350109a480066171180092177b0c004016536c005a08008f914e4d080060800bf500282c803c4feb94004208003550054d8809e309bec004608032cf03996080960801933063ffc802a14c760002a308274009e040ab000304c8af000282665e0009603df44007a1c034001061e42fc015608027b302719880920806f9d000f1481d80804f6302ca54808ab98020003604943400320801f99000a7080069eb63c00121bef60003c080069d15e09884304aa1c8004e5b0074003e082ee7900005080b8080881f0059408014,
  0x8009a905aeec801c08000b5038ed480143ad63c000c08001f32c3134805e1b6270005a229ca4014a0802fed000df880384505d801c616bd8c001a021f9800462e95b4007a080348b000f38802a4e086c008808003b30c1d04806802257c0078080017524c89c80245d109c001c080019905199c80020800b3f0018b0801e080002b080014b2441cd000c0803191008224800a0cb71800200808cad001af880120795c40016d81a88002608056ff0017a480700800445071cf4803c080013901baa4803608003b908003f100ab79014608036cd00770c838e08000a7026400801a99792400460800b1156a54080540800de5007428801208654d100006c806c080001712a14c802c063bd40018b8f60c0028925f5c0042089b1b50000c0804404df38004e08116f50002e4800c0941cc006608024a1000a4880220803d9100053480501887ac0016080020908002830073c9006808016090350a8809c,
  0x81452b000ecc804e080035503b068802a0bf6fa3000004803c0ecb64006003bd940004090f6c00380800bcf25f97c800a080090504d850800e082b9f900052480880800dfd02cfc48048076884009e1cd3d800160805fa1004194800208011690064b8804c080050917d6308048080340f0016e08026080a0fd004dbc809a01cce000264ca7dc025808077f30075f483c08d1124001c2c2374001e02c010000ebe6d84002201d910002a29ef8c008408012c1006b64816431d5c402620802803000858804808003ad461ce88036c8f454001e163e30001229e9d40012080031d017fe8802601b85c004c6e31fc000809947c000a08411b90000608006099f21f00000c800e080703900a948800628c99c01560a9600004e08ed0f700004c8010cb6004003208022870356e0803a08065ad007e2480fc103eb4037e08007cd003678807a,
  0x3fad800360818d0900029c803c08090530074fc802e0800599005c2880680800dfd13ef08800c080384101d420802808042cb0566d080020aecd4003c532dbc00e804cd94000e0800259029b8880100804a89000738803c0800f252473b0800e08231710007f4809608001cf0285888144080113921670080520838ac100078c82180801e0b00097482ee4a75900102087ae9100003480dc0800e6b02bd3480b402dfcc007e6b75700030080003508000591028110062025184005a080013700b9c880340801549000d50803203a89400280809a6100678c800825f364001608003b901b900801a0347140024502b1c00123a4720002e08000250678b48006080e831000138801208031d500ee748014184db4006625d86000760802b27003204815e08097c30009c8802850fbf8019a02b2ec001029f12406cc1e036c0038080317f0049f4804c508df400301c374c0038,
  0x15de60033e1014ac00460b4cd80020cf7bc8002a0c4c94000a081e4d9000090800608013270c21e480aa0430700022080fcfb000ef4805c02b09c001825b404001008000490996e4803208026590174e081c00800e590074a0815008001d303ef4080aa0802e79004dd4804c081b03b000b64801802726400fc08811c00e60800f6b00172080a0080116306b3a0803c080195b02dac880180802add002ce88014080227300e5d0801c303fd8001408000590efd10802408003e55dd9e880c0080006d069c0880b408828670001408082c812340008080065509e4a480103e34b4006208007cd03f6b8814a0800ddb00f32c842408016eb069ffc80484f8c3c0050073d24002e0299a0000807e650002209f3b8900000c80240801f1b00750c80740a7fec00102afe040426026c70003c08083dd006e5880241938300036080325d0015b480087317d40036,
  0x80570700055480ea0808717001828814e343f2c021008006f706cffc81d4468c84007a08004e1024d10805e0801b2300243c801e04ff08003c0627c0001e0954fb100000c806e066ad80018034bb8000621911c004208002dd2da4d8804608310df00099c805c08001fd03a9fc80243ffd840022080009548022882760809ce900020480385619d40064dabc5c01a40a1e1d700000c800e080098f024010804e080042d4e9274800a01fc200002081e1ab00020c80160800b890095d0820c080064105b7d8821c08031190089e08028080002b173a30803e08004cf003c8c802873c92c005008016a9002ddc803c0c3e24001c5ebc0c00d411c204024c3d49b40016821a18003c08020c50ad7f0806808023ad000a4080580805e39003630802a1000133035d9c803c061f7400182d71f4005a08004c12eef60802a08304430000b4811a08a468300001880620400c4003a,
  0x8003b301293c80e604f180026e08024dd030ffc807a0805afd001bb080943e4978007a08026c900589c808a08006116c9f808054895e0800280906301000018802408020fb004740803608131a10001ec8068304c9401d2063ea001441abcc80002080059fc5d85c80642d279c005c09b39af00001c80060463580016129abc002007627c01480283d4002608011e7019700804208003a1d43a348042080258d00cff8802a084f39700005c801e07670800307049c80004080002ba2c300801e071a9c002408012af017bec81b208001eb0556d8801865bfe80064080011500fba080020803d33000d3480ac0800293029ea4804e158088000c080023300b370802008f70b1000010802808000e9010980802408028df006f188062088254700003482502a06fc01d69fd1980066080033d0b5174800a0c60a80008953828009480c7f0001402e0280006,
  0x5a5d80002e080c7310004748018080042700393c8060029acc00960801d53000bb88090128e68005601d02400ca0800d85003d38817c2eb07000600df790017408000b3016be880160830f8b00006c802a080048b520cc880080866e75000038805a0800c8300568c80760800b5d005c5880140e53d0001c08001eb02d7988018c2bd58005a02bfa40084cfaac40186058380019a1903cc006408056e7000eac804208250001580843c1b0000b080fa0801bd703ec9480bc4ccc4c001c0e8a1c00320803be300b9788124080387d00de0080fc08007bb023808816208003590066cc800e039088007608003291a64cc8014050a8c0064081727f002ae4801408004bd0187cc805408005c915a9f4801e0800e2700de4080882c1c30003c0800f17020328801e1be004001e08006bb600cc08014080016108002a100d2c9005408052270275f080062ede840040162c2400cc,
  0x80075537b7a4824003663c0012042ab0000e03ddcc00780cf7ac001e13b628002e74e29c00860811ce30022008016682b84040e0810e1f0007688006a14d7400360805441001140802a52686c002c4cc924000608002d7240c0880c60cffd40012186a2800489a7b48001224377c00ac09d6f6f00000c800808097d900eccc803c080511100242c803a0888f0005008741f70000d0827a9c76a400e40800a61001a7c802c080044504bb6c801008006cd0049d48020051bb40078080652f013e14800c01f91c0018044c0c003c1bfe0c00a20801d9f0408f880940800d01036c60800c08008cbc804d8804a1889140204080230b0165448148cebd4c00aa080076d01faa880dc090cdfb000030812e0d9bac004003f75c00081d0fd400483ded94003c33774401bc091e77d00001c811408032b700218c801e,
  0x800c9101040c815a030840022a029ca400ae3576b0000c08f408001c080ac570009c080780800377004a70805a15fe9400c0082514b000d5c806e083a40016003978002f0b513e0005e080178d0140f4806e0800455011308801810799800280403c8001e089e8cd000024800c025164003008006070acc2c80a208090fd001350800e080885100050c802208000430800119b711d1009e08146a500385481c0a4235c00604fd0f4000803efec00421e39e00028104c7000fc0800869003e5883200f6158009a53520c00086292fc0096201068003c08193e70010f08006080064d004b1c8028036144009001e1ec00140800313046b8c806a08006b904f0c880aa0821067000e0c804c0c918c00380804f090128548030af6f1c00720f4e3800881aafa80032831604002208623b900012080020801f970432148244,
  0x3212400540800fd10270fc80f608008270b2d88808609bccf700001c80de157f00010c3ab378001e0bde940078081e2390002dc817029971c00520801d9908dc188186080109300315c81ec829fd4000606eb6800300800b03040d2880140800d3f21e0c0800c11c4e80048080038f0229b880480801ae306b1c8802222ad840086080101f0044f88148080011b0c96a88032080095f00332c803a08001f7028fb0806eaa0ccc00160800c1102857880326e3d2c01ea080023901bf3080e00800d138685708210074cf00204255488007008001fd0337988014ba98200004080043f09b32880624ef4040198080247f0012ac8064066d8c001808022e100327c8012080035f0364388006080006d02118c8020082ca670001cc801e0801d1b052d0080400800d8b728b8080b45d5c880102022e9c0048080f977000234805608006a1030bd88022080445903327c803801b9040018,
  0x80089f00d9b080080f30a0000603946c0072125330001c08000df01e0788002080091d027c7480060834ecd00006880780803b9b0003b8800c3a57a000041ef2b8001215a17c0014082313500014c808408059030010fc8094080004f0ea8f4800ca44024034e0808c53010c988126082ef4300048c81220f1508016c080013708002c500ffc1004abbd6fc004205c48800d80800b65319d08804001e768001e08115f100024c8014bf87bc00a608009890d8168805695bd84001c0804cf1000f24800c08005d501e30c80020dae1800700925335000018805a03db3c002c033ac400720800aa905073880a8386918021008004b10ea238821c0802f6f054d70820a082c94000408030c70016a4805a03450000141056c80028080380502638880240495c000e617a5d4003c083bfb100008c800a0814b01001ab8805c081ee4d000590801c9466c8004e,
  0x80336b011b68804e0f1e6c0044099d04003a080049d01368080360682d400020805f3b002050807c0800a57005ad880544ca67000b02cad1001cc080023b03172884b60837e5f00006c80323701f8004209a894002808001f3031efc800e094286700003880120aba3c00101117ec000608005934badb8801e08003d1008f64817a0800713002bf880c01c3e18004a1cc33c00c40800c2f15954c805007d7d400060bba30004e030824003c025894005e08002a500b3a080200812ca10000e080180801d350061108018082ed9b000680800608003f1088f6c80780afa4401420a3200007ac2ff5c013608235970013208042056c4c039e084625f0001a0804e080ce1500023c8010063aa40002080010f080028d0a2b21400a0b195400200800e8f00a0e481480801acf001e3c80500cb7140082080045d0642a881b61bcaa400060244e00078,
  0x800fef44d5948020b841ec0054080121d05df0480103bc9dc005414484c0030080536300048c806c08198e50001a482b2085b1a500016883ea4e7a7c01560807a11001a88801a0809fb3002f4480782ed7f40022112b30000e1d7c8c00700800b8902aa448018080480700138c80320282a0003c080e76b0009c88004054d20001e5a888c002a0808a0b000c3080c60b5134001aa6d2f00060020f30001c08000e3010f08800e01c6ac008422bd04008a25cea0004c0803c0d02a3a8800e201e9c002403d72407d40423dc003008002937bc0dc80041d3c64004e782e38006c083ed1f0005a0805c086bdc7000188803a08006c506bea480c6080026b1aee18809202926c00120d68a0001c080025f02ce98806e0800acfbc55d4801c1ec384000e082f077000068802e0800053080032910cb550002a1e708001e080009d0472848022,
  0x8595c001208031d50267f080080886400022080085102331c80bc0805e07009a9c80cc0b5b7c01c00801bef0011048014086aa15000044866005c854004ea488f8001c64ec9000020803749007b9480100518ac002a05c0580054031b90001e08010b100168c80c8080c1370002b4800608008591a0ba8800a238d7c00027fb9e000100800eb94fd4008038080003b061ed0800402098800145ed2a00022080049306657c80321102e8001c08001cd0acf808066080422f00491480080804465001e8c805a2e1e90017a0800f0b00dd5c850a08121b700012880d233509c00f60801105013e5880a608161030003fc80840800bdd01f41c8044777e8c009008004a9028354807808bfcdb0000348022080115900f468801802d3d8003008008ef03a18880140898f00052020de4001e18717000a82f2ec0003c08003df031a88800808685a5000058800a,
  0x86c7bd00018080300801ce1002b208002058dfc000c35477c0010408abc000c0479c400203fa984006408018c10038ac81fa02deb00046026b7400142209ac003ada908800422e887c00240e5f74001e08009c746032080a2242b5c0044080120d003e44800401b78c001ebd7bf000080888873000080810e082634b000544803c2731940042080109101fc18801e08122f90026e480060802c590ac220804c1ac1d80062402334000c081dea500008c805808007eb79f71c817c081417d000ca480fc3c81740610080260b00a6448008267244003a24efe8005008075b50012b8802a08bf4c00220801f3903ab90801a080003b080015d0d82fd005808065930004a480060800067080006b1a8bc1002c5f1d1800360c294df000004801e6b6440001c1ac778004e080033b11241c800c8a65c4001408020691354848184080048b12f3848018,
  0x81d0f3000b24820e0a932001aa355ddc00740818dcd00094c83ac035dcc006e18ecf00058080022d011c408216098603b00000c811001ba0c000605c46800300804f6700738880220800557080067f0055bd002a0800683005c70800e0802333006d94800a054840000e0806631000d7c800c0803ad50024d48004082fb73000054802a079d10005a1b0e7c005c01c4ec019808529670002e481f2080064d116cb083d85c5000003a0800dab17acb480360814cdd0002a0801208044f90004bc8006021c30000e03d7a400160800c772c9f2880ce080070903767c80d60b33a0006c8baa78002a08009ef002ba48012025110002a080bcd10026948036080074b002e50804808011d10b004080446f3608003405aff0000208032ad003934802a0843055000038801c01fd4000920800943248fd480ba08007eb042148813e1fae3400dc080056503bb5c85de21e588001c,
  0x80026b080058100f6e501d67ae06000060800821002114800608045ad003d888010c7b708008c0b77f0008a080058f05ebec800a0800cf100f85883180800065b058d8826408767e700009081ec0800fef00cd388026490484002a0800fa3002258801c73fe00001a080187f004cc4801e0800c3101ae10805e08001a30473f4800608051a700031880543d4220001a0816fd9000134809ca17cf400960abc38002e0802b69012354801e080157f079950801408003b303987880180806fd70004588006033fa40066101140030c080337300ad38828808001df03db5880a808009492bed88800c6fd3d000361798fc007601df58000608034ff05f1fc80ba08006f708009770022c900fe0807d590003c480400806703008d9c80120801fe7017fe8805a080ae4f000384801210c1a00050094cc0001608003a12afbac806608000b33d357880480800e870045a880440810a83000bf0802a0800b159ecb3480181ec70c0018,
  0xc9ed5402640262740060061bfc001408000ef05e0c480540c69d8100000480b808005fb0036e4810808013d902cbec803e080ab190011e0802e0800125018204803216ada00028b7b3d0003e03673c00060807a9300b5a88016080011500cf6c80505eea34000a081d82d0004388008080013d24081880240800761007450803a08002f9022104803e0803923009f20808a04d2fc0076c3ae600078080023300e3d08032080017f00eaec8078061ae4003408be367000084817c0329fc04ea1a5518002008014990082b8803c03767000460746ac00020935877000020801c080006743a0e880200800905044558801c0506d000260802e1901a0a4803a10da30003e08000a7080010f04750501bc086d2a1000074800a081af8f000df880360801a350db264803c08017f5075dbc8048032fdc00360800b5d1da438803808007790101088004bf4cf00018080112d01d5e080740803ec3005e588076,
  0x50c88010a0802f0b01ecc4800602ba98016c035a9000420800ce3004344804a08673670000e8812c08006a30073c08076080038b01958480560809f43003a7880280800761004c98808c0e494000100802cb7005ee0806c50ebd800443e24c001f60803d7b000e7c80500b0f3c002404644400180b1874000a11c7d8003808012b3014b888276036f8c031c08accc00600867b9d0000b4801e08072cb00c5588050039c38000c2ff5a0001008006cd1a79c0807e08016a9000d74805a9d49d00030080020912b0708024348978001a12168400d805ac94012a080011b01e6f0802a08000b305150480140805df10071fc80220800f4301a3d080120556ec005608006a10f2b6081da0855b370000ac800c080007f03529c801e1c5968001827dac8004c71a4b0000872b440006474d1f803fe0802b1301f544809a08003cb080044300c6d900ea,
  0x83bae3000248803c0801d230083c08006895904001610d298005a19056c002008255730000948018080132d069184802a3795100036a3466c00040c927c007208046d3001de880240820753000150800e091e6f700001c80460b5bd800300804b0b007e188084145c2001f2100000d32a47481380808cb10001d4801404547c00a80e626c00660ab0a8f00000880dc2fde7002ccaa33c800c42c68b000aa28e1940096081bbd5000f708024080917b00110880460811c9b0006cc800e0800ce5012080801c0800bf50043c880120222540012080289f0c600080320932a03000034803c0818c5b000554803c21362c00880800e3b0048fc801a08006fb0267c880580d33f80086084fec02f8080c0290096e4819ac95f98001c080802100a7d0807804272000120808c1d00d08c800c022b3c005c3eb2c400580802c35000b7c8062082738b0001888028,
  0x20351c0004082bdb10000cc801e29109001520e342c0058082d9190001ec80de0848a00048080021d008c108038948da000a208003e50800409006a7d0004486c9c0080080026521d6f48034154dc400300802813084cb480381c978c000434ae74004e01a388006e08b37a70000148004087937300006c807803a9740056040588001c080097700b880843a080017b051644815c0804dd70027a48018080085100df04802a0804a5d000d9080225fba9400e0086fbef00002c80b422ed24016e083806f00009880c40802fab03300080680809a130031308004086c7070001c8809608a4c0f000024802a0801f97000fa8804e2a0d2c00320825f15000818801276fffc00b2110d6000181f8ff00024962178003808141a300015880360d01a402080852cc00c0080af4300083480489dd8a4007a08005a708be28809c08001fd2d75808046153b6402de,
  0xf2ba4006e82f5800018080040f103550853e08021b50e2fec80aa0803577000680803c080416b03cbf8827c0812ae700361080de13d77c002a080033b00e000802815411000305cc730005a01b474003c0810e470006e4801a31be3000ac080010f01885880260be8ec00400800d55492ffc8024080125f00b76c803608128d700454880c6080481d01a8ec806e08000bf0228d0835a0843b310002548034080081501b51c80a83e604c00020698c00022ad1384004a212ea800ac1bd050006e0801a510159dc812a080a597001e6080c008000c71ac52081ac02844801240d8540001e0801f0f000ce480200800611017e3c8030080051703aa848016080006503e6b8801e0d6044003e081a7f1000200803008000ad0258e0801e0800f173d4ecc803a031a10002a343ac4004808064a3001bfc806c080348b01f7dc815e044d080312045b8400900e4cbc0240,
  0x8028bd044c5080180800e571b82c080066a426c002a45ffe0001c080091d150b58800e08009ef034f348012080017b5d7f88800626757400be17556000060804e4f00153c801208006410e9c10803c0cef88003808000e5168cc88006a074d4001ca69d7c00607b5a3c001e1a9a480068392ab8004c08000e301956080f208439ab00008c81fc08010fd0bb7f485720800dfd010e20810eca37d4000a080616f01a790802a083642700009c8032080268f0eeb68806c08e04cd000020800a09c853900000c80080801877053df48046080011b08001d30197d1002628d1f4000a294150001e0811c5d00174c802a0b7c00006c032cb8002402a36000080a5f3db000010803a03a584006208017cb00c128808408305270004108054063988009405b8c0001e08113810025ec801e09aab5700001880260802cb709034480520800a13003eb88048285df8000608003d10061448030,
  0x7fb9800480a55b27000008804608001cf08723480120e8008003c0800277505d708036674cac002c0869ec00040808225002c7c801e0802ab9020ce880140800d2b0dc220816004956000260275b4001c03d82400260a43f00016080002b115c7480c66d4f88008c0296c0009c4b0ef8043c134cd003c203da2c00d608023f9011820803005bc80002a03d1340008080991f00098c801077d624002a0450d80068080127d004928800a080786d0002f48038034bd4001e02aa58003a080ca9d0005c4804208005770080a0802c08081df0009e880280807807000f18800c02a8a00002080d661001f6480120802d71001dd880fc074fc0001e0800565ba6244800a0907f4100003080480801ebb0ac8608014080092b162758809c080368f000a00803011c0e000600801f850111a08370922e0000d80803dab00087085e4615428000c,
  0x65b52c002e04d4a800420af17c00300800599016584802c08208cf0008e480ee08001518d1bc0832cacab280034080009708001fd09000102a84ea730004e0802ce1060094802a08000df08004bd03ab410024130b28005a01ea3c00a005706c002008002875da2f480420b4c40000a02d3b4001a080103f29f7f88042b96e64007c080067f086e4480cc25e7bc000e081fb6d000538800a0800a990024b480240e0d0c00140271940246080036d1c0e08803a9a01f400bad21410005408003fb01888880420805399000f248030080e663003fb480060813bbf000138803208186a3000b148028038a3c006e3b59b8002201b624007808000c724261c802001bc140006080016f096b68803408005c901fec080603c2e80001a0c69b1d0000048130b045ac016a090cb803be081d3cf000264804a060d1800b4080011508001750619a100e808004cd006ed08164,
  0x80432700cda480780800b3f1bb4fc804a08014e3002c788010080340f00082881f4a420a0024a08054e900035480121556e8003c0d63b00074080035f004dc88006b618b40054080f97100011c80de08006cd0bfe28801e08016690217dc800a0801e2b02ee78800230ff74001e1bc848004602bb84000c08020ef054b7c80540a290c00840800139026e44809009d824004e0801fbb000fa88200028328002e0800bb903ddc481d6080914f000190804608027950048e48018074a6c001408e11400fa080024bd87e7882c4080025700b49082f608009f5024d4c801c0800e7d006ad4804a5bb818003c0800065080007102ab61002a4361a40010080139d05a03c801e02c79000480eb9e00014080003b080007f0bca09000c09051f1000020804e081d08100014c803a289a10004e0ae21c000e2d2f480012080751f00f3d4801e99d298003c08000bf0800119043e4100966074440030,
  0x7422e0004e081a4fd0003d4801e08008ef70bae88012020254000c25bb2400340803541000c24801a08315f70000b0803c080042d003f8880360800d2100d094802808024790154d4808c0b62b4002a3e5a5000040808003002538801e08010c9091c14802a112038000cc16c20006608009f701682480362bde0800d808009ef0070c880260a1e3401140800af3019e1c872c0f9d64000a672eb8001e0800ed1008bd4804a0b874800040d8480002a049fbc00b00800259007ef48036080326b01e4a08010c8b2c0001ed0b09c0020087a23f00005c800608046c7018e088096032e040004080122901c6bc800c080045500e3648014c9c3ac002208006d94e7800803608001fd017c1c807e08005150049f8808408004bd036e708078080089b0cfc60801202a834002008184c300067c808e0828ea9000060810a08835402d6088aef9000020804008957dd000060805a,
  0x82d2a70000cc80320f0658007e080db3b0006d480220807381014508805c0a60a000285a3f3000f60802ccf04d5bc8072081b40007461f5f8003a081f90100009c8024080146f0018cc800e0800a8b17080081f608021f5000bf4800208020ab002270805a0bde3c00e203a5d8006808004b19af888817401ada0027c080041b169c4881cc2b5cf000080809af700fd40802e036bac005408033f105d3b4802404c6a40068080025914fe54804008004cd002fac805c08062e9001a448042626ee8000408130e1000360802c08000b3034478800c26db3000940801541013e78800208032cf05558c801e0827a990003e8803a080076102a1ec8024083772700009c801246f5d8003ca760d000060c3d8c00600c23dc0054c825fc013a081fa870000b880881fd6580278080094f059128800a0edd1405fa080006508000a316a941002008001af05a80080ee080904f0005dc8002,
  0xce414000a08001b702e770800c0800ab51dbe7880300802e7f002328808a08003f507f3748084326874001e1c99e000084098b000360871cdb0000a4801639337800380802ed3026318802a03a63400760809c5f0043f880de03029400c008086ef0003b480aa03cb0804380818e330003288204080080506bbc080b40800985b8c0b8801c08075a1000360800c04fd58007a081d453000bbc800a08053f3000900800c080015b437e6880bc0b7d3000122b00340018083faa50001fc809003b2e4013007389c0012080eb81000618803e08001190274dc800a5e7e6800f6080022d08005270183fd006821f2cc00240801efd00d40c80220800251070f20800c080259f003738809e20f584001e10dbd0003a0803d1b00551480ea0800bb9017418814418c2400548029810005808000c1037200809209cb8c006a080002b1acd18800e02011400429d88980016,
  0x8063b300055c80180f7a14005a0808a19000aa880825837f400e00801d41000844816608007450137b8804a08047cb002714800a13a8200012839c7c001a080b3030027588010080a2950058f8802606f9c401600839b230001d480360795300054083bc6b0000a88026080fc41003aac827624a45000ac0800469018a6881c40d145000d808108730028008016083457f000174807e08018710023588078080107300b2f88092065164019e02a718006a0bbc4400120812fa30005d0806602301c000608044530007f8800804b0b8002e17ad8c000808002e3064714801e0809829000700803a0819fc00b6ab90e00064080044508006d9004ea9009610e8f4008ad470d80084a3ee10012e493cc4037e080faed0006f8840c02c460000608ae94000c0800d2b0393cc80202185940006b3f830006608005ad01185480101440540020,
  0x8009710180888112080018508006d90094a5000e080c77f005978805a0c6a3b70000048016080002f08000358277d90068142a38004608138ef00015c80080802c3901015c802a1965e80022080486b02346c8024080017f0405fc8090082159f0005f4800623c1f0018c0801e1700e8f8812c08003b3055320806e0804f6d00fc44803608008f5654ab8805e08032ad000cb480380a51340402033a18008e31d49c003808019791794ac808e180000508000616bad81005408004190cb448803208007550068e4804208001cf080064100e8d1003a08000b51717bc80926ac418006c173380005a32a28c004601bb400030246120002a08029a7000fe480026a1678000a261e04004a0830cc50000e0807008008e976200080d236f1140098047f24001c080074b0c9324851641fc28006e206cfc001e08001f7496610801c261fd8002c080ddab0019608054041cd80010023568001a100000b8f06ec8054,
  0x80b41700044480e613ba30012cb35198013208048e500070481560800925021778819e08086d7000ebc80b20ed018004408011590f1d60802269d56c0012084708003c73494000380220d0001014c1f00078165fc0001808022e501881080140a5a4800520803ebd008b7480360800d2d1eca68809c081a251000d208140145d200058080006502505080ea085a8b90001d480560846eb90004d0804818dee0030603c19400062fe4c8040e0801df514fd448004184adc00840b102400260985887000010800a080082953aa74801e0800377311e80807e1c878c002417bb9c000e853160011a0800a310a542480040840f6300009c802408000b308002b305652d0020080029300e3cc801c90f81c002c080625f00401c8042051f6800120c928c008e46453800123b41d400180a5d2c006605a7c800a80a40e800f8,
  0x82aa43000ad4802606b8a0000a08177b30005dc801219aa18002015a3d8007c09015f900003080440f5c18003a080657102234481082e736400180802ac500225c804a0236600030080002f07df0081848c323800560802197016a2480ae66d61000b4037598045a022884014008522d70000348066040a78001e0809a91000434802e6193b0000c083448002a08187b70000cc80540800d81005d6c801a08021fb03c5d8801c08001155f7510802a0f45fc0026080d50d002110807608026270096b480a20c83a000aa080636d00036480106ccf5400360803e5700054080b6080031300b884809a14ce2000060286ec0038080a0750020bc803026cd7c001002316c00800809de7002e1c801c08019cf03cc6c8008080319f00bac4804608001990800409008a31023a0dfd4c00f20801e71002fa880c0082e327000ae88034046c5000500800ed10062f0803a,
  0x8009354740b4805408005950d6f8c801e08001fd9e7750807208004cd9bd21c8020b45e2400120800a630023388072541d4400420801183076d80802e080250701e33c802c08330650000ac80a0180001357fb04800e0807169000e50814a09be3c001c0aa7e4019e0a3038007e080015b022ca4837408004c7096f1c8096080016fbebfe882d0233ca80012738b2c003c080119b026b348006080035f004990807c043a2800e408002dd0edd508030ce2170003c0802905046818807a01c1ec003c4b33a400640802f0b09f54c800e08072c7000c6880100232f800022255fc004e080a3a9001fb880460802beb00e40c80de12e6a00060080047f0cb820802a0802add000564805a08b4d3f0000788162020de40122095a85500001080fa08014bd048dd4822202a0a802c0080193101b3b88072065e940084080051750c04480a808c98c00520800e2f0404e8801208ec140054,
  0xf2c5c000a080002ba3d8e0803c0801253001f08801e478b84008aad0658000208076b501450c80902e972c01d208817001860a577403aa08077b90002f0800c08cb40700005880420803a4b015004813e8eb7480004058230001204b7440054097f5c100000c8038067cb4004e08041090008a880280800ac100d128803c084a113000030802004b05000120797b40004027ad400620ae100001e08000c10243c480280ed594002a01dca00014057ed801f21be84c034208024b5009ef080e4092ae8036408000fb93f3008020080051702b1c0805810b5d000127281b400140800049080041b0f376d000a080089b004110801e13dacc000609ded80038b92cd800580a594800420805e0d01fadc803c080012503d41c800608003fd007bc080142a500800482aac28000a09f5a4900000c80080304940028,
  0x2df90001a7f544c00100804963011ba4800e0885d8f0000208034287f5800180472c8001a080afd500b9b4800a0fd2000012080f8810005c480060804115024c308036080040f00d44c801408bb117000074800409a6d400301ff02c00fc1f61040134080085d00f9c48028af5fb40036080332f0009a8800608016d90012fc801e0805047000a5080180801ac905e140803c09ab775000018808a0800c770cfd5c801e020568003203cdc4000a08050930009008030080017f20ec2080180230d0001408294d900006880220d065c003c0801d9500993c84da0806f3d00160881bc01aca000862f279c002ab7e3000018a58cb0006a08351430000b4800271e1380012081903d00196480660800101080010f15b4e900420d245400480870a650000dc800408001678b800c80188f31fc0056080138705d53080044e54d8002c13525000a8d466600036,
  0x80364d02edec800c07ecdc00d008038e10185c4815e30a2a000120800b1502c35c804601e8d0003608008e90120b480423c8f40007408552fb000088804c3f1ec002480d10f0054c0801a6b000ed8801c03d7a0000608001d308003ad00c0cd004a080163d000c408018042230005808009d935c82080149197680058080075700b028802c084776d0002b0802808016130a66e08014082d9a90005d880162bddcc000608002f908ac008012080141b03e07c805408000c1080011501ce9d000ca016340078080035502568c802c0812c2f0001dc809608008ad037838808e080033d00a8848066083c919000240804e08001af101b5c80502b1b3c034201f10003660576dc007e08014a102442880160801a0500be2c809c080e915006b3480aa0800139080021d06778100100825e01000060807408028db0a4e48802808001010270d8801e087d8ab0000b480301838ac00360802ce9031f20807805559000300bfc7000c0,
  0x803d1b00041c802a0800aedc149e0803a080059f00ca74802006f0f4002a080694f00410881780804e53003c4880721c62b4001a078c100052080061f032f64805418e33400560801bbf002a0880b44faa1002da0f092400323bc6f8001619ca4c000c031764005405e04400b408127630041f4800e080015108573882100802e9d00af288058080015b0235088014091cf0009608002dd00fecc8052024ea0000c080994900193880980814485000158805409e510010608024b50059c4819224bdc00288224d9000440854c6700008880362f0b3c006c0826939000ab480220851bbf0000608054080568d00082880420801e3d00c9248338044dd4007c0b4d44001e0690300002080038f5b60cc805a08086cf005f4880ba080010709374c8022107b20009e08012bf00c43c80160808095001458803608027190c7aac802c19fcf40012031c90001e,
  0xec5e4002808002931b1d9480d2080305b00d500800e67209401361670b800aa14e33c00d811c7c40028080047f008c7c80780780fc001ebc96580006189e340042178248008c0801a230794f081e40812db5004338803c0800115534c308054086903b0001f8802a0e282400b6080015d01a048803a080074515f054800c08002e301cefc802a08001d3622098804264b234000e08145e7001a988004080033d008b20805408028f7000dc88218272d5800f6080078d06f37c803a0803a03000888802608005c91058ec805a0801e8f0033b880344966800066bbe4bc00860805261014d88825e099f04001c03a04402a60810993000e88804a080041b009794801e080023b2daec8802210f5b400060802afb00feb880183bf3880018094d05b000018805c080157d001370804c02113800720801efd000dec80546ec8a401ec0804801006054815877d6440108,
  0x83ee5b00003c8044071614000a0a959000060800c2f020694807208634000424ee6dc0056080092301b4908228070f40001e0800f4705cad480121e9ce000780800dff0016d0800a538cd400720800b7b0a9c08804208034f100c1d480840a8a74001e0803109004170806c08012413c25f8802c08005fb278500811808733bd0000308018080002b0932a0800c080005908003b30e9a49009808a03803ca0800737123aec803c38c7e4007a2de54800460828cc90000fc80800824d55000394806a01a118002a19a154004802667c000204bd3000280800557008640800e0801ac000408004e159bb9c8050068fb400a0081ca3b000f5481342df44c02e608c3bc50000188008080977f001d38802827f948000e38595400041afb5c008402aa44000e08004cf0041e0803c5371a8009c0800a63b7ceb080ae06d21401f20801ca50f71f0807e,
  0x80066500ab008002024664004c020ae4001e6849a800120a032c00360b8728003804e5a8002e103cec0018ceccac009872464c0016080227f006840803208a61f900001c801e0800859afbb608058670a70009e02769402d43f5fc40210dbd04403f27a5058001c08023e3000630806008000b5414ed08008877a00002e08002a5012ce480060800ceb024408801208006d30023f480260807c37003908804e0a8914000a08d864100001880200802e01001298802286c64c000845d2d40010080099b00294c80b0080058f007d0c810008108d90032dc80fe08004a900302880360dabac00a007fe9c00ec080649301ae04805a0801a21003310806c080d837000238801c08039bf003a208078039d50002604780404d49ae5cc00604d7a240022292a2800080800805006c88806a2c9c3400420801e2b0141308042,
  0x8093d70002a8800c235570001e0802ccf00a15c802e0800065060168801409b117d000010806a08006df1386b4803c06cb6400800800a130a30cc80640806bbf00147c8236af6d90047e080095f026274803e024dd8001e03ea1c00229f6fd8008c443780008a08283e70000bc80341f2e640078080176305964c806019f1f4000c0803c7100860480480f8b8c003608107990006c080241c078800384d690800222cee240012020fa00012081dfa500021c800e7a9120000608066f50044d480122c04b000460800305080a5480360800bc307138880c8080020b080042700b2d90010080010d2a0858802408002f5452dc080aa08002c52c806480a009399c006208018f50abef88402238e5c0264083c24700017c820a0808fef00eb48803c388ff0003408001250229c8800608008e9003da4806e2c0ec00072097c7c003a0800f4d1325588024220b600090,
  0x811eff0008a4810ca23474019e25e1c801c80800bcb1b92e8830c0802a5500069081bc083cb830004688096080057703ab0c8032084ad19000038804c10d970000e082e7c0078815ce4003c0462dc00363ba0e0000a0800cc746b24c802013aa740054082d14b000bd4802448c5240058884004000208015050034a8803403a080001e089695f0000fc80382fe88c003c8ff37400d808018df08c04480cc080083f0fe83c828c02e5cc03a4080eac00127cd5d000580801b410b83e0803e080029301d6b4803036e32400540822979000b2480105f3ea4001e0800017204600803c080a98b000468809208008bf0034348064080008308004a902cf95006e6b3bc000586e9850001e14adec00620816af9000b908022abac44009c080002b08001516dfa4d006e109bb80058080031d102af8800e0812ee7000214808408127bb001ce4802e0b93e80050,
  0x802273009424800a06c51000cc0804e350005b8807e02cf640080080c2a7004d2480c420861400ae0800de70c6ca8804e080586d00f03c801e080003d19fe608002080207d000d1c8028cf384c00061dc100006809cccdb00001080300800bf502d230808e30c87c007a68fcc0001808095b7007630802a080227f027c7c803c0806ef301bc4c803c080011b0f0014802a080c39d000e68801c080061101194080145834c8001e01b83c00fc08157d30005cc817a5793b0039c86e108010c10c6200042080006108001016c94d5005406a5840074080157d003dac809c08f92c000a080159709e7c0801e0d3c2c004411a2e4002e08001e7019f20803e079dec001e0812f71003fe8800c0801c270355d080780ccaa0000a0800be112b6f480d2080743f000498801408013d5018d00800a097841700000c8002047558001e0c3dfcf000004804ea85ef0004608026f5019dc4808c,
  0x80906d001be4801e10000890373988026084cff10000448016080020b8ce4708008080064d012fa080844053f8039a01bcb400844bf1d400920266d801369b08d400a20802f0b0158e8801208003df005d0c801e080a585000438800808013810017a8800c08016930788c080640800d850026e8801e080ea890001a4800c2a08c400021120a000180802419001d9080ae1e5e94006008049df0159bc801008003fd012c9c802c08005271330b481080a9d8400d0080841100713480f862d4e405288fd06400e2080080f20b4b8803202df04003a08008cb32e170801208006b9002724803c08001af01eb7c80140802d07000a3c803a932aa8012c080011b08003b9059dc100cc0801459001458807a7d32cc00a808016cf02212c80842d1b34003c02710400060203780004080645d0010b0800e08000d313f03c800a08007db483de0802408005652119c880440365f00136080124100273c84d0,
  0xe7e9c002a08001a300feb0814808014b10013808084080006104c338802a019ecc002a3f2850004e08043c701a9ac8012438e1000200806da5000590806a08005fbc3b46c8002030818002ac7859c001016c9440042080112700e70080120492e4000608034a500cb10803e0ff6f400cc08005cf0035bc801220dea800660801619000acc800a0800097041568801aa7efcc001e16550800d01308d8000e03c09400f608b5d23000020826808005170c7e3082220802abb02718c815608001a32e1fa0814a08005096c31ec80b086d9ec002810248c00fe0e69e000de7857a4000608002770800293024a19005a02263c00460800cb50542b88030037cc8001a080034706aa2480a0080016700ab3c801201cda00008080621d001450804e64b46c0060080a7ab00070c80241699b403100801f5100471c8092135d5800220832dcd0001148060,
  0x2fedc002a080037708003ad011d29003a03315c000e080d393000268803c0a157004c00800125080043f03a231000237841c001c080fa430009b4820c032cb4001006bc3400560b0030000664d14c00048dc4d4001e08002c58cd4e080740819b67000398801e026da4000a080161300106880981c67f800280203e800aa0393ac00281000035af2d74801402f3240058031164028408005c901179480a60800e1d015018800e08017bf0526b481de03900003845550d800300260e80020c9a058004e0e4a0c0090024fec000a0259c8000e0800eed0080148004080069d7423748014ad36a4001e10d200006a036ef40014080296f003e0c80280808eeb01104c805a036c0000780800e8f005e50800208000a705e8bc80e41271fc004208161b3000740819e08039af0007ac802e08002a10b338885d6080557900054c808c,
  0x1b2658000603b13c002057388c001208179b900011880280805e27000528819a080122b0067ac86660801e01028478804208083a700061c8058439584000c296a0c001e0800b2d004e60801a031a9c002808003a90800493012da5004809c744006008000a30800223020a85002408002771101cc8042cb4a80000e62b304000ad508700012220f8c001aa9bf58000a0800481005214802c03205c0016209820000808452390000708082080578901a3f4804e0800c0b681870806605ccac0002087da0005a080353b05e724803a09003b7000048803009d2d8002c080009503880081306b2da004b215b6fc0022080245f01fe1880146a7d5000540802c5701689880460800e59001aac8020123d9c002808093730001a480540800d2d001c8c80805904740028080065b0a34348074085f8a30000d4807008009859803dc800e08015670068f080640800833173f2882de,
  0x57079c0064080164f00567c80141000011cdf834800a08024dd000690810e0800175108bdc801e146fb80020080021d08005e700ddd9001620fd5400a808013df00150c80141dd9140058080085d1f098c8084080094d001b24800808000bf0306ec80460800167d04ee0803e082453900020c80060bcd38001008042c50111a8806208009855559bc80a603d488013208173ed000b4c80c6137958022e0801ce1097a0480e40801d3f0123b4843202f13000260803be100085c800c0808e5100031480243c527c001e12c778002a1e73b4001241e61000240846a1d00008880303af2f800060803d910415948024d273fc00c4093677700003c808a7b77e8001803457800020445dc001808003f101966480168087e8003215403c02085530d4000c08004eb00b13c801a080014b15ae888010023e98006e2525cc003c080e8bd00047c801cc68844002a,
  0xbd315c002008e1bf300005c8048080a4750031ac80ba081019f0001408012aef3d4003c3a42cc01e43cfb94000608032a70006f080140800b15003538805408029f303b200802e080013900b8a480c8450f5c00e8082eefb0000b4856c08f734f000034813008018c101ab5c801208002ef009678800e25b26c0006028b4000400808c3b0036c080142be398005a022354000a0806943021e10801806d020002c08069f7000bf880240800e7100e680802808029d700189080380800511009a408036080048b0cf3348004080032b4d6934806e08724630001308064080003507c33880b41b8c40011a08000d308001d30a4a55000601e000000208005c90061ac8034081b4510001748026080332501a7c88024083226900070080600ae5c0037e08009fd004dd483de085525500029880280417480086c3d9240006aedd20007c0800fe9001c08806208036d1001c34800a0801a8716d5508066080169706a1348008,
  0x635940020080da0500010c80ee0800b1b01090880420800abd001b548006689d4800780801f9d01276880ba04527c00c23e64b002083b50e00182080047fca2574816608010f10019b0800cc04068011c080016f319a808190080e2190002a0804a14b3e400b4891bb4001608200f9000078800e0801c090b00748040080175d0019748002cdfe3800360b39bc007208215f300015880460800617005bbc802a0800943016e18805ad6bbf400980801d71002d3482080806f170003cc80b608004cd077f7880100801025076bd8803e080faab00050c809608054130078408046084e19d0001ec80560802f7d0006e8804004c96801b602f184000c0819ee50002f480380803f3702ece4846c0800281b64dec8030ac8aa4006002388c005608029110058708028180000b51cde080080ec210002e9c86f4000e080016f02c648800c1dfb00000404d1780036080d1c3004f148084,
  0x2acb40024080004304aed480081613440006b4b41001800823e5500029080c40800653108528802608010fd00139481d4026f0c01a208010f315aa10805c080051504e9f880d60218dc001a0801faf0163788186159c1c001601b18000320800af101325c802808364ab00042c8032086ff8001c0802c6901329080843defd8006e0803413009734800a080023305ab888032089515b00001c8012080059f6ad150807c0a50d800b4bfcb500266081ba19000ee483e408002e332fcb480a80344d4000c2d257c002e081df770000788012080028100ba6c812c0394ec000c02d92400a408035a1055e448004080d09f008d84801808005e706927c8014d7a37400c4080059f04cbfc805c0c95cc002809cd74000e08016db011390802847d0c0007e08004d5048fe4800e09f3cbb000008802808017770025688006083e33f00012c803006be740020080109310d0248034,
  0x922ed5000048806807f0e80016080017b1298dc807a0803bad0018c88010099deeb00001880060cc7ec001e082dd0004e22b68400a2080760f002b50801e08045770051848036873f18000e080062b003d24812a113898002c080010108001bb1e248100ae080014b00bccc80de324e98007608002c508544c802c64cc940052080046905ad80801a084b91300008c801e0800dab1b1d9080340481f8003c080034750d330803806d54000960800ce530f8b481b00801051001ff480a8b3752400ae0820efd0014988052081309900039c801a08af0610000508078602d40007607c9ec00c2085177b00025080880ba24001040802f83079958811e05d6e401f208971ff0000a880140800bb9108e30802802586000562627cc005e080bc770010c880d4027eb00010034ad0002a0aef8400ba08003e500d968800e46e3a402440802e5b00c8ac80241ae95c0024,
  0xa184280018080058f07dce880380802b690305c880c408000e9033270800c044568001e01bf84001a020978000608003f1004ba4800a08063ef014538801e03d80c0014080065504a00c8012638c80004c412a2800869472fc006408039bf00e184803e08069e5007598800a6dc1ac00c202c000006608032b30263a4831e0dd9a802aa080668b0051cc8036080891b0003d88018d535880024080356f00f6c0833e01d8c400460800c0b69acc8801808026b30883688054046b60005608da4c000a0802875004b608014053dc80018530438002a175ba400041ee5bc0036339300005c12e4e8006c115930015a4382c40146076d500006080ac1500017c8058128394003c0800e9b021d4481080820d670002348032080251900072882be080102b01774480f4666d5c0050080047f005c2c80100800137015bdc801e,
  0xcf738008a0801855005ae4801a080010f0986e08028080023308003c702757100380884cb90000a0800a0807ebb00030c80262374c0007c080079d06cbb88042157704002c08069c1000d948016080b5a30018c0805a0801b0509f32480860801e070ceb00800a36675c007a5072d8002212a9ec0044080e4c70015ac800c095b5f100001c800a0809a9d009f0080ce75989c00becdc878001201c314007a4952f000580800a31048960805a0800aa9086874805020692c0034a4c5a4014c021f8c00ba0c3d18056808002cf01b1c8800c891270002c0b9d08000a081eea70001d480180c1d94001408096fb00083c805a0802fcf010778803a04653c003e0839e5f00012880243a39400034080137b00b56880260dab3400c4080120d00a614805a080006d35709080861144f400a208012411c0e8081da080b26d0003f4801c080413f000a7480c008001df014fac801e,
  0x24bcec0034ca278c000c57b4cc00380800b65005a64804006ae9c01140802e9d008cdc8032080015b5f5988800a0804e8b0012fc803e0e8b88000c4aad40001e081d791000094803011a7cc014a638cf000520207b401b6080032905d30084ac080004f4eb648808408000c708001af1068a1003a0802c770a2c54801ad03cd8006a082740d0000b48044080051b0800653006eed001868ccec001c0801393000b7c805a0800295034f80803c048dc800081c69180036080524007008000fb080011b0103d501200800bc300213c811402c7fc00320800371078260800608a693300002c80121cc790002e8eb1d4000c08008db00765c80363971d0007e0806b050047f4800803b4ec00361136380024062e100022080195102a7bc8020bccc5c004008005511c365c801408e3040126085d87d0001e884bad338cc016408006f707a9b4838a080008ba8f8488010,
  0x800065080032b03141d00080805cc900ec54803408008f58491a4801208004a3013218800c080033d00b4c0808c0803d1f00108885bc0bf8b0000e09432ab00001c800a080011b1bb4008030134b20001a2ea14c0022083cf070003a8806e0c7f3c02320801343088ff880141211c00046080819d000c9c801e080002f080011507408900801e85a8002808004cfd27578807a080115f39a81c80060805bf101be68803696f7c4000608012af042d108040033c30001499bd38002e080408700038480680800a67049b048096973f7000460955a40038080445300187480464173780012080c91f007b9c815e0831d8d0001a8814e0817dfb0000fc8012d7aac8028408011a50017008364081165900079881e6080085f4fa16c8068080164f000ed480121419c8001c1a3f400006046cd4000808002335056ac801c08009350019148048080a24d00090c80380816f370024ec802a0c2f38001e319e44003c,
  0x800985005d44804c0809f910024548012080c839001ed880020800fe90018ec803a063930007e01e684001804bdbc001e39973800320ccc68b00000480b81788e4007408002f901675c80640985e2100000c80ec081188d004d84801c05766c001a065f0000102ebae00090027fc0005c0800107080012500eb2901381466d8017a0a641403ba14b39001d44536380010080269b001998803c042390002a080a4d1001dc4800c0805117003c6c800235ee800040115500002408021b3005268802408071ef00b13080e00800fd9027bb08168020f60003008083cb00068080460805d9500330c801e105768000c0802cdb0006608008469eb000760800d8d00cabc80c208000ef08001751af6e100a808032350012d0801c051d38001808002e72d31f880060800649002ea4801e0801337010fe0800c0b4e580050081a9d50007b8803c080048b1d35f080160800443b0cf1c80a8,
  0x8002331c97108162089b8c003c080187f0bfafc81dc080497300517c803602f7500058081394f000120800c189ca800900582d80018080025f023ce880bc08071fb0067c086a8080009d080011b0d4c9100120819f75000734801c0800fd90379ec801405c9cc00640800293215ebc8036081170500355880323e2f040004080023337e38480720811b2d00010880080645c80066080124141fc0c80762d67200158080098f003d3080060804de10002e48028080037305abf4800c0819f3900048c8008080188f151c9c80040867ed10000cc80687de96c0048080c5a7000c1c805272cf6000260821233000dfc8016447a980030080b00500133880f24f66e400e8099d5c004e08000710efc28800609b857f00000c800208003d7016cd8802a0d69cc00300810df500229c81ea0801b3700db60809608437210001a4802c01c8140042080030100903884a40819cff00035080040800ed1630e2880d2080312d00708c8020,
  0x800ffd02cb8880040800dd349db208018738e70001218f6b4001e02a7b000180804f250127e0801e0801c8d00a64480080807d4d0002ec801633e38800060855c3700003c80a802fc0400060800419031200800e080813b0005a4802438e3940022300378006e0803277000a7c816023c814003e43cfc0001e083295300057480160b4af8001802c1d8008c0806f4d016c3080240805c51005fd8801e08013f3001f24814a080739300b5e880fa1b60e402ae55c28800940800305013800805a0292740018080895700660c805a08033790020888030271758000c01e33000420801aad00753c823c08184df00017c82aa080d32b006120800c6460f8000e08004eb00b8ac801e7a08900010c8c13000189f4da0002a06113400d40803109094c54808a08001910106d0802a080f60b0001e480240851f3500020c80600800e0968395c80880800239036dbc805a,
  0x807bd3000830802a173dec004e01d66000041224a800022adff400460549780024295680000c0e7e58002a0807a23017dfc8006080006d08003cb0390a90032081ac350001cc806661bbf8001c080001314c3a0852208024af000e34842c0212c4001a42a0d0003408011ef004308802c0803607003650804c086e083000078800805a598004619c77c00200a675c003a08262610007c8801e9d5c84002424777c002c081dfed00046c801e0800059080013386ecd100060609c4001e080330700cfe8800408000fb080038f01a341004a24400400841a3a7c003c1758d4001c0800f6b55203c808008023f904e7dc804e89e778008432ee70005208000df07733480201f51dc008ac6d85800304a60c80120068cd800c041e2b80208db5bc8048808001c10fbc48819802e3580024080004708001cd58bf21003008398b3000040800c,
  0x35af300042041c94005a07d988009608012fd00288c808a19f998004204e4a400240800a8b06c2dc806e07c7900072082efaf00055c80ae2cf03000d20d07e403ca272e6803900800293182ce8803ca18920002c0800f312c0318801008d60fd000078801408018b300a780801e08000b5035c3c801201ed6000340801cf9009a38801402d05000280800089039e40801e080026b008cdc80ea08255e30008108008080085d05ed6080c0080013900d7e0806c01ee68000a0800d8700192c803c04bf9c00420803e770318d880ae08001cd048bc4800808029a100a76c80780804879000b5480de6f38600046080181d22bb4c801a080032b5d3160849861bf10029a0906dc00160801931007590800607002c007a083810000408000430800053070159008c08006df0376f0800a081790f0007d4805a35dfd8008c08010790a6750810208001a506176c806a09e67a30000188014,
  0x800cc700694c801e080003d0ad140802a080187f0009ec801e0802a1303d9f080b408001f304292880e80f8fb800800b90c8001c0811291000540804a37532c00600809203004bbc8018269fb4008408013eb39c7dc804e2ef598001c04cc20004e334eb4000c0800d1f00111c801408008590055b480480804eb50078d4807608003fd146838802c0803481010f30804202c7040036080563f000c40801e0a98a4006a1000017080004f13227100aa179224001608039e50354908008bcc1e0002a7105f40046081ba39000fc080624130fc0288294bbc04f6080010f7d238080480800125080025f05a87100981d40400096043f0400065f3cf80024085ca0500004080100803d7b018420804e080157f00d1dc8078032a2400680813297002d04809408007c9008ebc8048080385f0005348020080134902017c804c0346d4002a080004926fa608002080a37900016c802e08001cf02b9808018,
  0x5d808004c0802fdd0031b080842c85780012080160f3102cc80260cd9a8002e0800409005934809e0800233007f0080de0858dd5000034801008001670edabc804408002cf030a54841208002a100dcc8803008004e109241880180512880410074f080070030498002c3ca330004808061c9003200800a497eec002c080065b029a9480401714ec000608022bd0ab408800e051794001821a8ac003008024f501f3c4800450acb4000e08001b7d5b2488004080283f001650803c08078590152288134080008b057cb0808a388c2400d608013f913adf081460800199adafdc819c080867d000c6c80c2080062b013198808290c5ac001801e00c0002090c53100005080828a294c005c080651100047c821403021c033c08010f100d80c804471242400220806073002b68803602a27c00060dfd10001408016a90112b880b8124578002c0fba800042,
  0x800581c66e5880120436440038080094d016f7c802403f58c0006bb17a0000a13df9400f80801d39008d1c80404ec144001404dbcc004869b60c004e02b9d800880800ceb004e788032049e6400a201eaf0004803878002d01f016005ce08000bf080038f01823500720638a00026080060d0d9b34801e086776f000118802808002d70075a8809803a078001c0da8e0003c080015b080958800e18e1ac002e1475d00050080b49d008e30805e080417b007254804e06d158000604c76400540800dd50049a48038088d62f00007c80e2080033707f9508090035af0005c0800ae700228881540bc43001e23e39540420080358f00337480a608028bb053b80802c096478002e081c9d90019a48038a960640012030748000a08119e90025ec807a04655000704839900012080006b5eade4808c0800419398bf48036,
  0x80631d00c4ec802021d25c000a0800cf1068718802605316400ac4c3a4c00540822cc1000804800e0800c07008800801008042cb03d6e0808037742000060cb6fc008e08012b3003138800202d04c000c41c0ec000608000f1080022d0651d1000a3854dc001e08161270003c08098031b7000820806b95009f0c802a058068001a1097e4006c08004e167f114803407362c0020142ad400100801f3903fdbc802a0802e79000ff08026025c3c001e028358007208570730000bc803a08014b1024090807a0801e4900124480fc195c6400280801c2b0092648708bbdb1400088f7e5c00340357540068080051108201c801608003e5206430803c080028757c2b880b4abe910003c6b4108001221a0a40006067d8800063a767c001e0801b65016620800894ea70002808016970084c080320bd14c004008003b32e20e4802a,
  0x835d35000578800c08001af06e2f0802e08095e9003144804a01daa0001c04774800500802849000c58800c08244b7000070804608002f95ba0ac80120800e2f0756c0803608992bf000024802c0800e710374b480d8080872f00247483b203fb8801c20800059064dac8062088b51300002081bc256258002a080332b00052c8202026fd0005408035800140800089045700806a1687a4002c0ec5340064415fbc003c088b6bd00006c8006739ab8000e5dfe5400166b16c0001205934c0024082c4fd00051c800e08003c7033e388034170670000e1718ec0046080166f01b9a8800e08009052596b480120985eb7000028806c36c9d0000a0802a130374648342080022d10cd58840801dfb8000608000d3014b2c8020080821500025c802401f064007808007db033b2c800606767800303f7558004e08000610800071053c3d0052022908002a08065210137ac8054,
  0x80283d01ecb0801008000e9021630801a0807a59000704802808013df032904800e08005db1caa10803408001f747e2a8808408043cf002520803e08026f5004cdc800a9478b000a423213801a858a088005033387800a008002cf009d3880c80814cdd0005d88636081f58500091480300801343000d84804002d4d4001e1d1a80001e3d167c001a080349d01009080160f73bc0038aee2540004080001f0800047472fbd00841ee10c00120802c0f0642c080240800397005448802a080059f00a62c80261229180072983584002a097edad000020802808011e7145bf080300804a5d008910803203a1cc003408028970036fc80428ccb20000c0803199005e688048592bd800360801bd9000a5c877c1192040040080062f00e304804a0800283005b00801042d0e000240800a8101b588806c11124000ce31756c006a0802c41018990801e1f1c1c00300762240026,
  0x23ab70001a08109b700139c82aa3e0808006e09d22c002808004a909c78c80421533180006080109d3abb7c80240818bad000384823c080019900c794813e08fe3001900801d63002df081880efa40005208000b327a50c80121a2d58002a081c1ef000174805026b7bc002e026d18004e029ed4001e08005bf003c9080026e161c000c080033b05395c80700a2e3c500000c8014081c3df0010ac80360cbec00028080061f06dd70806e080416b001abc820a0c760000be44495402780805ea5015afc8052082737f0000908042080011b1a6634801224241800420b0bec00081f6c3402bcc5d08400d40801393009dc4800a080060d30b5808036034cbc00180800a574743e4805c0803b3901d2b48004081f55b00011480f61b1b7800120804d810010d4805c080142f00f86c803c08038e303fb0c8012080566b0003408006080052f1d05ac8024068bac004e,
  0x84c9a30001748012080531d01678880a4080329f00dcc08040080312d0006c0809c061de8005aa77edc001e080178d02ea58804e080092304f23c803e08003a16bb28081a4171aa8000a085a87d0002ac806c080883700060c80060811641000e40802408016090050e8800608000e509d0bc800c080f9cd00027c80a2080ca93001fb0804a089128b0000c4800c3af3f40064080060dbb37948036080033501929080800800061769070801e538294043847ac040076080037725dd48802a0a6c7400660800dbd0501a8803608014e7001074805608002a11708a08004084f903000048802a080382100a71c808c080123100b66c812c08003ad004204808e08008710159488024080009701a190805412d128007808004c1027be88074080aeb9001610801e0838b8d00029c800c2a2f74016c8b512c009c0800851009d4480120857245000228801e16bbac0002080094905b1f880180b0c08b000008800a08011c53f324c804e0ba168000c,
  0x5d1a5c0018687b54005e08250b50001208030080139f00258080960800a6f90126c80540800199082614814a08822f5000048842c080045508dfc082be12e49c00088200040030080a0f300085c80d6034098007e05ffdc00501c181c001e271370000a0805cbf011cc4800e09a5253000020800a02badc00442595bc00160819d8009e08101870000ec80b404c91c00101174a40074082c42300014c80901fe55c005e0800dab095f70805c01ebf80018c6c628006a0800d8d2e7eec807e08074ab000f78804873c9c800440800779005000802a4315b40042080189b005588804c08011f50e5f50801a0800611c3bcd481260800d1f4f75f080d20802f8105485c8036080049d0c520080426ed1540030080079d005cec84c2465b1800b479063000342435580012301344000c1ceb7c000603078000de0800883041fdc800c,
  0x80084106db408006088fd85000074829a08009711bc8008036087694000408011470017c4801e08178030005708032080f21b00217480c6873b60000a082662100021c801216c188001e0facd400980800209080023900fd350004080a7d1002c1c804208000b5063ab0803c08007c9023b6880320800ac10151948082080121d0d4fd0803208009ad011684801c080136d000e64814c0800101042a7c8076080025f08003f5021f91002c393748008a08160c90029a48054080340f000f0480820806449022a2883501cee08003c080042708004cd0085010046080102b003c0c801e080016f08001fd00dc99006c04b1e000540901c27000018807808000972551c88176080869900031c829e05e02000182ecf5000020b9efc000608002ab006fe0804e11b06c00902bc624008e081198d000678805608007e16ee7a4800c080388f007e4c8030084184000acb8950002011d950004808101bd002780801c0800397060fa8802a0805aa101bbdc8014,
  0x806d6100033c807e0827a570008b8803203202401f0082e8cb00012c80080800aab00a634806a0800ffd0055b08044080fb0f00060880100802fb3018e2880380801a93000878803a4751dc00c80806db700972480300804a8f001d748084100004f4176ec806604c46003a80802507004d308118080002b150720806e08000ad119644801814c834002215cd5000180325e0001e08209c30002dc8024080019901a94c8024081fa5f0002348116080046302ee68806a08002955d5cac819a0756a001960b4f0c001e080035505a40880120801367339edc802401b36c001e0821ce50006f080601f911000740b99d8001808003b969eea8803601b6940064080281f001a94815e0804faf000818807289e20403fa08000530800101045ab1006e0801247316fdc801c3b616c003c18282c002a4164f0001e08029870b57ac809e08010a300cea8800a5e559400981efe9c001c08003976ef37c800e,
  0x806ae100038480b4100003d3081e4800ebdc010009c0801e2b150f6880120800b7b002ffc80240800af300a2a4811808031450725f481fe080025902fa6080380a93d0003c08006f7047e28800410003df0052b0804420abf8007601b51c0002966e68001203f6ec003002e534007e0800a7f059cc8802e028c440054082f695000324808a5d096000060d8a14003e0805c890002f88040081006f0002b8804a061b14002a0e9ed000180800139078e808012080130d001a5c80960a15300012080557900178480f00801cf900175c848a0801a35006dc8826a0800f7f2b19ac806208019fd000980800a0807e7300024c803e0845a75000410801c080004f08000c11a86090020043dc800120801079039acc805a080653f0070a08006025bbc001e0800445003448801c2d0120006e10190c002e0802069000c48800e137dd40064a4c64c001408062270004cc8046080014b106b90807e,
  0x81e39b000164803cadfecc00280825c6d0007d480080415b4005208008db0b95e08002889444001e0c9320005844bef0007a046c2400100d049400f8080315d050c5480360804fa90013c0804805bab00004c5cb08001e080ac5b00087c801808011693a515c81a0100dcc031612f7b0014c0344680022080059500b10c802408013d900378c8014080b885007a44814208000b3080038f018c0100027d36d4003001a2c4004e0801073007d00803601a6ec002408004c10049ac8040080138701b54c803608001fd007c208252080013900f11480560d8710002a080103d00aba480642cfed400a408006fb02629480300800971027d9c803a080074b5b07e8805408037030617d080180c7800002a0805a9d006aa4807a0823bd5000178805a04bb0c000c77dfac0030d4794400340809acf0005f4801e0593b8004428106000d0032dc00366,
  0x1c562c0034080334100078c804275c510002607ffac0016080340f0016f88084bbf3b00014489a480028080658007e59643c009609350c1000030806e08015c5129334818a080467f00abc082a808003e50ab250803477a7980054080095f005d60805c087a1e500002881eca0441000ba0c8d9d90000048082080023b1a27b8801a2ee4dc00223e71e0005c08007eb677438801eb7023c005a02fb4800220800943008694801a08148630035c0818a08056330005f48012046338001222c2fc000e125b2800280bdd98000e0ca3040028123684002403dd340008038564000a08007791243208030080075703bc4080a40807a5f000d1884961e7a7c01109a98a4000c314404007608006d30b50688018080136900100880a413e0b0001603771c010e01b4680180082f31500013880129478740014,
  0x15d8b4002410c6bc00624e5528001008686800180be9c8001a084697f00021480283d035c0006080b1f1001de8809609f144003008000bf01c014807803300c00145ad6e4004e04cc48030408008ad02b710809c08000bf080015b02737900ea0800125022e2483200801d6901e1ac808a0800551012bb0800c30f3280016041bbc0018020a5400600af9bc001e0e7de0001e0800355006cb480144e18ac003c71bc6400061ebab800663d991c0076300000363e700806e080002b3b617c8004080ae5900b7e480140c77d4009a0800047080039707a7c10002080124100b48c801208117df0003c8801002adf80030082146f0002e8805c0802479000920831206683c03a2085982700002880b802ecc80224c19240001c0df908001808001b70711a8804a0df064000c080099b0f53d480c02293ac003401f74c0044,
  0x804423000b7080060800d8102072480805aaf5401540f6d8c00b0060974029a0800107157d68804e36b944004001c1340206b1aee000769313d40006083fa690000488012080015b27ee748186afa1a8001a08159c10012dc800453679c005002e40c000c085bb9700029c809a43d3d00092076b4400c4080006502ee3c801809817e300000c801442ec54005e0800a39009450800c35fc2800080800761001f2880282e081800140804de10005908016080022d01f02c80c608028970038e880b00202b802a608004cd009cac83c605f480001608006d900fe4c80363227b800860802f410093f48016080521300069080fc07bd3800260423c4009008001e700c95c80901ede64000c08002a5b00dec804003a17c00425958300030080c93d0001b0807260fa440030080009505be3c8026084a3c30003e080400f43e0007e,
  0x1b16800e02b9858001804e2f8002e0805815001524802c10915c003c03512c026208009250cacc8812808173ed0011c8824603113c0028080024b00bd2480500803f410003d48070080326b00a704801a0800301006ef880220800293023844804405cfe400780824dcd00024480f4080064900474c801a08006fd06c6b080040c9738001eab2e74007464fb040094082ee2f0004a4800e0587600010030d80000e044654002e08005ada04598808608032b3002c5c80be9a5180003207712c01381bbd8c027a15bc5801b28e4e4c01d4056284001c0800dd500570c8006080094d71b4288068281698000c080079f003e8080160801bd100315c80d810e804000c0973ec002008077cf0030f48006080136900554080340800e9b27850880366cd7f4002402ca9c01080800209100f8c80da034a20004808005d101e1d080a0,
  0x8002f90099248032020d38003c0e9aa0001008000670800517084301000e449e9400b208020ab07a88080f21fe4cc045003cb6c01721a07a8000e7bdea40048022ba4001008015971acb7480140800829012f5c800406051c0030922e3c00a808003c701b8dc82580824d870001a480020800e7d006b48800c08024190144a0800608437930001548028080259d01a43c80c003acbc0020372f0400420800281a10e00800c080079dcec1b880840803c530012e08094080205100970880e40800c73117e7080cc08000a7080025908e8a90032c01bf4003a0800043080006b17c88103fc8c3508007a0800125080029505432d000a10e4800006145b540002080040774521080161378d4000e0800175065438800c080020901dfb0803c5c573801a20facec01a40804ee9005e14800201b00800180807a15001858809022d638000a8cfcf40002066b2000480aaed00034,
  0x804bad0368a0803e3bd2fc003c64a33c005a08721800ae08010a5032a0480e888fb6c0002081505f0008f8800a02fd54010431b0d404de183870002a27603c003e08040bd002d208094080019100d9f880e60f32b401c2080061702c4e8803a30f21c000c0801da7013434801e21e3a0008001f1600004082f62d000468800c21e7c0001a08000b5031aec803a080202d009a68800c8dbd000018120630006e36154c004090cbdc0006080139f0124c88050082e46b0006e8802e080008929ed3480021e3c6800a2505c9c04c06958d400de0800d8d001bd8802617c56401a22d49c8015e514cac003408001513d9f8c8030097614017c2761dc00100803367000c0c8044095f5c001060af8c00b00953fa900002c80107ff1340020ccb82400121a5bd000300804729014570806a,
  0x8986230000308042086ac1f00021c807808004c1007a94801808009a998f0ac8014080aba70005ec812c08030a900049480220948a80014081e88700008080182c5af0002a080035900590c803a0800071067a5880300dc398000c227490004e057e7c0054080089b003c548012080539500514880f6080051146be4c81741d51640086081b905000cb880e206606c007a09dc70002408032170014d880be08004e1004d4c8060140fc4035a080f1fd002808818c0807ea7001bc080980801a2d0d84f08016080094f01e9b48050080a8e50003f4802414e454001002fafc00441044ac004c099a05300000c80323e1f58000607304c00cc031b7c007c45ab540008080031d5038f480361ff9400042080008337175c80460800b6f003b108180080002f08001af0b5e9101a01162f00018426f40003029aca000060805bf300d3ac800a1355400024080052f0b9d78806c,
  0x80a39f000bc4803e080161902c60080d00801a6b01e3608002080102500e344801e1c6f6000040801d6313e97880560888e2b000064867c08bb77b00003c8096080002b080003507b049009e0823df500010c800a048948000e0b6e6c00109f3f84002404f5540056088bde700011880580800a210872b88006080089f008bbc80240804333001dc480720800c0b6d1ee0804408016b500317880465ec9ec001a0837831000548800c0e0380001808012313a6eb081182ba2e000081335b0010c1867f8008607b814001808216c10000a4800a08050ed017f888078080097102d288811c051f80005208592c000802eb04000a026c880092bd5dec022608012712c62388018068ef8024e0697c400e403f46c009a0801a2106eb808176080722f006d0c811429176c0010089f83300003c80c80bbd3c002a08011a5000f3880580828af3000618803c27c5400018,
  0x5dc8d0000806946000a83e16d00004400968000608013811dd534803e080015d080028d078141001608003f108004eb00de850014d0d614006cce228c00580af65c002001b7c4003608436801c80800d4f0a8908806408020b10720608284081f43500018880180226a8003c0293500066142e0400cc02d3a4027c0802fdd0042f48036590a080010040c6800b408001f336c720800c082e0bb0000a8800608007c3079e9c803c2c8674005a0801727025e30800e0bc3f4f00000480100801d530736d48024080ebab0066cc80300bfd84008008001c13b5d44805406e3ec00241c3d2400460800071027c908068082ed2f0002e082a6080122b0014cc824408015c1001bb48060080bf8700090c801801b2dc005cd7bab4000a30e6d00072754ecc004856ab9400080421c4000a09b808001408002f9012190800408006490035b88006,
  0x80dab30001c880365a8eec007a03f3b800725df9d4004208007cf8c7530800c819de8001608007c9006c6c8018080bd71003b64801a3db758001c36b2b0000229fb84004c12537c004e098f2803561ef374027cd6b854036a0801f910d0fe0805c06ac880030081e77f0001588028080010f080023901b6d900120800167016ddc802a0809d3d00f18080420809fc10011ac802a0801cb70034f8804e082fe1500006c800c080008b01f20c801e02f14800b47486500008135bc0000a08024a104272c80200800c7300dd2c80229ed648001a0822db300008c800a707a60001e0b160c000c01dc64000244a538008a08004c727070c80160cd458004208009eb454f5c80266ce63800ea08012293266d4834603469800322dd3f40444080158301a4948028023e14001e0802197002e208048080010f0146d080120e9964001e,
  0x80006108000df45e40100360391a40024080484703f924806c8e04c4005c2a3f740006ba72500058024300005c080074b007b98816806a0b802286b24c801d8080543b000fa8810408072b30094d080d203829c00040800b990046d4800208010910418c08058080083f35ba70802a0457a4002c1a2904003a041f10002008011fb0a61f080100809ab7005eb0801e0800a995c6b74803c0810fd900012c800803aa3c002e080035b011970804408003f10bea08815a02c1e400743998140012b55bc800c601aa2c0034075d74015008005ad3d4cdc80b6082f7310001b8858e08024790060ac8076080003d080023b08f1610050072380001e080f22700060480040804f67000a5c802c66dc7c003c0f569c001e0808ce90017f0801008001cf080025905cf11001a0845c4700006480120858f81000058803408024bb001950807808000ef080010f1206610014080118d005a28801e36202c0022,
  0x3608ac009205d12800180821a4b000ce8806689416c006408000ad01c5fc8012080526d008b5080386e1dc0001065eaa0008c18684800400922b0f000018801a080014b0124e4800cb23a74001c02c934007206b9a0006009a560002c0301480028499f98001a69c224002a0800acf00d510801c3ba3a8005a0b384401381477bc00e4d181ac00200805afb006524801e080011b0800139012fb1000c0800617002f1880307e3418004c083247100090084f8080001f111930830639441c002c080d43b0019048024080019101cde4801808b866d00004c802408001f3048854805a083cbf5000358800630d4b4000c0803263084fac80120808b0d0007d08084080d7b3006f88800a080051b026cc4800608026290139c8803e41f474001e066fd00004080035f0b6958801e1513bc00d20d4f8800c8019fb801c00bc058000c,
  0x820b690009b880241aee10000a063eac0018080ad3f00548480fe0348d00084361b68003a4dd4d4001a0d99c000245c163800220801237001a4c80080802db300112480c00a997c0088521c64003ea5df28003c1278e0005a429f94001e082904d00077080820800d0f06b754834e10623004aa2dd56c00120800209080038b0292990008084c58001608000c702cfc4806801fe94001e0800b570dba70804c0802eb7034ff8805c0d1c80004208017d50408348042081fd03000088802208014a1009cfc80021cc0f0008a0800a99006a3c8024080016f00da4480cc15dfe400100800eb90fbd8480180bfc1c002008070c7007ef4800c080a855006b8480060a0cf3f000008800484f480002009cbc000102ff3a00018066db001ac0806917000308837602dd44032c080605300085c80780337ac004602e9c8004e,
  0x80023b20c1fc80020800265025468801608032ed077fac80660800a6100198080720808f6900060c80180800089080010165de6500440802c87031934801e04ed1800fc0800e7500769083f0566e9000b20674ac004a080ac5b00096880fa03e394000c0896d03000084811c0800d3f3c63d48022080055d0158d08008026d40000a08002330a8174807212d9980012080009510860c815e0801723000d8880100203e8005c71c41000040809215002cb8807808190c100019880421f61ac008a13b900001408003730b9f08804808032cf0331588030151778000c0809883005b9080160e861400143f18f4000a2a0768003c0804adb003bd08150080096b00207084380ad220000e082956100055480300283340004ce529c003608024790263708024080033710fa2880140803635013180805404d30800e22cb89c01bc73fe3c0074080531500a42c80120802a5f0015d0800c,
  0x800d030264ac819e08019150029d885320801cf300c3cc80380d402c003c08e472500001c801e50d880001008173110001e08008094f84500001080040801613003798809e03d2ac00280801c551ce3b4804e086cebd000060801a43828c0076080004309720080120818abb000a14801847a03c004e059070000816f30000360dc264001e0801391078088809412e370000c05419800080a6d80f000008802408020fb03b8408016ae692400a208001519735908584143758026a0993dc008a08016d3028fa08022174c840068080bfdd0001fc800408011810d1874800c236a840036386640006822cf300016080061703789c806808007f7002f14806a080011906c960804a28bd3c003604a2600030080042d051040806c08100c10006c88022080e1cb0002048006080016705d5888002080006702f684803cc74b4c00340c299400060800c41006eb88096,
  0x8000ad08004a3043e9100680808ac1004dc081f805417000720801237001774805a0801f97001058846208081b300522480a808000b5050ffc804c06896400660800043080009783a5410072081ef83000b9480ae08003ad01b60080064c8e4c001208008e9019830807408027350696f88034131280000e0802291000e8c80280801163003dbc801e081be2d0000a8801e08002c506042c80180319ec003c0863c4300002480a2028410000261b2fc00304a879c0072080c997001dc88162082dd4900005c80f632cfc80366c2aab4000a080043f977da88018100001308000a72dad5900062cb47c0042080631d008d18800c080005927c000800801b670000a297a5c0036d8e7f0006823aca0009008260cb00008081180800df30445b08092021fc400be08010bb096cf0808608003970bde448046065b38001e080020b024204803008006850d86e480800800449a7144c800a0802965001038805608070790049f4803c,
  0x1c278000208039cd0016ac804e0b30d80082079c5c00cc08702770000cc802cc4b34c000a080184900768080a20418d4000808053ef0011748282080f9310024b880be027dbc01d408043b500069c800208004c115d600800a0801bd10d875c80260d4f60017411505801200805b2b00029880ca02277c005a560c700032080763300cd6480188c9cbc000412fe64002c0802a2f004214806a080020b08692880020800a7f47453c805208046b1000fc0800c0800359817668801e082d1c006c080076d19ed7480300619a400a40800233080048b01fbf5028801cae4001c080004908000970d3eb500802510a400ae080595d003d5882500898f650000a881080801945002688808408001af07611080c008005bf19daf08128081fd87000ac0808808000f102e2908024080160f0660a88014c22f40003a081284d0036cc800c080014b080033d03f8050014125714001604b360000810829000a0,
  0x80091d0e74388006180000559a3e4800208034e10037d8801c080215b0018608048080fb7d00279080120fc3b40032174d78004008067df004338805a0388140008080b82b00029c80061a27f800484c4ed8000a0800e71034bfc807258ef90006848082000880800a8100183082100829e850007b0809c081f5550000d8803803bdc8006494938002420c8cb403a0080049d24d4ac800e08000c1113ae08042080010db352a4803a080103f02c7d8803c0802da90aba50805c485af8001c08007f708d0c0803e0801a930c4e64801208cc600052080926b000384806201c4d800ca5db0c4002674dc380024080077900d6d080460722ac0042022b0000182bb3f00032080309507f394805e01bc300158084bcbb00010080e20804db30008f481261421d00020b605f0002e08007cd00b61c8014080008b1ef794800a8b34b8003208004b108004e100ad0d0046,
  0x1b7c880046080035901bf3c8038260f7400a87ef0bc03d00806ff1001e9c8074080009d02305480643b166c000e20cf000010080083f1837e080f608057a1003714808a08000d306dfe080a407e7b8000c08114a7003380800a082a263000054833804cf1c009c0803fad046054800408005950318cc80323231c8004c08003a132de408006a9f2cc004a0803fbf016420802e16af94006872b52400580800fd320616c802a082664b000150800608006411885bc80840634a4001a0774f8005e73683c00200800e0900271c8006084b20000a080022d00b5a48110080055100714480a8082e7c300053c83ea080539f00393880fc3a5710026a0516c4000a109a580012080460100120c801e01fba80036c6570c005430c62400188b18ec000608006f1007068801808014e301603880440801aff00aa0080900841d1d0000e0807c20a5b80060,
  0x801c8b016770811409217d5000018819a7c17c400c015c1c401200d9e9400480803d9700490c804608017ff0ae3a8802c078a40003a08009e3002d0c811a43f66802225bc944000c2b13ac002a08028bd0d31288026d4662c001e080160f00a3a0801008013372585408066060c8400147e613400f008001af05026c803ac93a680024087f90000e3c5f24003c080170f0014e48064080044300a02c800ea28888002e08001f35765f484d4080d94f00192c80a4057f6400040aa6ac000606a90800500800805259268807225a63c0030bf6c9c023a047e00011a5316940046d3224000a25108f400122488c800421104b400ae05aa3800140800c5b0f83f0801e126cac001008001cd04ca34803e0802f27000898803c08001250d2c80801602250c000601d118008408043af007bc08044,
  0x110ea4004a09ddc0004208000bf01912c802a085f833000058801c0800c1100fa50804e850bfc0048080e29d0016bc800c080680300045c826008007b50c529c81e40272ac0012c225c0003cb6e4880002080f4130002a48030c77cbc005a76e29000ee4754dc015c6445bc007208574ed000108808001fa18000cc4ef20005201d27400ea08008510067c88032044864003c0dc5a401fe0801d530053f0800471ea2800840a4f40003c535c0800443c7340000a7063ec017c2340bc005808002bd0d58f4803c1523f4012c0800b6f7b753c80320804465000b908142081a23f0002dc801a0800449009d2880a6271e54000e038c90010008043c7001170801808002e3126f00812608006656f0ad4806008001332d2394804a14356000060280240006080259308d028800a02e86c011610fb8800dc,
  0x55a1ec018605e210017808082d50003c0819acbb45c0076035460004ac4022c009c27a864004609a5b59000018802c8d6650008208009ad0058bc837a0801069008ee881a2081948f000dd480180c098400440800c730534a4801608002ef02b5908030080103d19e5d080620a46b4001808040bd0372c4800a08001fdb65ea8800808061b50003c8804845d31800040804e9100abc0807a08017cb000e9c80ee5ee3f00036081695b00225c800208018d1001f00803691a86c0040081c6310018cc8084080392f0264cc80381b3a3c003408001af03b73c801a085400008e0802ec302673c802c0800a93005e3c812008071e100434c83405124cc0018202cd400fc0800067080016f0caa1d00c60800a4901351881ee06321400460805ddd016290801e080095f001854805008125db00020c800c080364f0006ac8028074dcc006e0827121000c10802e68570400a40bea257000004804c,
  0x1023fc000208002bd00ce0880a01619e800900800821552fd8813892a88800d4080bc330022f0807008000c502d570821824fd60012c080006125dca880160826de9000144803e28cba000d604301400b67ab4f8000c93ac900010080187d02d3f08054081b227000fa8803809a228003c8f968001426b9784010e08003ad0bd7e0808c145bb8005abc915c000a0800b8d004b00803608000c708001eb017f95002608002dd1553a8801e08041ab008d5c81601ff47c022437ddd4030408fa62b000024811608e8a930000108024082f0690005a880a00800d0f012a08802008041f900c8c88078083067300011880180811b81000cb8801cd04bb00020aa9a50004c080357104f4e88030082fad10006a880240801247010e3081ee559a2c00dc076fa4000601ce90001e96e9c40014096984d00002c8012080550d010f28802e080553900c534801801a01c0020,
  0x8012d11b64ec80f2081a251000d7880c601f7ec00280803109002cdc80120c3bb8005a70c9d40020080170900218c806c0b1d3c002a0803eff000f68803a08037c9002f94800c080011901e23480060804df9038f1080240804c61000d088038870fc80030019a18009a0800469009714801e082ce0f000978813e080017f14e34480020abff800a0048ee8000608074ab0003e4800c0800e6b0f03fc807204bae000a8800370006e08001bb0089ec80c6028a7806120804c2d000fbc8114080decd0037dc80782d4b1400120ae0f8000a08007611938e4800c08030df055974801808005158d91148006acfda0000805a89000a017d930000c08016970d76b88030081d14300010880540800503002d30801e020eec000c21f774000e9884c00054080b2a9003928800a039f0c00600800a7f5ff2d48024080468b000774817a0801349001cf8810a409db40004,
  0x800409080060d0053b500361f2f88000a113cc4001401fbac00ca08003d10f3f48805001fce8004e0802615011d5c80d20800727002a3882c20443dc075c0801c4b021a74800c08001cf080026503ad05002ad663b0005c0800b93003398800402b0b0000208004930eb3848016029d000012081770d001eb4802008006df16dddc801e03c6a00016085a4c005003e744000643dfc8001e08000d30bd52480180eee1400760801499010b90802008001b7994e108036080e2d9003b3c80160801867051f18802c0801dd7012d00804208064db003304804e01cba0004089502001342920480054080211301c370801c0db5b801321ca96400b6080073763c3888034087eb2900012080380800eb70a4890807c0ae2e801be0f8bcc024008027e3000c4c80ae9ee4600040080257301962080320236ec00a608001df0f33f08006080049d00c9e4800808005e70bf30c8064,
  0x8000b308000d33116b90062089e72900007c8022080067f16bd50801e080169302f64c811a08391bd0000c0806e04defc01fe074db8038408004c1ba2ae0831e066a34003a0801b0519b9f0802008059e9006f108028080187f05d5a08042080101f0a566c800e0804aef000680801e585ff400523cd3200018164af000180800869002340805623b7ec012408013670042548002080a3c70014388064097f80003032f4600014080051702e4c8801c1df7c000020804e0b0248ec81ce08806005e206879400c4080018d02634c801e081ecf70010f8801242c9840030090f24002a080452b00bdc08020035d8000600801a6b019b40801e0a5fdc000a3ff39000aa05b7fc001cab9bac003e1c3dd800ca08039bb0007d4801e08010fd02e788806208058f90002bc80220800199155bb08018080321d007aa08002080160901ed34800ca1c4a4001c08007c919206c802c,
  0x8001cf05e3c080cc0800c9106203881d401b80000540486f8002208073570056c480380c19fc00041000061839f3480a20800ad97079e8804e080005307db748036080021d080032902e231000c08009e3084318805407e3f0000e085233f0001dc8106080118102b69881c8048468014408bb10f000030803808322f10000a08022082e1390003b480560e4bb000ca0802f0b03713485e20837ca50000a8802a069ec4000e0be8b800360345d400220839cc1000108801a0810c7900097c8042080061701b5c08036024fac0066081e26f000118800408001fd007c8080060385a400081fc15c007216b080001208030370393148030080194501d7c48036080048b00341080062e2b5400360703a8003a01f914006e0807c490052a880840800aed90f440802a3c5d7400780805e75003f2c8054080478300efbc801e546148000a0800be900d4c4800e01e748005208009c70e166c8006,
  0x28d34008c35960c0082127ed80036080071f00687c800e0be760002ac99dac001202da88005208006493039b48036033138001e0801b831deeb4802608011ab4ae31080240dafc8010840a6a8006c080032903b420825c08008f50033d88090080a91b005298802c080cd5b000130804c01c9c800ba03f564001217a78000200816a89000ac0802404553800183863f802940e06e000be08004bd00a8e4809e0801a030196a880d0080043f00bce8814408178490024c08134080e0350003b8806c08001b10345808018080881b0005908006080135700debc802a0807a65000950802e3040a400360802fd1000dc8808a08000e507acc4804e01b678006001f488023608000e9054ca480160808acb00e220801a080232700065c802808038330038c4806e02bc40009c87135800c60801d350089a481c80803e290095cc800a092538005a08335ab0006fc8032,
  0x80fa0d0001ac803c1f5a0c0126082c61b0003108010183930002408000831012388014080035901c66080180798d00040087437d000030800e080c9eb0013fc80462cffb800420800f4d0cb184801a0803a0301205080100801f670008708188080d28b0016608012019d5c00660803b7b002830801208000ad08000c7554f75006406318c004457370c001002724c0008609ff4001c0bf694001e08002a50056b880200883b570000888246040c64017a080b14d00024880c4080030501f4708054080824f0033788026080085319904c801c1ea4dc00180942745000024801a0805c4d000380803c08008bf0035d880521d757c004808dffc0084d68e6400f60800035080006d0695a100c20b0ca401360854d3300003080c6080032b051b4c805c387fa400220807d75002748800c08003e522ecf080b60757e4006aacec300386045cf40022080cf8900264080502d2c20002e,
  0x800e8f0027f88024080156504b980801c080047f0034c88044080d1990006408012080017f080031301e7b5002e080004f035c40802c0c9fc800400f8448001a042d1c00481000059029414807208622a9000040807205b27400720809b450001d880420800f4f00925c80369f8018008e08020ef001b0c807e1473f000a41398e800760974c4033c07f9a40018113574002c045eb4004808853bb00006480220803e1d000a688576044cc4001433478c000c090e34900001c804608117f70028b08014084d131000358804008006b90039188014494b60002208013270c2f34804405a71c0076080103d00238880327268a4000a0802ff90503d080200813607000190801ec6319400480811bf1000134804c05e9bc003c5568fc012e080031300f0c880dc0800955006900817008009f545292080420800851122abc8592028848002a080026b057da4807808110930007748020,
  0x8002832eae00818408008ad004368809c0248400152377d7c002e080035900fcc0803e10e26c004e0808f65000e08806486bda000140800be998b018801001c00800b026e23801924fbd7c053a080048b00fe608036080405d0016cc80280806bef000444801a0801d5d163370804010c170006c08121b70002b88008080be070004d880120801faf006e5c800c0800397033d4c8030080176300bb64800a080083f00256880424db91400240802c69000b0480180800eef004fbc809003c87c0060153ec40072080e1430003d8801a085b271000274801c0a6bb5b00000c806c08027e3000f3c800808002f508a6dc800a08108c1000c90806e0a5ff401309eb98c04da0475800290272ae0003a0cf834003208877d9000038800a03de54005a080018d04d4c0800e01b20c00785adb64004c0a8aa400201934e40004080127300cf9c804208187d9000e108044,
  0x80008b043fbc800c0800a13003a7480480800bc309e57480180807c8100347480380c4e2c000a081619f002dc0801808b75ad0000908048080034756ec808068022990004c0805dc7000ca8800c0804937001500807a0802fdd000574800a08007090661c8803256de3c000403f60c003e0800a97068e70805e08062e900027c804258da90000808068ff004e40805e0800d0381066c802401b9fc000c08001df042fcc81380612e40894080273501a0648018077a3c0050081f6270002cc804e080010d0524e0800c0802c93041e48801e3f5614001e08090530001d08010080275f00b7f0803206e6fc0024081ab4b00217c8076053118003022b348000802f398001e300ae4002e0800871153e1080085e5340000c080d8a10083f8801208000df02f17c803008125050002e4805e0d8138001a49a9e400120947900006080049300358c8004080017b009dd4800c8b2c840032,
  0x30d0b00026027f4c00723e8de00004052d88000c0816a1b000f008002080033b16befc808a0804e9b0031d880a80804f070243f880780800b11001d48865a0800b51080a8c8006155158001214fef40054080157f002fb4804208000c508000f10c2c990028080205f0a0458800208195130003ac801c045d140098080064d00ab04801808077a700bf1480a6054420000c476a18006c0800425003570801203939c00721ebb38002a08005db01e5348030094c44002aa90aa000504a1f400004082f647000408805c0800dff7346008016092f3400140d3654002813f47c00120800c250044e880620c829c0214080eef10049d480e075a1740366066f40030c08ad9fb00008880303f51c80046247f2c00600800dab0135cc802c080b69f002764800a0800515019590808c120e6800420819d050011b4800a0808d790020a0800e3056540094,
  0x80041900aff080400800665425bb08096030ce4001208000170b5200803c4b583800420804de1007524800e136568001e02299402fe082f4dd00009080200841f33000050809a83efd4003c08009a30027fc8038080690100229c8052967830006c080017b039a08808a0800e7501f794801a0801aa701415080120804be500a88c801226022800401680d8009008a69f900004881ee02b294006c08001b116ca7481ae0a4538005c08066eb00eae0805226615400322899a800220899ce5000084801808049ab000ccc806c0800abd00c15c8014088b94052c0306cc00fe0800151010eb080242f6578007e0802231001aa4803c7b352c005e08003f5055c98800608000e9020f1c803608017770060608008080391d0276b080a20800827304e14801008000c10698348090080332b00543c80420825181000348805a080056500495c8162188b50005408063d9001e18803c7983900090,
  0x17436000140ad498002a08008410c218c84501c373c036007bc5c017439c614003a09b08800240812dbb0002a0805008005031421808030080096b11eee0801c0adef8009638868c000c080042d6022a4803268fa40003068aa60003c080002f08000e33cdc79001229e69c00640800b65286adc8084081439f00012c801208001b1281610804802a6c0004808005d5025a10800601f08c00241652040006314250002a21a554003e080006508000a30df401000a080663b00140480123acae800301ea668004e080d8110018cc801e08053f3013770806e1aad1c035401ffcc00160c4f2000260803dc900247c8046081db1f000168800c283230000c08001150c2b08803c0800be15a59a08008024e30004c025848003608004cf73f59c81e2264728039603fc34001008000e915f894803e081f09d000140805208019ed021dd48026,
  0x8003a1011e50805a0800301028b84803c0b121c006e0d0dd80012081589300011c800a080024100e07080264633540090080079d021d4c80a608028310038b8852808005c903d8d880203c7018002802a4c8000808001fd00c6e88066080013701c1bc80241fb604000a080413b0013e080200802c23000e60802a080187f0013b481d21a656801aa05abac004a0b5880005a9e2e1c002a080114513d28880540807a230019908040080026b01d61080021ea3ac00520801edd12c678802608033cb0318bc805e053220007208008dd07f73481b008003df0a4d6c82420befe8002858cd58003e080154304e584804808040df0003a480d001f4dc004a0800067077428800408000530348c0800604278c00140d3744005e08010873a7c7080860b19c4000a4a7ed000020858bc700004c803608004c100b74080f6080031d0365d48022080010d08003f501c29100540800aab0785888024,
  0x820fb10000d480de0810213004fc0801001ad60004e08002810db93c80f271a8e0053208003a103663c800c080112d005484800cdc23cc00f80ead54008208004456887e88014080d94f001790800a036234002608001a5080035f016f31007008002ab3e6850808a6e6f7c00781330bc00a4089dacf00001c802e080268101687880320c254c00ae0801b2f007778801e05aacc004229ba080066080187d01876480240802185002f248054080015b6558f4801e08013670d24f080460812db500023480420800083331980805448aae8000608001b109adf481683c2a84000edb53e004240800f29001c08846a5cad2400167cc1b800aa2ccec400361ba8b8004608002772966c480208113ac0022094fc8000608001150f1914800c1c74b40014080045504c3e480a808000b308000e91cd6e50018075e6c00a608001f7cc3b708048080708d0016e0804e0295a400ea,
  0x15ed0800ba0805461004dbc821c0b728c0108d5d654002e080009d08000b3309d510050026cf00052080177b02340c803e217810002208004c7009e64807215e65800425de12400682de96c005808017330015cc82d25e6e80007e04c28c000a42d770001808005cf0825c0804208040db002c1c8098080134f062ad4817208003e5043878804e0800737003c0c8108055b9c003e0803e5704d18080426ed584007004089c00020d45280012035c2c00128f5b100046778e54026008006f137ac1482860800f470041e880bc0805da3000400803a08046330003fc80200802bcd00142c801610596000800db16002820301f40006d60330007c0819b79000498800e08016db00c764800608f50bf00001080580800e750d4ac0800611ada4001e01fa28005608005db03436c802e08829630000f0803c64a118003085e1c8000e,
  0x810dc50003a4800c0803eff0007e4801e7399c0009a169ca4004208017f3000d98805c089a50001c080a223001248809e0800e2f0018d4802e08008e1465180805008019a9001b20800414ce980072149e74047408016332a3d8c80b60800175080031d053c2100304f39c0004208150350001dc800c23bc34001e4c4488001208002e70052ac804807966c00121032b0004208023dd0014848114029054007205620001b408001bb9d6db88018575b680018093cc81000018802a026b74001e1715880080084cd530000e88016129d14004e458e2001403ff6e000e208007f70a4874843e0801f7b001c2080365b7c1c0056100001120fc3880460805d0b00030c80204171c400480800607011fd480221b1c3800140800bcb0677c080520803f3b0049d4801408003c713982c80a208052bb000d90801e4d511400420d0cd000225cd5f40002,
  0x10e1fc001c821c6400260838a8f0000c8800a0d2f3c003c080038f0800653004bb5001e1d349000440802ccb03024880d61660a40014038974000c0471dc002205a918000208001af0ad05c8064030444003208018d70497c881540801bd901cd408050080006b0438a0805a0335cc005408042f1003ed4800a081a07b0010b0800e79ff34004210ed90001e0eda340004080058f0205ec80aeb3f7f00012080159115732c800eacba90004c080074f137478802a08072fd0058bc80123105600084108b88004201ff74009808109570002e4819e08047290017f882f2080015bd4cebc83d41141f4001005b74c000e02446000360b89640024b12c0c00043c85bc015c0800bcb0223bc801e0800a13604f50801e08005cf28f104801211079000a208260170001a480020800a8b009d28801e0878cbf0000ec8046080001d95cac08056,
  0x8044fb035ebc803c08000fb04ccd48002080909d00736080102b560000543ac4e80026506a0400ca0800eb7002da880ba080134f00e064815608001b70800259008a49002002252802380800185015888802c08011ef00db708036140bfc005429e7d400461049d0011a1370c40056ad7eb002320822af30004bc81200800c6d066a448048026f9400020a13a8001e08066cd0003dc804e08001f723a2c08010080b54b0004208056080c25d0049b48018087aaeb000134800408111670001d4803208006530be448804609140401640800a750194a480a0080100f002244804a0801543001d50808a08139c900323c807c091f131000024800e0801619073178800a080052700399c800e08007cd05739880580800503013f38808c08013f9000d7085f8084a675000060801a0833b630003bc802406e8840034080f38f0010bc800c081b4d900081c803608031730028f8803c21684000500805a950003a080060e5dd4003c,
  0x832257000744802608048310203388066039224012a0452e807820800043080006108521500720802acd003dc08046059814008018c9bc00167fff98008c080296f00dfd08054084cb730000b8801e11d8b4000a310c9800420d8bdc00060804d8d001f68803c0800713080d9080123d8bc4000c0809103000474801e080718301b0a8800c08006a30068a0804e314b74001406ae8c000a08002a5005898800208027b3030a1c801008011d7009d14801411eb8c0024445bf4000a08112130002a080260801069203dbc802e0800463004398809c080052963d380800808053ab01a7d0800a080022d0b2ddc803201c73800b40800b2d05bcf083be081c06d0000b4846a080012513ed408118377fd00018cf74a000721b92640074080157d07f444802808032d1017ba480180820af1000e7c807a6e4920000ca486b8000a08000a301d58c801a0803ed70029c0803c08005150104988016,
  0x4e9964021a080005308000a73d98c1000c0800277019f3880504a9bb8001202dc1c00160800493008118800844bfd8003408079a3001140800808002d7044110804e377174000a08007e10a4b80802c237de800b208005ab2e2ad481f2080179505c22084f2080044f069ef48006736b3000020806e9500031c8076180000508000175100010014080062b0199d88030da53a8001e135194007008034c90006cc802015efcc0024080026b00b4bc800a0803edb0045c080a2080003b35bca480300663cc00784ed35c002a0800af31d0178800208026d50fae4480426c5a500084228aa80018081c39300018880420953e40082080002908000ad2ed5b100260800b150cd19c800605be980024100594b000eb0801e08003f106bd1480280582b4002c10e3bc00225884380038080a28b008d088010133f08004408140dd0000b0802487e6f8001c080024b00639080083052a00046,
  0x80036d0146ac8038080425b00038c80961535180040080017b133bd8808c080013308005cb017291027a26094c00023162b801e40b073000560800ad9001dfc80240800377019334801e0800989008840801c09120f700004880060800ceb4c9e0c80240800c9500792c803608001eb08001f30209e900120458ac003803713c002a080015b105220802a08ecf40058080c98f000bf483ce08731bf000040819605fe7400120337b00066080443f0024cc80120af680002005c6c0001e3c925400dc78a794000e080009d019070807c080060d69fa6880485f16a80036082efcf0007d4802601b910001608006071536cc806208289cf000700801008000c508000df07c7a101d0080a111003c40806008004fd18668083480800c5b04103080181fa0c0001608089ff000e94803208000c189471080e208075bb00021c801e04641000da0800161014f8480042c1f6c002a08007cf02b92080eac2aef4002c,
  0x86750003c2034e800d2080e81b00388c800408000c70198cc80d80802351041d6c8218022c9c00600f7ea4028879ba5402e001ee94003230e7c8001e042f44005a0811c230018088012be900c0058c30ce4001208006ad0ac9b08066080013300e7548036100000d0800053af13b9001a080121f00c1fc8094311124002a0835d6100016880480800bb7003888803008021c10083b8806e08069a300763480a872feec0082080062b016308802a0808003001be4804407cfe400d20abe557000008817408003a10051e08066080319100325c80820ecd30001e02787c00120814855000c308012080015d00d56c802a912fa8002a080de19005124803202d34000b401b4a8016e080e56d00230c83a66bf5500012080050b00567c8018080909500e01c80060800269080027700b8b1006e080059307079c80a2674650001c5865d8004e080c6eb0001bc803616bff00006,
  0x835a3b000484806a0802ecd0296b881ec080683f0005a0803c0800cb913a178802c080d7b1006070800608002410406b4801e080246706fd888004334200001e08000e505cd8480860371780004ca4eb000d4677df8008a080749b0015ac800630e10800b84f7b38005010000c1040618808808361db00019883d4080026501486081e608061b500096480189c245c000c0895d1d00008c80460800fd3079680801808001cf080020b07ef31002c0819dc90004a88016a87f8c000e0806c91003730800451c558005008012af0526b88042080244d0031f4802841fcdc001408024af0061848060080160700b48c8244080006b9b4bdc804e08021fb027b58814a080755f0070d4805c08050930053fc80340800bcb0219fc800c55ca640074080b6a5001054800a0800047080006d18c361000e080366b011a14804208013d5197bc08004081bfa1000888803c27bc4000146fd058000608000e9235a8c8012021cb8003608044db0184c48006,
  0x80095f0859e4803a579408005c0801b47001f40808a08006a100285480840914f710000148004080025f068b5c803c201d5c0024080020b1e0744804e080003d09684080360711cc001e08da6930000488012024b1c001e03dd8800140800481714cb0811203093c022a22040803f408019490764d0800208002cfa043a48186155e60000c08083cb000ce880220800cf7026ea4800c080018500aadc80180800827092484808c080170903d3e4804206a3600030080033b005200805262889c00ae204000001202db4c005c049c040022080e4710004e0801808000b508000bf21c51100d2082dca7000a5c8066080ba17000cc0805408000a3265518802006bcd8002a09a8a4000608032290008688028080003d080033505fb99003270ba6400900800ed52f5a84801e01fe98002a080058f008abc82ee0800515557278816c0800f43001020807801cef000860c2e9c01cc082398f0005c48140,
  0x1b43cc006409c684000c08002650c62dc80020cae2000120804c4b0253b4803008061e10116e4802402f1a40078295f24006408001850800529018d2d000e0800e59020f0080901c11e000baab83d400d60801ef702f04080080801475001e5080ae080068501729482ac24640c040c2dd704000e9146f800102cbff8002c08297e500035080220bd69c00bc0800233038374803a0801c8d000ae0804208010e73f3c3c8024237abc00120464d0002a0802fdd00747c812c0801f1b1502ac803c27a3bc0018203d6c00360807b2b000990800e7fb9d4001e080014b0800313018e09004e031984003a0801085000ee880200800025080003b07bc29005a026da400a0080036daf2abc80028d7c70007008002ab09e850826003c85002940801a870018b880e40800611999940801e6e844401b60803119000728802402da9000b211b704001a0801ddb00e7588066,
  0x565d7400940801a690113048032080bd1d000e20805e080141b0027b480c00800503021b64810e023a48000e08013430994f480480850dcd0001f48018111194001e0800a3900bd708090080044300ead08048080d0ff001cc08238080b569000e70814613f48c00fa06bd90000e0eb7140036080016100d23880d80823eeb000248802e2c59a40006080240b001770813e08000df0185ac80020800071348af080460800065080008907abd50020083d0ab0001b4804e08007d336daf880820800de500ffb4808008024430058548016080092b554bc8802c0800be9007fc08028080125f0efeb080140812157001858801005aac8000c16b0f0000805a280009002b6a0002e0826f210000b48036080094d0275b8806808381b50004b8811808b62a900001882467f605c0212025f58046008b6c8001e08001390133448002182c08002e03c0cc005429a4bc005a13f350000c080065b07edc8804a,
  0x482c400080813cb5000194805a080146b1bdd788016080010f080041b0323ad0008503ec400400800905537b34802a0810a03000138800608023ef015b94800c080cbb30038948008158fec000c080d8730033d480ac080032b006e1c800808003970046fc8010080083300363c80360294d8082a28291400ca0ae0300074080009708000e501c3b90018081a95700009880c4083944b0000f08018080118312d9808032080153704b454800a08000d30332b8800e0450dc00040802f05006d44801268b8c0000e080037300f274808a080064d005750808e04b204002c03c5ec00040806a6900033c801e084f0390001088014025cf0000a1679040050cff0f4007e080078d33f8008100532e0000ec080254f000b1882080ca698001e0503ac0066145ad000740800251080027700ace9000a8d82bc00a2080032b026f70801e0c966c01c228000037387f0c1ec0e629800200802e07000e988006,
  0x80039704752c8054080091d2a7a7c803c0d03440054080149f151374803c08c1d8f00002480e06d92bc003c0805381001064802e05f52000426eca840006080428903c870801808009e32368e080120377ac002a041298007214927401c868ca2401346dd8840172673368001a617aa40054080358d0004f4809c38140c01ae0800139025c68801e08002e733fad4801a08001cd282748805e128c9401dc080028d0c04348076bb0cf8003c0919dd1000030801208008bf0052bc80a8ac068c0096899d3000140821c6d000328802a081561f0000dc8012032e700016084896500038480200af24c003c08036e30010ac801e0829e6d0002f0800a08001c9061c44801a40a3c800ca0800cbb0041648030a3f07402a00db27c022a126b800280080016f34b180824801e0b0001e080d9d300016c80222d3ff00008af0460000a,
  0x80220f015fcc803e08098e30001a0800a08000f107baec808008020e71548ac801607e5a0007a44c6d4007c5ee30c002a51c2a000620481f4007e03272001a408042070006e8814a2b1bc4057632ff68003c080332f0006208010080b4dd0053408048067e30000e0806e9f002914804c05f244002008092a10084ac80ee080033d080036d01ffe1001808001f704bbd080300802443001290809cc6f498001821235800060b3bd40032080049d42ee78803408001bb08002e700fa51002a8951c4002628fa50000404312800560800053080008b570045002208012af000df880620846940198024fa4006c0833107000074801008005c9002acc801e76aaf000320800af121b834802e081a9d50000f080bc0800d3d09e768809c0801619001ee080cc03ee58000a033a5c000c61cd94000c52e2f4002a1e81300054025668000c0800aed022650801e,
  0x22ac400fc0801a6b21ac74801a08008a50152d880b808043c70003d88060210bb801220801edd000b9c80700800af10a512c804a080014b08004270423a100b808637000320830d5d00004c80228121180032080ae4f0032e480e2080016f0e412080145bdbe801065d7bcc008c06b4a402200800b23036ce481f2195ab001b0080230b02889080260800b1b008ef4800c0f9f8c000408009a32f5e3c80d20805e210147c080020cd384001e080039701f400802a0949d7300002c800a037818007808029e303bf58801268a5c400b401cf5c009e08006cd002a20802a0800a671ce814815c0836833000214857408001c901608c8012579a0800560800fa7029f84802a01e5c8002812e7d8000e08002a511a3c4807608003f108004c10050d10020410710002e08002dd04185c820a15f240013e8889840026185c38003c08000b30d8580804207cc1c000a0800db7002bc88006,
  0x6d4490003008017bf07c65080360299f4005477dc6c000e03fb200082050d2400569fab10029e0806c9100063c816208000970800599049051426a79c9bc020c4d59c4003c0800281042404804e0801525001690800a0a387cb00000c806035d99c00021561e80034082aa1500051080388d3b80003608001016afa14814805247c00180366cc000808018e5010c0480a008007731a5c7480620cb840001208007cf001f348004080d8cd00050480380bd8409000004802e08004fd013ba880ecabcc5000700801f510012f08092565d8c01e60801a3510f4e083de08d455500002c804008016ed03057c807208001f7080024b019681008408026dd00c13880ae0972cc001808052430006e480440c2a4c020a172db00012080540d004e5c80220f75480024080188f0050a0800808008412101708010394230001225fbcc00300801b2500fa1480367090800006,
  0x811e6f0001bc8024071ebc000e08051350044b080b40820d25000f3880c40802f4b005a00804a08043ed000ac4806031aa4c00a8080166f071bac832e026d00013215059400062b17f0002609d72c001607c338001e09f60c00360803c97013590832c76f4f800400ce7d800062ba37c0086080007f096380805e081b4250008dc800e08009850636f880300800c5f010d388018033c58000a0816fc90000e4805ac0a6b0003008370430000908002b788f400548398e400ac080403f000dd481d605884000c005c140030019064000fa3926dc00540803dc9000abc80121f4d0000744b51e8005a082436b00065c800a03c570002a0800cc7003804801e080018d0506408026080374f00dc1c8096082b2a7000328806016f3e8004e307a9c001c36a614000c0807f31000ef4802013fedc000a08005150068e8806c,
  0x802513001cf8802c05a430004208007db69f4848022080019100a12880241732e0000801bf5000a80800119080060d00fc81004802fed000be080008b080009501b75d02b4d1ea540090504584004c5a55a4002c08001b121ba44802202ae58002498dbd0001e0336cc00060803be10241388006085aac001e080070900852080500811069001cc0800c0808a4100f53880340808ce90051c080320268ac0018084760b000284807c080051700fc9c803e0b454930000088022080025100753c801432f00c00ac089301f00003c81b68658780192080ce6500119481680800859039e048008080023b1d20e4800659ab1800420800aed775e5c803c08005ad0b3524803a080078d53a108805463942000b008000fb08440080b8080071383b77080308ca4b0031815fc0000bc0801dc5001798803c5d3c700016d4d87c000c080016708001850a5f25002608000830c8f80800603eec40010,
  0x8011a518df2c814008019b502aa9c80060daf18000c0801d2301130080de08010bb052dcc80a808e544048608009eb049e98809a08004eb00c5048038031c9c002e029b3800a80824a990000d8802408012c11bf930802008001cd0cf670800408465170000488006080083f0397ec8026080076d83e570809008035170014b0800a0800a9706137480a20800089374d4880260802f51004124806a08000d3202ab8808c2fc000003608010853e21fc817808000350709bc803c080055d08008a5002bbd005c08009e31add1c804808006498de77c800608025930008c880a6368cf40006080090523c580801e08002ef08004e1004c2d006e664a68003a147d74006e060a8800f608122350001ac813603e4c00012704afc01920800d4f0063a8812008004497f3e48830008017c91bab4880aa080503f012b24801247f6c000780be5b0002a053cb4003c16cdbc002a08fc23b0000108034,
]

theorem S0 : RSFrame.seg 52065275000000 52065275997142 0x410400000110500114000114100000414410014410104104000000110004010004104000504004004104514101545545155155145145044155515545105545051141101154055115455045545551145501145555144144141545145155045441505515145155141145455144145145145155555155145545151555145155545545141154555145115145145155505155045145105145051445155155145045544145505544155155155145545145545155445145545154155545145045555105155545155145005151145155155155155145545544145550145115145145544145545141055555105505555145545141154555145555145155055155115545555555155155545555545155555555555555555555545155554154515555555555555515545515555545555555555545555555555555555555555555555555555545545555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065274991808 0x0 D0 7642 = true := by decide +kernel

theorem F : RSFrame.finOK 52065275000000 52065276000000 52065275997142 0x410400000110500114000114100000414410014410104104000000110004010004104000504004004104514101545545155155145145044155515545105545051141101154055115455045545551145501145555144144141545145155045441505515145155141145455144145145145155555155145545151555145155545545141154555145115145145155505155045145105145051445155155145045544145505544155155155145545145545155445145545154155545145045555105155545155145005151145155155155155145545544145550145115145145544145545141055555105505555145545141154555145555145155055155115545555555155155545555545155555555555555555555545155554154515555555555555515545515555545555555555545555555555555555555555555555555555545545555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065275 * 1000000 ≤ n → n < 52065276 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065275000000 52065274991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065275 <= b) (hhi : b < 52065276) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065275 52065276 RSData.cov b hb hlo hhi
