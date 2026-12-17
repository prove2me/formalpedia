-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065499
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:16:27.504876+00:00
-- url     : https://prove2.me/submissions/d2bfb4ae-13a5-4128-9dda-08218038a3a2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065499. Every even n in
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
  0xf8b14008a4c6e6002aebe81cc031c04bccc005408010a3000edc80380800f0d00178c800a08013ed0223e0801e080236b00270c80f80b6b9c0064346dac0008080024b10041480127f0cb80022033264003c08005fb0800905002e750024647d54002c03239c001c25c16400480800053089fdc80420201300020080184300efb0801e020a94020a08161050011c080421889fc00421483d806000805d130131c88054081297f0014b0807252685c0022264c78000c0800a75023d308036081509b000264803608023dd0b7b588050020458000a080009d03d05c801408002ab29f614803c1cc43c00100830b0500068480d20628200002096f64001c084167d000084805a086b5cf000030800208b484002202692800060807087018a748030518b44000608004c1074f70802408001910128b8801407c9c000820809299000b7c9622,
  0x80312d000a9c80221e3f3000200809103000cd0803a080031d08b8cc801e080429d002220803e05c33c002808048cd0014648008029c5400105c46b400800804bdd00101c803a08001cd00e7908054111978002601dd3400c60b2cf000280f6ea0003c080021d0360d8806e0b9bf406160800cb50016208050080022308003cb00e8010034080028d047a18803c08000b5033360806e080044f1c369480661ba2c8003408005f3025290803008024df00da10804208002dd006d2c8060376c740096080092f10b0c08024080580f003c78801e08003fd0aa2448012080025908004bd014869002c0801127514c408058358ef0004a0816fd90001e4802e08002090247208012080035500d83c808c082a0110000c480222926e00006080208900a40480840824e5100038480da03936800280355f801a00ab17cb000008801808028750006288016080009d12d11c804e080142f00a350803604cf4400321fca000106,
  0x1be2a8001617736c000e12fc10000404ea080146080a8c700787480fa0803f59002208806e050624003c233dec001808000ad01a72c8030081b3ef000974805208009590096c0801a0805d0b000484802801bf3c006008000650cf3cc802c0801ec10891f480540802a8300119c811a08043330172b8803c0803d3f000a30807608002dd512f048030080013740860c810808006cd00aecc80b007fabc0142034830000608004cf05450482f0080082700256c81e40801fff0008f481dc01a41400460782580090409158004a0d4d2c00060803c2901562880180801feb0035a8802408009550018e08004080002b548298800e0c1114003c083281f00009480e20330000024083c0590000a880180815daf002a7880780804be500ad28800e023ac4003405c24400e6226468013c08000d3080024101833100680943000012051944030408021dd0009548230d5ced400f0,
  0x114448005e080004f080051103c17500ae0800c3100957080560800b890025048034080009d287544800c080359b0004a4808098902c000c08001150111a4802e0800d0f8367f080660a47cc007a0800f7f0015d080280a9500001a0b1fa4008e0805623000690814c08009f50098d8801208008292bbb1481b00e3b24007608000c108329880cc546b10022412d7380030081ce01001a688126082cb4f00007483761268d0001208026d50a01ac8014058154000408013910011ac80380803ba70019c4809008011690087f480064b2a40002e08008bd05d21c8042080013d023be0802a08001c10b7054803c0800a7bb8e4d480120b757000200800337052b50801008120b3000210800e0ad1a4004e08000c75676388096080044904ab64803408000e555ac0480840801223001494801e080006b03528080600800ae71b15c0858408055e70200d880342cb47000f60d73ac01620801b3b00912080080d4ab0003c,
  0xc7878018e0801d4100d1ec830a020bc8000c3b3d0000aa02a29c0018080052902095c801827f05c00220753a800c008005fb002bf8806e08084410012c4811809480c001439883c0046080004f0c45a8801a080266f0ea5248160080023301a154816408006ad02e67c804c08001c90c2a8480b008000e9033a04801803520400280800329080060700848500140805455000e6c801c0c27fc003008007bb034f4480d208008bf15603080a208025f7001254805c01b61400300806a930003ec800a08001250e82c0804e08020a1006aa480ea65cb50015e5d1414001276ca30001c0807a65008d188378080819b001d5880320806343000a9c802a0601d0001e080b4c100085c800a94c14000c6080020b9b070c802c08138ef0000ec800c0c2294010ebce65802f40800e9b017fc080b87189b0001802aa20003608020b901dc1c802a059160002608011ab19ad7c8066,
  0x1917d800364ba1c40014080849100335c80ba0800503003680801608010af00f12c80f2019a30003450bb48001e080051508005e70072e50044085079b0000c4803a080076d055f5080da592da4014a08030ef00312880e20800527007be481dc0800265477a84850208002e307597880480549780050b172c8002e0760d400200ae064000c080af5d0016fc8046dabf68001406df700018030f400016286194005a0804945004560801208013ed00f1ec80720856263000288801240403400120806191006ff0802a0804eb3001c5c800e080233300d6a0803c029f38009a21f5dc011c0801f7501ce8c806c08002e701534c8142080098f0019208030cbac0000080800679002690804227ee64003c2c0684003a116b8000140196d800060619640016080116f0122a0808a08554c300009c805408000290de4448002c1f7e00022073d4c00ea,
  0x80185500ebe080aa1f6a5400225a271800360811e3d000144802408026ef00234c80420800a81007f508050080008308002330400f10040080020901ecf080140a865650000088010089599b00001880540597c00014080e22b00036886000d1008026a08002e302746480524933e000060801f4b045eac806601f54800123f97ec001803e7fc0056728cd8006408688000300800a6100f8a0801a01be44007c080067f05f9f4809c08003a9022d048026081cd0002a08028c102753c800a08000c709c768803008002c509b6e8803c080004303a1d080328221c400280800653005a2480f208258770004b88054080817f00a390802a1d3a1c007808008db1ee36c841a0800e2f04f588803a08014b1000bdc802a0803a27002a3080300800e3b0024308002027de40084031d24008a0800647103d3082ce08b9e2d00005480c00a53fc0002080085f04721080120802e97003584801c04a2740096,
  0x1800005080004f5d7e61041c080051740136883cc041db0002860f0000056c594dc005802f2d4003c080cb170023c480aa0300880064080685d00ad10803207ac8c00280ba9fc005c080568d001964801c02157c000e0800241085270801c0daa4800480801565014268803c08005fb080071f003d510012b03ed4000e080024b00a4f0802208030550058a480e60e6ec0001607a10c000c064674001e29d84000da49ad2c0012080052f27aa48803408000c7189c00805001a0e0001209f0d400701627a4006ec4a680000c8bb968004e0800ae7a4347c818689864003f404fe1800060d713c002403228c002604c49801ae0801ca3034ac480120832ca5000168819e0d1814012c080092b01aa9c80324805c000220800e87002d0c806e054ee0000c0802f51063cb880540204a000361597dc006a,
  0x81bb2d001e78804a75e65c00880800a63005ab4806208142430004c082b808eb15f000010800615c19c0004080808f0018fc80b00364ac0054082906b00023c802e0ba018017c0800841250c6082d4082a0250000d880361d951400240800f310148ec8042065b800054080013db45bc8800e084027d00016c802a080a26b0039f8812408000e5295ce080328067bc00300800233018c04802a0c335800280809caf00247880200803ab7037a18803a080132d0cf6cc821c6f42cc007808118b50006fc8114cf72b40114080b999000e34803808000f108001332efe15001208000a708000c5044c190018093d88001208005810692bc8084140ee4003c01e814004c081497b001a1c801a0cfb08002e08001a30ff3fc805c080129713334c803c04d554001c08056b100db9c800e081cb2300023880423c2e54000c1d2afc00ac1761fc004a08013bb003b30805a548a1400224a6ef8006c,
  0x80e4d3005118800e2e3b040078804e24003008005fb05cf84806a08015c5000fd88180b6da08026c08006f13d480080160800bb906ba548014080a75700151480a804c8bc000c0800bcb33b1dc803a0b0d900026139e940040094167f00000c801e08000490800295090dc901dc080015b0dddb08004083527f0002b8811c080247900c73081426f88bc01160800d8d07ee6080b40801e6d05dd78804008011fb27eb988024080142102a870802c080446f0058b8800c080317f006380801e05faf400fa0800d13015570806806f28001ea0800f0b00600c801e5fc4f0002c0cc148001e85ea7c003c08156d700038c803c0801993000eb4802e09acb0007408133800640868f810001208042807f3c006c0d9d7c04b608013c3001ed880741e0410003415c588005635ee340082080047f00f4f88068b7e57800840800af3003bc0801c08001194b3948801e592a4c0012,
  0x80112d0019d8800a0800b0301770c801e08005d5076b188002aeb014004e0800f7f1eec088022085035f0001d48024080025f0e064c806020c0dc00180803daf003294803e03afc0048c0806f17015ff883c60b903c0162080ff850006f880be04071c0024218acc00129d87b0001e061614000c080007108000a7075bad000208085630055b88024101510002259058c001401f7540010080a52b008ba480c80814c39001fac803cc44734000408002ab00f7d4806c6fbc4c00f808032630008cc80040803d2d000984801211274000aa080682d015dc482020800fd905eff88350102a28000a31ea1400141b1504002438275400340804e3d0008ac800c39540c000c2f760c001e056370012265b13c033a0826bb7000078813e2f1564003c04a7e400020801e3d0832c08058080064775dcb0803808034f1015ce0807208096fb0006148052,
  0x1917e401440e0334002608106c7004a60803624ef2c00820802c8706a830801e0800e9b1a72f4800e080025f858878822c080015d029ac082b208005fb004b84803208012b3006148805a080c109003bb48076084fd80024084e3a1000330800e03cc7c003ac12780019a18c02c0012080028d0e65b8802a02b19c004808032b70017e4801208011c500172080e40239180040081cc81000a088056080a9b100023c800a2f6208002a396d2c0054056c1c014608000e508000f10131f101f84ed2a0003c3c9b68004c080037700ad7080a8a647c0011c222f9802280802417003878802407f210002861e720004808000d30405908006d535c4003621ce58005a080564d000fe4809c3dd784008c08058bd000644804c087d8c00120802ba3036978808a05c9f40002080049d04ff4080660525c4005e047a78007a24e104004e,
  0x8135d70003c4801805527400ac080910300204c803891b70c006608000ad111320801683b11c039c083568900018c8042b8636800148180f000a608004b1003d2c801408ebb35000014803c080b91b0010f480460d5e58002c0800cc72d74008082080020b10079480140808d5f0048c4802496bcd4003408028c102d60c8024080508302151c80fe05d0e0009408003291ef528805008030cb00075881660269f403ba080163d01d6588078080085f0e6568802608001a50270ec803606c4f0002e2d1b6c006208001df70afb080f6080af43000404806a080006d0800251176f1102060803fe900b9cc80660800191080020909a9e900041528b0009205bd9c00341bcbac00449293d4001e048b20000c065918002a08003f142530c80760200e8007a10812400880801a2f0028148152083c8950006208048546cd000480802d710010008042c40d3c004c0973b1900000c8018,
  0x801583002530804608009ad3425c4800c095ff9100000c803210fe88001c33d650007a08023dd002b3c825e08002b3c1c480804c0800709014a4881fa912e2c007608004ff81952883920871cdb00005c80dc08a8f2900002480fc74b35c004e10bca8000239cdfc004008009710019bc80140da59c00160802fcf078b40802608007e117aa6c80040800493003b94805c0802b4b000a1c805e0800d3f38806880b4047430000e080025f65769480240803e1100b00c8022080026508002b3005cb90008079ec800dc080078b09bfa080e005252002580800059079c30828e046edc019c098544000c07a3f4009202a560000c4660b800220800aab8cc55c80126566a0000608024290c8544803e080040f01b4b880160c435c0024080090500b6c4813805454c001e186f7800181a4d68004423efc001eaa6cd34012808002a5012704802808002410583448014,
  0x72ecf400c0d1d2ac00240800871589e5480300802141000e04810e0802c2f02f778808c081cab30004a08034b7ec88000c08004cd02f2e080200805281001420805e081e2e3000144801e29ca1800a2080ab4d0003fc8026022b38004639453c0036080016f892020802a0813a170010bc800e4c4fb0001803e540001e08fa70b00004480243b389c00400800dcd002cf4805a098a70f000018802a0809f2f00d20c8026511358006008015bb0f8a688060d5c5980300043d98001c08009f5b41b3080ae08030290374348576a5d03800061227b4005a198a08000c08003cb0b5ef0801e080109303ab24808c0802605000794801e08000df080035b015e01000c679b68006a198d140050baf0bc000c0805d17000604807c083c4bb00051c8008051b74001c086b60300003c80680882ff300002c801c03c75c001e080e455000498809e09a5ad7000014801e0f37a00078,
  0x1c5e80090049da8007e080031308aee48036080485901f580805810c9b0002a08045050004148342087f0bd0000a8801a0800b57077dc4805a080045d070b508036b8be5c002a0800a6700497080c0022310001c081e557000078800e080092304f654802842285c0008080015b080028300c125000c062864001c08041b70004a4804405d46c010e25dca8004e08009c70a8e3c801005c19c003008008bd9d98b480440260d40016080144532abe8806e14607402940251e404ce0ea4280006364c84000c1228fc0070080fa070002f480b4080017f0505bc80080da0fc0052080959f005388809c080006d4a8860801808002813ec190809e02a224000a3c1fe00008080026b01409080240803821001328804c1b5df00012161d2400c00c7ca40096080619d0221a080260be2c2500000480b85502cc00060c0858005a0a8cebb00000c8054,
  0x8001b100aca8813e080435700181c800a01fcf8002c06200001840802f4d0005288086b7a4d40046061aa000300b43000062cd3624003408019510011dc8026c73be80048040c88004c3812a000aa080201b00352c819c025cec0014081c0030019648040b2698c00da516298016008017f51014a8803c0802615074340801e08000df0dc5548014080acf90013ac805808010e70a9374800208003a90828f880307d10c8002eaf679400420866577000048807201985400720800833002220821204318c00e80801d210008048026080006d08001f70258e1033601b46c0006837778001e09716c001c081d1e3000bc4808c0497ec00a6aec8d0000e08020e300a64c801602f9b8004a081f7db0002748042080017f00ff50801601ce240030168a8c002c0652dc00580801343076fbc80a8082ef3300029480de080127301b8708044,
  0x8016b506fac08012080b45b00013c80101000017106adc802a8e5fa800300807b5f0008288090080019127f9d8801e02becc00a808002cf01377c803e11f8600010402f0000383021b0001e04ebe4003a32e620005c3801e8001008012fd06e5c880320801a69006af4801cc1133402820d1da800180800af3002028805681ebc4034c286b240006080017b0b6148801e0811db50001a48036050340022eccfc3c00240856a4001a080006b080015d0da2190004080f4a9000a208014261848006408011c52613f080020816a890003ac801866dd44000408004eb002de4800208086ef0140f08034035da800380801b41021898801810dd98002a0803eb900065c80183982cc003c05b5dc006a05d9d8006e0817e2500013c82580807a1b00fcc48058080415900888c81fec83b20003205971c011e080574d01878080a2080006db250fc80aa,
  0xcb14c001e200000508000a349eb0100160800de7280b3c800811a904002a080046300bc90805808045a300d5c0807808078070080708144081de13000b28800e080009d0ab2a4809008008ef2050dc80480eb34c007c08008517167b481f883c76c04bc0a1cdc0032034e880024057a3000180800f0d00ac40801008073e5000960801e080031302e3ec800e1ed0580076080036d008bbc802a1c309800320250b400420800989117920802208004cf009e94804a1422f8001608006532a231c8002717f68002a080064905023c8040dbdc14005c080016708002a1076a0d0030075be4002403392c00180813a69001634808808045ad000b9480800800a670285ec800c01a03c0024049534002814d87c003c112ac4004426c404012402405402d203a2880082080021d19fb6c806e021de8015c08059d101ad10837808009f531900080400801a890010808020,
  0x80354106876c80140815b570002ec8042080045500a34880120801307009f2c80400800ed1017e2c80a8080026900a53c81c4029bf4001e080061f003080800c080890b000ab880640875f3700012080500800751119300801c03f798001a08002bd318afc800a080013d110880800c08001a501a838808a080374f001d9480020805beb0005f0831e080143300def480dcad44ec009c02fdcc001a08005ad014a50802208000fbb6b2e4814a080654b00049880d80adfe80020080a12900036880060802eb100309480343fae6c00540800a8116a784801a224408001610985400140801ee300776c8010890de40038059cb4001c08196990001bc8060080d7b30007d480929fc57801de0635ac016a080f2bf00051883520806c3100ba6c810e1f62a80146080a02100817480281b8604005408502bd00015c80247734cc002c0806857001a248004046704000e0694c000280d425000da,
  0x3498d000b408a40ed00005880fc05ad70003a0a79dc000c0801ca300a08c80b408023a7002f94803e1d2ac00006ac339c001e080003d08000bf0bde39001032c4d8001208001cf4bb994800c095256900000c805008000e30475c4800a0872ca3000198803ccd02f0006c08001b717fbf8c00808ca5fb00002880460800ce5733c8c80540271a4007206d11000d808646970000c080121de014017008001b700f334828208003df0436d881ba0800f5900914481160879015000068800a0801f7b03d3bc80083f760400483e97bc00100800751002ebc8006c87c48002402f670000e8bee5400361373a8003418000131b210080d4286958007e215ddc00107c6b24001a080006d05ed08828e08001c90b620c80e208064850056b880780800f0b19e3a8804e080018d080026b0334a5005401db7400420800cfb01bb1080200800167118690815c080333500249882321997040018,
  0x800af300d27c808208017b300de908140080276b02c45080b8080064900e940813209e18403de0803f7d000ba0803808003fd889870804e8ec184004208023e3002fb0801808047b1001820801e2866cc002289d720003001e780001401a248004e080201d005c84803408049030013ec816a080042d00d28080be080063d006d14800201ab000028085264f00003080a8080052f00a7a0800874dfb0004618edcc0140106f94003408000ad0800287029c65001a08005b303a0b881c606adf400300801b4f0024cc8020088704d00001c802e082c6c5000060803ecbbe5c0034116ba400440807bb300125c8040089efe7000084804a0233e0000a296514006e08001991682f0802408006070099f881fe0819a6f0003bc82a408003f1027114803608007bb093a38801e615ffc003c0800fb505169c81ac08001df03caac80d20803b23008ac8807008006850134588054534780005a080211310aba4815e,
  0x6e7e0002a08d036f0000648004080150b04b624801208014711360208138082830001224d0a4000c06836400121a3730000c312228005044dfe80022093a05300002480920802987010390801c0844ad100022880302a7128002c296b000076080035b05b2548030054dbc00c6084498700028880201c1b7800b808014bd082f08803c0b3a0000380253f000ee5f3fc400ec1c82ec00dc1000035c34104800608040bd03e05880ea097794002c0800f170177ec80520800d0f1ebdd880481b8f58008c080260b01076083282843d001ce3f52ec003804c10c0078d78ec4000a08000df045e4080140462380066176614002a08019db0367d8805a0808bd500079c8028080059f00ca74805008002a1080050900540501200802e9d0056cc8016080abf500031880242983e0008c0802405000aa8804603a07400f613b150006e,
  0x8030fd02f60c80540807f5b0015bc801c081b8bf0005348008694aec007208002e70674c080040800bc3002cb8803809e81110000088082080195b008b448006080169f0034f8802c61306000060815695001d24800408ffc400361e0660000c267e880050080002b3d5ba8805805a6d8000e085214700013c80340800a61020d6c800608148c30007f8803c08002930ac17082820801a6b00492c85c008192a7000e84808830000037bd8c4804a0802aeb077af8801c21bdf0001e0b60dc002408042f10059ac809006003c002608010690527608040038e20006e62f5b4005e082657b000498802c082481b0002908024080107b040f288016080080f258dd4802a080dfa3001f08801e0800ac100ff84800804660400d2c53cf80036074a74003c0800c4101073c809c02335c0124081352f000204807e01ea6800e04832c800d0a9d148007a080236b033ca480e40800e2f051964840e,
  0x1f87f0006a08001f311dfe4806201abb8001e6033a4002e0891075000120805038e540001819b3500100080064100237080420310bc00120858b610000a8806e02bb64001653706000360e76cc000c080684500111c8044080189b00b34480666321f80046080013903ad7c807a0808e910006c8804c0cabf00042082ee790001ec8416114a40016608041bf0008f4823662bbb800540628a0003c080067f002a6880162b140c006817d29c0036080296f010a00811a080014b0b692c801c025e6c000c080229d002c4c80660365d0000201bcf400a8245f8c00160418b00096080156b0024e4800878c064006007e3bc002e083059b0000d88008081a903000508801c06ff9000c6080006723d51c801e0800b0303d69881d00812c1d000418829a97ace404b01a7ba40016479e38002c080229f007c30807e,
  0x80210d0035c880665c612c001c01e69c00aa080550d01e790800c04500800640800371838ef080600802c57030cf0830e08046c7010d1480ac0804ee90002dc817c78f0ec0126080123100696880180e8ca800480800eb100117880540801d410029f080162cf22c001202a0000018273f90003e03649c001008014b10a4a9c81ac0450f400400806a87007f1480bc0803c170021ac803a0800251116d3080184cd1c0009e880bbc01ae080009708001672050f901ee081f89100032c800a7869d800060800065080016f0534e5009e0801eef0bf8f08028043ce0003e08006f7026fd480b208041e7002dc080980860b0001c083cd270001388056081eee3000b84801ca0be1c00b40803ec900041481820800301009638825c0ff33000300803a150681f0804a170eb40216081495f0002b080d205cce4009064c96c00d0beff8c0014080045500850c806609f5a80024,
  0x801319020670805a0aa94c00320809f6d00057880d0080c4f70060d8803c080017f0359408086cb38ac01000800c8313e77480960810c790042a880680800b1b003038803a0338c4002c080c2bd002e4c800408004c70090e4802c081e17b0003f48058080dcb50026ac801e0ac2600026080d94f0014e4810008038570244a480fea653c801140817a5300059080be08168fd001f14808c1286a400cc03973402760800dbd006488805e2a73d4001250ef38005c6e5d800046080036d01ac64806213aab0003a0803aa5000ccc80200894f4003a0800b9b001b488024080004308000652283c100300800e7d5c1ba08062091b2b5000014805e080050901dee084dc16e418011e03729c004e143f10001e08008331fc9ec801e08006d9004848800205f9a4001838407c00883bd03c004e0800cfb002ad8803e08073c9001cf4801091826400200800599019fe4804e080b303000280800c,
  0x3192000a21b90b400063558300140080975b007430825018afb0007a0806b41007e5c815008001fd008dc4809a0800d1300fb2880020801fe700331c804e95f0780012080058f04863481ba081af53000090801471b8e8001c024db0000e081033900045480c40c6ffc00e608018df005e60803c0f7d7800360800dd5001dcc814a083c4730000888028495528001e080aa4d00015c80060801795002a30804808000e9080019905d60100961459d4006e08009a300aec880a82f67280070080037101d68881d40800101c1dd60815e5a0d3402f208018a700cd80806e080b8930003c480180830e650002a480a00868cd7000174806801bff40064080007f03b124816a0aa2e8002208003ad0db8f4803208008a5004720803c1635f8002a08008db0664cc80b20800773af1430801808a88690000c0801a0a91a4001640c4a000e40801145002a7881680cd278016421ec000088,
  0x8266a5000444801a044cf0003a08028db0e016c802008008a50147bc801e08020890932608012080085d05b334802e083be0006c4b4848006c8306d000ae080b1d30054cc828808000831d7ffc816e3a11a800ce62a5ec0114080351700d46c805e18c738003003a848002005d8f8007c08000fb0129f08018080badd000ea0828808022e5099cf0809e08004a300884c8036144758003c0c0230000647648c008208001fdb8d520809c4038a800260814057001244803c0801a2f000c1480a20d07600024080125f02ac8880ac080045500a740812c20e4e802f4256c8000481ab5300050080011901f4f08012cf2ce400a20f5e8800cc080917b000530810e1302ec0010080015d03d3ec80a808019cf022d0480868c51a800880bf3b8002002352800220507840014080075100718c806c080234501dfd4807034602c0132,
  0x804f07012ab88042076e7c0012080397d034d908066038674001ca664dc001e4875f000269935a40030333fbc005e056d4800d2519ffc028208004eb10f7a0808c080adf5001dc880220812a87000b3480721f032000d806c2d000fe0800b8d00190c803408028490015848162081ade3001c3881ec036ab000b408035c30093a88026080039700e21c80e8792624004450a494002e0801343325f38806e0801ec5000ebc806408004cf0d01dc800e08028bd052d98800c084d4cd000050801e8628ec005202c1900024026088032030410800600ac852300000880060ebeec00840800bf500247480160d4628005605ef4c001804add400e4083ba730003bc819208005b303f400804008005ab012d80801408002830e6048802a0904957000014801e080289f0580e88102080683f0065b4802e0800761644a78801e080127900171c809c7f11240018,
  0x8016cf11a7c0800a7945ec003c080101f005184806008051cb001824804e081516d0009488002045e5c00282721e4006e0800071080008b661409001843a888010208b2c2500005c815026d35c02e0032bec00065ec608002c08001cd012d7080d0080132d00e2b0803e0800e2746b3a4815063ead401489eb044019a08016f707b3d08034029bf8005a0801bd101458c803c08002872f7bdc80a809f0b4006e5fcb900028080f755000120802c1ba1d8000a0800c41036b1c8060080028d080040701860d003808008bd055fe480ba0800355472cf0814208011fb203bd481ac0822cdf0002e481060810c33000b88804e08007518609ac800e0cf910000a08018c1214d7c8072332508008c071360003c0804513008d38800408004ff00ace080500ae1c0001202559401301d7ef400f801daa4025e0c2cb001b4080474d0092e8805a083eeaf00036c800608005650059888008,
  0x134e740018080fca700018c806e080005303be60806aa3f5e4002403ecc4000e080243d011f988072081616900269c802e06cb28000603251400aa08000ef3d95c880542fe16001f294e254066608002b31b73d08174298388000a080016101095c800205b670001e5bf5c4001c1bfaa4000208279f10005f88010cbf3b800140800f6b00677080940dc42800180800af1058f68801a2329fc002e29b7e800240bdd80002c456d88002e0800f1702a3b4802a03eda8001e80cd54000c080337900c45c80ec080236302650c80368e51a000460802b9901443c815008009490103ec826605ff08012c08004cf4b39108058041520002a0477cc007808008f9091bfc80e408231670006248080892de400fc58ea64002e08005a74e70808054191f5800240800167058b30805008065570019d080280801ea10163e080b0,
  0x80549d004bd080120800cfb22d40480040801a7b09114c80861cf9e800160800e3502a4a480140ba11c005205a2a0001a08002a13ab5fc80600822a5300038c80cc080640300478481fe0801bd119aaf8808210803c005c080026921a8f480d608007e1d83d50801a062174000c08192890000ec805808000532f3d0c8014180cf4000a080006bbbde388012340be4000608008231e36a8806008683090000788012080b3f900251481400c759d300000480fc16b41c001e36b230056251f78c0014080d27900632c80160800059150c4881080802fdd02a16880600335b8003216f97c003002dddc002e08212cf00037880088008d8003008029ab017278802a080144d000b2480be2ee4c8006c080013d03efd0801e207aec004a0805617009b8080100804bbb0088e08054088a2800060801fff0012848020080189d00568480c40800ef963abfc80540e67cc004208007eb004c088006,
  0x8001f7966a54802a0311a800a20469b403ee083dcaf00007880722728a400600801b650762b48014080abd70015048084144f04006a081763b0007b080424ff3d400380800de7065a04802a07d7b800280817b31000eb880140b58500082086b7d90000fc806e08023c90d271080c60800097054bb481ec0800cc705250480880807225002a9c809cd508ac001a2b38b0000c0c8d88000a080008b01b3fc800c08017a516107c80a808004a300c9e480140802209002dc4833407eb64007a940808000a0e66640008080624b013abc80ca094800000ea076cc0024038e9400b20800a39004a2880601000053449fb88002083f39700008c8294247a8401361000013080003b628c21005a08017f513f86c802605a8e0001664959c001e080065b027768814008002dd009e988004352e300062254fe40046080079d0197a0830e085d44500002c806c0812ddf003e54810e,
  0x8002f509818080160800337018f2480c60802605003c18802c6ab5f0001c08013df00c82880b6061024008a08007ed034c88803a04425c000208005277376c0800c0be7d80058080022304d41880500801247002878814208010bb01230c838c022dbc00ae2a2660008a11c0d4003a09d008000c8ac0c00042080065b1d064c804a05f9a800645292600060080055717d5a080ea0a773eb00000c801e0800049080007f04bb71003014d1b00020080425b004610817210f8fc00d40bf9f7d00000480a81c015c000606fae8000408000e31c0e0080660800ce301e5c4806008a0e4f0000b4807208005ab003ff08026082e5050000c4800a08004c70aad30803c080017f08ec68804208000fb0122ac807808006853bbc7480a414e99401060a4af0011c080094d0068c8809c7ef08000940800b03006e8881d40800359007350806c1d8338005c19bfe000040805a2f000b588056,
  0x800a3d5faa0880020805da300533c801008000bf02d744809e0803f8b0092a88018082616b000148800c080045d11d940809008fb3590000208042082ed1d000674838a0809e5300bb58844e095914900000c803808fbf400040816b4900009c80d20800cb3006c30804e099d2c005c080b0e100014c802806e22c002a0801723003af88018060af8003c08000890800139025ef1001e0802ec102ed3480204ea46c001208328a90001f08022082094700015c800208057a1003ec880ba08f745f000014803408007ed0036cc805608000e30e2fc08018080036d046510808451675801c646e7440188080c25300035c82bc092784000801b914001e09b728003c033ad0005e0928bc0038043b04017208072a30028208038ce201000242f5eb80004087999900006080cc0801a17017e388078cad5f8003e080521b001aa4805220b5d800ce080ba7d0004cc8066080adc3001090800a080226700099c809e,
  0x805c77002514808c9d258c011408061ff002854809a08004813ddf2880260800a3d0e62e4804e074ec0000c0804fa5003778802208001c1071cac805430414c005a290fe80068080539f02b74880a608028df00116480b4080067f005a0c8002080151700f50080ac33d9c8000808003fb0085e88030080fc9b000ba8804608005091825d4803e0805b79010270800a080006d03d194802a026da80032859d2c00c40800907226c74806619bdb005f0080269b000730800c04ecb8009c08896470000208022095c79300000c800808180bb00283c80160805b250048608050080332f000f40806c08e7d8000408037a901ba20801252091400260800265007c10805408006a303cbf880180801505000f9880160800119487a4c80620680a802fe2f01e400260801c131a99e0801c08008830452b8802a08001bb028a3480600801b9d00117c801478c68c00700808fb70003848140bdc6bc0004063c3c004e,
  0x39458007c1fa430000c0800af300502880020ac2f4003008427db0004c480220217b000e06612d000041ec3a8000203676c00120809a91001c40805a08161270001e480be0800fd338b4708228081c8610000c081c808000b504fa10800803766000040811081000b58801e0dfa4c004e0800c61001a40808c08005990683f8829e080753d000a148284080130700c6dc803a08006790314d0807a08032350020148006043df000281474e00002087c5c00102522ac004208000e308002810b3ef9001205007c000252d1d00024080d76b0001188004080015d00e58080187687b00002084e3c10000dc80c609a840005a194564002e08002090442b08036081219f000774801a0814c650006d08096979a5c005808007c90080c480d408019ab00096480120242a80010082533d0003d881b8049168029884220801221485c4004e01bc380016,
  0x55f4400060f20a0002608005990bbf0480a006ee14001e08001e70204d880129b319c000208013ff35659080100804f3f0067b081100800b9b009dd0800c05691800100c3d68007a080023b15ce6c8058080030505ffac807e08010bb016f38809008eef01000018805602e8a400900986a402f2081a5790000a883140800d2b0062208244063588000e0800c6d0b547480220803635002c28802a0801ee30152ac80320800377020080804808003c7043310807008016d90010b0802c03a41800040270f0006203111400480b89f51000004803408001f30083dc803c1dd8c4003203cf6800462ad3a400360719a0000e96ae940070080160700b5ec8008080132d01c2748066126f9800060931e27000014802a083703f0000b8800c0297b0004c5aead801da69e6c4017c1da2d404680801e2f15b504800a08001a501f3988006077f1c001a,
  0x3516c0024080149f223104806808024dd0d70cc802e0800fd90312a880664e79ec002c08024c50075ac802452c3e400fa0800175037cf88018080299b08947880260830b4d00046c802e080080f0033308060080a43b000b10818c040e4800480805b1f000858823a080006508001d30dcced0020080034700c604804006a80c00320803b11010d90804c0803ec90041e8804a0801f7b000784802a0801777000eb0805858aee0024808131e3000650833a0592ec002008007e100247c80040af43400142e3d3c00240346fc000a064d700068080fef300044080cc080098f01a54880460801aad00213c803e04a920007001f74000560c5c8c0070080002f0f945c80360318780032080cb170004ac80a06e577c01c264ede0000e071a9400a00800fbb295d04809808005ad01502c80ea02c14002800822c3700084082724402b400120cefc80018042cf8002e,
  0x8016e1000b4c806808027770a9c8480160833fad0001e081f805b410016845ab6000c21110bc0022040a58007439ae10007008000f1039d50818ec367e400be0800043075d6880020801ecb0008fc803a071c40000e080085d06ab8c800a5186100006080238f007bcc800e0ac2c8002e0800185578f7c8072080eec90002e880140800607048e0080d00805deb0005a08008674650000a2ecb6c0024455544001e305da8027e0e4a6c012a96d27802f008095b900380881ce08c011f00002c80305ad7d4002802d57c005a36d8d8000c08000a308000b5059071001e1db1dc0050080026500958c806a20f9400054080033b043ea88014039910003c080032907a938804008032f302c568802c143da00016080044f025df4804a08027b3009220800615f6ec00360a70180096080044304250c83cc058d2c00280802abb044dcc800c,
  0xe315001fc0d8b58000c08002cf025920803c08001d31813c88008336d280028af9e48006c032d30007e41f5ec001a08015491e3d4080540801091032e488036080d4b10017a4802ed1f7f00038080010708c1e080520823ffb00009c80300cab0c002a080234500c07880480802d070940c8802c1396a0003c08030d7000538801003ceb800080804ad500279880300806265022e98810215ea940040505d7c00f8081aba90005b4852c08009d90cb85c823608014b7029ea0802808000b35f7d508020683f9000420d4ac40018081e58900097c80704ef294005679973000462b42ec000c08001eb01d5a480420800c830ddb388018a9f578001208cf87b00003c80780801a2103da0480620800eb9002920801e577684003c552f34000406882c004207f1a00024039ca8015208003d105660c820a080ea5f000b20804e5714ec0034,
  0x84f5c007e0827ded0001b88084081c92d0002c0829e48987c01f20805c090023a082c407dc88005c08005770055a080900805999015d408018345a70006602317c002204f800000e928d74002e0800517043188803c053af000140802735002168804e0841c2700007c802a080d2fd000628803c160d80001808064c900053080a008003cb0073b08078527ca0004a92d53c01a20367680188080c22f0002c880e20800277006b4c80ea0800b9b00c2a0810ecbd4bc00024c8e8000542a5df80042a73524002e08000c12964188008080e6950005a880a02069e800d2079a64015008023d500129c8072080006708001611e1381005a02e074002008286b70002bc800403f33c005a081bb09001710803203d55c00183446240042d06c58000a40b48c0062084bcbb0003a0802a0bdf140054047f6c00420810ec5000ca08558,
  0x6ed380051c1ccbe800100817c5d0007c8804a0e43d4001c080ae0500030c80180803217000f2480068a246000544ce3a8006007b4f800320c6bec00a80ff68c01560800611033b0881740494b000f617d17c009a080048b003690800808679cd000140803abb32fc00360803b9b00ada080060810be50030cc800c0802c93055adc801e052800000277d9dc001664a0700006080038fb81dfc800803160400103ea09c003209c7747000010812a23fd6c016e76320003980349d001241bb1d80066094f2c0134080010102e96480ca08001df080065300864100c805a5900042080183500a324805e080060d091ad080660800be928239c8014080195b021e24803608036e3019ab080180800bf5134da08034080013d00cdf8801e03954c00063d41900026080a6ab0002ec801826e924007032960400720368100056,
  0x8c5171000014802a06e9c00136093d740260080536301a84c80540304040030034294001c48e07c000e9fd538001e3e90fc006406de54008a080013d191ca0801e084c52f00006c800c0800035080010f09a08d000608004491b1d4083e008004cf254000809c08020e7006ff8800408254510002408006080c15b0017dc802008002650cfbd4800408025ab001a1c80b01f73cc01b00801cc9001ec48120081bc3700125c80be0828efd0000f0804e031cec000c080097117300480184e0f3c005a08061ff003ac880b41d4bd001f408396670000b8802e03f00c0002307be80046086ae310000e480120801ec701a56880540801eef0108f0804e0808ad7013e5480660814219001998801a0800233077a7481de08019990015a881920c95f4005cd8c74c0030080bfb900085c803003e2940060c9209c000aa887a80012080bb91002514803085a46c005008013f309ff4c8072,
  0x8001d30253b0804856808001f4c4cf580184080002508000c717259100500de410001202e52c00340803be3015a8c802a08cb521000090822a01a6740106175c500032080105101a02c80462360400020080ce7b004480801c08437210005288032080689f023384801e080082102e01880220a80b4001a0800a75005c30803a1b12840060080625300cd5c82125c0c180064080181d006d5080600801f1b0121b0803c080015d7adbb8805c0805b1900e620800a0816dc500033c80ba10270800aa080fe6900039482220800581103c0082f8080102106bf1080080b1a00009c08021f1000b38801608003cb091cbc801808000a7015e04803808111bf00026c804020a7a400560800a210bdfb0800a080374f04347c803208000651015a8800a08afbd900003c800c081449500303c8044080887b00535c80306e0254009a080193300291080e60800c11005d4480ee0800053080006d373639007248f3840006080a9070014288032,
  0xca0483000004804c0295ec001e080352d001b6080480804e8b000a50800e08096a9000c7c800a0802681022860800e080d5b50005fc8064b05bfc007a0802c39017728801c3b6010000ec5203400300801ddb000794801855019c0012a11ec000a8034990027a6f59ac00e40807d6300414c82282200bc02340881ac00741fed7c00060801625001a68808a0800f5b04e88c800c08007bb18ff4c800c1051cc002a02a7700004080113925bf7881a406462001da07a8ec0044402dc4000c0802e5b05bfac800c0796c4003a1fc140000c15f85800960e699400240801da70349a4800c06a04400740d9ba400420804bb3000e90801e080022d013064812608014b10492f880d201a95c011a080060702adf080d60802a55004044819e080002f08005510aed9900e006ff580030080062b0040d8800c0853995000110806a2bc92c0126,
  0x16a28c00020e3038000601ddbc0022080123104b37880242eb3f0002605e3f4001e09af2800427916a4008a080061f0113b080480d1500004c054588006e08003c702e9b481da080069d0034b8834e01a75c036a08024410aa3b88008080d631003cb8802e08719150001748072426348005a08023c90007148024323b5c001a029ea800780cfea80006051fa40016b5cec0002a0800a61025e6c800608015830cb8e080f2027cac001c080860900bff480360801fb5008ce8803655b624001eb7d170001a0b5654007e0802231005000801208022e5000a9c80220803a7901f3c881f202f79c015c08003a906603c80389b231c00065d5980001808000c103fa108054087b871000188800616c0f4002408028d9001cfc8054469c8401d25818f8040e080004f032f34806621be20003e0800d4f0029448078,
  0x80011b2feb4880d808001b7009a68800e44d5e40084080023b03c8fc804e088c1cd0000e8809a0806e150018e4810208000bf0666c08116080a6490045d483400800527d7d87c81081a02a40056d834e8000a0800eed156e7c805407617c008c080037700efbc81c221518001480802ac50405308062080260b08e1fc8004772614000e0bdc280022031ee4005032884c002a191e9000d008000e900ff9080780823df5000240802a0808621003d148036051a800002081aad3000154801805428400180249d400a208013870627c881ae080008b019884846e4e1aa0004211c6dc001e080004f2ef0e0c03201c174001208a9369000088801e216e140070086467300021c828808038c500057c801a08002a539f988801e0801ad701d05c801e08a50a9000080801c05e51800089feb88003c08000132d62c0805268916c01328030e80006026ed40030,
  0x52cb400700800b6f0023dc806c08009ad0ba71480383220f402bc08006cd00531c82e8035ab402be080b6ed001b30804e080055d0032f480b6080110543064880482bd128000c08cf3430000408058080d74d001e308042082763d000804803e019a500016034dac0006084d795000048805c0804e5f000320801e64e754001e4edb5800040800293015660800604cf2c002a083c6550000c0801408009d90818988042080106900523c8046080280d00cc7880022376ac00120837e00096100004f1f795480060810ccd0016d881e40806f530002a0802a083b02f0004ec80bc1ecaf406b40523e40064080099b0ad67c806c496a94002a110a48000608014b7009b6480083965b40004ac230c003c08012b50462548020088028d000034804e083721d0003408010080012502fe20801401d198007c8dc90000020805aef000a7c8006c18ef0016008036bb0007508024,
  0x8003fb205a3481020800b510c4458807a080503f000e4480602b21f4000a42efa003926e623c0036080069d005ad080043997c80062460d5c0012781060018690715c0084080049d08005bf007c9d00721e807800580805b7901be5880780809c9d000c488032047b5400640817b0f00165c8032080815f005278800a0803a63006f9c803c08089230017f480840947b4500002480d27c08c0004208005096da394808008031d50079fc80160805c870004b085f0b79850000a6eb2fc004a08003a901cbf8804c06e910002008013190087b0810008334330001b08084da2de8003c27beb000120849e010001ec8068080443f00126480160315f0001208007d31884e48012080c3010003488050047e78005a08021fb00107c801e0947feb0000288076c1890c000e08006d316aa70801c1641a8003cc89100003656f75400241bdd3400980c703030000048060,
  0x820fef0006a88092082fa410005d4807008017272615c48018080007108000f111e71d0008164b4c000a03285000480852f69000240801208012533ee05c807ecb6fa0009608083b10018b4806804afe40024081cc0d0000d4804646227000b40802ba3037d88805001b98800063617d4004c08000650e75f4801e080031d06dd5883b408024a10066008336062a84000e9f7f88001e0755a4001c0800d8154a11c801408005513294bc80a6351930000296ddcc00a8253c9c007c050e1400a2080002b080012513f20100380800cb300361080840569f800280800581003618800c030ba0001a080006108001a31056450058161b8c001ac26338003c0800e710067f08024305048004e21e1a4000c0828bcd00049c801605c1d8003e080c541009c5c801808001910b743c805a3ef018006060b9480006084d9e10001048034080008b032ff480b0080384b0012ec80c4,
  0x80195b047f2880427587e400c8093a1c002808e83c008614ebb800280edf780006234d4400ea1dbdb801be080f7eb0017d48264471cdc001c0800f2501926c80906d0d64007209b5c39000018805a080058104e1a4800c04e96c004a08096ef00546881b608276f1000c8c80100315fc001e0801835001650806608001e701ea14801408002e7024d4c804608000bf08001fd04e39100300ee1700048080001f7508a08098080139d02c75080c4080025f078d08811a0800355005334800c25c5fc001e08002f901fda08006080205f000abc801e0801d8700fd68803e075c4c001e08003e50cba2080300904f8d0000408040080011900f240807a0812cdf001c3c80b20801b59004608800c0c237000780800eed0013e0801e080a7d700516c80b0c4bfbc0036080beb100135880ba08000bf01ce44831e0c7828029408000ad08000e3183e0100d8080017b00af90801e1405e40040042ad40036,
  0x836e8f0002888006025c5c000c08028bb0065f48020080026b014e9480e4100002f2994748070080380b03cc0c826a08002f50055c88044219ca000240832b67000058801c027d20001e08000b313c6a4808009e174009a6d1070018294b574014889e50c009cd71e4c00ea080b31d0003f080500e29d0000a080da9f0079ec801460e024001008005fb0108cc806c0964b5500002481200801cc900c42c80960801669010d10802c0801aab00284880120800eed06f4cc80240dbc140028b397cc004a4a8e88024a1950cc01640803c170003dc800618c4000012080092f04ceac804031e7bc0182045b18038a0801d6902cc84803c080160f001cdc803a7b0ee8002623c954001608046c7004020807408005a727b7b8806408058a9000f30807808001850ed9c0802a0800949ae64ec8032092ba8007008000a708000e33f68e9002489ee60001a06af0c000a,
  0x1d1d8006e080b6b1006274801e080016700b7a080d602787c00420800a31138ed080fc980b9800120cea3c00421a7a5000a8080880004e08000e5080036d016405005a08003a107995081aca0f388006608009a903d004811a0792f800280238c800081d6a2800040e02b0000e1543540072080017b5db410804e2f8fb4019e0852080328080059f01bdf8800c0810f0d000150800e080039703d79c80e20800517589a1080382e6c600256048f0c01400814e2d0003bc800a0f0360000c0800139044d188018051fd8002c12aa00006408000f1080011b02ee49002a08002bd10172480bc080274d0016cc800608717650001608040024a20005c0688a8005a92237c003a080050907290080e01710400012080019108001b10295f504aa06e558007608004cf16e6fc8008080033502411c80280abe64000e04cee000b4080013906f5c88058,
  0x801d9f13ac4480e40801d7d00f1848016149460003c021648006208019510b924c803406f36c003608186b3000270803c02404800360cad7c000c08005d501ef9c8032080cbb9005fb08012a1b25c0064080109116494c81d64de0d80102080873500727480120801fd30253908040087dd1d0000908012c6e4cc002c2381bc008203b13004a69acd3c000a0800907002970804a081b1b500113c8070bd48cc006208004a35315f880dc0804fb7001aa0802a0b57ac007802529c005a08003e508de28806e0da08400647445640036080003b090558801408339a90000d0803c080060d022e288018080f3fb00068880180a6ce61000008801603693c00144eac7c0040d01f940068027fdc009408a4bc004e08025190e8f508006185f7c01820e1fa0014808002f90a485080b0080c7750006108042080d489003dcc81ea08007db351a388030,
  0x55ed0c0016080016f08001f3025f090044081d3110003b0801e08fa79300001c805a08028d9001580802808001c1059c70801408003550099f8801001bd6800440c68200058080046307ebd0804a7c6bbc0030080317300270480341ffecc0008036b540084080cce500617c80a0080cc4d001e6c816e08034bb00f960803e1b782c00c00fb014003c0969ac003c15aa0c001816486c0042046e8000d008008cb0037208084184ed800a83296e801329b3dfc00b0030d3c032e08014210688c880387b6c080004080022d0800305007b31000c0800dfd0019c88050080059f40a8a880360800125b1da5480541af26c00160c19f800027531fc003002182c00120803c1102def0801e080d04b0064c4806a046fe0002408011e7001ba880c81199c8039c080a91b000290813c09ffd800080800757034298805208053e9029d9c803ed2c458002a,
  0x2dd0c00169623b8004820fb380030080170f005538804e1e434400300800dd500398480241bce4c00560800871038ab880340802bbd007e30805a09d70bf00000c8024222a5c00a4080fde50041ec800a0815601000198806e8edcb4001c02bfd4001201e600000203e7c400e84e11c4001208001c904639880020a6c9c007e4b62680046126abc002026ba2400162ceb300006080048b6ea6e4807208bcd1f00006080241fbe8800660802ec10033cc803c04743c028a46d980003408057a9001d28800808015c500ba68801c080a32b00435080187c53600690080189b00a980802422f158001a08defc00301f56ec000a080481d0003f0806608001070800529013d3500080806427009ab4804e82c6e80036241714005a08450df000388803036702800580850c470001688044080b7d100016080060805f650005748018,
  0x800119227fdc805c05f82400060804135000398808e2dd044012c08439c10000e4803e080d15d0015c880040800d5500459081c40815db70027388052033c2401ac085539700006480dc080a24d00021c80140800463cd15cc8036081325b000100800608003770800419009d6d000408016c003208a274b000038801010e34800620801f3906797c83ee08001e705f4788224080160f00cb80806a080f1c002a060798001e0800095080044f07128d0054a36a0400600dd16c0086081ed21000418809c08004cf01fe50809408019cf0c68e88066080154129ea64800c0a3444500000c802022b8ec004c08039af013164800208004937d4728800a081854d0001ec803e043808000a141da40014080174100401c80d00801edd001584800c2b69440062080004308b040800c0800cf1003b7880600802da9008b8880585fd49800e60fa774009608006a31243c086309c59e001f20800d0f00b57c800c0d411c0030,
  0x237300062080062f02fc3c80e214b9f8008abe647c01e60805b1900079881aa05c37c02700840a3b0004d4828a51a960000a0800ed50639b48006079980003c01d2f8002408058bd0003c08014be0708007803c4d800180609e8000408000ad063cf08032080013d0574e4802a0296f8000c9f8f60000a858894002608022f7000dc080400800b1b00c8408014085b6800124336ac00065e5ec8001643de74004e059160006e5d13c4002a65b7b001f88a7e80009008108b3002fe082ac08009eb01c9d882880800655006518807c080011b042000801202883c000c07cc74005a0811bd5001050802c861068019c08035bd000780804e026574001e081eff7000888801801bac8007403d5500006082c4310002748046080046301264880e003eb88004008000df19117880020c47bc0094,
  0xd3f4c007c08024fb00dd348078c78e4c002002590400900963ec00068ad5b8001c08076030002108042080588d02f154813208000f1045b28802c575b300022190a04001e01a550009c023ec80062adfd34001e080016f08003d7018399000605a8bc0084080107900157c80360e2aa80028abcf780054076800000243b0d4001208009ef157d088018081608001c1800005824d3080c8240c2000a808018d715a2b0802808010210ae840847604d2c4026471bc34000c0c7ba3300000480100eaf9c005403381c014a975ee8001e081cd990003e4802c0815dd900064c802208000ef080041b035941007e01dcdc00140813fbd0001b48018080328d0005ec800c08058a9002a048012052d300058080001d08001bb4650010072d6b84c006001bef400680805c2f00eaf4802e08000470726f0806c08000bf5d10f8803e16fdb40046,
  0x8007cf7acb98801e14583c020c3eb7fc00246e5fe400180324ac002e08c40000a208095bd000564801e03e5800026080051b00f02c80042e76dc000226f518001e0802a7300902c812c047c24000408010390d43c481be0eefd0024a0d99a402a81c9a6c002a085e4230000b8801e3ceabc0034332d3c00a808003cb0282fc80020894cfd000020800602013402080596dc0080455774001801f51c00061caca8004002ab580014080d2000a8b293f0001c0800fb50140888078088dc8b0000d880060800c5b057534801e666ea00006080018d343e9c8050364afc00760811c1d001038801408005b3007820802812fd50005c0825cf90000c8805808001c111524880200807967000de8803008b38e5000098802201cd1c002a0800175080065300fcf1003808042430352008124080268301144885acc9b5e00032,
  0x5c4cc007208008e12c2db880541405e0006608006c5009ccc810e080139100124880680805d5500054880060800b5124886c8048080014b080015d19253d01ea0894df300001882ae082ad49000124800a0801ec1068658801a139e64001c2f7c0c00d2052668000c03b76000903b64c00020080187d0659008082649b3c003e08010e707e980801608501eb000144803008016eb0013a480560e961800a60800377003fe480a42486fc029402b58c00b43c4124004002ed64009844b994000a090360001802b1d000140805a2f0005a8807225651c001695b128001244694c0050080e19700259c81480863ca700012c800e0c264800880800eb14bf16881bc0800745199e0081a02dc1c000ca080247f04227c80600804be9000f84803c10b66c0074163f84007c08000fb224e74816206a29000bc1f6328003a0230c4001e,
  0x800551005d3080064dfa6c000e08379730001788024080076d09ede0800a0b5c5c00260c76c00040080298f012b4080200800fb5009e00806015f2c0001808016bd000f70802e08020c503915c805008001df05521c80580848515000084803207870000700832c33000960800e1000047112214803c01ab54011e08051c10031b0802611348c002403d124003a03aff8000608000490800355043f75003e062840000a1d1dd4004a0800137492238804c0800a85421f80812608a20400c208000e5058670805a08006230156f480166f1350007ab8dfa404620b7048f0000088090083e3fb000178820a6d83dc00940a863c0006b808900006080281b01935c80300801ec500a32c802405a5f4004a0faa6800520800aed3c32648018082854003c0d518c00560800b1b05e3d08012080083301dd5c806008b34cb00003481aa08000c507f418800a081ddd1000384803c,
  0x35670000616c734002008007bb960b548078080397900b93c80cc080031301352c801c080b4170002dc80663463080026033e5c00462a0a20015208079a30119a480760800aa95391f080ea08051df000b94802a0807a1b0016c8802404db2000143089c8004e08b48c000a0fd248001408d82000d608470b100006c8290687e9c030602a178004e0800fa30213f480464f236000320800f290d95bc80820800355083838800e08008db16a584801c080083307596c80960833a8d0008588098135bd80046473c4c00180811041001e84802c1492dc002e733b7800060800c2f00200480aa08239d7000d5881680800eed00891881180806629000378810e0801a510e20ec80140f2b1c00045c2adc00840b232c000e5a44780010080035b0142f8801408001f700c80080040d8318048201a4a4007c080013d01a72480140200d40322,
  0x922e80066146d1c003a93c2b800203f7018004e080366b00094c80181225c400900d53bc004808002cf3552dc813627a740006c0800649015dc8801e08002a108003130072fd0042aa43d8006810cf18009c2fbd6001e005fa2000e4080095f20d50880e203ae8402cc080110b150044807808860c0010182e14001402533c00400807d53000984807207c020008c080089f0097a8801008003fb00604880bc0392f0003407ae980030c336480014080051b044600816614849400de28141800f808085a90051b880dc0249f00008188140001008001c9009360801e080013908df9c809e183ea8044e0801d23000d74804257c858002609859c0054db4b5c00b2080052f005190802a080006b08005ad04730500500806811000b24804e0514a0004603f80400140800aab005ce4800c0827dbb000bd48082,
  0xa37250003613eb94000608dd9800420802629038964800c080049d003f6c80020382a800460800ec30019bc810a084d4250002a880c01f2f08002e080044300a02c802a15ce58002623a84400640229a400026698b002740b278800a40818e0014202bddc010a08008411ddc38800c080041b0400d08076080098950409c8048d260fc01d6083476b000188808a04874c00d0080843b000864802406d5b4000608006a37bb880807808925670000f0800808003b90800529004581002e0cb3dc0008080092f9012a4800a120f000084083e1a1000588806e080e6f300640c810e080891b00070080d09656a001dc1c99e80064080b8c1001ce080ae0800e71005874851608007c30021a880500802581084a78808a2fe2a400421233e000160809215000294801e0800c89038298800e74cefc006a1cb2b80018080153d000b88803001c6980008,
  0x80835d0018788042080073701746c80300815e450000cc805c0800c0b05f30c8090080b9e7007b74806a080033d06ee3882469c096c012c67f86c01040804937005354800c08002e702c4f4813c080039700b1e480b408001a5034134819ea9af580006080017b00d8548008034bdc000a4a5548003c08011a10237f080500609b000960e95e4027c2133d400040834a8900084c800c555fb400140800347008c3c801e034558003c0804ec1029590801c0814615000be880e00802197064dd8846208003550084a48006080a22f00b1f8801c0849537000090802a080509f0006cc8014515e3c00520801f9901f41080420800a3100257480202a63a4008e0b5470007e080092b00f4bc807a8b7c2000360801343005324802238d0900104081f9800820800c5b1d1c0c8074028f1c00100800e2f00c2c4802005a9dc00ca080043f00d578801248057c00120801acf0335408018,
  0x130e3c003008007d30e8cbc8084080760f00c90c80c608000b57311c08026080194500466480040800c7300d4f48006510360005a08b3e190000b4817420cacc00c86acb64001007968c00c8022a3c0082080187f013f8080b0087718b0000e0801001b300004408003ad004be8802808002c52a4548802008c6bef0000288028119fb8004a43483c012c08006a11faad4822603b8e001b8080031305cc5080d60d9d94002008038cf0010f480580860c7d00006c807805b794005c3056ec028c080139302fcdc800c08a9d0900008480680ad89c00100a0165900000c8062080151100c628804211f4ac000a982d10009c08015b5004a288080648c68001e4078f400d008003a900d7dc800e08000d306b500803607e7c4005408001671419c4801201d3a80040a4e2d8015e01dbc400907326440036a123000028080758b0012f08084,
  0x2dd2800b40802be70736d080062b03cc0016034998023a080183501167c800c0800c1100d1f4802c080bc770002d4805208015171a17b0806c01f218006e2c69b4018aa7560800e408007c30916e0821c080010f24a06880140801bd905b040809a0800233c776f4803808002bd24098c814e039f00007e080d757004e0c806c0817581001d1c801e0d38f000060804a1d00096c8032080076125bf808058080033d07be108008080519701cac0802a080e125000f1c804e37e97000186e2960001e03bc14000a01a01000149e7db80024080018502a620808208000bf032334826006d0ac00780336a4009c0cbf54007c13a90400960803ec9001b908020080961f000b908054080028308005a700e48900180801e25004ef8800a196ac40020061094007208016f904918080780801499032dd081020801f9d03119c830c44cdf4008202613000a8024ae00036,
  0x4e1ec000e080108501d9f88006080334700274c80280800b2d0053ac80200801a050027ac805a08136ab000638803c080341900fc708328080002b080011535dae1012c0704b8002008000951ea928802e07a514008c080309507a68c830408000350486fc80b435f30400aa0a2fd0000c08184f3000c6880342af0900032080385706e72c8006019d200022026d8400142c8ba40054082f92d00011c804c080b2f9002004804e2200f8000c080033702c580803c7c9de800140800f07010820801e0801a23172f04804c08018fd001a0481ee081e58d0001f081500800a49004e708058319e6000ae080087111516481640802195001ce482ee0803b9f023de0819208021c70039448028080258d05bc5c802a080112d15241880120392c40036407e38001208008ad1bf6cc808420865c00aa17ac0800040800e2143c800800e0801b730014cc8052080082114574080c605be24009c2af78c0092,
  0x8071ef018094803a08017f3075cc0812c053dd8004e04ea5c0002092288006a01f80c0014081f3e500007c8016080006111a120802a08e8079000024800608039af00aec080e0080023b00d400801e08083d7001d3c80464d896800ec0b2ee0000c0b8178000c0805c0900c4d0822207c60c01c2080010d080033b0171e90258019ee80016080032b043d64806808143c3000f2c815015e3fc00d6080015b01299080440900f8001e06efbc000a0804f25001488804804c2a800426ccf3c003c08005950049d48012036a6800d40835b69000140801601c7c400b608018370292a8800a08003df04eedc804a08000c50bad008084053d6801d8019ea80354080191502c760801808006171a0b50802c0800a9f002bb8804c085e57f000180804245fdec00183e868c006801a524001e080a805001c4080424e9a7c000606f9b000241dd7d8000a,
  0x80158309117c803e0b0b54f00000880b4080045d1b32b08010080337f0212708032080227302a16c807c02daa40002c4df9000228a41f401b808001f702706480be0d24800488257f90019e08003b9040c6c80120cdaf00028081073f001a40808a0807703000e34800c54809400307daabc001a08000ad02d800802e0805b79013b3c803606c258009c080003d08000a72b3e01004e07e81c00480b3c04008c080008b9e27e4801e080894d000280801c182058000e0807759018c5c801c0edabc005420fc3400240802d710a37dc802004eb3c009608000d305bfe8802e080015b06c77480c80801a5106bee48040080316106d1ac803e0b6b9001300ea870007a10e6f400820802221001d8883b40800175d30f50825a10c6c4000a05f208002001eae8003a085fff300003c8002083b7530004d0803a239d6c005c2e67cc00060801e49043f288042,
  0x4384400070080002b5fcb20808a0d1b740014083c08900004c80160811e3d00025880140803ffd03d1308076082ca7300084c81ee080006508002e70f54f904200800647098098807e08c60c01020803daf02a608803aa2213c00a20801253001e308006092ed4004210f500000e1ec6bc0040080835700327c80241748ac000608001d339e7f08014a56da8007e0802c81019fdc803a080d873003108806808058bd00a0d8803c0802209014f9080a801ee600022080011b020f7c80240800fd90284c482d0080037106c26486de0880a6d0000a8801e0800301080060d0089dd000201ca9800400811a1d00028880122257bc0032afd15000061a9c9c003601c508001e01a65c00480802d61035fe4801867fb9400060b8750003008009d9a2911080060252d400420297400010a1c8e00050080236304768080ee08008f502049c801e08544df0000a880200693e8000a,
  0x8018c1001b38806c08058d5000e60802a0803a15000454800c28bab4022c488334002a02257800060803c4f002f348006089b50001408903800ae08014e701cea48034080048b032424801492db14001e080174103c460802210bce400e6315cb00006bd7ff4003c080654b009e0c80520817a8f0005b88014080008b0800107158c8100100ebb6000a411b768021008002ab05a758807c036c00009c04e9a8022a7a045c03880800ab59584c48066858018000c0803c01010380800ccdaf880026c2413c00240a4adc00100804d8d0046a4804208000b34447b0802008026c9003770803401d6b8001808006b92dee388060080186712dbd8801e21ec04001e08023ad01eae0804a0809a9100aedc80220752b8003808007cf0247888010028ff800aa87bf9c006c01d3d400760dd5e000f26f0d6c005808000ef2980ec8026,
  0x28fb280004080017f64a490805c080150513ea48802a082d55d00041c80060800eb92a1e98800c0af0000058080008b01f9b0802a0800a6f003f8480325fb10800cc08002ab00a700801c08000c5080048b01db99003e05608401020870177000088841ada956402b80808821000284807208004e10719c0801208f4be300001480465cb11000260dfc6c012608083ff000998803a0806a87014604800c02eac400243ae4bc000208024bb0006e080a05e9b60001e819d2c001208005953bfa00803e08001fd0797fc801e0800a8b01100880220a73f4000608004fd0173b88012225b4c00ba08001191090e080380ef6f00004100001108000a7692e990050abce980064802980003608000c503fd14808608047ed008eb8803008004eb10c8b8803408001c10800313008941006c08004490cb77880e408004270145e0866077eb600036080959b0013a4803008007eb1c94948006080134906403880563962540012,
  0x80031d00f42080660307a4001a0805d05002da0800a9af3bc002a206028003c080061706354080600800f5b016500802a080b54b003624801e080264b00591080182c184000aab6c294002e33f45000a40801231081ec8800a127614000609ac6800541e28800024abcb8800fe0866d010000348030080095f0e684c80700800595026c348144080893900075c8006041f88010e080844f0004a480ec47b09401fc080d82300123c806e02a2e0005e41a3e40008080b269006eb4800a075e4000200801139003080802a0803923004d248088080094f00369c80c2080098901a90880dc1dbda0037a58b71c0046080009d08005cf02b32100307c8000009c0812cdf001368800e03ab1c002409be3c014a113a7000ac0828fc7000ac882940800aed687bd080fc668d7800240855c6f000150803c6f1a28003808051cb001438804c080021d0359d0802c,
  0x805a3b0007f0806413fa5800261359ec00c008022630f4f8481001bcb64006c1c830c00b608053fb02f918806402ab7000320804369048b5c80be080017501833080140800f070052a8814808dd0801081311780002088701f00003480360b0d75d0000088004082c3d10009308002390d6c00240854a2d0001cc805e085dc6b000048801205b4ac00060800f6b011da8801808008cb9c9dc8801a0c0e4a90000048016080243d0006188084080006d020e2080929f73fc018c08194570000bc806c08125e7000a84813605c5200032080419301933c811a08207d100026881f80d5218032a0804a5d001a44802e08008a501a62880783ecfb800080859bed00006880100864bbb0000488024080007f34c980c0060803f6501cfd480780800a3d0104dc809008002f515c2048036419c88001821ad88000223afc400b239cc60017c20150800240959b6b000020802e080004904740c8012,
  0x20f640000e65ac8c002224a6e00048080017f0a1070801ab3e78c002a929d28000c0452f0007e0802c93005bf480820375f0001805ee00004ad6e39400060803e290037608004080188f00229880500801c5509d628802a304ef4008401f72c001656253000383f19c000040807415014a48805008004c701c898803c02cb60004c3efe68015c08255010003f080d208003d76c243c84e2084107700012880180866b950001888006079f6c002a0800eed0192088058080010d08001851943e900d808d09ff000048809602559c010208007d32f9cb8808408010bb009fc080f0520b60000801f690000605e10c001e08000470535b880060bcaf2b00000480060800e95423a10806603a9cc00b4271d9c002e2393a0003e1572dc00226c8a60007203eb2c0048080273700099c803c0800101080028101368d00b6a35b0803cc,
  0x8008e103fa9880180ccbe8006c0800be9014ca080020806ffd01614480220a9608014c42d9c0000a091d8e100003c80121547e8005c01e370001c02ff280006080d531000f24808c712c7c001810b0040036080fb4d0017688006540b54000408000fb0e061c804808002cf080039701722d003c0802ccb00962480cc080009d0185648302024e60019c177ac801d00434d80114080021d022ba081240806d3f01030880b40ed45000482e88a000320bf614003008049ab0007b480240805c6f005314804001cdac0020245264003a0392a00038080010d08001c101f431001808284b7000680802e339ef4002408004cd1a4a2c80120896835000048808c0811179000220800c0b018800404c17180054080029303a62081e6c7821c0068bae04402d01026a4016011b9d4002608065570026788058d5dab8003c1572f00018,
  0x801db300989080300282d000460801ef70021fc8224081f46f0000bc804614ceb0001ed9d31c0020d7baa400460801cf301e528807232589c0008080021d06f35c802e0800b9b177d08801e85dcc4003e0b19e0006c080028743aa98801e08116c30047b481da1a86a8000608007130028fc810008025f90039cc80080864d9f00004c8084bc44b4036a17e3e00174080762d0052f882161491e400bc08073c90028f4806090ca64001608002cf035d18800801ea4800360801741023ddc800a0803599000d088014c9769000c020ca5000280802881034e60804e5ecf740026050078001e080089b053584801808a53a300001c80d208000df038b2880600800515009bc8803a05ef8c002c0800b2306fe6c800a080a321009ac8803e08ad54f00004c804008028750089c4800e08009a9059270806a024024006815a274074a0800b47004618805e023874008a,
  0x8066eb00423480e808e41c003869d0fc022e90a22001b00800e3b051400802a08060790033ec83360800f4300c34080280800959017730803054711000503cd370000c08002dd0adfc88004080055d062af0803e0801e8f01b74c8046098f580012104e8c001802b61400080f0eec0052322a4000241abc6800140803551015dd0829e558c84000e0cb858003a190e9c004808011a701b9fc800c0800f253d28dc8024089c6af00003c80cc08131e70002f4827299fcc800220802e370007ec808c3086fc0060081589f00094c801c08002830a8b7c8066080008b08000d3c96559002a0808acd0001bc80140808fb7001384806c02ce34007804ec8c0036080015d00d898804c085890006e080015b033734801e026a98001615abb4001a02e25801d8080017508001f702749901920a02cc02b8a062b40002080004f045dd080284e37200098,
  0x80028701298480421800007432c18c0720b652c001a0800fa30d24608018152f30001c08019c702b9c8807808003f102c3288468cf6318004e4d0a24003208006c508006fb002f79000c080830b013a60805a05035c0016080002b141240800208002690074b4803c042dfc0024064dfc003c506d74001808031c70014848012083054b0000b0802a080489b000a9480400343ec0042157d88017605ff9c00e20f6198029c08002f5656ef080060801327002a648016080139f079338802008016e10224c8803a0800aa93cf5dc804e0805aa9004e1880aa080392500103481180800d2d00662480b00821ea500027480240823ac010c6de59400a20800035080011b890b21004a088f0e10000a48024080098f72c89c810808010c1128794806a08001df00b22080c60807e7100719480360813153002b68804e08003f50ada0c804e08066cd000c908084072c1800080830929000158805e176c340032159ef8001e,
  0x8047230041c48060abc384004a0801ab9118ea0800608001b70cb64480660da6d80094080095511f820817413ea98001408000a708000df042591016c08000a308001af05c5690032199e4400420801f4906cf70803a080ce1500087c812e022880008e0800125080013900ffe5001e080017f08001e7016849001a081eadb00109480ba08149b1002c808496080033701e93c803cd89ffc00020801cb5005938807c039a20001402d068001c0800f0b31ba80801208011050be6a4804a082548d0000b8800608e176d00001480a0080127101811480c608006410f71108054085dd570000d880da228ea400900801ca30748dc8072c73b1000160800b8900e6dc800e7f548801d408001c900cce080420803055011f8c810e334700000a0800277006024800e0800e87069850800a08202ff0003cc801e1b8e800002a9a48c007c01f0ec004817a444005a080094313e0c0803e27871c01020ccec002aa0d65e40138,
  0x1f29c00680805315001ed4804808024df00060480960800a991670b080a80800d21642340803408004cf0135d8800c08004c106654080a201fd04007408042970067fc80580800c9502b79480c2097baff000020813c080c72d00082883fe20a544010c1a4d74000e08001850113d8801c08000ad093a80809808003b3009e90800648c134000c0802867004024801e080a2a9000190800a080008b080009d05f76d005008035990004c4810e0804511000460802808004b100339080021e340c00340801d35000d2c80327de000001c08000a308001a520a8590024080033b01b180803c04d2f8002c08031f7029930800a08164c3000ccc800c06e28c0006080003d0514c88032080153d00bfcc801c0801003003f9c80b40811617000a7480ba08000f103090082060bbed4003a061f8000180d7e50000e0800841101b4c830410073401ee0952d0001808000350d5fe0802e9cf8dc0060091057f00003c802a027810001e,
  0x485100032027e240004576d740078088974300009c80b00c2f19100000480a0048aa400d408018710012ac81ce0266900138860a800396080008b03e0a4804e538bf800169b07fc001e08021d7001e3080485c0640003208000b5017b7c801c08006cd0020dc800804aa7400b801f88400120800047093780805608252c004c28c914004e08239ef000720801a03740c0034080050300d50c8030080be9f007df4803c08000470800377138b0500320a226d30000088046080260f0423b480721b8aa80056499d6c005208001af1cd47880320459ac005a26d8b000463909cc05ea08001af08002cf00cef102260801fb507fd7c805608059990023c8804e08059e30007c4800a050f88003208003010139c48084021944003a0802861001548802009c298004008049ab0031c880120d7e2c00060801607120fa8800e04025c0030080038b08003b90075450040,
  0x88c814001e70b6a000120205dc004c034dc40006080052f003eb8802c022c0000703bb6e00050210e80000c0b19c800280801d5d00082880120800293080089b005ab5014c2974640214a97c94024c1813a401640800dab066b9c8136085b48003c0802e5b03555080ea0804465002c0480b0080179f004c3c8004080007f0333b4803808002ab02cb84807201eb6000060800c5b6a22ec8006865a1800be9b4a5c00360801a7d003120801413fb9800a20802875001e8c806408005ab005dfc803c03c384006e02915800180cddd8001c0837a95000450806c108b2800b608001f3013354848408000c54e3f0c81c408540c70000dc81900f53ac00fc080106900276c800c0804fcf000e3480320608a8002808001335bfd58806e4cf91c00300929cc000c08008c323d9f4800a08176b30003f0800e08036ad000c5c805a0804b43001a808028,
  0x265100048080065b16e220803c08000b30a4fd8801808ebfd5000038806c3d72600024112c48009a0a5297300000c801a08008210033108400087a8f10000908308080017f095a2080420f08a4000404ae8c00380805a5b004ad480300a5d2400a6080002508003a106e5f9001a20d9940010080221b0f632480c608003c700c2b8800208035d50160e4800a08000b5575d00802603d3cc002a08037c9004ba0800408019ab01d928801a4889ec00a2cde760003007be8000640805da3003e588098058358000cd13750002208003ad2a25a4802003ca64000a0800e7d0a2738801808002f5060348807808002bd1cd8988134b93630055608000610e7ad4802a059d300054020b08001e080281f00168c80b412d32c013408861010000c4800a0803995007c98801e080c6eb00027c800c06950400127655d001ce7a98d4001a081b635000140805a08016b500d78c8018,
  0x3e9bcc00061559f0002208017f300213c801e0802d1d0280b08006080143302b85480080837b1f0000ac803416c3bc009e8aee700084080358f047018809408047390114c080de5ec02c0030080075101f08c804a0800d814df1108186095b0400760804ad500cfa8803e099ab40024080099b1eefa480180800d1f0208f482e6080b75500b1d8806c01da00000601e9b40072054450001e050e5c0008080006b03e1ac805a08ad57900005080b4085836100002880b2d67b7400e6080c18b0004e880660800a9705cbfc8018062ca4001c10000474fdb8c808a080161305db108108223320015e083154d000934807c08004fd8dbb1480960c6e40025299b52c002a061b18004408052c90112c080e42aca8800a00800515026958802a0a387d500000c807a03e4100028081941b0004e080f6b4fb0400080808ad700218c80360800b9b02abf8801c08001cf04a8808008,
  0x8031d5000ad48048809364016a080085d6aa4e08006080095f003db481c8087d8210000c4810846400c009a084daaf000240812008000610502808030080cd15000420801e1db98c000e0801357236d28801231b17c001c0800e1d14c0c48038bdca64001808021730268fc804604dc4000060810c790017dc801208003130058b0801e080004742e40c80da0393a002e20537ac0078080a00d000304800a024bb8003c08bed41000060808408001372ff8c880c21d96fc01081f7a64003626c1f800580800c7323ed58801825d23800800801aff0014d8815608235f700037c806cd074d400882e506c005a0814e610006f080485e9f2000180803445063d50803c314e38001a18b4ec00460800305080035900e71900180807cd50188b88012cfb48400a808044d7005eec81625708700090081d111001ad0852a8953b40054019a2c00180810d8900023c8024,
  0x80be09007c8880640800fad0014a080cc081881b0022c882ca081c477000d74819a080010105f7408070080033d0800427014461000e028acc000609be88001e5464c40036080f4bd0015d0803a2f792402d60801c8d00b430802408043c7007a288092358c34000408001250112a4801408020290011a480120804bdd000790802408002a50095488010795a9800c8082820b000148805e080254b001764802a080947b00a3988044080694f008320800a0800d7902967c80140800dfd001b14804608010a50056e8811c080427d00a0608232080111504ffd480aa2fc8b800880802011000708800808a68eb00005880de58307c003a081b58001a387274003c0800b11001a9c805808011a50063e48012baf798005401cf5000a4282bd80144086f3df0000208322045b94003608001c143623080140818d570009988022079314001a0800065033170805e084d69f0001bc804e0802eb7085818811c080071f008b40805e,
  0x802a730068f880a619cdf4006008184150000b4801e0800f47003cf08044073fd80004080008b01b9c08024021438000608004c73df9bc80188b9af40032080058f08005cf002bb9000a0801949007c8c800606ae48001a083324003a3bccd0002408088fd002868804e08005150045e4801e2b7790006029349000c008046d300393080200800af1005390804c27f6a800b60834fed00015486700801e1304751480a26a45c8006808010bb001e08802408038dd0005f0801c09bc8800543e1db00012080011b07fddc80209e8fac00280807ead0045b4803891c84c002a080013312b0d8803a0800a310171b4803e080baf1003ae88018081de1f0001e8802e080025109b7e4801408023c5000cbc81360802e7f073b1880140280a000040800185d633988044d1d95000120800db7012bec803420369400d2022b600056082809300016c804c5215ec000843b79c0012,
  0x86280000025f92c4001e0800e2f0016c0804c0830ae7000438805c4f5df0000c081032b0001a8802208016f9027384803e081467b001478800418a530009c672258002c0ff400006c080013d16bcb8807e080509f00aeac800c055d5c028c10000f121bb7480c8502d24001c080e2c9002f1c80020ec87000480dd8a0000604342c004e05393800d2080035503b2dc811a0800e711018a080040802ce1002c588018194b6800480cc3a8000c0802047006fc0802a080019108003a90104ad001a6891880076020f040024080015101ad84806e0801c2d00a088809a0804c0f00750c803e813508004e080170f03b23c8006080032b2b98d0824408016d9011568816408005150c350084563ebc3c002805efec000c08001331ff56c80560805e39000ac080280801b650444f0802008012fd009d30819e080b165002c84800408003cb02ed64806e08011150294d0800a0619bc0032,
  0x67e40002e08015b50087fc804a6de190002e25a1e40056458c38007208001156f34e48054087eb4002e7081200024837a980014547630008e0291fc00140818d31000724801087ecac002c0e2cb4010c0d6ca4003e330e6000ca0806f7901434c83b605c7a000b40765f80268080006d07906880984343f800e40801cb7020210805408003d7009aa8800a0803611001ca480120f38d000500238d0000a141a1400b008014cb16a48c800c080125f00107c803a08000fb07467080141c65c800d208007f7005204800a82713000420883251000144803c31f1ac015225d210009c03e66801263467cc01c008003d701da9c8012080013700e0b880240802bf9055380809c6be7e8004e17c46c003e740bd0002a0806ebd00061c80164c0710005a7450ec029a080004f02f5f88264,
  0xed2140036198a0000420800a813295fc801608000d3101c10802a08e6d37000024808c087508b00005c80b20802a6b0106808018080020938b23081460817419000dac81920800b03002a20800a50412c0008a55f3c000a08272a700043880300802159009f488048080062b4220e8800e0b7e74000a081517f001998806c76b870001208000290bd2f4805a13468800440486d0014e080084106a104825a18afc002e0080006d06cc00802602f5ac0028081ee1b000da480481807a4003005162400141ecf2c00462f6940001a01f36400c40800853036e34800809630400040808da700a1c480802211a40028080007f1aaaa48012065178005a4428e4004a0800d4f05c650803057b39001e40819cb5000f18801a91355c001209156130000108042088ef40028080d1870038ac80e00805189001b8c82d44be9c403c0048894001a,
  0x80144d00834c80380654c400520800c615640f0800808029c300502080840803f8b004178800a6dafc4001e77eea800b45654a0000c08096cb00d87880120800e5d2a9c84805a08005d184bd908026030ac4019e17c5a8012a08024fb0a73dc81520800269016b1081004d9d9000129e90c4000612c6c00024083788f0001c880aa04aaa4004c080007108003c7067b9d0018080a2d100059481f4081099300551c82da08098c90045c08044525a28001e22912c001e164e40001008001b70137a080866c710c002a0803b11000740809a08199610007a48072080235900559880560800c8300182c802208022a3007128801a68422c0018023594005a08026ef0135e0805808005b30c07b081ec10be5800440838575000050806408003b90138a8802a080e76700423c804e0754680068080052f00fbf883ba0377cc02280805e2d01480c801608001610a405880260b7d040030,
  0x9daab800f6689074004c290cac003e043a4800a60c7ee40092acf86801800314a801ea0806ebf00057c8048019884001e0804fd9000d98800208c5f4004c080177b0109a4810e08000f1714ba080ec08003b300a5f88028080314302c4d88012083180100078c800c02e1dc00da93f568004208d684300003481622a0340001c081652900016881f408000a30fa8208052082c2390005948066080009d08007450174f100184df880015608001eb1bed2480200be8a83000004804e08000490ad7c8806c12d7e000de019d5c00304e0db400de08007cf1e6478815c08008ef0065f08006025b7c005e08120a9000648802c0908c7f00001082c801a8e0004422ac380034866010003c086d52f0000a88068080637f00786880280828e710001c8803608006d30031bc8020035e840018ac850c000c1ee11401fe080819d000988803c08008336c47b08016,
  0xc0de0c00780dbd74001403aeac0870080746b00041c800a080843b0079f88044080170f1c5c50801217bdcc000c0801aab00c0bc804e1637c8000aa56e340054104c4c00380800f4d001934804c080fde5000264800608029ab000618803607acdc001207156800200802f0b0017f88004080079dd3b270801e0804243000b64802a0805f5d000f008032080fd0d001b44800a0807f610032288036d24464001411b364010e0f389800220827dff000084823c08006fb056f5481f606e0d00512ab55cc00580a8d6b700000c800c1765ec0062986d80001e026a640052080224f000d2080142102c8000c080064100f4a0806a081a11d0002dc8020080c8e30010cc80660800cfb67798080120801edd013a2480160801feb007fb0800208397690004ac801201cda800100557b8000c100006517ab10801e08003352434d480d4161abc002e6e57700014,
  0x808d91009894802c141ca4000a0a72f8000e0adc740036bb0c40006c065b580276027844049608000fb0227d0806c01c6c8010a166acc007e05ffd8000a100007f0f717c806208001b101b9b0802a021424003a08005e700310880240804dc9021900800608169b100113480380804d8d0016948048080005903227c80660804a1d0014a88010080004f10b55880087e53c800220a6f1400960800d8704e85880ce0d1bac0036085b0a5000080801edb4984008e0802acd0011b8845c028410005c080137b0015f880de080007f5e051480cc0805aa10002ec80ac01e0b4013e10ce9000aa08005770d732c802e062a6000080802735001430804c080b06900172880022343bc000a08018b3000d20800c080008b0e5e78805a0806c2901d8ec805a08005db0688e0808008001857e7660803017b1c0002a080051500eb6480960800059286f40801e08017e1001c848070,
  0x80006d0214cc83f6b1c28001269f27dc00340836809000324801808022b700153c802a147af80048034ba8003eb94bfc001003eea4000c080a09d00501c805c080630d0056fc807ecfe9f000ae080115f352d74803a08016db00cd808006a5a41c00b0108a6400780c156400460803a5101f72880060802d1d01d31c801e04d850004a08054eb017ca4800a05a9a8001808001010800133011089001e1d9c94000c08003b91c90bc801e080036d01c90880020800dab006f748030d5ec74001c087322500009c807491cdcc000a0802e2d015e108078061f2000266fc514002e1d4d9800d43f06b000400eb4d00270088b50d000030807234f80c01201403ac002c060c7400a67af508011c0822a5d000490806ab42cc4015608001191d3d9080329f9a9c005208006114548d8801829d528001408033cb000950808e,
  0x8013bb089ec0805e080019901277480a80922b9700003c802c08b78c018c10534c00d008011f501842c802c83ea5c00280731c40012080020b2f014880a4080298301d8f080100803023001950806c08209a7000af8800c064500001e08bfb4500003c800208049e10047c0803408011270d44d880420519b400542c87f400b016f544002808094e1010af48086742fd00178080062f314e8081944171880040080f0e300067880a40809a0f0002b0800608018350010ac806a08001f323b230805008035d5028510803a080010101bb1c802a08011c3001ff880420a5ce400180803659002334807208023ef056490805c75a37800ae08000f101717c804e0807e610034008094116b38003c0801c2b063060805059dbc000041dcd7800300813f870014e88032080d95700356c803008013ff08dcd480043a1a3c01263fc24000c80800e9b017b70813203065c008a1cf4c80066,
  0x821c610000b4801402568400482da2d4005a0801a050014d880841b8bc000be080002b080017f06bbed017c01e95c00900838e3d0001fc828620f6a00072037284003c6abd2c005629e498006a081a023000474808a08003fd023e50800c0be66800320800b8901c1748084080444b01271c82b01a294400080706cc00161300b0001208021e5001efc807a080025101d1c880580801a030c928880065049cc0072c70788003e074d4c009a2f3508003805b5b8007808046c9004f888084346b40001e18d4d400ca1559d004340805c6f006dd8801617fbd4003208000530491c88024080020b008a1080460cb7cc000e33e878004806c8a8000608004c1c54004800408075070003cc80060f9678001e0802fa5004ca480b471bfec002640adc8024a080028700d19480184aee3c001a10c6900018,
  0x868d4002008066f5023954801e08002bd018050802e080008315b63480320801e0b04c1308018080026900ce80801c080e2fd000b288038137b48000a5667fc000e66ff2800c4080010704dd60805a08005ad7a6a6c80020806d2b0006b8801e080179b09250480784cc0ac002a02fba80006081aaf7001ffc80ba7c8ec8004e0803fe900ca0c81320407a801185ef638007a080bbc900a76c8022080002b139e00803008000b506dfe080060821f1900006c8020080d559003fd4802abbbb00031c375828008635fb0400767c0dd0000c0800ab50c1608801acf0c8c004c669da4010a0800e4b0aa7f880160800fb500bd5480b4081263b0000e4806602fc58001a021304005a080013774c110801c0804327000eb8808c85aec0006a34e024028405fa7c009aad58f0000c08000a308001bb0658c9001e0800d870883bc80ba0800eed4cd26880081420e80052,
  0x1fd9080006047fcc00040750fc008c08164ed0001248006703e1001ea3838bc001808098f500027c803c09750a500002480120804bbb03729080320805597001b74806c5e70540126125428005e08005c918003c80509c2f44006608006df032b4085d4080217d002e98803008000290bc86880303945a800321d0534001601add8000c113fd00008159fa0000c04efc80076082f17900021c80540307ec00682895140046080016f1496b8800e1bdebc00240801727000b2480340805ddd024f54809ec49b7000241cf348008808005a7a50ca880200803b1b001088802a045ba4001808001c908003fd0102750082080025f080c708014034d180096445504000c0803f0b0011e4801e03018800580590e80054091bf03000030803cc5002802d0080036d006ca881e81e31d80406add6e4001e215340002a,
  0x80362306fbc8800c04c64000040809f050001f88002158e0c005208007270724508044095190f00002880301b1258001e2ab71c01800238f404c0b512d4002c0874e510000448076aa13d8004e080001d080021d45fd7500200687f401382d3dac000a08072190010c880380803ba50084888016080ac9d0095c482de0800dff080dd0800a080ca25001b0c802c080a8c100277c800408878f5000024801e0b3f400030644a6000200800b890492e0802e0800b1b00603c80200c4e1400404a03f4018e0829b0f000a5880128dac34003c0800de502731c801608021f100e76081640801aab1f33d880de0800dc90018ec801c0801f9d001ee4803807168c0064080526d001adc808608009f70021a081180800bdd001dd08306041c0401ac08df9ed000014804655668000480800f070176708024189c18001a0800d2b001744807e8aa6d8000a08000d308001b110d5ed000c08019810095ac8002,
  0x6bbb401de29f0400446bdf3d400960800ab5019058801ed80fec00d09543e4009e1017b0003408a2293000018800208001fd01f1fc809aab70b00090080ea190007b0807e12a704000639c4c800d80800ec300160880080392f800160809cd7006c0c800c080509f0172d48038083c65f00011c80a208633000040801c19022fc880ba0801a7d00873c80020837b010000d0800608212270004e4801e0803901000ab8802a080038fc441f4801c353814000608002ab0e25f0801870536000240800db7002f28803c08008f94948e08056080164f02f31480b2621ed005e2080955d0043a4818c0800ddb00567c805a080003b052f8081da08a924000e25f550001e16765c0004080009708000c14bd44d40060835f5d0004e08014103258000c080baaf007b20802a08002e7080042d009425007806371c00fc076cf400060623180064ce0c7000360807b5f00bdb48026,
  0x65f4400120810d530015b0804603a8e4006c44d144000c0e027400500811a4f000a9c8070080e1430008dc80420669900002083dec10000948012a2b81800dc08007c31c9e90800809d36000360803d2d0015148084084fd400640800611099ce4801a080156b001bd0801e08001b122531c801e0858a3b000118803c0800035080009507a3010168bcb6f001604c647004f41a46b800400800f67059868802c02fff0004c08026150247c88006083468100065480480d467c00920805b3d001a4880540744d0001008003470800455006cf1000e49633c00120800511385bd0805a0804e67000c1c801c080064700fc24801e08000bf0175088014082e343000400800c080063d9413f88064080021d080039700d021008031e26000163f73d4001408001cf21a37c8040080010d1e53c480720802737003c1880240317a000308618400020471680000448f6a80032a4624c00cc,
  0x80630d001680800e022ba400121ff3c0031e08140e900010482e22b3dc0020408045410025b88120155fa8000a08001b733d50c800c080094301fb84801e080068334353080180804adb034f20801406555800be028eb4000202d2a8008e08005bf00ad94806c080004905a744805a080160f0957908032093fa17000014801840ee24002808011a5001104803009093c0024265a64003616e9a8003808000e903c548800c081736b00023080223c6bdc00300800b9920f9dc801e0835500038b800c000060801bef004c6c8022039e70005a08007c900aa9480140801d950126bc808e0800b1101d9e8803c038b8000362ac48c0306a8a8480498081a705000eb88212081770d0001fc802410000351a21748022080002f105828800e080ac630050448042080014b18bc3880240800061080022d33af41001802363000ba08010e7119284801608006d9010a7080120b20d4002c,
  0x1dc04c0006606690002c0e24f80018080bc8f001b688010080114512a1e8800e10ac9c001c08013d9049f5c8008080005905b8f4807e08000a7080017f015239024c08022bd0064d0805a08010870045348012030278009a1692cc01b615895802b45ed410009c08020ef009e98802211ab7c001808002e316d96480360800be96c8b988066080165500474c8026080058101ebc080100326a000780800b89249b1080e00801c8102725080480800c25002b6080ba1c14d4000c0800b03005bc480580800257240414800e087b57d00009880280dccc8001acd585c007013b9840012336300000c08ba9a7000018800c0291900014428c3800300800481015ad88052adc03400e608149050000b8806a07f22400547e1254008004925c001605aab0002408004cf1143d8803604b27c000e08331310005208010080014b3095408014080189d056fd8804c,
  0x43112400147afef400406ba63c005a0804043027810801408000fb00ef688094040c80000808046b10194b0801e08042910034e4801c057d74000e0800e4b0051a08016080de4d00015c800608007c90c0a0880080df6b8002e0800bb7036bc4801804afac002a08004a960a5188012080018502ca54802c2af0ac0058080011908002090174e500360802d9d0040e080242d6a6800205251780028080871f00328880481914d80012068e74000c4e72b4001e080001108000830dd34100740a2d28000a02268c002012323c001008010fd014bec80320800b1121bf808424093e62f00001880fc07d64000de0b0ebc001e08000a3031ae8800c080082122ee10803808006d3c95a40802a03a904002a057218005808026dd08cd7882b4086f0000900351a000100805261001440801a0c4e8c00b208008710107b88002080cf4d00076c80660810f07002518802e,
  0x3aba00178094cb0003849f9c00018080041941cbd0802e08a61d1000084807435366c00820800641443478807a38ca1400b20806ae100f4b08032081c8bb00026c806408023d503f2dc803008000d303e57480503587b40082084e8d70000c08018035e50008c08007cd038498801c08000c710194080ae0d590c01b8080152906436c823808008ef00b19c80ced778680018cef9a8004c08002331f7a6082f0054c4000c0025240008e5a2694007e080094f00d908805c10001150d98d08052722ebc000e05ae90002208000a7080040902fdcd009ebd547000ca08357ad00009c803804b89c001607ff8000120805ae500447c80021bea68005201fa34000cc7c74c004433d38400300800a1f00413c859a0800b5703fc80836635eb7400060812479003cc8800a029d9c003c080085f008bec800c08009773f3e1c8006051af80066,
  0xa957cc04a808002ab00a464807411d28c000608000e901dbc080420803ad50425548040a91dcc00620803209002c68802e080026b164d3c801e04a220007808001bb0178b0803c08039830013988018080448f024ca880023efa8c00100242ac002c0801181089bdc80787ba45c001008003a1006fcc802a0800329006a38801e08040df00498c800c08065a500405c8018652b54003208000ef06b78081b0080118d00b4a081200809ab7008ae082624d12040018082050f0001448122080ea43001238801c080042700e79080783649800086497fe401da17384001b402a5e8000e051f4c003408005095d96fc803c194b8c0020080d31500560c800c080122b013c3c800a01b4b000360808a4900c7bc802a08004ff028050802008001250559d080520800ed12d575480443fba3400ac08037df00c87c801ea60830001808057d300c000800e08d597900004c809c08009234c216c8306,
  0x84b9cb00037c803c03d2040042056158004e08002411e3a64804608000a72442008036080302303957c802a0800529009cc0805a08b7c40018080003509b784807a08005a700a3e88018087db750000f8805808361d5000798801e502f5c00ec0fd2f4003c080650b00aa84805208023090048a8800c717240000208005954435fc8004080166900d02c801808342310002ac8044023bcc005808020a100453c802c01d4a404bc349ec4003c0801ad70a7564802208001b70a2cc08066080451101c0d4808c98e87403522698c8003c0801f9d0012c0804ad128dc00a009d524002408009710b949c806208009f5136220800408001eb008718801a284cd4000a08002b3005d90803e0800e171fbae4804008012fd01e1d4810427cb240028080001f590f6480800800b8d0f53a4807804988c013201bc0800046e7ba0003c01a778001a08016331ce46c8022080048155941082f6,
  0x807877005af0800c0200280024150330002a02c93400a8023ed401083fb45400f808000c587869c81360800d7900834080bc08036f700cdb880ba06356c015a0c4c20020c581158004e1fd7c40028080052f00f36c800208023d5045958803c080204703a4e080ea0812fc006a080055700bda88036032724003c1aa09c000215ca70007802d8200064046c08011a71ed4c00a277e4a000060801c4501863c8020080605f00325480880812e4700020480860497a8001640fe5400320bde18000609dade1000014800a08029690c72188054080294704cf20824c08002a503d278808c19ee3004cc0828553000438800201fc6c0006080fc59000698801e01db9c007c0802f57010f448014231b54001c08067ab00fce480080801c55009adc806a08087a100597080444545380006943a840106080262901ce308086,
  0x8000834e6474800e97cc4800dc09fe40027206265c015a08001a367e73880c208049ab000a9c8022080181d05c820804a39adfc00642b9d0403d2162420001408000ad08000b50594e901602bf4e80044080085d0034d08016141bac0014118afc00160800d0335d510801e3d82940014080199700695c8036044e6000101a44800032080684b0004ac80300800905001c6c80a6080061f0800805003451000c05791800c8b006a800360b98d67000004802802730c010a27053801d408000e90203b085a007a2f000400803167005250802a09cdb6300000c80080800e8f11f00c802416495400d2081e22f0001c0804c37b43800180800119012f18802a3b0c0400080879fff00011c802a1d45c0001c1b2c2800182fb338002a08118fd00075c8008080061f9931648154087b0c10000248024085bf0d0001448002064a00001e080215901ca5c800a,
  0x60c5400140851540022080c6cb001c088092085a0c100002c809c3a5a0c04e617ac2000b4082023700083881fe046c9c001c02e71c001a08000fb02de90802e09ae9c00240801aad00d2b4804e08139bd000ab08054080351d06c588800608002e700e004807e080ef1b000c6080240800065062e088032080858700652c801c080c93d000d74809608009fd003ff0801e0a0d25900000c804808006f100954c805035c30c00a208015290015a0806008001eb012fe080161c2b040002026e7003ae0293bc0454080064100257480920805fbd0002c8801092f808006808001fd21ca4880e2081d755000b4c800661bd6800083f4a68000a0800f7f00161480200806a3d0021d480220aeae00056080576d00215c80640800da37904648090034014007401deac0076152148000e06f9f400583f4134003008007550495e48002080021d006e78805a080317f004ccc8040,
  0x3924c000e3cf1600004074028003e0728bc0016082662f000090800601b81c001a59cc9000ae08005e71f5ecc80400804b6d02c76c80140808b0d00079c8010081da610001d4802a423c18000c0d5f60002a08016db0c1464810e0804be900273080180806b87002700807e0802ff900a914800808030fd0110548084080924100358c804e080013700cd10800a080387100a86c8026080f5db0009b0801e18f5ec0028806f4c004e080e749006f78800629a7740026246d70003c0807151006d5881a2080134306813c864e041b38000ece53cc00220803d1b002b088006080089b01b624802009b71c00b20808d010010088032082387b00023c802a0800683003610803c0800833d1846880640800af307431080360801c8b177d8c801a0801f85022d30807002dc90010a080e52100223480160802195012b10800ea4b37c00040826d29000bc4800e0a5a64b00001080340e63b8005a,
  0x2b2dac004e02c25801560808d2300e2cc81423c433800124b594c009e0801efd0b86b880220d28f4000c0800d130408cc801e1c1ac000620803a4b00711480160800251031f508050021910003c1ae7c80130261258014c089e400226082ebdd0005dc800803aef40040080427d0020f4804867305c000e0801e0b0030588010080029300b268804a1f0a44006603978800e408247ff000d90822202439402b8066e2c002202f2c8000e0803dcf0012bc801009f645d00000c802c6fe4a400046250ec00780814e7500027c806e0c04d00028080007f151a4080500816a0b0018a0801c08010512c17f8804e09bb22b00000c807a1cc438000a0802653046e9c803c0800b9b41634c805a4497d8005008009fd17ba3881f20ff1ac00880f70140006b76c18002c0802329000b6081d4da4c280552029584004c,
  0x800295a3b698805211a3fc003c032a84000e080016100c6b0807201d65400580800c9d00b69482640800241723fcc8006088a280020080009d08004cd0275d9003c8b50b0004e08021c7000fa4802e080654d0104b8805a08085fd005f3480a880a5dc02b434892c01b408006110227f480aec7b018003c080002508000970cdfb10036077bbc000c08115d900012c80140200440012021820000608011451e675480400803cbf0043d48042925230001a080023b01093c801e080025109aa60805eb4816c00080c03efd000004804e7776580084040e10027407483800e60ba98c00660800c6d0034f0804208008dd4c0abc809a0800c9500a81880564b1afc004608085f900798082400333000080080084100220080be027bf4007e0803469000468803808000c7023af880040800aed02b8f08002097acc00ac0d88f4004e08023ef0044e8828408044bd0056308006,
  0x802203143f4080140805441030e18801c12cde0001e08012af0dcd0480120bb800001440ddc80120d1e3d80004080003d335b50815e1c6f3c02320800107013ad084aa080031d099b1c804208200c30001c88074080055d01a77080221f46c4001e08004cdd37df08012c7722c00c00800449026c7c801814f5ec00a20b2ea800080811a950001a8801008354890001f8803808003d701335880822bf944003208008050fd750800c0804505007fd880420802ec3001c7c802208002770085b080f24653dc00e20813c0d00025880622fd92c001e252838014a080092f1dfaf4800c01ed8400ae4df38000d265074c02a60ab91001d208001e708001f30361ed00183954fc001e081d70b00018080d20297e4002a0aa448004e080470f0340d4800608005e77807208002080005906629c801c0800871022d7c80680804b3b00061c802e0800059080008b35e5d900240405f00044,
  0x8008e1001990800608011ab0322fc8022080397d0309c08120080074b105180810e080006708007db0277a5001208001d33ca5c0803e080015d0bc9bc8054080112d00376c800601b5300034080512301e97880bc03e530007c098bc8001e0813d1d0000cc802402ce5c0008170d5c0124a4a02400483c70ec02c6025640015a0800bb700548481380800ab500c06c80360398100038d159c0005e04515c000604b2580020100678000c85cde0000a080029305afe480263e49400010080037103bb2080b0080123100fd4080780866d3900007080183660e0002a01a73400300b8e740118138ffc00180716f4018808112f9000a6c81189fd73401e80801855136e9484bc0802db302139480300ac2bc007e0800827020978800ac1a13c0036461c5800560dc364000408002f903a9ec807408007c93143b4807008062e90008348036,
  0x63daa0001ec46df4009008377b30001d480180800f593920ac804808002090224f4806806bd740004024eac005c089524004c0800241454e6c81380802b8d0637bc80020813af5001808801c08b3ac1000030808a0800029080002f18d56d01c22252b8003288f87400160dd628014c1ebab000880802ba5015360851e4fea34000c082d7ab00013c801e08009f5011ff0802408003ad00dda8807e080b747002cd4801008001fd0363e4800208038210033288024080121f00182080885b4d90003208007130031fc80d208001f706f548802208007d356073c8054080316d03d404800c080799100bb8c800608048f70017e88048b2c4b8002a081191b00204c802c080078b002cbc801008000c70800611016a7d00243814a40032a85a700034080037700dd2880840800b4705d00081223fc0ec01660de7500084080004303ddb880ce6906f40160080268f04aa0c80501904a4013e080023ba799f081b0,
  0x5b9ac001e080035900b5588046080039704d0c4801807f614000608000df08000fb02ffa1002608023ad111694801e29d8d8002a3e9efc005e1557a8000208019ab039184801645e32800080800617026138803406a6e0002606181400520804fff03b850808408144950009788012080082104ebac801aab979000700800511051bd0809802c540001c0e2ab8001404682000160803b9f0065dc80125e9e30000c27b778008a080ce0b0030fc804a0800a214350b0810e03823c014a35fea004c208b08a900002c8240080062300866c805e0805e2b018660800611fa54002a08000e316ff8080623498a4001e114f80004c536688000809ccc8003408003ad0114f0800e0aa894002e0810d350047588024080025113c770801e08234cd0001a4800c0800dc900165c80123fbcb8002036f1a8002a195914002408002bd005294805e,
  0x8000e308001750a07a1001e166be4006201b2e000460801529011fc480260806ff50023c8801c758f7000240802d43004728802c080017f01e3508024145598003007143800a817c848007c05b80000380800f67003d908018080254b00d8208004080010d0316088096080b8390019ec800608001615eec60803cd7e158006208007c974c74c802e0ab288006008e4e8000e082255f0003bc88d0080037700fe84807c0801d1b007aac800e0f8fd800105a23b80006387a44006c06d79400082b465c000a100b300008046c400046080064d0800827003775000608006cd0243a8801208d7a4003212b020001c080005906bf58801821c378001a0495d4005a16dc30002208016690790d480140804997002d5c801815ea740046245e08002c080025f0d9930804608018ad027d8c805088da9402322a03c007e806ce500006,
  0x1ca83400be08059ed007bd881020bfa6c03b68501c800480801e6d00f748829801e3d8001a0674d401260828cbb000148805201d6dc005a0803e0f000a508030b5d190003607e86400200912a0500001c802e0803cf7008ef880960800013080001735eddd0068361364005e0814287000630802c08009c71f94a8805ab8106c001208001c9040420801807b730004c080863f00070880cc0802c0905a9c08024080260b02fd78808605d9ec001e17b2d00004086e1430001088014081666d00080080ac080000d1d28d880a8080349700b868800c0803d730003c080120800139080044f01cddd002a0803d9d001608802c1446d000880547e0024808006a100581080060801a21003764864c08000b501fd3480622c5ee8000a080001f08001af413bed0030080005308001850657b5007e01d658001801a988001e027c24000cc53ba4003208036110063b0806c08043cf007688800c07e2200040,
  0x299b0002402798800704e649800122fa564003c080161301d55c802485bfe400560ad9080030287078003c09081fd000020802a08024fb000e9c8016080028d0287a080aa6cad14010e080061700d9f0812c2decc8000a06b4b400060806c590008588084080050b00735080120811b550045e4801408551e300005c80540804ee9000b14827c081e6d9000164851a08ffffd000030801208005270071f4802001cb04000608003f11d9a208004081dad7000558809608091ed0013bc8018080067902c34c801e0800833093000802a0800f25002904803c053e440032080228700c17081982a2ae0002eada5f40042080006b7bc3c0801e080421f00990c8026084714700008880720805567019574801005cd9c000c0800935227f7c800e042100002e17d144001e09247800320811645000c94800408005cf8eae448060091ea4b00003c800c08002e3005cdc806203e1200036,
  0x8006fd008d188014080615b001bd080300800b1b0036d0807808004c70800823003da1002203722400320d0dc8005808039bf001e788018033bb80024334b9000960800d85038acc8002080038b0800989004461001008008f5613a408006591e64005a08001e7080028101da010008494050004203eaec00ea01ca6803e408044db001d5080040c409800807657780340080823f0019f8808a08063c100030c80f027f6b400122a40b0004a0801c55028054801208006ad1159188046080107904167c80ae0fc0f0004e080042503f3b48014081ed85000124804e0800301253ff0800a08001370bc55c8078045024002046fbbc00420801fe7004558802e080074b244bfc8006080491f000f008026d9831c004202d2b0005897098000c802c0f00430081a8a500063083c8080156500b000801c2b8978006c080011b01ebd080480800a21004560801e0802e37000a8c806e204248000c,
  0x187a480012080262900b1bc801c080254300246c809001c1940006080006103630080020a17ac001c08001f7166e24801e080124122c3688056080606500a024802e20000036fb58080c00b4c0000480816ef10014708104081cf5b0001a8848c080319f000a10821620233400fa0886459000150805a08000d301a58c80300811d4d0033548014080015d0800577016d3d002808005ab0066e4808a080116301fbf080142d4378006a0b64b400540326dc000e0801349082c9080102767b00024781e18001e08000c50800151177cb5001e209cd0006e08007ed023fd480602ea1440016080a17d000f4880060802db307d754804207c338008a05385c016e49e348014628caec001e0ff2e00072147cdc00220afb48020604b01401180919d9100003c817a08182a5000918819408d36d30000208046496a1c0014161ef40070035bd4008c5cbc6c002e,
  0x80da0f00021080186cabc000063a2aec003c080037701ee648018792a44005a08011390039d881040439d0052206a844004e8768b0003c0a8598000434587000301faf70000c08000a71153688032067fcc0022101190007801f7a000180800dbd018db0800c0806415003ca880300cd51800481c3278003c0800f290015308074080095f3b80a880340593a0001e6347f400140800685010d5480162343900012081f555000b1c800808024cb0019dc805e075660000608004a331e2dc801e080006d03b4488044080142f02fbf0802808002c504cd40802a46b054004e1eecd000380e81e000ea080020b038c2481c208022250b4ae8837c5d4350006688e5340008080735b005c448034ceb824005a080fe950049f8808c0add80016680cd84016a0801dd7003ce080dc253ea8002608008531d6bcc802a,
  0x2d5c40012243e70001e08028bd06f84c807208001eb00f030837408055390180288138020b4800e4b60750002e0c02dc001808000890801e4802a0803bb7000ff080d20802813017c6480122a3e58003608006d330eebc80300810c6700030c800c08955c000c08011e702cba4801477408c003608130ff000f58801e112814006a543678006c080266f01875080207cc570004c0801aa7004038805a0800fbb13e264801e035ef8000e295774001e1ca990001008001191724108096080062305bfa4803008007bb00b214807e0256080024080016f08006490196e1003c08005091b406880180800241009258803008016b502f5688012080015b00aadc803008064f900ef04802a08026b3000b4080a80cc210001a0359d400060806427000410800408024d9054e88807ececb7400540819fd300018c806c0800755008b5c805a08018c702a588801e11e1040048080295d076f44801e,
  0x800593012c5c80521ad79800380c6098008e23043c002a080062b002bc880540484b0001e081d27900018c80ec0230ec005e0800ad901a8e080cc083a8a300037882d80820e0d0000c881841977900186080021d0618e482dc081d633001734809608000ad080043f04f92100203bcda0000c1f2248001c0805135018bd0800c0807673000dc880060801597044ebc8020080ecc30018ac80241dfc74001e0598b8004208000a30add34800a080011508cf10802c08000590800685035559000c2de1a0003683c0b4000608de4f100002880a8435218000c08013f9079f40803c080081500ad988016080dbad002cdc85100604d400065e569000c2056efc007235343800300c1b88012009dbb89000008801e0f64e40022080ebed000a38801408027e3000740804ed48c94015c082c7c10001c480cc08003d708381c80a00f3e4c007a0a5520004c2a9a68002a,
  0x29c4840024080002bce3f4c8032b90b400028270c9000fe0802c7700fa9c819608004bd004218812c02e1d0000e2a2bfc0012080103f065e9080d80800b8d014300806a08009eb021dbc801a034af8007001f2a8000256825c004608011f50015a880b4080b449000ea0803c02d76800327671740010080d24700021c8014080794b0035fc807653d0f000200820ad30002308048083ce5d00004080b2080003d08005d1055e25001484907c0028083c34700047483ec01f98404ce0501d0000a08000e508000f16a3cd50030080101f00153c800c08002b300f114800808005c9006634802a839600001c3e5278008cc8c8d000280260a000440a6748009a0358140054065544007a02f0f8001e1ab60c001e02cfb0002a248ffc00100801ab1012984803c04a9dc002a27cdb000080800185080028301bac100040302b8006e,
  0x800d8b0019888094099fc0000c080047f0423a880080a49980022051f9c003608094b500eb688002080785300035c805a080487900037082a63aeb540016089058007a0849063000124805216bea0001e08011a70a674c800601b0a8003258c7e4003c0266ec00400803eff01b96c808a15be0800f208058a30008ec81d20805e850010e081560802e3300f054804e08018f5000ac8802c059a40001208009d9001c0480600800e2100efa481626d10a8019c1cfaa000304b3600002608065e3000334804e0801fd3008a38828c1000005080003b46e001005a04d79c003ec90df0004c456588005c08018d7108380808a3f6e44000608002b3005260803a0800f95039e94805a0808e6300b7a880746fca3001360f6bdc007a080a2bb00037081ce08178070002ec8046080060737a748800635fa2400420802abb0025688320080293f0806a8802808066cd01e798801e,
  0x803a6d0013348048511b340028080f1b700030c803e022fe800241381f0010e09754c009614a3c8006a08002cf00ebd480061514b800140bdec000186f69100018080570100266080842f8258009a082ce6f000534808a080c77f008c708042080786d00042c80a20802209023b68803008000c508001a308d589008c04dff000e2080006b08001850300b505540803d3f019f1c80182c2db400480801003001d0c800408005cb0081fc801a08105d9002b58804008bd419000018815e1483e400100800d690051b480260803901000940801e08000e902c7bc808434612c001008d1bc003608031ff0038d080da0812d0d0000ec8166cd8b10000c09bf30d0000188096080d6310006e4806201d30800640807f790032a081b6083d05700015c801a28250000601d59c00054ce5f4800360a8fdc02da19132801a68c67340048080051b743bfc80160d6d700044,
  0x18de3401660adca000660580ec001e08041ab0014b88002bed80c004c0800337010914803e431900004e0800949107944805a08660fb00019081d8066600011a05a54c000e06673000100800a610038108008085bf01000080803002c1a0003608039ef000ca480123c92f0000a0800943003d74803c0a6b0c00b62552f8004e080260f01adbc8006080345700293080820800c2f00348c807e08036ad011070802c08002ef1c71988066080107306b0e4c01e0801b370129d08072bf3be401a2080ac5b0005b8835408107cb0018c080f6080263b000e4c80f00804d05008214809869145400120501e0003008048cd00e440809a0800c3134389c800808005950178cc800c0b5c5400067c593800a04a4678000e01ace40012052c88001e3106dc007206adc8001c080028300c00080560aa7c401963c02e8012608008f900408c8014,
  0xd3fdc004e082a1190007a88064080009573ce90802c0800eed03b0a8801e081a32d00025c808851633c002a29d258008c46bda000a8038450003c24326800a80ec2b800a6080486d0003cc809675f9f000600800c25001b30801209d972500000c805608017630020c080be043d7c00081fc244005a0800cf78e700080285aa2f0002a08001010867b4806808004cf014f5c80b40802881004d548022bd8be004b2088dc410000bc81aa01a6a80022080040900582c807e080343700124880a808002c500b41880240800649136470804a088dcc008e0bc52000187fd8b0000808007b50089e0802e097d64005a0802c7700c750814408005034451e880240bf2800066832fd4004801a90400063d75c800020942d5d000014800c16eefc0058020184003e4fc250006008198e50002f08060c9eed0015a0d794c0458,
  0x22977c00d8032c0403ba038b20006e0814077000f74804008010e70011dc80565b7d9800180a1d511000008802451692000646b5f38002c0bd1c0001208017c911cdbc81fe0801993092fe0801208003f501c2bc801808003774e8b0c80640802be70106ec823c0802b330108f4801c207b3400020daf9000220808b5d0002c4805002eab4008e438870002a2674a4003c1ec45c0042257b80006620f79c00bc28784c008408002ef9c7444821a08009f74f1d00833e074654009a0fedf000120920040026080021d009760804c08fab47000018801408fa44b00002080e4081878d0001d8802e09cce4009812839c00de0f94f000120800be92d61e4800a080112d3de34880086d1428006a08eb3c0018080060700ba0c800e08001fd02c48880a002908800bc0805c33000eb0857a080019930a35c8012080044f07a9b88002,
  0x805f990007d08084096428003007ccb8006408003f1003fc08054080011505ffe880300c26b80030080153705e3f880180466c80018080015129959880cc080d26100312080b40840c0f00019880ec0800a613a61e08004080075500b2f881160fc9a40012185b880016082956100083480300800bb900caa4800608111fd00363080d808189b3000f0080f0080070901da6083ec0801445002c088012027b740016410328003c080106900678080240263b8004408031a9001750808228e2dc002c86189c001c08002d70168b4807a4dd4a800d801aa3800840255d00004028128004232aec40008080048b23bc6480400cbc1c008408005c905f25c801408a4fef0000948072080035901c040807c25795801ac3fe8f0002816ba2000440808dd3000268811808121db00391881327fb144003004dc7c005014e10c00a823a8fc0058,
  0x8035bf004104808a08010f1052ad0800ca19cb800121854fc006e08710690000c88022080157d018834804208001c90087f080120b7684002409bbec00f0086dc370001d48032080010d080013d02db8100060800757044f848022516a50001a08013c3001fcc803408015c100779480121ba350003008010a300e2b0803c080f60b004bd88018082a0f7000588806e11cb24012c02076402f808038c9002ebc804208028c102e140808604f69c004c021b940068076184002e270f3000720e9f64003ed6fe10001c08000ef0c65288074080dc93000310802e0802d4d076284812008014e700c024808c080026900e2ac81780800125080025102af250054d4a654009c0f825c005c0a0c1c003c302bcc000a04be88000e08016d900124c80246f47440066081f35d0003f880a808011c5040b288342762d4c01e0081ed970007ac80460800c6107dda8800e08271490004cc8066,
  0x2c69c00105daf2c0002080c5d7000b18800a81efac011a087631b0000c0800c080048100ee38800e13034c000a0801fbb01ed688002080bd1d00472c807208002ab0114108010080035f0b1d50806c08002e738ea88802c08050e3001340801208003fd07bf5c80de6f86e0003c03c6980094798240006808001cf02497080a60800cf1089274801808048cd00063c8062099c10007e0803ad5001ebc8090b81e6c008e080010f108a68839601d43c039808075bb01843c80123d385800360829a37000074804008009c700678c803609f2a000a20800d2d07002c800608035a10004b0808c080446f00318880a80609b800640766e00018a88f70002a086ba7900006c8008124cf4001608001c1010560803808022e5086a1080a02fba70009e080036d4505a4800c0818d690015f481020800773003568873e08820400060cccb000600cd8b0001208001eb08002c50257850064,
  0x8000654d52608002ac1a7c00e8180001311cea48074208e4c00dc080011905391c803008000df0609fc86da84d9280006206b940034080015105a924805c08025ab008e7c8030704f2c014e18d650002434d4d800180896f530000a8800608002e77ae554800808001011df8c4800ad87ed8002a08009850017ac80020a22053000010805a0ed4240064080170f0323f4800865f0540030080079f0155d48018a52cfc00160d19b8006208004b15a016c80b2080622700f7808026080394d0017a4800408022f700255c800808005fb004aec814208004cf016ed8810e082b6850004bc827808030a900241481e408baca3000054814c02047c00a2710218021a5cf10c001801ddcc0042080008b04bf008032080545f014cbc80125358380028080575f01e1c8801e04112400504684240004474c9c0014306794000c0800e3b13714c80603a9e04000c,
  0x1166f4002c0a3cc40066080136901a3d8803c080005924266080720db0bc00d808027c5004984805a815a38001205b0fc00280801e6d000bc480660801d23000ca8804a0803847012b44800603c028003c080035b00c580808a097574001808182710006c4806608017410455f0803a08a7bc00d40800f591114848010080474b000c6c8032081e3d7000f5080280800097027d8080d212366c0036a1d81000080417a000a608894110000e4803614d0180042080fb1b000edc804208000fb0800269010aa100683f9e300072d945e4007008006d936deb482240800fa103e95c833408083ed0019a481ac22b7e400de0800e71027ae880ba3a9934009008015250c58f480460812235000138816408004e1aba82080100801ecb000e4080b40824e51000408801208002c50da40c80083857d4001c0804f6d00270c801a0801bef000dd880100516a8001226d00c000e2b7a58001c,
  0x8003d101bf14800403939c00ce08005b31a8c10805203d3740012080038fb2e7988036080003d50250c806e13ae4000480532100154080006b0368b8805408001af012420805c08978800580665e8011a080040901ca34836e2082b8002a11fd64002808113ef001554801208083e70049e0809c0800be90021d8801a0f92cc00d2b153f00072080010f1e16ac80b28213e8014c080b0fb0022d0807817a440000a080011b08001af01484500362799c0024874bf70003008007b5006770801c08021e5016728805011f858000c6ab6200280a47ae001b0080032b0e0400800c080795d002658800e08038990014ec800a0962301000018801405afd000a0b6ae10001e128d3c007e88e0d8008a06ff6c0008082c3e300026c80300c1474001839193c004c081dc510000e4810e0800511046890801e0658bc004208009070081f0841a,
  0x8036af000c58804608006c50c975c808a03ab4800420805f77026b2c802c0801b3100cefc8040080cc8b0009fc8056090dfd70000108010a5b550009608013df2879ac8012078180001a08015970b833c801004cecc006853ed0c00dc0800377082fec8150087ba0d00018c8134061b8c00245ba8dc02ee082ee850001d8803408129d300069080260800ffd0d61d48022084180002607d384000cd0449400060562f00054928748001624681c0032083b73d0000588010048738000c134760003008001150558c0804e0800e170fdfa480b404938c005c0800edb003fac82460480e8033c39b480003c080019908002cf009a890054080db430011e080405264a000180800067080020b026cd1002a20b56c001e08003293613e08096080504700588c8014080b9401c00800eb1002d848006080035f08004490165c100420a7c25d00000c804408057e500590c800a080571300b5208056,
  0x376e000180800bcb0738f080120805b2500705c802a424638000810aa98004c080555101533080741e2b2800044bbe2000180807255001170803008053fb0004b0804e08021af0e35d480a40852b970000ac803a080069d011b988030080022300d06880320373e4003404a5740098138e0c00d00802c81000b048242081b6eb0002d881380e7b08009a04913400c208005d100637084424cdab4005607c1e000040831f3700004880380801ad7000b38801c080052f08008dd002e5100060845d6100006c805c07664c0016081593b000540801208056390005dc8062047de80016084c7e90000b480200806bdb003ddc80101f533c00020800239035048805202cfac008c08109db003cac801c08022910017ac823c082aedd000ae48070061b6c0038019b7c000a0800bdd54580881d00800683005d68800608002c5061d8c828201a0d8016608000a303a944800c080526d001ee48026,
  0x1a35c0082196f20000c07b8b8003e080433300038c80465d1d4000085f8b1000160835b21000504800c03e604004a0800869001ca88006056ccc00cc02d3bc00040800a6f10224c80b0d26c4c000608004190649c080b22d09fc00260800aed006ef08058032b200056080017b080d34809a08075d900030084281687f000b408041b700065881a295f9ac02520801f970089a080720800049057fcc800c08036110026348002026f60000a0800f31092cc48002080cb9f0055d880940804205004e60806207bebc001c03a4ac00740258040004098b68900000c803c08031270004d480020257d800120803d19000acc8004193404004265ccb8001813e258010a0801aad049334809c0821bb3000bec801e03e5700270080006d04e97080f608172b7000194836024cb0c01b012113c0030085bb4700025c80240d0514002e,
  0x6e89e4005208006650039f0800608080c9004584800e52a0d8003a0825d7b00012c8014075fbc003a0813e9b000468808ca2ad800340100001d079e00800c058608002a13bedc0018080878f01140c8074488cb4006408018ad26004c8036080004308000830935290048c9439800200faa08005808004ff003318801836bcb8001e0801e8900e03480428f0778003e115874021461eaec00e40801d8904a27480320804e4f009188808e085b3390000cc800632ffa0000e88df8400060801a11068d58801808043bd00f3088076c30324000603c090008c034d4800a0434778002a034b840078080157f08fd54804a0329e0003c04c80800f6b328c40118080019989d83482163ff7e0017645bc2c03ac1b549c004a082f447000688801c0808c990002d0802a9cdbcc00260807d59000af0802a262714009c,
  0x80017f0183e480780844df50001a4805417427c00380801f97005924805802534400ea08072950001f882cc08010690427a08178080015dc8607080300800c0b00381081040808c53001f48817e32afe400060801d5300fb408050080511100cb20802208053f5017f6480ae080047f2a3300805a0802e3f00798c80740818f050001dc806c0c9e0c00841a0d4400180b72ee9000004804650adf8001e08007bb02a83480aa0968f8002a080164501520c82ee08009f702cfd8808201c674000c0809a250003e4807894deec002008019a9005a44802408003370216ec82e20bd770005a89773c000a080a469000858808c1861f0000404861800e42c1f000066be2edc007e080014b01dfb8804808095810038b8801208013ed002874802408019fd000984803608004cd08cf70800c0812b57000258804e0803afd003834802a080337f026ef88032080486d02209c800ccc2b4c002e01f410003e,
  0x801f49003348801a080052f002eac802e080016f02593880080bc2a8000c080010fc28cc0801e08020a100334c80187986c4005e0800653003b288024080a993004d7080380800b89005f60807608017b900150c80bc5fdb9c001c08012c100152480a20801ee300618080c0080059f029a00809cb6e7b80188d17ab8003005d53800420804b4900aaec803c048a04007e04696000221777ec0186080094900873082300800133136ed0824402941800300803c53000fd880da01bf1c0016080013d00c6d88014080186700d9c08030154460004e1d72cc00a008002772665d4800608006bb00a1e8801801d14800500800409018ef881a40820c8f0009e080a208085e100026c808a335bd8000408004c72790008060080029500ef40803e6156d4001c2dbd3c004a4e6c380064081ba5100021080200800b1b12a7b08078080003d05cc008090cbfc200084080e95f0004d8800a,
  0x8000610800133798ab1006c0809c350001f880ba0801cc90014c4801ac54e500012080228702d55c808222fa2800140dda20000a4dd204002c08004fd004a0c803a274d4000fe08586400780811d770001fc83d8080178d003fa4802e3a7a4801940878da90000208042080599900032c8030080006106148c80580847fd500021c803e080017f08005ab01af5100ac08004cf012288808c0800e570084e0806cd693a80024a2140000a0080024100d8c0800c08000fb028cf8801e0800265028a648012080139d120af880240800641007e008092080b4dd00a85c8018125e04001202d80800caa6ab5c019e08201550002e880180800a63010ae8846a16a3bc0052a5bb50001208006fb0030e481320ae4f8000208006d908e4a480280816a230002948012bd525000360800dd305fff4801208017410fac808032083a6f3000064801208007cf4b01e8800c08005e700cda080b40803ae1002ff880f00233480250,
  0x81e34f00015880486c8618001c080042500a4d080240811e990000d8811c080002f1935b080dc0801ec1170e98810e0bc6dc016e080cd5b002a6082b2080cc0d00249c80b4081d699001164820a21da400078064410004a0801da50b4b24800a0800cb301429880320806ff5002e3480ae306968003c3a98700010035b5000140c40480004023ee0003808001f30f8330806008002a508002f5022791001e08002b300e1dc8018059fa40088ad78ac009e068068003c086c16d0001c0800c5632b800222c3c3400bc080134908255c8160080064d23937c81e8080134f00448c80704dcb74004a10dbb80034080025700f7808018080285b0006f080960779940044080017508001c101111d01c038ac0c00b6048fb0018422ada800a802608800ce04873400240805c4700071c801e67d6a8000c082cccf0000e0802a080092f05d3c48004043584002a,
  0xcbd14800062232740058190074006608005d10a0410805c08004c7032ee8806a0800397016c2c806e08075a10008a881180800269010b7880660803c6b0156e4806608013ed01cda080c6022074000e0552e8002273fd1c000208117ef00023080d008046e50017d080680d5dc000d803ca700084081643f0000c8825808026ef001b58806408000290ac8f0848608019a9001df4800c080072701622480200801565076b1480e208007130203888038081895b0000e880420b057c00520881d51000030804e591d5c002a08000c10233a0806c202f38001e1061ac0008823a6c00041623b400bc0800f17001c3480d00b0154003e08003d1004ba08016080010156c3948014105b5c021c0e8bbc000610000e95d81c880404e3678003808018770013a880220c216c003034fc74004a08008bf007060800a02c6ac001e704730007e18cc84003e,
  0x808ff90073508026d9f04c00660805cc9000a2880160a6434008c0800fa7003524816608004250442c883ae081474039009e2a401280802b6d00b0a4800a08022870083b8807a01e1b4006a1000017080006d0d6c21003e1837c4005a507ad00004080f4210008288044048920000c1f9448001e11f9bc003c1f8dcc00280e7894003608000e9d161d8801a08000711fea4c8010080025107d3348068080f8cb00011c804e081e97300050880706a50a800aa080d3b10003c480640800305255dec8032d513e80036d3747c002208009ef001e188044080045d2c5d8087bc058d6800120d547c00180a3dbc006a0801613074a608002080051b0a6324800c08014bd004814805808003fb00585c800878f7fc004802b3cc000a080019902e86080481843500078080048b019fe080de1b50340026dc0cb800280847093000048804e0d2654004a,
  0x80b6ef0008c880780964b802b81139f800542830600034b0d498009eab5eac007e081fce700008080760fdd4c006008017cb03840c809209196fb000010807c0801b2500a0688014080179b000bb08016254ff4002603e15800181448d8008e098dc3100000c80da080016700d328802a080a0990003148082080125f0393c081d0080332504d660806a08059db01815c803001edec0002085be8f0000388012187e2c0010080028312ff6c80c0080008b08000970427d5010e0800d2b001ab8800e02cc0c009608f12a1000040806c050d680010083d7d10001f882400800a6f167748802c0c7c3000f617257401fe2abf7801200d56280048027868004208002690de31480160806607022cf880303b00880048069108012c0800b9b01ee40800c0800a3d03a998805608000ef08001a301787d0022d07268000e080955d00031c8006080041b004ed0800408001e7426bb8800c,
  0x800059196fc0803a039c2400660cbd000038080325d00b1508040080591b00a950800c0743b8003c080637d00048080120c3abc00c00806aa300489c80440803b21001ebc8010080136d0b567480f00810df500410483c60801edd0060a8812815a4780046a7b1c4000e2e8e90002e0815cb9000384800203feb00024,
]

theorem S0 : RSFrame.seg 52065499000000 52065499997732 0x410400000110501155000114541400454410454451145155051051551414411514504555555155551455555451455455515555455551551455450555545451555555551415515551450445551551555551551455455555555455555551555555555551455155551455555551551551555555555555551451555451554551551555551555455455515555555551455555455455551555551455554551455555455555555555555555455555455555555555451555555451551551555545555555455555555555451451455555455555551455555551554551455555451555555555555451551551555555551055555555515555555554555555451555555555551455555555451555555551451555555455555555555555555555551555555555455555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555551555555555555555551555555555554555555555555554555555455555555555555555555555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065498991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52065499000000 52065500000000 52065499997732 0x410400000110501155000114541400454410454451145155051051551414411514504555555155551455555451455455515555455551551455450555545451555555551415515551450445551551555551551455455555555455555551555555555551455155551455555551551551555555555555551451555451554551551555551555455455515555555551455555455455551555551455554551455555455555555555555555455555455555555555451555555451551551555545555555455555555555451451455555455555551455555551554551455555451555555555555451551551555555551055555555515555555554555555451555555555551455555555451555555551451555555455555555555555555555551555555555455555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555551555555555555555551555555555554555555555555554555555455555555555555555555555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065499 * 1000000 ≤ n → n < 52065500 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065499000000 52065498991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065499 <= b) (hhi : b < 52065500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065499 52065500 RSData.cov b hb hlo hhi
