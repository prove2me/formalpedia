-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999798
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:59:27.519903+00:00
-- url     : https://prove2.me/submissions/43b6b358-7fd1-4b90-8333-4f060a9f0137

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999798. Every even n in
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
  0x5caddc000cd7d2d4003418f60c000e080d321000a18809008003b902292880061de2ec00100242c400e6655c4002f4080061101dee881440bb4f0001008001f3268770803c0800c311117c88050024068000c0802ff500ec80801c0bcb38001e0805cd7002904800e1c7cb000104e0750001802c520000608002a501971c801e083f8f30000788018080004906a93880ba082874700012c80c808183d90001f48156080e6bd003b0880280800f0d00d3f88038083e04500018880640805a9d0179108056237484006c03fc94000a080421f0138d8805a0800b8d00240c8042717de0005608a3db700001c8004325b9c00241171bc0006080dd7d0070088018cabe2800260bea9c000a0a0d88004e0800013080033b0c0e05003e0800503004c1080840800a7f0030f8802251dd4c00de080015d08002b301d9e900321252b40046080003d0459488026080d67b004234961a,
  0x8027a700187c80243fe27c001008045d90073d4801e0665b80018643f08002a08006792e557c8054037134001208005cf007128801e10830c0042103188005a99d95c00500f0d04003c03d6cc00540cba7400ee0345a805be363864000e080011508001d30ac041003008dee0002808006a300e3708014462778004e06d63c000408f973f000054803601f90800f6586b6c027c0583a40002180b30000a0801a5100feac802008001670316048012080d2fd0031e8801c0807f6d002940800e0ba1fc00420800cf7053660805402e08800540800c91069cb0802e0809ac3003b1c802408017ff000ce4803099176400320314d8001e08858190000c4803408008ad001a7c801408157190022c4801e0eaa60001e0800f4d00986c80960801aab02852880e8080a82b000228817c08027b9000e90808e17ab7c021855e0c40078,
  0x8eceac005e4c6410006e08051230044148018080033779c1cc80e22fe50000e433f408001208009d94bfd5c80cc0e8674001a0803c4f0089a8800420c1c0001a0800a390146cc8022080127d473598809643df0400cccf5874002008024df000e24816c080020908002ab022d0501d00831f40246080148d13a74081480802e7f03fb70803caa7bb800386fd11800948984a00098897eb0007228793c001e08036310004f0806a080326b003d5c80300819dd7000774802a080093500a30880080800e350143f8811408006d9008090805e08035d5003324804e080049d005f28806c08be60011c0800355c57f0880b219d124001418f22c0052080006116c578800c01caa0001203afa402422a9ce800ae03c0bc043e08013450091a080902839c000b2083f03d00009c800c080a9390001bc80d87cc2fc0002080074b004730804c09cb1f1000018800e,
  0x8072fd000248803631a42c0042080b53f000ae88006534fbc001e1725a0000a08011fb06390c8062081897d0003b880480287f8004608001cf0c167480360381c0001215a4c400140800dd5628174801208004c7056450803a08024cb104e5c814627053001aa080296f02191c8294081efdf00060480180c58a7f0000048010855c3c00720af0e000060800fd900855c803e08000f1cb8d4880106f6d3800068be9b40006080006b0800151021de1002a08007610fb60480782c36f40030024a2c001e08000950313808018080d2110006f0801402bbf80094080007153a90080140808f2d00051881b60abf2c00de0802da90030b080de406984049219b8900058150d20001208011d1001c5c806e0800b930074e0800a02abac003010000830800089039a15003608014b7001d40800c0800551004248802c080102b002ef080280807be901848080500803e23000c2080160673a40014,
  0x80055d00de848012080010103d6808030058ce000a208016af001b6c800c080093508457c8092657e6000040805dc10005e8802a8dcb7c000e08003470081b8801808005ab0cf2f8801608003f1031adc804208109c9000348800c08012df001050805a101e5c0026080131901c070803ac681fc00980800ffb064ba481020e85b80202080011b0800293047c950002080065b7cd780863a25680c000c08000610800355158d6d00c2403f900022080352d00711c8038080058f004ba480060801ef7007f30801c079008002008004451b9ce88022080a4ad0007a4804e071fb800060805d1700450c800611c040001408009a900a478802808000c76b8d28801e080671f00d38c806e0804751000a708036c9d70c000ca43bac003a080122b000c78804a0800823004dd480060817e4f0000e880242523b0001c0a7298000c01c680002c0840be90005a880100800c2f005aa88338048f380024080062301bcd0803c,
  0x802ba3086f2080a8080377f031f9081b608013ff03828483780804937000b5c804c08000a30fb2a480304e5b8c004408128cb0000dc801e08ac91f000028800c04c160001c10000e905c418805c0801d75004ed081b608003d7006bbc801804e61401360803835061338800e080ba2b0002fc8082a6b858001e1e6a4400600a5534001e0822c43000090801e08699400300801387000d8c80242c26d400420994c8006e08010e7008b0482020846ee50002b881564d8974015c447abc0020080a0c90007e4805202a3c0001a0802cb70039dc802a08053b902aff880ae0f8e5400220814183003558803604542c00121036c80014088a9730000a0804608000d302cfc4806808006d30031e48004080b28b00249c8020080052907fea481bc01a6cc045c08012313d0cac81740a064c01560b3e26d00000880300207680094080113901a13080360809a57007b248006080022d08002ab012319002a,
  0x8002410800469007f0d001c08002a50113dc806608017ff00b76080660802da900f6e4801a080036d00a96080b8081415b0009f0800e08001e7011084806660d71803be082b8e300041480908949fc00b6c620c000fab2ac1c01ac0839c6100004c801e0c060800580807bef00a668803e08016b50cab7c80480d77f40010080115f006aa4801e081e7ed0001e080120c318c006808043f1003c34802a16c89800728a241c0064092ebc00f0aa78c400e6080009509d280801e0514c4007208111d30000e08268080a52900111080180800a3d181f20851203bac4007008002ef008154800c0800611497bd480066d71a8001414f870004606840c008a0802b69017df0803e0800599016ea4800c0803991003f648060278cfc00ac20088c010e08001b1052e1880488937d800020801d95082b94800a08002ab080055d009f0100560803995018ed4802ad0280000768140d4013a,
  0x8001bb029adc801e0800ae5128ab08046134f4c00421aece0002a08001611f7afc80121daca8000c080002f0ad7f0801e05f33400080655fc0004081a857000594800c08000b502e974801e083b7bf0000a8801228326c006003de6c005c08081a70002e481800453c400720267e80028092ef8002a1c91ac000ca576a4008c08175a3001c1c803401ecb4003804450c004e080a76b000a6080be034e84003e2b26b8000a08000710942b4805421a8e4003608000bf080013d347b8100d808005150c405085a0086a2fb000030801e08130cf0029c4807208016931a2290800e084844b00041c8012029950001201db04002206e0580020080565f004fa882a40800ef9001a408020080403f00ac0080480a2b3c7000010801c08c68800121402bc002a0b97c000560841ce300005c8006085b8c5000148806c51e81000a808003a115a72080de,
  0x6d614008c08f03290000648004080399b003e4c80140802e97002eac80786ff164003a08000ad080014b0683410170080006b0800097d836a1019e0819e7d0000ac804c0801a69005e7480180803979000c8480b008009770722a48034175d940042338eb00074080016f2ea9a880e408007eb91d96083c08ff6200228097430000404f6980020080066502b8b8806408007b500b40080180808927003c90803808085870080208004432f78004e080122b01319480063a92f00018080011b01de8080e40801849031e48804e03006c00180800a9300e994801a0806c9b01a008808808002c506154880362b8b7c00024bab68005e8612ac0024080050b383c04802c80d0bc00ee0804229001b008060594cc000ec080044f0459f88024080e455000aa080648e0c3800a247556c0026dd29580660080050b042968800656e90400660807e01000550800c5b40080030144f880066,
  0x80013314302c802a31ed3000760801343001aac8042080608500cea0802c080188f1055d8805208077ef001044801e810d98000e081aaad00016c80720800551009b0880e40dcfa0004008007e100a02080720800d87027444c0600208bc009c080005308002810413ad011ca147c4005e0801b2f0012308398091b4d700002080060862b6100011c800a05fd000036081a5af0006848084080130d00308482be08002510a14308098083a5cd000560805e6d78d400201000011a126c480363b08d800120800d4f6ac1148034080c307003f9c807e080064d177c30800201bd84002a08018350019188030d3c9280030080010d08007db00f899003c085ae270000a0801608009e302a984804808002bd08003cb0086ad003604180801e208011ab000f6481cca5738c02160841e7b00033080140e67b8001e02a604009c0486ac000a14fa00001e080dd6f002f9480269eae4800340812fc1001770806c08007c3038da88066,
  0x843c87000288802608003c702d9f4803c08eaa4002e080048b04ccc88042080bfe3008904800ea74f580046081a0ad00011484d408de99d0000248014080035b00592c80242e1e040078152e6c0018041fcc0006030098007801eb18001c0803991006ba08002a141cc00a20800679019dd8811406ab5002983415800066053f4c006008003e5027aec80482d5b8c004e01c9f800080800d7901ff78804c08247010001208008a25a5000280cdec00020127580008a9ad90c00300810aff00062c80301975ac002440c92400120e6740000a08a452700002480140809e3300915481ce03ef1801360e41a401e810f6540256080006508001eb415c8101b8703ff0000a26684400180280bc00060800a571a7fc08012080bcd100203480744c369c004e0337b80030078118001808932410000588012,
  0x8005d505ad74801a08381a70001b8803a0800de500ce4c82cc080001d1b389c823e15ae9000020803fd30155a480180806fbf00554c8006080d46900541080180808819000c40800608008232f7434801608008150527b8808408009a903f18080420805c0b0051cc801e112ec0012684edcc013e6ca488002002fc08005e08005297be3948020080187703d75c800a0ab3d800bc08025e100463081fe080a6cd0002b480a6047208007475710000362aa0fc00780cd02a500000480420800337014d20801608153e50001bc8008023e9c003408001a303bb2c806c080219501854c800e06230800f40807db700ac20810808021a10c5c7081e8080187d008840810c08003c7004e18816402cde0006a74bbfc00de656e5002820804e9b025e6c80180a9b15f00000c8006084439b0001b08056080247900fd348036081c0790006e8800608084ef000c44806c080184d017eb4802a0800035178cc0808e0802ccf0144e48066,
  0x80077902171c801e08005cb01fee0804e0673f4007201c460004c08009c7001f68819a080737f01b1348208080305b02619c802a02787000060801079008db4801436b7340064231b64008c080025108002a50195950022080006b08000df05c17900600800305157938810e12b70c0084088742100003c808452ed2c003e310bb0009c08118c70002a88048080835d0031a88010082789b0003a8833003355800146908000060080943f0015408004080006718e4d8802c0805c7d0013a080400800ab5031fe080f203e44c03240801ca30012f480242e9d2400880800d0f0133bc801e08000c1015ea0800e0de1940094c4e864021208057b5002278800c080475d008da080120805d5b0015ec80120800095020ff8801c0802a6b0019e080028cef2400a20800335027068801608c0c400ec080166d031b8c80820803f5900ed3080960801319046b5480366bad080030080556f002f288050084323b00014882e6,
  0x80b0690033d4800c0821775001234807c08001af08001e70b26d500cc085fe990000e480200800053079d9c807001d2ec0048080007f08000b303a8e5001e0800985017f58802c0800949004e40802e081de4b000144801e91e9780024080060700bd60804e01d19c00060801bef005b08809008017b900f3a8802a08077cf0199748026037ad80028080004908000670bbf6900180816f9f002e9880440823afd000cd080760800ad90060fc802a080018dced6f0802a0800ddb0018cc80326cb55800460804799000b1c80381ec284004c080c5fb0007148092080fb2f00014081ea08000ad08b61480620641d802620210e4002a08022e50087f0807a0908140010086e7b300006c809004cfbc001a29dcf800060807fcd0005fc804c081ed850000b4800208343f300010080481465d000d636374402ea0800bdd00bc90807658c6d4011643f328005e141bf4001208017e90156188008080259f00485880362cb7240030,
  0x801231002688800208061930024348018088dd0700002c800a024c60000ed65dfc01488ae2ec000e03df88002406c2f000a20800fad0041bc80b404961c01200801fd300170c82700818f7300223c807e44d9c803cc0400f000521296e40026080099b92c9c0802e08000ef19239c800c080011508001b711b5fd011a7fef48001e082388b00015c800608000359403b08024080014b080032b06caf9004e09f53400020859b09000058808808058ff0004388048b69fe80006080004309f96c80183d6bcc0056165020001e0c2384000c080823300251c800a5ae9e8000c08018b90029a0803003c00000304c1a60001e080089b01e59480fe0b2ec80088080501d00b2c880240862b0003202f5cc029a7136f80396080fcb500086c802a080038b01d0d880ac0802afb00f7e08030280000308000536e4ec1014a9b59ec0018080057701b4bc804452bf7c0024,
  0x12f69000183131a00006080157d001ecc8036080016f012678808c040250007208517fd0000d48052175e4800240990c0003e0806e75005194806c08003cb07777c8028ba2afc002a09d93800064d631c01b208070a500041881060800083080017f15c45d035608000f108004fd02fce10124081c06d0006188018080044301462880180803b7101efd8803c08041330073808074081170d001f8880880800cc701fc9880305c7eb8003208018b300a5ec800610faa800a6080061f09135c80140d7a14003a080023b0095d0802a080e203002544803e03c800003a080246b009a74838c08023f3006c148054080013d080044500e975002a04f558007814a608004e08011fb0067dc8024093914006401cbcc046e626400009c0801d87006558802a62774400cc0801d410011dc804a31c4680040080019101465880306a2318002c0d3cf000060807e71000e748076cfec280018,
  0x80052f0918b080a208003730061e4803a082427b0008b88054690d50000808043070074e0805a13040c00d62c94000006080351d006b1c800c0856099000144804e2736c0006c0803d79002808838a12e07c0416235528005808149db0002b8805c039940001608001e70174cc805c0802b6d011a5c800a441c480060c73878002a080534100044480f2235c9000300800f5b019f90801c080b1730052f88066080241701f5b4802a080002908aac8802c065e400016080226700d1c4801e0802f41008958802c08000b508001bb2ced01008808002a50199b08020059b7000d0080a5430017708014528de8001808036e3000d5880120800de50188a480dcc69e94041c05ff5c02220800c5b0132e080640810dff000e88818e08060e9002d04807e0826ab90000808006080012508002090678f500663e9cd8003002721800040678c000360fba6c002a058980000c080017b0570d8800c,
  0xa1b884003c0e1504002a01fa400302218aa40030033f14009a080245f009a6881e208451c700007c800a08573a1000030801201bf8400661756e0000e67fe4c005403a5c4002e21fcc00018c5df3001e00800d3f090bd082640c508800600f1ab8000e0803ca7012cf4803608003e501e440800c08002b3005438804816d648000c080094d05eb8080280802063003e10801e0da24400a408990c000422b3540038080061703abdc806601cc28004608004070088a4802608002e706047080b808c5723000060821e080143b0099c4820808043e700621c807e08007d339b0e88002081131700089c800c080016f00b45c80600800f671103b480ae08003b304c3a080c40fb298001e0802e1903c2948014263554005a080095f5974008034080022d00de7880260268f400820800e75004b7880201b6cb80060235f18001609eebc0026,
  0x801499016c14801e080115f00c0d881bc080d7db003e408078080007f098310803e1af55400904c31ec014e08004a908005f3008989014408000fb08001a50f5a31023a03e75400320d0918003034fe6800b408018710cac10807c080095f028c3880080800a750202788084080214f0862a080120cde3e5000004803a7089d8002608006b900a18c803c328ab4001e20f0380018122038033c0800cb30ba860804e7210040046038f58002a090f9c0012080010f0800805014401000c6be248008a080100f023c4c80840800bfb0014dc80aa0801a05001a6880ea080289f000bfc835a08007611d62f0809408016bd015888800e0802ccb0009bc800a208218007408001852adeb0803601c18c001008123d90001a4800ea061d8001c05acf0003008184490004b080a21bb9ac001208008a5832548803008008c31e0df8804808006b900dea8800c5376000024125ec800860805a3b00038c8010,
  0x26050006435a348029614134c00280800fb500c33c808080de4400160817585001e0080a40f1be800b208307f10001748038080006708000970de2e50004071904005c0c4fdc009a080019908001a30209110038080011b98f98080063544cc003c047734001e216740003c08003052291d88028080b4dd0065b8800208067e5006b9c80a208011fb0b96f0801039f7b0002c574fa8002827556800d804e31800d480cb1003ea08718390000c482e23b519800660820063000d3c801c0388a4003033b3dc003263443000342856480096110de4001a2e7a5800961ff59400360b467000a80800df33072808058080006b073e30801a1a519c0028d3c65c000e0800a7b039590800412bfb8001203c5dc000c2910fc00300800eef021804805ab72f28000c219cc0000608036590004d48060,
  0x1a3d6000e41352b80078034698001e08004ff0edc9c801e08000e905997080480804c0f0074a0806208106510035fc81f25c600802e608004b10781a4808c0803983000d848040082a1970001bc8024044cdc0018038b5c0006080013d270e70801208013811a5c2c8006299d600140c0f220001808118130017b08018020fc0008232cf64003c21c2dc00840800ac1001c74802411aef4002c0810b5b0032bc801e0800061060be0813008001a500f480812608004490911dc8026081f34b0002f880220801b23038db4806e0adedb3000008800a2588dc004a0800b03092ce08070080022d0d674082469f885c013e08000170d441880c608096350109ec826408010f3010be4803eb58e68000c6643f0002e080052f05f9c4801408002c500a60480fc08003df1ebffc80240806e3300039480660806c8f000dc0801e08bd419000014801c0800b2900714c800201e6b8004808009850ca1a88024,
  0x800f5900114c806e08007b551246881740800641116750803a08069b30112a4802c0b389c006408225bb0001d4808a2ef7e802dc0918597000030818c51a0c800aa0801d69003bb4800c37d78c0004035ff40050080a897005cfc80041a17a4006603db30006c080097702548882b808c8b3f000018805a295f5c004293a8f000ae07b51c000608018771ac3b880027d564c003c61ff24000a08016f7000a98801428667000060802be702101c802aa4b0f0007815fe00002a080026b04b59c801e0df85000a80d052000361949a400a8043d740186021d4801f2083224f00035c81a808325df000054801208001190b100080a208008bd00204c801a080048b8b733881260db45400d808060ad00295480de0800f67026950803c080035f0050a880240808fb3006850800408001337f204880021dbd140006095190f0000288090080154901eaa8801c,
  0x8032a7037d208346080007104bdec80b0020524005a08061090121c0805a080aee30050548012cfb19802a60803dbb00053c804e08001b708004a9018b8100880800dbd0101108012080004f6d52c4800602f7c000b008096fd000b60801c0801393001c388044080038b008de08070080010f0759c0800c080e5a50006d880300a8a08000c0800d000301555b000420807fcf005ea4823c18266c01800e9fec01da32a620004604659c001830221400260800c410773a88016089d96900006c805608001990f76408022080546d00105c80020687e80010080c2a70056b8800e192afc001c0f798c006c0499bc00ae0800f0d0021f0806e0802195088274801c0a9d7c01dc089d4400100802ba500bf94803608000b3021018800c0800067040ce0802a08003010097448060080a5a7005fc480b4090e7c003208002e3016280809c9394b800240fdc00005e0539ac0018,
  0x801619085a40814a0800827057ce480f608000a7080017b097d410170a124e000a2286bd40024034d3c00040800059080006d05b4ad00620803b3900053880d0080001f08000350dba39002c080681701543080ee08004a388239c821008032150017348014080268f0008fc802a0803bb900c038809c0e21600084080bbcf000b68802a0eb624004808035ef01069c801c279d5c003c098724100000c80301f31dc004e08000650575e8808c92f21002ca081a165000274808e080025f6fb10080ae08088610006b480140dabfc0028ad2d0402006b92ac022620000037940a0801801cad00012080ae7100024c804205bcf8006813ef58001c080743f000f00809802fc50000a1234ec00620c249800300815a570008c8801e080ecd7001c24801008000b55fe98c80060802f830017708054080023b00c888801208018eb0044c4801203e94000200329000006080073742d5148144080f7bd0047fc80c6,
  0x1d3a8001eb0b6ac005408066c50137148076459d380026080629b00c83c805a08d7707000028801c0805a95000e40800208000b507001c800c080259d00115c8046080103f20ac18809e080164f011d8c874808655c0026080040f141200800a153cfc000201b51800121c945c00461e0c780024734430001e08026c30ce364800c95c52c00080801b590057f4800a2ea1d80048080049d0c39d8817c207a100054517a1800c608434ff00005c800cb4cc040076080086900c7088042080010d024d5c80200800e570036748058075dbc0036080622100c168801e08095b90004448012166bd8003236e264002208000530a73d081446ab6a801861920b402463dc6b0027e5c816c00180c6ff57000004801275d1e000180a605bd000010801c08562cd000228800808053810331a8801e3ea1fc00300814ecf000a7c8040080239500d4348006,
  0x667f200018863af0004a12a93400100800a39026b5c8002164b58000a08001750266c4811c0b14c4004e080041b003bf0804804ce80007c5115d8001a0804f250025ac806a08002650ca0808050b80ba0003cb1384800540800f4f26f240803601fe1c00341b033c000e080015b015a10825c0800c6d00d5d880de080006707cfec80120252a8001a080264b0d057480280800ec3014c64801a03778000660800cf1067abc80d22bb370005202a6e40092c43a38025608023c5016e9c808c01ff6c0232080015b3926a080260802c9f0005248088080a72900779480c6bb54980006080477d00840c804888dc0400320800eef041b188034118e300024080538f005b98800e86f1bc004c080071300471c802086d40400b40d2d3400763ae54000180806d2701fe9080e662bda400340813ecb00089480fe0800223007360800c,
  0x175f8c00022b01d800d2037a140154084433900003c833608018d701c5f08138080055700f24080a4080bd8b0001e880108394a80014082cac50000b0807e1134c4002253e5900038135b0000120814e7500019c8010083f0950003248026082647d000070800c09651800060864e73000244801808005a708007370049650018080a7b100c1248040080092f0320c480320807c3700c1b88030331328008a08011f50067c4802a08010c1004c40804e0803bcb00271c823a086d100040080019108001f701a2b10014287c4800348938e0009cbaec58005008000a708002570700a90162bd361c01de08060df0094c88078033648016a02952400400a5cf8500000c80ced44d480046082f4fd0000cc80f0081c8350001d4801a093e6800040800a3d331d40806c36c558009808012b300a05880103b46d800020ed8bc001007f5cc005a0800f6730b34082160800dfd00135c811a,
  0x8001615cb0a08088080016f0ebd7080300c5cd001383db6c000da147cd400060807169000200805a0806427011744801e172f1000420829b8700071c801208015f7166f7880780e8088001e08056230007fc800497e72c004e08001fd00ddb8800e18894400460801b83134130805a080161b06b6048030021384001408005991f931c80660802fc300e068802201e9fc00140800b15001de480c401f4ac001e0813b8f0000d882ea11740c00dc0800e8f008e44803c0dde14020090d8c40276040778003408000170800301157621004a12ffa400100913bc007e0800065080031308dbd1004e53b38c008c0802b13017894800a2d9dc80006080010101722c8024083c01700012c801ecb8f680062080531d006df4805408003b300443c802408025cf001b64803608a87800300800dd5503bd8805a0917743000014803402877c031208000fb0222a8803ec694040058,
  0x3b4a5c002c195134002e0813adb000438807210242c00620755e00010080014b00f6c0801410a12800043a389000120cbf34000c08007b50065dc803c14d72c0008080021d0bc5fc8018042d0c001c080d29d004adc80144b20b4003c08002870079e4801c24e064005c04fbac00fc08004cf159e2c85ee0a1300024a025cbc00204568fc000a08005c9012a98800c080048102e800800616d54400840801bd90e41ec80180800f4700176480320800517002db8805813f3c8001a0800de70119bc80e204ac7000928884fc001e636410001602d72c007ab46410006a08d27db00003c80e01ed3fc00041839e400720801ec105b53080120806b5f0003fc805a3b09e8000c11e140003820cb90006a1a4c9c002c0800b933a171c80e8080727f002f94833e08058df0010b8808e08003972a4f74830e,
  0x800649229250803c08001f701e668801c02ece0003c08019a300472880c216b63400060a7048000403513000420478440066080001308000590e5b01000c08001f301a4d88006080a97f0012cc80182ef62c00060800751100e6080241b06d80036031494005688cb400058908d30021e20758c0226151038000608002b300648c81ac6da64401740c0ecc00be026ac00018080019108002ef00a351004e089d51900009c80780800b112d7b24801e0e3cb800500802d3b006c68801e114364000a03475800020800cf7024f14801801b4e400a2080c29f0029e0805e086b36500015c806208002bd16c820801c0670980080080a855007978801072a87800cc234750003c8353c800920800b570d8a3c80123606b0000608168bb0000f4805e080026500f888802608097150008d480580800151070cd481f41000a570015bc849c08016e50430d48048,
  0x803a2b002afc80aa1f4c2004f603cc9c029a08000e95c4c00801808031f704b6f0801e0803335079f148014085c2c700022c80160905400068080661d00e21080060800f7f001e7c801008f7c0300003c8080b8d434000a080227f010dd080980800161cda000803c08011ab0b45c880720a117c000604d4b80022080312d0065948060b3fb140048038cdc0048080009d01f8b48008080041902b97c802a08aae39000070803c0800511533b28801808009430399988088db1c38002403381000800826dd9000170820a08000a768bfb48636036a1000de083904d0000ac800a0834a890000c08002080a0f100dfe4806403a3140042083d6970000f0801e2b08cc005408000df45534c80120800c618e72988098cd9a08001c08020650a7100806c0801525037a288012082135b000264802c080c4550002fc800c11962400040cfc6c000eb919b00016089a16f00005480061097580014,
  0x3611c009402f2d4008c02fec4018408015b52100fc831408089b300940481a808001c903846c80ba080079d4b0a68805a63dc2c00742e2acc003c080d957000fa4803c1b0584000a0804a4104681880260800833049204801001d07c009004e75c00020805c2f0066b880180800709003ad8801e08005db14e94c8048ace61c007201abb8002808028ed006828806c080247901abe080020801a87001cb480b43b2f9c0148100003b5ac4bc81229f81e004c60800599088dac80540803d0d001b84801a080f7eb00036880180f55e8002a08650ff00008c803003cca40078080009717b084808408451d900026c80ea021e38001209f904002808059d100e61c800808039bb02cb64802821f3cc001e1c86a80012c90864000c0804601001be4801806d2fc0074080127d2db46480e4b49a7c011216138800b679b434007cc86a240090,
  0x18b6e0005408075a100d0a8802408d94cf0000508016a686e4003c542bec00a20367c800860810fa3002414840008071f500794480601bac44004805a654005a037cf800126b1b340036080198113c1b8802609a09c003a08057770030d880022b3b1c005e08078770002288014089540000a0801025021fe48038081edd500044c808426eedc013208067130206b0800a3efb440060080215b039a2c8056080076100d570815c08038ff04aed8837615f7bc00440ee744000613a0c8001608e143700003c801e080095f017610800c7cc4e8008a08fcc7300003c8012080002b0f8e20811a080f863000654808601dd20009480c0580008200ff8008a060c7c00d6086688008008020c50305988004b4b2e000260e9164000a0c8c4000143299d8007e070a5c0088456f84013208023bf0019c8800e,
  0x80051b07dd60818008006f7007aa0812e0800455024784816008002d7926f7c8456072618001a0810499000afc80240800d13595fcc801008017e103744c803e08003c7003dc0802401ae480022051f3c0012080138b006450803285ca8c001c087aaeb000024800c38c6c4001e0801127187860808608000f1040ff4800608086cf0145288030085a2a70001a88018082f3030004a8807e08910c7000034806674e0f0006409454802960800199012d6c802a08018ad1427f88082080c8270001748032080062f71ff00810008002e70f6900803e0a471400300800b2d00616c806402b41c006208263a10001d88022475f5c000276ddd0002e02385c00f8057c5c00e208000b308000f10dadc101e01018800042020ea400840804d6b0004bc80602f9f1c002c08206f300014c80f63460f0003c080065308b328825c0240c00104030e78001208807c00540aecbc0006,
  0x14b63000220f8c1c002c08006b90077cc8024080afa300394c8072080033b012f6880d80812b3f000568804c3689400080080015bc30940806008028bd001d80804c8e31b800140800d870026c0805a08006c500d5ac802a03e81800eed57b5400ea0817b990021d882de873af40022080009508006a101ebe90012080230900189c800c0801da51875fc80440800115080048102b8a50004089fbdd000054801e0801843035a0080b004a560024c315c28019208082cf01492480a25db7a0007e042ee4002294542000c00801855001b60808c0428c8003ab0ce5c001e2d3af8002a080008908001af11af0d0026646df8000ad0335c00202ab2e4006008390d900008c801c080001f12e43c801e081da95000270801e02f874000c0c923400361145d0003c080033d1ab668804408003d7005ed08060080035b2ab210800a1b165c014cccae34005208005bf00786080c0,
  0x803841002ba0804208000fb013174804208011d1088d48806452dc1001220800f6b0156ac81180800d87060a74801e01c92000f61517c4002cc6ef540090d8fa9c006409fafcb00000c8096034608008408002570ee5c080140b565800520804f63000d2c80020800305117af080ae41712402520800b1514ab5081020802f4107e5a481a40ebd5c007c080e851004fbc804208000c5076f98804808001c101012880200d35c80004080f35b004b308020357af0001c0a4ef8009c085dfe9000060804410d34800660800c071c3774805808004ff00e514806e0800d2b01064080341ef55800364c4fc400900803ec900342c80660800529007c80814a0800c8900788480904b626400364481a000b602e42400a8081799f0003648046082eee50000a8824c093a80003e03466c019636a1b800b408000e9553d10802c0e786800880846da10004c8805c,
  0x80224f00a46480068dabf0004e1000049097344805a080055d023520803c080796901174880261dc7d4001c08008a5714bdc807403b0cc0042065ba80030080f79d0005f880066ad21c006408001e700e25c804208000e3d79880807808027a7003cf080b61da424028c0f1254021c08002d7005cac81320800025172b90802c082a90b0004e8801e0822a6b00040c803a0837bcb0004f8808a080037321bde4802616a9980048080014b3c32c88072080051126955480040abd1d700000c806e08002571e5510800c03fea8001881d7680076080856f000cfc80080802e1f00125c81540804445003cb4800e0900f800ee08068110004448308230f2400360800b5d0a8d10801e08026530010fc81ce037b08004e554aa4000a0800b8901ac58806608027b90009848012080260b000f48808c2e7440026e7846d40006189318000c080040901a940801e08001c902918480120803a270009608020,
  0x808a4900620c803adb7e180066092cac001402173c00700801d2106a71c8074063a9400c00801a170cc5ec80040804e6701a3ac809e276a880006131ffc0004080139d0021cc8012080025901d790805cdbe33801cc08003e5007a408024080085f0042788276080008308000fb1a58e500b608596bd0000a0801e080047f003674800a03147000480248400006080009d05f9948092080618b0056b0801239f374001661d7c0006808010bb00193080040804f750017b8801e08039250327548014080024b0800293015a85000a08016750d29308006080319f01cb6c803611101800780803a310250c880201ee0c8003c088074f000110801c090cd800440800b570336d080300803235007e508024080247900c7a8801820d818003602545c02040800d3d1caa7483ba080049d01c8708006b7f70c02f4417614007c11a4bc00320964000064080b17f0002e8800c1df2e00012,
  0x4ba0803ba080bbcf005fac82f005e264003c253dbc000a8a5d780042080017b08002570236f5000e08017bf04cfe880f4080685700402080060f42840038082d7bb0000dc801852c35400a8080023900b8ac80665a56f8001c035760004e06e94c000c0bbee4008c0b0bcc003a9151e0000808063ef000f108004083b43b00055880088d1508005a02eb4400360498380088080006108001512d44e9003c0800107022dd0806c080010d034a8880c808ded805f4162d4000820be8cc009608002b3035c70806e0803f41006a9c809c5e01d400161bc6f00018055020001e30df5c00180801f0f00cbc4801a080f499000400805408069f7003a78801608037f105a5dc80780800ceb1aaaa4805408000bf1a35d48018080289700069c80541cb7ec0008080285d00f76c801ec8af50000a08025f700b9dc800c2e5e94001e0800a31097ea88026,
  0x6d060c006c08007bb00200c80de080490d0027208094a15a88007a0882ac50000f4809a01cfb000500808321000290806a08018fd00509480a8080021d080025702643d003c05928c009e08023dd002cd880480802cad000d88806a080269f00440480ba0803745029ac0812c080004f0b7af8806c08017c90019b0808c08029830008a8828208016b50028cc809c9131ec0292b826d80002111a0c001808006a3002894801e0801391001808801208059f502efc480602f7554004008f65330000248032080398b029ce080d0434f4001a6078f340060080684b0004ac80060bb5c8001c080630d0047708074037318000a690bdc004208d09cf000030809008001cd02cfd0802403382800080b8508001e019edc0082044f58001e080006d08000ad2d681d01923e82d800860802abb012ae4805a08019990f08d88082080062f02139c807e0938d7f00001880140801697000b30807c08115ff0005b88078,
  0x5e0800062080042710559c8048065c8c00580806949002424802414fe44000e0806a4b00dfd8803405a570001a9408040078921e2c003001fa5c00cc0814cfb000224801e18674800300956e6f000028802a08494c500004c805801e6cc000e0803ba7000598809a0800c6d0016d4802c0af54c0010023bec001808bd04001e021e4000660370a40116080083f5695b881980955bb5000028865209f1a4002c08e425100002c815c58d824000a08001e7035f708026076ab4002408001cd01eb5c80060804717000910800a080011b3b3ae4800c0800943022224803c088efdb0000fc8012081d0ff000438802a0800d81389f4c8014103274002e0801b23000bd0801801d3a0002a0804bb50005048012acc938007e7a4d5c003e050a50004606372c017629d8780040080080f201b588006084487b0003b48008080118d0068a48174,
  0xdf24400180809fc70012a480100c8ae4005c080137b0f966481ec080139f00430c86781d7efc001608002d7235e60805a083c18700003c80020845d190000688084047e60006405a5b80014109850007620d534005a1faf100002081514500050c800605140000160804b1f02a32480240803127041c4c8018151e6c00d20862735000048802008d528300003880061441b4000408028bb05c49c804e0844fc30001c88030084673b000078801809e7d09000018803c270840000612530400320800823005c3080581e5ca0002a0801ecb07919480de08a4a9d00003080080808f99000280801c0805cdd0084d8802a0242ac000c08ff6400502a5374001c10e30c000e060c880154080161300aec0802408a5e801da082925d0000848030080011908005b302ae9500020c092000f00c0e00011408c73f100002883e205301c01260809d970097f88024,
  0x810b550035f4806e1fc8100076088840b00003c801208001cf0800277025141004215ed54002c01c75c00c406f12c00360805363000f90802c0a47880016059a84003c08001f309ae9c808c08269c00be0b95e000d80802e39005eb080020b936c001209726b7000028804e080019108684c801008fc34000e08004d50039b08010681f9000aa6e2d6c001008002c5008214802c2fcf3c0012030e200562085a2d10000b481ee114e8000460801cf3009864801808001f70280ec802408011390673bc80540806caf0043d48068080022303746c806a080068503f090804208002770da454805a0800fb3001a88801e1998540056081aa29001090801e049e940016cf3d0800320800107034064802e7cab080024081352b003f6080140801d53002858801897aeb8004c2e98f000140800bdd0055a8810204ecac00762ae298000e2bab7c0090,
  0x47c200004080438d042af880060805a01002ae4800c31101c002409a92e500000c80020801a2f090268800a08ae70d00003c812004935c00560800b89005c38800698542c0040080017b02496c801e0802b2707b360806c081406f001c0880b00807e47000638800a286cbc03f6080ee73000378800c080402b00c690806e050e94000a0370200006080d085000a8c80543cd17c04be081a23d00173080060800edb00128c801c0e9de40062080022d22a948803008006a10028b880460f54fc00b0080259d01853c80541b251c000a01a3a0005608d681100002c801e080004f08001510411c900d208003e51c6cc480420d92b0004612c654001208014b7022c2080ba080c1e700057c807408013bb01f9dc807c08072cb01248c801e08014330052b0810a08002419e0a5c805a080128f00e858801608057610002f4808c01a56c03ca0803b11000b708152080f2b900139c80464c9c80000e05ca4c001c,
  0x802c810209b8801408067e5010090807c0800517030b58806208016cf0154c481960596b802d634d2d400243423e40050080059f04c004805a3734800052080103f00267c803e080fc43004820801208abd4004e0c98600550080003508000715d390100321389040016991530001e0495e4003e0a3238001e18101c00286f6474001401d624002270a4c000680810ae90003d0800c0506780028080015b08001c901a3b900146963e000060803a1501403c801208086ef0004d0809ccfddf80004215550001a84589c004c080019100fce480180802c7700162c80742fe84c0174d3c204004c080018d07011c8092080033700d8f881360410ac004209ce2801100e0168058e080e6630015c480f008119e7000b8c8004080fbe90020ac80064c0368002c0800251013390801808001d30f09408012080081544deb4800a0802a5500f7088014,
  0x801a3f0981c4806417883c000c0800503021504801a0800eb7013588801e0a03c15000014801608003c70326a08014c31ca800825b21a400b40801b050cd944805608026c9042b208006080013300cc6480300f9c8c011e155e080264082e9670002d080e003299004145c526801003f6ca8008608000a718845c80160802a2f0a1c708018cd2ea0002608199910006ec802e08010c102eb18800c0801105002760802c0d57e8013e08097c30007348012069fc80016080538f000714801401b6040058080084100bf7c801209b4c00038080008304e1308024055988065e080393d02646c80020807115004978802a781c6c00044a7684003c0800c4100c8f480840802329000744800243a7f8002e0907ec300002480ce08032c90005b081bc080769f00021881125de94c00600801945007d7c800e187e38000a080021d00e00480120820c7d000b408048026370006c,
  0x8016d91b6fb080160800d2b70d0dc804405732c0006080d6d9000170801c08ce98005c0872967000020813c080014b210318824cc9b73001b207a37402b0385824018008000e92f214c807208000a3080049305b2d900ec0800a570038b08006056464000c48e1ac000a080fdc90014e8800827c6f8000c040390008e15693c0014080683b015a0c801c02a57c001e082a3ad000dc88098080028722e148804008005ab005148805c08002a100acd0806c03fa18001008007f7010398801e08001af15189c813e4130a0002608023bf000a3c809008036f700d234803c08004b100755c80e207078804100800bb700237880a836ce38029a3b18a400060800c5b040678802811aeb800ae5719d4006c0e5f14001426c90c003a0800043080035f06baa9000e080b22d002974804224a3d800040807dbd00c240808a1ab854008c08397190004ac802a08008db017e408012,
  0x80114700141480363c69d0007233cecc00340803b2d04743c80302fdb1c001a08313150000b0800618685c001203d1600048080d7a1000910802a08000ef08000f104415d0016048330002608000d3027e2c8016080010101e3a880540800c251f797080540820b9f0001f880261934bc00960356b001080802683085400808a06013c0052021828006210f99400fa08340e100021080de080122906c0b4822a080086901c180802a0800469034db4807c080042d32ff3480b401a64c001208000c508000f1044929000205a3f4000a0804561002070852e0436d4000e03afd8009409c5d0001a0e152400160dbe700044081412f001958803c1965b0002808023ef063e40800e080279509f8cc802a01f51000540807d75002a2880240809527001de080060808ed3000244802a0800ab516f780801e0b31bc000a0800679020610804e0800611006d74803208010f10351b08030,
  0x8000c508001992166ad004802035c0028080266f015624801408006cd002464801e080975b004af8801c080353b0025e0804208182a50006e481080f6d4400bc08002dd04a1dc80282e2b4c00c6050328012208003fb01532c839a056040005408016b5041ce8801206b4fc006e031f18003012860800ac02466000a20d3f8c01b208488e7000238800a08180af00024c80500491440018081da230002548138419f4400f608013d900e2b88030c5f2580022080094d42d74c808a0800035191f408014080038b0c4fb88034119bb00026080766f000eec801208000710352c0801608119cb00012c800892798c00281f6e8400420803b59047550801413c0a8001c1db3b00026080037700a15480b81afe7404860801d3f01b2e8803208037a300101c806abe665002a008003a157b250808cd9ab48006608018d9012c44808a3b44a8000408007e1166050801a,
  0x8001eb00dc54801611bc0800240804aed01df10802a10e06c00d80800829bd2a9c80140635d40016087365d0000788014080059579f45080220801345001a6480260800c772b0a008012b1ffbc00ae080155f062180820219c67404e81c0ba4023eaa9e500002080323506e4ec800a89b278001e080f79f003e1c80720dd148001417b2700022088104000e138190002e1c2054000e08000490495b8802408313c90000708036341d8c00461bcc780074080030101bf108010511bf0000608001c1339654803c0800101080019908bf75001408008590edcec8082080002f37140080120816d2f00039c802a080022300e8f8803e053bcc00240f532c007008064430032dc85d6080a2130006a882ea5646a4001e2df488002808004b18ecc68803e0800b154bf1e4802a25a09800880800c0b04e7c8800c8848e0004408000472268988084023890005a,
  0x81d7650002f4801e08006830105c0839c08a097300004881440800925044a00802a5fd654001808000c714729480683930c4001c080085100eb8c80bc02286400407b020400120800f9552078880080889a61000098800c0802fc301b670802a0801edd002d44807ed770a000160847d4f00029480200800bc30043b480f001f63c00ac08003d704ee0481340801fff001754800609bd423000008801e0eaf1c003403a1c40026080f2770019d880540802a550022d0804208120d70017a480f61abf4001b60804adb015c9481140800edb002a5c824608000950c12a0803a087fe9700009c803608507c70000c080060ec46c000e274b6800887ed2d800ae080049d1a4bdc801e05e9500012ca7a9c004e08006410025b0800608004b1021e7c80360803437048b58801e08043e7046d94807808237d10002dc81ce1eb310002c023ea80006080657d00035c80460800185010e008012080829300045c802c,
  0xd3397400300a13c4000e080358f00236080540801139001858800606b89c0004080015b018c24809047a59400f208384c50000e080a608002a50071ac80480800c95005c34815e08014d51eb99885200802135026328805601edfc00040801093050f94801e04600800624c792c001c0283d4004e44eec000984dcbf000180851e0003602da9c00060397180030080303b0031b881dea325dc00024bd058004e02d49c0028081f1630000b480083899bc00240801afb005df4809a0801543096db0800c0801609000bb88032080448300076c8004080d577000eac8056ddda60001c3d5e5800380800649003718801e0808759004cac8046081b95300015080264390c40070080b9d1000e348018080300d0177fc802a257880005c080103f0119f880122c83b4009a08cfb03000030805646a7bc00541bc76c007e0e7d600112,
  0x8001a508001b704349503540803b9f006714802c8bbf94006033f7dc004e08008530027e080300c38c0005208042b500522c8026080026903f430800a080195118117c8104080064d035534805a080026bc70d80807208029a700100c8010628d4c003c1515e40002080030101ee00800c03b00800040807705003720801e12150c005c02cd94001878b29c001c334524005003bd2c00665fe508002e0568ec005008670fd00024482b610d4f005ae9109fc008201e2700018125a60008008064270004608028125bb00020080a3ff000170800c6e61e8004c1397a0000c2791680038205b28002204bcfc001e08069a3000b8880024d53e4001261ce100046080085f43ce548062080154933f9a0807008076f1002e8080321c2f7c001208007b56b50a88018072c58003608e5273000034803c08082090007fc8004,
  0x80169f001258804c2c2fe0007a0800a7f0579ec808408003ad12a8ac80100376a4006808cb7e500003480100809f770032dc80123d689000180800b150c0f00800608273470005ac80660804f2d0066a8800202765c002408008cb02702c803c0835a9700007c802e0d774800ec4b1bd0001c03f078000627d9ec00602ba4e400f207fc1801cc08027730ebfb0830808004cf0106a0809a08009ad06d26c8024080028300d6bc806e080e7f10001e88028080245f0233b8806e0849f6f0001c480660801efd002e908028080007f1a400080de08033ad008274802a11c2b0005a08006fd0d656c80720801e6d0d0de881a401f71000200800259009650801808213010013a080301d1f40002a343054006a0548580018082f8990000d8804408000470e9e60802e08010f300e784834425895c004208343e50001b8810e05765c001e080060702a2608004426e8800180811d4d0009a88036,
  0x9b803400220a2d80000e1d1574001017f0f400620800ffb001780820855e9300014080c88d0016d8808419bbc0000a081c0c003608240ad0006c080380387d00010026250001808001eb0b580081040262e805100815af3000a288072226ff400dc080066513d8d4801e08005cbb5710080380a3cf000480801a510038008034088a42700004880240817d230002d0801e0800d8b0023648030a51e24001e0800989019b78800e0a4abc0064086514002608523a30002f880de11a71c008206ca680084020880002610291400600802a8300254c801008072f5003dec80080802e9d004a8c80121abee00084080075739f63880580800425005988802c080098f46bf10801c02d588007e97509c04100800ce3058d1483c6027d100024080033b007c88801e20a27400760800125022bc080ae080224f0060b4808c0813099000184802a,
  0xd1b8c001e080b86700016880aa0800a67155d4c82760eec7803f4080076d08007cf002431005608823010000ec802e0476b8002ccbfb30000c082fbb70005c880e81909f8003008009ef01e708801e0800fad1daf9c800c08001390a095c801e02b878006e025ad4001009d1d1900000c802a080012507ea688066083357b0009548024080005908000bf0bb6a5004a08005a700428080420802ba9000ed48048084889900042480280800a81122fdc801404d1d4003a08000c51f2a808014080069d003208805e02154c00060433b0002408002691018f880740d0ca000300a88000070081c9190010e080f002454000a205db040062081c3df0013d883d80800511010058816e08859630000dc8072080dfc700072880589a78080030080006d080011b573e890048112db80042a4f16c00020806023008020801804cd5000e201e3fc0096080035b00bb808012080013908004ff00e9f5005a0813613003dc880f2,
  0x8000c1080015b0fdb8d012605714000160803c4300b4b48120057324005a08001e701866081c20803ea1000b6481ee0800f0b0046408196082bd7d000894813801acac003e080058f3d9a48804605c1b4004409c5fd1000014803c081593b000a64805a0b23b800a20e357c00960b29b9f0000088066022db4001c080169301c71c801208665b10000f0803246873c001657504000980800aab02129081da0803c11001064800a08001f302d648804808002abaf95d8800e05948c00041953e4008408001cfdbf894802a01a77800420806faf008e748384864eac01bc6529d4018c025914001e0823647000ae0802a080a3e500030c802c0817825000284806c080a1110025348034a6c11c00060938280098020ea80048dbd5e8002408008bf0024e08030022a00001e1d2654003408077e10007bc802a080240b0058688014505f6000f60802965000a7c8070,
  0x41fc7c016408072a300b57c801219fd18003606718c002a0800bb71b1dd8800a08003a9153cb480380800af13d057c80040805bf3010e9c80c6210c30013208003d102e7f4802a081588005c08000672916e0c01205fe9c001e080083300370080340800df300145880bc08055a9032aa0802808000a7024630800cccd15800084e3338001e08579230000dc803001c654017408052a500134c85348d27a4003a84d8480066023a840012080112d3d70e88018080092318a57880c20b85777000004801e0623f800240a2ce000d0080187700138080840800869001cc880080c671800480814f5d0006588006080118d00611c8016080016f08005510224a1006c6123a8003005d618004813729800980800e2f0b0288805808000e503e418802608005c90034c4800a08eea8001e2b3764001e070560003c08859db0000d880840299a0003e419d8c000c,
  0xaa2ac008205185800540831c210009f0805008006072ad510804cbf52d800063dda2400a2080ac7f0069d880120c70ec002a080061f03087080302c14b0002c082a011000128801c11b0e000600815aa5000420808608001cd080022d0114bd007e54c5380154a5057000fc081c27f001d8881ce08010914b1e6c801a51de28004608001010ea4a480020809d61000e38800c080011b01e1c080be062a6c00080b345c001c080010f07cbfc80e005acd4008808011d708001c80c005940c02d804baf4003c080612d001cdc801805e4e40060c9d5340018099b14007e04d5e8001808005170049888046858354024e080364f0017b08286080077922fb848072080003d08000890595e1000c0d1a1800443e9f800046080bf4d0015e4803e08017f5040eb8801c0806f9b000e408008193d900040080509f01ecf08060512430007a06dedc0034,
  0x8008690a3b888012080013900f2848174099cc43000014801c08051f700516c802a0805803012ed0800208140570000c4800a08062650042a88020171278007c52c860013815045000f008000617297508366080019130744c801408003df004d6c803a08002d74373e8803801fe5800120800581998704806c08003b3010a548054080008905d77c800408006f705253c803e03ccd000729f96a4019001ef6c0132080028d0155b882101b2508002008000e3045448800cd78630002808000c10cb460800c03e17800320b8ee910000048018086a32d00002c803c0800d1300425c80460801949178110805a01ddfc00200801367096f64804e080262900cfa080400801231029e2080b413cf9801d608023c9004ba481b60815bab001ea081800813c870009e0800a085014006c1f9344000208018d7279cd080180ea1c0002e224ba40026078958005aae2c3c033a0a9230001a,
  0xe354c007e08005cb4cee38800c080d355005590804853a74000783aff10015034477001844930c8000208013f300161c80540805c05002a5c805a428248002e87864c00300b358c006608000430ab5408090081c60059a2ea2ec01080d6adc00320800617005f6880060ff61400245c3c0c0012100007102a400801208002c507f10c8022080067f0093788008080b6ed000ba88034080010d0458a0808c04e4e800460a3662d00000c8036080c4bb00015081680e49c0000ecea764003005d76400ac08750400740bcfcc004208001c901c3008060080064d5d5fc080188477f00006111d7c0076080008b01e1f8809c08002a50b7960815cd6519802000647d800fa0263c4008c5a1ef4006c08003971d7eec8048c5da8400f6abaf18009a02444400f80816f6900092c800a603bd00044,
  0x80a98700044c812008004070180348070080002f0edf6c800e08fde31000040827409bd78012c080139d00108080620801a35003124801e26cc80004608048190030fc8002080002b08afd0803a081f3bb0005dc800208018df016028805a3f9be400100804d9b001aac807e080052f06094880ba10ffa400de0802acd049c988038080191b000ea8810603bb8c03ae08044c9007b6080061109dc0098164734004808022b7017d14801208013eb1d9ed0804e080618b01b0f4801e117068003c43cfa000dc11215802fa08003972be774802008009ad001ae4804823cb0400a807f894002a72ddc0000a080edf1006b4c800ebabc50004201c58c003a029d78005c0800d2b002d20802208021970133a4801e080072711aae0800c080041b091488802cd16f30002e08001e700b07c805008000b501976c807608000c508000ef0b9809000e02a43400067dfc600060a863e0001e,
  0x8055e70029c480020801c2d04409880280800e3b00a57880c00801ad71cc7e88416076c34014a0205d8009c01d750000408034a5013788805c0800805014ff080180b8720000670a29c007c855bf4001e8015a00014082e21d0000e8800a08006d9003b64800604945800360808fef00bdcc80240db63c008a04e3f00020326810000401f9080144236100004a247cfc0010970fec003e0802c350079908040080c595000330806e60d77402b0081589f000114801e76f158003808182330003b8808e080017f35558480de08002e301d73080f04021b0004e09d38c000e08094090066c8812008176930015988048c0eff8002e08208cf000a1480960800a930032a0804ea0629c002a0801297005550805a01c23c002a37d4d800ec0813c0f0002508172084dcd50001bc8002b7b9480048080044504b5f880100f30a8021e,
  0xd9a13c00480807a23000924800cadcf3400a20800a99008e38804e4e5274001208002410152e8803008056ad001938805c0800b6f05c7b083b80801e2501a580803e080f11b000904814408006bb04f954819c0c0b34000205ee4001980800e9b049b1081441d8cb80040118458002408146150000c0806008005fb1ad600803208157990008d48004080003b0800059237b7d00120bd390000c08236ed0005b8803208018ad0069d480180809841002ee4800a08027ef000ab0801e080012501143c8096080047f17c95884acb31d90005a080de7d00029c802e1031a000200800c9d00242080be08001c172c15c802a05b230003c080010f08dfa8800e438c74000a2cb30800540802351001f8080c009e400002c421ef80160080163d038ce8800e08002c500a0048006080004f03c8c0802813da30003001eab002c008022f701b89080a80806f830008c0803c070a080070080067900b5988006,
  0x227d00086082d70100046c801c080008b043a1c812249e0f8007c68e410039e1381ac002857885c00300800287040b0c8002081a27300050080a80ee870002e0816237000bc4819aab2e600252080493d01a3a48036378d1000b2265df400c808010b1001a54801c0807d33009e64801801fd34000c38e20c000e0dc580001651291c00020803199066d70802a0800aed00388c803a080062f0cd4e880e44cdc400018258f3000240803a67041c58800e42f23c0010080622700210c815c08001eb01f53c833e0801e8904a0f88354036dd0004008024fb01dc108030082088d000090800c047fe800540800a4964afd08050d513700004172ea8003cc3bb500056080085d012d84801e107648000603301400780800f31002564806c081b08b000364804c0801c8102cf04802a080015122a628800c42ee50000287f164007c,
  0x5f8f5c000208001b70321a0800a0807ef100048c802a080612d002778802c08004d5003aa08028080019115f7b080240800f9501261880440253c0007608013430059c480f205d53001780800a3d3c300083020c0de4000636bdb000180800f17001dc0807c0801ca300d1b8800c08004bd1a2f50801408014bd00254880120ed7ac006a080015d155550801a03ac0c00280a2651f00000c803808082b5011224809608062d7003bb0800408007bb0036a8800e0275d4000a28a1a800c0080b98d000ac88044080fb7d0037908268080be79009ae0801a0804639000884802a080026b098c68801c08005292860e0803008199cf001140804208012fd003234801e08018eb022680821808026c300749082d401f3f8013208002e76b817c80b6080a2bb0017d8803408170350007b0803008b114b0000308056081546f000ac4801e0cc1e8000c025850001c08009ef01db988006293dcc0014080359b00664c809409b4a4700000c8006,
  0x87bbad0000b8801c08006b901284080f20807f61000524818c0ba4159000004816c4f452c003815cefc0064052494002004075400ae09a3e8006c4852c0008a0806f9b019a3c80e808031b100329480f00345fc02900ec8ac004c08281b7000aec801408001a508001f70810bd00040800c7304f83c807e08003f101b0488014028030001c8a1ab8000c03cba0005a0812a0f0022d480b008149990002e48022080496d034548807208000890bc814803e080044900d8b8801e7633c4009a08009a354e478809203d8c4000a08005cf3393c080260801e2f01ffe480340802a5f0772a4804a0d968803660440e4060a0800061080028304693900180c9048001208067df00027c803e1fbc6800184484a80046056ea40032634a18001e0b6a4c0054080035f25ae34800c080047f884234801009c32400444a7c1c001e064a6800280804fa50161b8802a,
  0xc783c00c899cea4002440d774000415bab400120390f000260803cc7026ffc803c080184300242c80160800eb9039f60801a0393f40022084e8800c6082961100021c80084ea99c01ba080022d0236b8830208144c1001a54801c6945b400546e1c24002401f50c003808492070000c480d8355cb40282114268012c0800d8500521080d8030940004008035d50330c08020100000772d100801c020478000606bed4001a061bf8000a8298fc0042125d90002c08002f904f3b8803a0800d8b00969c804202dde0001e4f490400320800eb7010000801608000710b4c6c800c0203ac00f0734dcc0066244770018017d030028e08004254e38648020044a940010080611b00461480860e1ce800a00800f071823b8803cd5baf00072080031dca30ec808c08061b5000554804208038e10004d0806c,
  0x8011c300b444826208008ef00658881700809d9f00d02882be02630c00c60800e71001570804c02ffe800365022fc0092080076dd870d88024260d20000608c396700006480040262a400ae080dff3001dd0814c04dcd8004808096310037a8800a20322c0048080380b007014801e1bac080024957720002a08026b3003114802408002ab008844800e0801139008588809408002933672c0801270b0cc000c2aecac004e08a8f290000d880380811fb3002df8805853a618001408f4f090000208154035988054e04926401200867de100005c801e080206900a2a0800408006f1019d88802a0801f0f008b2c803c06f2c400ba080038f583ab8802c080044500404080cc040fb8000a080204d003954802008929c003014b18400466e5ab800a2cd5a8c002a1836f0000c08102710004c880360800aed01fe5480480ae3e4001241a8580042,
  0x802c590567c080de080244d00108c803c08017d500e01c8074082a18b0002d4807c08260f500026480080241e4001208000951a2898802a2bfa84003c08248e300017c806409212ad00003c81f2264f00001a0b782400588b3884002a0aa628002c118790002a080510b00067c807208a4221000058800a0363fc004e08199af00031880801080380054080c8ed00026081200a6c6000e8038af0001a08013ed0019dc82ce404400001e08005f3008c4c809815b6d40162080403f035630802403126800707b8fe802ba08219e30001cc802a0800fa729a92080160acb8df00000c801a080008b08000bf26c7810018080562f010b508006d7963c00161caec80048080749b0009a88090026268002a029b44003c08008dddd958c802c086078500003480368581e8000a0a31e5100000c800608002a1080058f00d9990012353cdc004e080100f236748800e08016db0147c480f0,
  0x800c5f026d3880040801951006d20805001c100000c080e8e10025d88018086409900008880421947ac003c0ccc9400b808002870059f4800608016a90d2cc0839c5bb9780212080c9bf0009a4829a0800d4f004070800a0f29dc003ca7a05400081aedbc008a312400002801c4d0000e833b4c000480fd6c005608f8cd50000208024055a78003a08216b9000264801e361ba8007e5abe2c0018085edbd0000fc80140800c31004e64800a260280002c080da0f000a5880a02158380006267e7c0048022b3c00c00802bbd033dd480020a5568006c0801d950015b080489da060005444c228000a3bff640042dae0e0004201bb340354057cb405d2100003b080006b1cc2110024a3f208002e080127d0097d48044080467b00514c80101f14240002080074f02da008018125050000a1173cc007e,
  0x108438003608004a9007434803c02685c0044087fb5500008c83040800133080015d08eaad038a5d24f0000608044bf000b94804e080011908001390184c900ec86ce3000061a0714002e08003fb009498805cab0190005208019b50ccbc4800861a8e4002412771400180807ba90009348046040b48003e604c3c00820803481086418803cacb0000168080011b05a7508008a3ad2000120368e4000c5c692400120c6340000c0278c8004603dd640042080033b06faf88068898be80096080c73900151480dc088ac850001148186b5b6d800080804393001658801e0804c01000dfc80220801f99000eb8802c080003508000bf5e601100280802fdd0061e0801406f308004c10000ef19cfe0811c080002b068d2883220801ec5022e8480f83f61e400880471cc0062083848b000760809472ac68016803a098002a0800805966fb480200a880c0036,
  0x74664000c0d4184004e4a6ad8005cb720f000a80800185cfad60801e0807f3300b05c80540f5254001c0801a690011948078080102103d6bc8044765404000c031f9c004043101c0054ae2154001e08006cd20a8708020080009d02aa308004080118d0dc9f8801e1db89c003c0800dbd001584800833e84c002a0806f530005b0806008002f5006ef0800c531bf80034080275f0e60d0811408104b3000ca880a40b32c00102080042d16ce0483a81eb72c03120848a91000148800a080cdf100078c8006081df81001518804a1e7cdc0004086138500024c803623bf20009c0800c917431d8801a08016f9002174802e53c6b800085c3e18004606126c000201d5d8003a212cdc001e0800f6b0046f8801808019990022f8802408004fd0e85f08018051120001a08000ad19942c801008327bf00009c811408002dd03681c804a0e0c50007c,
  0x1c8f0001a080580f000d3c8028080078d00354c801e24a470009601ac7c008c080e39f007304816c028af4001208084110013b08014081d9e10007588004048f00002408017f31de9f8825a0809e3b00019c80a69478f8007e08003cb6bdcfc806c17dfb4001208003b900bf408032080759700454c8058080268f00174c80ae2719500020bc52d002f8080007f04d9a081be0a22b4500001480d608003d10211088018080040900e1a8800c081b79f0002d08020080016f092a50801208108ad0028dc80223791b800145c32600010288840001e080051704518c800c080080f002cdc806c0800a3d0835a4804a0260000018080023b2f5c7080180800e5d035da0801c082022b0008e88062028a2c005a16f9f00028080233509efa080aa0802c3500160c81740800d2100e77c84c6027018003c08002e78be960806c08000df028668814c08005db203ab0803c080d5fb0002d8801e0819b970000ac8010,
  0x804aef01b62c801c08009070c95f480360801e0b002ca0805a6ec0c400e403e76c004e0815c41001608807817ab8800021f42dc0010080922100366c807408222e900038c81cc080f7b100327c83000207840300080017b9fe0ac803c0802011033d748032080238f067fe88066235b4c000c1834dc0072087f10000c960fc8002a0890dff00001c806007f3fc00640800edb007914803e3959e0005a0800b3fc298cc80c6080f8b7001420801001d04000502f9420003a0800427068c64803c2aa2fc015005fd3c00fe080871f002de880520801e13099b048026027398007e08006c5003d94800a08017c9064c98805c34a620004e8667ac010008002930800335007fd500aa08026ef000fd0824a264e7c035601fff000600801115008570801c481ba8007a373444001e081bd250001b8803c081c3cf0005f080040646f8000601acac0066,
  0x19b43c0036163778008808000e908001a312e419010257753c0038025bbc00280801871004a94800e0272c8005208025cf087a8c809e0800eed06bba882be032f1400ae081b4510001f084a40800edb006e988034a485600050080006d0308008060080007f080009d0580c100045c66b8005a1bf54c003008218b1000b64802629a428003a0800337053724802c08051d300379c801008012970046a4802a080006d0785288018023a4800260c2b0ff000004804c08030bf0253bc81860800fa300dd28800613332c000601de2000367d57f4004e081587100022882e208035bd00120c8014080c4990004c480820800e2f657228801479acc00036322aec0028080dd87005e5c8414080e5cf00222c815e08b160000c069a78002a0801af3030274806004bd9400182a6f6400300800427003a34815c08000b542415c801eb49670000a08002e702d81c801a2ef9b80012,
  0xc9e4f40406080f79d001440804872ce100030792bd0003809472000344d4d38002a0c726c001208004fd299280802608017a5002e0c800c066b0c007654ccf0005a0820dc50002048038081bc7700014c80640b40fc002c080d54900040c80600801aa7006b0c80be507db0018020253000de080332500102c800e0813e9700102881020846a270001fc80420892300072080cae500016c805203c9a8001a21ed8c001208000890800281025451002e139ecc01dc080ed3d00024481369da2b000320836bc005804085400020800bdd00624880fa08003290d09bc832c2c9e8400460800683003600804261dff4003c03ccfc00cc2ed82c005c080ac5b00078480122d8d1000c00807ba1002890801c08022870241c881640307700022080026b00bd3c8026080017f028780803a080562f00653480c0399414000c08007d310b99c8008,
  0x80025700648c86a2043f38000e03e89c002a080013d080058f024cc900780817e8b000b4880100804b130039a8801208000fb08004070603fd000c08001a308003b902a8dd002a08001c10ff918803c080061101e3f080380800e350045a0800c04fd0800280805c0f0223f880020801f670063bc80700304ec008a08001af01ae80801a8da96c001608043af0005a080082af9d000601d9510002208044c900978c8002230ca801420800a61168d448032080153d002920803408e855f000018808007a948017408015cd007cd08484080018d44752880e60804b2503576480ee08bb3df00006080c00802e2500ae60800c022fc800b408000d308002230319e1001202e11c000208002cf3ff5d8808a0852e650001cc8066082e46b000178801608007b5ac8c84801e0800869004890809008024a1003d5080325db89c00648b358400320800fef002b008010080eb8100012080fe42e6ec003619bd780012085b97b00010482100800c77082c848234,
  0x800bc326b5a480120809ac7002f08805407cb700004080067f26839880d841b728001241f1b40066084dd1f0002b8801498654000240806b9500183880640804429000e10806e2fb96c0264057f8c003a04d238005c0dde600010080014b0276c0801a08004bd008a4c8024080550d00157c8040090dd40012037020004418b758043208016d300214c827a02e440005408002d713d0288026067d2c00841d335c001601d11800080802af10998d8800a0a7b14002a080244d0bcd60800e080d03300866c80e201d1c0009608090fd002e14801e08000ad21d48880060800b2d14a03c80960800d870050a0801e08002f502628c800c08418d500006c8012080d84d0001688012186594000e60ac18004289bc4c00341778ac000c080157d0b1fcc808c0813b6d0008a4803c080157f01dd8c80240861bd300007c80f050e804020a08bd0800be,
  0x2772f4004c080571f0012fc8030c805d400600802a6d0540cc802c0b13ec000a080000ddc8000801e1aa774007e05efc800600803cdf0244c8800c7abd7000e4182ec802d80800d2b00fec8814e28b24c001e08006b900c060800c0801c27110e088006a62d2c008c984cd4002a3eabb000700820467000570808c08168c5000218800a08017c900b7e4806c08013ff003f3c80c608001515177a080fc4678f801dc024730001e0800d0117c4d4805e0800035152658805a0cf92400242623bc001a593e280090402328003c08017b3007a508048080648d0019a0805808098cf00399080380800305015080821601b76c04300800f430c63cc802a07fb600014080161b001f5880160973d1d00000c80360800bfb001920800e0287a4004e042fb8001c052fb0002c9ee8b801f607b7d4013a2486a8006408c0d0004a,
  0x187bc400060800f4700bcb0801017d2d0008c122ee800280801b73061f98800609a2cc0134080033500d2ac80a602740803aa0801a690029748064080058f003f9c8012080172301786880201da9f800120800241080047f00fc1d00dc04a31c024608000c1033e40808c0455c800280646c8000801ec58001e697ea4004e0611500006089524006008009050080fc8046080003d10033880120801387003e048020d13314003a7320c0008c0803571000d78809a26ff94003008003ad00891c803e2b2128007001d2f8015c080035b470d0082a80800aa9007750842c78dd180046033fcc002c08098b900727c80a808003f50cb0a480460801f49001b188050957628015c08000ad08009890170c1001c040ea80024218c400018080023300abf0803808000535595208096081dc6f000bbc8040a72e240032093b9000a60800a3910d7848050,
  0x800095080020b04344100261c928c0022080082138535080206155b000f4080132d0ef388802c0ef3b0000608dee0f00002c802a08028510165d080cc025568004282e8bc0066087db030001888034080830b00d500800e08072c0006080bbc9001ee880640806cc701c5908006080358f03de3c800802b57c000a080038b9134a080840801b9d12c2588066408114003c0800dc900599480063b2cc80042080071f009dec8086080be5d00243880040264f0001a01e29c00160800b7b00537080f21410c400ca020ad802a816337804aa0800a9363cc94802a08000a72a0ee0801c08049190348a8800e086514300013480b2080aa3900025880260ccbbc00281000115161e8c802ccca55c004c0c522c000c0938af900003c800274ec40001c08005958f257880120313140072081fc4f001080809608ca9c00840806b0f0105fc800e08158c3002cf08100085383d0001b080da,
  0x8008bf102db480340e6154007a3332f800420808aa3000a94803c1aa014004208008efa4e4988010080ab890035e8804e0800337005bd480660801aad00582080081fc790002a08001a3019b7c801c1805f4002008006fb0cac9c80220801609000cc080749d0828008e0804d1b0016ec8060032e2c002a080121f0149888080082afd10001e8817e64a8d40002069fe801ae08008a5001c8c801abd174800702895d800681f4ba80022080120d009444815e4415780298080169f06db1881ca05ca1c0036080096b031078801c1fa2800032147e84003a080189d0869e88032080059301de84802808009a3ad7dd480c206e030002e080c6dd0004ec800e082d3800040801345009630800e1dbc04001608001df08001f3053dd9002c4eb27000c40800f17023f8880a80f9d3800560805ced0046e48016080127103b2e0833e08016bd056c8484f065e8540042,
  0x1558a0000631af2c0024d0b95c001c086917500002480020c7510003a08000a301b4bc802a08c7a800800803ffd000dd881da096fc4013e080d957000938801848f0680022087bb17000024803caf7a0c009819eb3c002a08002dd00aa6882d00803b7b01359881f20800dc70f74a4802208000bf08002e705aae1002408001c900a0c8800e080110b2dd454801e0434000024080010706ab08809a08037a30009e4800608179bf00124880cc0d67a0001e08001f71edefc80360464b80078022ab800e053061800480800a3d0dd7c88024034a300052098dc4b00000c81400800295007f0c8042080632f001f7880160802627014d0c806c0800cf713224c809011832c009c0800fd361e21c83de398490001e031134001a08001bb00ba8081482a045002540800ab5a0be18801022a3e8004410e760007e08007cd17a1b480786e49dc002452256c0054,
  0x8a40e000380800db7006190804c3ef74801680804d8d0075d8811c0c3e500298086b3ef000060841c08032cb00afa8803a29c76c0042080146f0018308006381744004208c46000021b5d1c001e080229f0008e0800c080094d00a04880040803cb50009c0806606552c004a0802b6f003560803c658bb8003a080309104d514802408001d31444a4814c63536c00a8039d54005473d74c0010096c73500000c803c081b133000c0c80020800f4f001400803608023f3001e04801e21047800880b092800d413066001d2080baaf0009cc84020802669001e488240080002f4dde88804804006800920a6f24000c0212140022081458d000648801eadc7fc00aa08051f501c0a8801c0379e000020800a21183d6c807e116020001208a0853000094804004020c001a0a9b08006408001fd03c600800e07900c003c0561640006,
  0x244cf80068407168019e0811c7100266c80d808035e700043c8310080b47700258c80369cce40009201d0d401b0106abc00ee084ba00006080a59d00e45480180800593002a0c80240800355073f44809e0800c912021e0803a086aef10000b48032086067f0001b8800a172014002a083942b000060801408021b30c48988244314f10001e09635400140800e71003acc801e080179f001ff0803a08000e5080014b1cb81d008a35404800e6045df400343bca540066021018001208023a704aa24802003ed44009c034a5c054c1d3d4c00060800b5d15f9c8822e08005510702a4809c0b332c000a0a8f600018621870000cadfc28002a053ab400120800223140be08002080085f005edc80b4080c2770005cc801e08028c1007e0880464cce54001a08014bd00d1c880880800ac1234348804e01d3640026080d4e700460080220ff9fc004e,
  0x801b83099bf4802a0800fef010e60808008dfa000c40801ab1010bd88018080037329977880380df74800464f00bc0002030e080046080006108004e1038b4500540803d3f04782c8012048570000c08001c900b8c881040800ffd001b708024af63d800700bed580044080002f080009d233c01002813ddf0000e3d84cc012a08000ad08004cf01a4c1003208022bd140f2483ca2ce4880020080028d132e9882d602137c000a048cd800182af978000e786b540106124ad000840800d69011808803eab2f44007608292e1000180803e0808f1d00133c800a081906700027080389adf800198085fbcf00007081920809acf001004806c80fa1c003c03d42c001601f77000360804879000774800e080dcd30079e88052a0017c001405b9b400040ac25400780800fa35d2a0c801e08004070037f8803c1f8f9000300803d4300b370806c0985080078,
  0x10ed7c002e3227880054088560003808001f3009b50805e0802e1f000a5c80186da79c0084080008b08005a703f69d00440816c7b00092c81ae4de938010408037a300f3b085981ac520001864a310004251d07400260292600006129304002401b79c00220800139621258803004f908003008000130c2f8880080800259018d1880060427f400e40800cf1546bbc8028080099b003ce4808c0800e6b32191c801608432bb000090800e03b864000a0806227000f60806e08003f5018154803608006a104239880105bbfd8000e0800c3100587c80100807e35000b1c805c0807e7900c31480180800083080028102dfa500a80717ac00460a36980020080e095006a4881260800ef9011614828e81dc9003361fbdac019e080232f000f98802e0803f6501c9148006080025f00ce4080540803fad04ed08804210eec400960543a800aa080079d01b3dc806408b35df00003c800c,
  0x5ec9400180805bc9007aa4802a0806947000398805839af68039208005a700d3e4808a08002b3029ae080ee0803fe9001e9c800c14d69c006c10000df13a0f4802408006df04316480060804d6b007800800e01b8ec000408a471f000084804a080080f0061b8807808003770f72c88058080006b080021d0225d9003604bf24001e081e9170003008042080dea1000b7c809e565c400042080008308005cf047015001e08066890245808028aa25f000605fdb10000c0835d5f0002288026083e1b5000064805e081e20900051080cc048bb804620e1744000208000e9020590804c4aa7c800144651f0004c08008510038288024093030006209704c01127df2c8043e01e00c001808001f308001fd02424d00140804787003f14802a080452b0030408010256b60002608072d9000284800a2f13c0001408001d300a1f8802abb9edc004e08060df000638809c3c92f0017a1568fc000c,
  0x8032b70591e0821408000a708001cd03d1590048066f48002a07e27c00b0080ab7100071c803c0850bfd0001f4801817696c02ce0809c2b0003908030044f7003422c86740044080035b15d37c802e0800dfd00e148804a31f424004605c8380006020e44001a0804be3000b9880060808261002224802a08004810c9a888060bee5f8005a08092b9002c3c805a52c28000180813e9b00013080100823ec3000bd0806e14a21400061c7ae8009c27245000fc28bde8004208000c135d184800c025f940018080206500be54803c080283d0007c4804c051c0c005a08014710413e8800c08047a50030f080020461d4001e08027b3025ed080640804c3303aa588042246c24004406c9d4003c08a8e4b00001c8042d61f6000a81833d00042080132d001d54800c12e9a401301ef48c006808002410073c484203657d400360800e8f164de88006,
  0x1a7b0001ed59914000608008e9014a9880240c47c0007c0812c7100010880240808ac100078080681300f0018a0800c83009ec4831208002e304420881b25e26a400367efb38004c0d7c10005a1d016c000208259f10000c8800c31f1c0010e080121d0035ec80843b200c003608006a1007a90802a0803a6302380c801edc0460006c02f5b8000408003b30123c0804e20ebe4001208005e7002e80835c08002f5006578807008003fd0605b8805a0803bd701b7ec808a080002f0800059067321007420e258009c0801d7502a80080ca6972b4037208241a9000108810e042f9c00241a967c003c0e3f1c002c0d9c7c000408027c1040824801a0800337080050b0056f9001e3941b4000a08000650bf2688024322080002c088aa80030dcf6280010080f96d000228803e08013bb055dfc801235bf48003c0229100078080222510ea6081e0,
  0x804f4900030c80c009ef42500000c804208022e1003960802007166000300a72c0003c11693800f62b1c9c0154081d86d001b3c80b417193c002c01da5c00dc080b37700033c8032435d1800340e96100002572684002e08060f5020d908014a94b5800660b57d4002a0800e2141283880c608000df08f354806c080038b004264806608000c102bd6880e808051e3005fe880304979880068216f680018072938005402bc40000c0802cdb0221a8803608015651e14ec813608015c52c38b0800208024df00157c8004025dc4002cda568400245752540006081581d0002f8801e0800989007d3c801e0823cb10003208034293238003808299650006f880901074b80082096d8c0084080016100ecdc800e082d529000100805a70147c0078080191b001514801e081e36d0000e0804c0803c350003d880446de40000602197c00078,
  0x234ffc000608011d10079f880680800d0f06282880ac080008908000971a121100b6086dda70000c48010182f94001a080032902083080540875d51000038807e08058ff003e3c809ab61768003e08001c108001c9009b8d003c1ba15c02ce080287504714880900813b9500355880380800ceb04145881b0080f0d9003ef8823e08573310001bc81b207d7c80040082a763000288805c080013d0174a080100801837131dc0805035002000287fa2b0003e0ac3540030670e44002808013f90f22ec802c0b6d7c002e02c1f00048080006164f26080c62b8aa4004a5a8440016c0800529475b18811c025b50015008005153b3fb0800408021a1002688800641da2c00fcbc8eb4006608001e7045078804414d070004e034e1c00360800c832b8b18802a080017b01505c809c4797bc004008003f501ee7c81020817e370003a881f2c64404002a49dbe00122385d54001c,
  0x2079d000d00423f0001e0831e0b00039c80120572100002081d1430010e4801c081e335000a8c805c0805e1b0041bc808a07aa5800722a9c14002e08013ff0081d8801808000670425288018080166f003618807a0801dc514eeac80660de0c80688139068001209e6ccb00000c811408002ef8b3e9c80720801b4f00427880320f4514003c08d5e4001208028bd01065880a80807669011428800c080092f17b4c0805a083541f00062c80180802383032abc80460802b3f000b70800e080136d073acc80160ce838000c080214f006e108056080026904409c80280800779005acc8072034bf0001a021dfc002208016090229c880260800f0d2d3afc802208014990070c880262e22bc015401a9f401f208014b1014190802a16601404043abd1c00222d93f00008c94600004e407c84003a08009c70f67b080020fd73c00480800edb37e8cc802e08025d9000c00801e,
  0x3640b00012080006d0bf07c80980810799000c3480a80804285055b7c803008018c7005c5c80e80aa0dc00d440ae9c01246ba3cc004e142890021808024d90006808142080277700e66480e408019a905a41481b04599e4004a080079f003ec08012a5929c005a0f4ce80030080bd9d004cb8816009d8180020083d86d000338801024592800300811a73000a08803e08de8c0030080006d09b8b4805e0874507000090805c1cf80800c40800c11030570803e01b0ec00121517b000be1241ac00d407ee240046080305b0004e0807409f838004073db080050086f83b000068850208011a516c32c8014080013900d48c8030080303705ae8c800c08bf92f0000448046080080f8abd48807e0800419032424802c080011901d584805a0801ddb000d6080428e56d4001c8ed1fc001818f9b400420e42d00078047dc0002c01c708000c,
  0xa7afcf00000c821c03737400080386e4000c01bfa400a2082ec8b00079080180800329004a80807008002d701572085f016e04000c66ea184004601aad8000e0241840048080017b01fe748064086034001a025300005480ae38003c1ffca000060bec6c000a3ad7c0001808039bf0025508042080010f786dec801e080b9d1000690801e01e29400660800f4d01d8c880080804291004718801808002390d55a880400802ba500277880500803b03004328800a080263f003c84801e0807ba10003a8802c7771c000c6091ec400d2b274b000cc080085901331887560800f6b001c6c802808008697c3be4804e101760003008019c701dd0080060aa7cc001a080042d0143c08012084b3950002fc8064081ad3b000c9c80200802b6f025684800408038b7000444801e8572500078080a9d9008e208012082494001a08020c512dc18804c0801f490081908030,
  0x800239171fac808a0c1408001e0af12c003a17f4d8008c025270068808179590010e0813a0804f810181f480a8d7b60c000a08029d7000a38808c0d78100024080551b005a88802a08001858c797c80700802ff50032948066081b15b0001c88006080135d003714803c3a89b400261016c80052080007125ba5c8030080800b0032048024c12f54000edc7cf000421826d4004029487c004808f09fd00003c803e04e820011e0805f99015f9c820cba8c3c0238080504700585c8068080011508003770214cd0294080fc73000f1c802e08019990008e8804e08031c7001704800e0800b7b0b5b1080120803f790062fc8046b677e0006c02ca7800720809e2d008ed4801a082b5ef000110804825882000580825e37000090807a15e3fc001e08006cd0166c0802208005d50088ec801208058d3006f48803c080635f0002a0801e080e84f00132c807a08016db01b950804c01bbe800a2,
  0x80085f0182d0800e080044300523c804e0839a37000118800a01a0f4004e053508004804eb880050d25758000408002a532af3080080802c59044da08028080754d000f90809c0801c81001848803e0800d791c81948012737368005a08010a5018cdc8034080017f1a40b4811a0805da9002e9882421150e4006408020c50007bc80300399fc06ea0589380024853f20002c0ac1d8003661ff7c0010083959b000054804210d7d800240803ebd00f4b08008082efaf0003e080062b03b40018075c34005471a6bc001e045f400060757f00004c056f580032080c65900040c8082080002f08000490bfd01001e232e240018080035b08004cf0056c500d40800a7b02b6248022136638003808235970010188022557b2c0008c7238c003002f044004008052c900822c8006080017b191ce8807a0801709134974800632f30800280800043bbec18800e,
  0x84d04b0001c080523e20ec004a08243730002c8802e080003b0b384480120821cdd0002888014080017b4e6be08072080cbd100093480240807b7700ab34804025ad0c00060576d800380800bdd001b88801e02391400c6080062f130c7080820804b6503fe64846808001c919170c803e100001337ca2080062962b40054633fac0024080f44b0013fc803c0800ed5002e34800608347630008e0801819c79000a62d492c005a081aa9b0009f0804208030bf001af4801e7ca970004a3600f40006080023b035a7080640800011080042d1bbc2900da4a22bc00a0086260300006c805c0dae6c000a0818c2b000ac8800c08008710040508014080035508003970074c900280814c23000138800608006d9005ea4800e8cc4b00006c91aa400100805eb70004a4801a07369000540801cf902c9f880d0085cb130000a887fa406664002e5eb438006c080015d01d280801a080100301e0c4801208059ed007a48804c,
  0x80353b00edf080080248e0006c086366d000118805e080382100d13480060800035671880803201d0ec000a08000490caff8804e0800aa92e5f3c800608002ef02022081762ca2fc00281238f40002080090704e020801c0800989001db8807a1dce64005815b7fc03f80c52ac02a4080013d01cd0480b64cf120002836c6f000d46d5e78002208000e9080013704f3d5003208002a1080056500c40100480800dff00bb308016300eac000805b8c4001c03f5f4000c080058f01836c800c855fb40014080f0cb005114803c02e09c001008016131e282c8072746e38000608008213c37d4802a11fd780054080092f8377e0824c0802d6100058882e20f6f54000808074e100a06c805408000df0800301019fcd006c080e23d0002e4800c080066507fe8c800c08059c001c0886d4001e69b0d000261e0f14018408003b900d7ac820c01b43c00ee0800d210012488044,
  0x8001190224ec844e080004f08000e3494491002008001330800209020931002e0800f253b5e6c802a0800251080059f00834100f0080009d8170e08008080107b13ad5080422aa5ac001808a3d290000a4800409a1b6f00000c806e036d18002a0802b55003a5480220af4a0003c110a18028a1918dc000608148af00194880049ba30000200806a7501a5408036b476dc004208000d308001a3192a310070155010001a08142400a20800f95368cd880360802b7b0a3fe4800608000a3546500801c05b75800560801db30af91c805808014590212f480121c90f80066080fbc3000174845808003b903e7bc82e25d5128004c080009d08000c704ee11402a03852c0054080260b0ccec480860b3d28000463a9e000b44e5b98006c03246000320800443051a0480700800527003984802602369000340e0748001408329bd000100808a08002c504513c80180eec54001c081e76d0000848012080006b08003fb0490210018,
  0x80b8b7003218801c0813af50002a081a0080163d1dea6081420807ed3000294803c08019cf01746c80724eae000122d5eb3c005808004a300315c81e80831f610002bc80c0091310500002c80820800cc7036438828a05c78c0060079ea4005e080045d395268802a080002923d36c80140f287c0040073854000c02c754000811b75c00247b63d40064080457d0020dc8078100004f31130482fc08002f500891480160801931000960800c85efd800060800b51002e74801e0804d1b01c080809c0801f9100abd88008082a485000428804208004cd0344fc80240805a0100137c805a6363b80148028c68002a041964002435523c004a1715f8003c0832b6700058080dc0800641028278807495c7200130033d8001500809a7f00aaa0802c123628004e08233fb0003ec80060c4a600018031250009c0423680036035b7c004c08112b1001ee48014,
  0x20adbc00120800de7001a5880780800eb9054f1882c6333454019808001373dbb5c801e08005812af260800402290800d80801915226848802a0800ab5008c4c8050122dc4004c0dd73c001e0542a000380cd8b0000a080023302df84804e2388c0004408099fb000988806c08013ed051ce080844fda0803ea1a60d401b608038c5032078807c080074b54612080300800dc700504080a8081ba15000e10801208009d90ee74c802a0842ec9000078802a080027701de748030d7feec011c08d9b3b000034814e08001e702f4f080ec0a53d71000008801cd35ba00012080029300f744803e04a840002e172494002a080049d004fb0801e385dc40062080160f0100f08010049470003c080006d08000b50c751900721b04d400382380e40180081e029000ee48046080acaf002ce88050080022303ae28804c6232e0006019cda0008403cb280002c6335c001e,
  0x15aa000024082021b00092880ba04b1e4001c09d8ea700000c804e0804fa500177080180800b6f1c7340804a47ed440048040f4c0076081a05f0006f080ea080063d167274806c0804f7b003da480e4066f84015602dff001b00958c0b0000308002080183b000c8c80120a4dd4b00000880841da98000ee816ccc0272609ec00006080d67b000194801eba52d80024080076100ee70803a027bc4005c73777400121745e0002e0a72bc900000c800615790800621e806c0006275968006c938bf000160800047067bcc81be080e329000758801e03758c000c89824c0016056c5800da03a56401743c2b9c00ee4611f0014c0e89d8000a33819c0050bda7140004080006b063bf48024221e5c00060803e29012c7880900802dc708f7a8800e1c4e640162136a38001c080007f027c908072,
  0x80c6a90001908102088294300002c814408014991152ac80880844d910000e48104082887d00029c81801b199c04da08008052a19d8802802f2c800120419ac002a2c7210003c080076100bf8880600d91e8006e080010708001f30431850022033d080008387c08000a0834fa900009c804e0a1dd80018083846b0001f880140887517000040806a08008c39b715c8036056100001e34343400560800277148b388034048c90015e54049c003a07ff80005408234b30000a8801408001390902b0802405afc8003003b9c80004080079f02af0080840802eb702a8588038080098f692288862402b040002e0802291007014802a0856af10000f0801201dcc4001a0800829bb1068802208033cb00a98c801ec5b2d8002008059f501a6f8801c0249c0025a67ada400f40800a9f0023ac8042080002b119d60801e08004193d14cc801822cdf4002c0214b400ae,
  0x2a83e0005aabf73c0030094b5c0028322254002008019db0020fc8094be64ac008c0801877014d44802a08016d30d5c98801013e048004a080024b01beb48004080229d01695c808608020b108bfa0801e52feec005808354fb0007448002080026b071450803a143ebc0140074914002808054410003848318020e5c0132080031369fc78814a04a7fc03124219200068088036b0000d0801e0802aeb0c70dc80222cf6d00074103838000c6a64900054080a4630001888010080033b015e28804e080748900405c802c08005f3008aec800c08008510cb4c4800a0801f67047988803208020ff06bdd48012030e60010208000c108006a1014745002a575b2800300204b80034589c8000440b777800300802c930191f8805e080ac9300243c80780361a400120800b9329ac4880200806241000508804c088d3c10000308098085840001808022ed0007708060,
  0x80036d0104108044aa52380048080061702cbb880300806d3f0029a8803ad971b4002072dfcc000a08003cb02ca9080800a5050001e08843c0034080014b0a44b48024087977100018c80060f727801b25db41400ac0800f9500918c81e05acd14013408058c70005d480340801537018f9c8086080127d04058080460803aeb0391a4801e0e00e80080080258029469d150008e080a9850089c481822800005c09f50c00c080181d0033388012038d74008208280970000f0800e0d9b8c003a0801025005ee080260818de70004248016bb5c1800261412d400220804a03001bd883385f4cc800100807c6700b59880e008003d756495880facbc78400480800017080028109d1ad000208000d30923c0802e823b0c000ca0233c019a082999900093881080800709110cc88202080202708b6ec802c08004bd0122cc803a55fed80002080ae9d00947c800a08001a55c88608020,
  0x803b210048cc842030d4dc02645e93d4000c55005c00380800407029144804815c3bc000c295844004e06de08001e100002bb231cc80280800b93005d248006080059902f5208002080025702fbac80ca31d95800b63c8024000608004a9090290801808000c5054460807611d504003208043b500103080e2080010d5484248138a11abc0044080017f01c2a480aec2063804740863e810000b08060042bf0006001c5500022080013900f11480e6137d8002a00637400030080091d00e260800423fb9800300801bd1014028801e0d97c4000c28392c000601ba68001e01fecc006608006470fc030825208002390f935480180809cd7000cfc80240f7d4c008c2feba40022080cd97003e88803808006230038d880100800e17168bb88080926ac8003408375d90001e0802c08033eb035e18804208000a70dab9c812c0808c9900125c832e,
  0x8006c500ef408014080582b00eeb8804c08009f71d9a008012080085305cd6c80380800607003d24800650d9e0000602411c008208010690040b0804808008151f1640806c08010fd0093a8808c080aa5900023080c00764f0003008000ef02ae90804608022750057e48036080025f0111a88036081edf9000264802a080033d006e288144080026b2bfbf080d8050a00006e0c4ff40388080124100d73482a2acd770002a0967e4001cb54a5400aa0806c7d008050802808001250a48e0807a0816a15001a54800a07ed3800200f0ae8001c038d600002080dfc700025480ac08003c705901c806c01d8a400747ed55c00541a0804002e9e5b0000200328c00066080398b0009bc801e0808233008ee8803a080023b133d64805402ec14005a0a02d8000808029a1001dc88042113894001802350c005a080d4e10003d080e208002f901ed4480aa45b97800a6,
  0x6ad70002408042190116288056080842500595c8022081351d00058880e046650800600801367009208800a080017f0182dc80aaae163003c02809d0002a080b4b50002e481ce6c61400316080422301d0dc801a052a20000a1ca94c000608067ab0141c0801a08001330b3114801208015c10380d8801026710800080804d65000ff880761039d4000c509ff400480801ead0014f4803002613c0048080011b00fbac8060080148d0025448032080035500b7708034080019901daa8805c05bed0001c0804e190002e8805a0f696c00202e27f4005a08005bf1b9430814a083a25b00027480048c5d64006609652800aa0803fe9006d4c82ca080151701834082ac08001b7ac97c882263d8e4c00360d9290003c08002a101a958804e0800035080033b0e946d007208008f900b4d880080802615002d68801c0821d5b000e10803c739998013a3e4f44001208053230014608010,
  0x33af00046080074f028f2c806e1d0258064e08034690008ec8064374a8400200802e5b001a0c800a0800ffb5f0fd08012080017f08002e700e88d00240801ef7010adc80540802bf905da7480062b3ad0000e09839c000608046c901f4188036033d64002a08029210dc058807c080017b05c5b0801e0837f7f00039c8072080051702f130800212fdfc004c08000b3427ee482a808018b3011e7c80b20c65a00014081dd80004080136d00ae30800645b87400180800f59176afc801407dbac0010080353303bf7c803e8fc0f0001c08147dd002b08801a0800a8b00a1ec80460800c890101888068212788017408023f30788c0854a16a15400080801ecb002cbc802808143c90004d4805a0800bf5020e98800c025e00003c7ef5e800060815ba5000bf48014295504002a080017f010100804e0800779005384800485f2fc0032085b33f0000b880223346bc001e08981290001088054,
  0x77248002e50652c000808227ff000484805e08003730b106080440800e6b004588802ab0bcb40064080006b03315c800608001c92f07f080385c494000dc2e01e8008a08001151f8c24801a233a4000160808b91005dfc809811043400fc31be3c01aed385d000aa1e41540096080187701f3f082220c33ac031e1579f0001e08002cf267254802208003fb4ef6f0804201b3e400180841b0100008480060ce0d0003608003cb008d9c804808470dd0004a48068020f9c001807b7c400240a65dc004608001e70a9500804a0805747002a7480100333b4007808008690bba0480480800ffd1b015c8026083b59d000080804608023c508823c800604a3b800061bcd44004e89d8400078137af0018006021001400815db100305080940805fa1000618804aab323c000a0805cf900030080420800373006fcc8012084859b0000488014,
  0x82777b0000fc80380806553015c5c803a080cca7004ae8813208003473b33c480d8080085325fd6483060668b8000814706800161f37dc00360872a1900009080382b7980005a0809043003f4480d008171f50005948138080107300ee1480600801f670a619480201e243400420801aad0037e8800c08004070087a080301e7640003c027958003c08003591cb670801e082903300029c8066240ba8000c07c870004c048ca8024e187ae4013802ca4c005e080042d080078b0041110056334244000c29a8b4004e080b8af000b90804e024014000a08097490006c0802a08012790035348054067824006c080035900428480746e7e240088080010f080014b06b215010428bc9400220815043001278805008015bb02f94880b82b5a6800bc0801cf9011120819c06874802e20f038402f6072fe800821000071b4b244802c086619700002c800a0801b9101f3988020,
  0x800445080063d003c61006e0980ec005208029690005a080180806b27006b10803202b97c00820802ec10091388030080085990b058806208001d30098e480ae09dbf800f00e691800420800281018fc480761d0b08012e63b21c01ae08003f559e5c0826c0801aff0fdd188198058f880024080664d0024d08046bdc7a400a427f8a4007c062bbc002408000b309dd04806e080004f0c868080242deb8800780823029000638805808091bb001098805c08003b9012760804008d0427000060802408048e5000c4880560802063169b948034080110b001d7c805a20bfb00024080dd69003198817404fce0027e0803ec50047e481260800dc7005288801e08167ad00028481b4080d96d001e24811c0800d2d2106f48016044fd000720ac9bc0018080144d01305c802019b7e400181284d400160800a630187e080260be63c00043b817c01e8da62f400400826a1900008480f0,
  0x569ce4001604ae68001e08145bd00024c808003523c000a0802531097ab88086080062fcbe69c8024080021d0155cc80760806d9300e5f880500821d0100113880520800d8d00954c80260827f3b000a8880d80800dd3003ed8806c0800599623de0805ad3b8bc033a0800185080080500b2f9000e080151f01b7f4847a082bab900056880ac074a90009625f0bc000208004c10031a080103c6c0000069e09ac00320800185176b70804c028b1800120800ffb2c12348048bf3574000209397270000408028233370001a080048103ba7c80340d8234002a11e500001e0800dd500915c8012080002f41dde0805a080031d010fa48026081fa6b000260802e35af540062d88480003c08032b702bdf8801c080fe410020d0808a0a347c00b0080694700188c800a5ecff804c41d1a4000965542fc00185156540046275988001408295b70001f0800408003b90423188024,
  0x80993b005b44802408a36d900006c806e080385305b958800402e1a000980800bcf0019308072dae3fc00ac02c5ec0134204704004008189c10000cc8236084a6590003a0803608001d3080038f029dd504920801357001c308016080568300141c80183a761c00420805047022c508030088b2dd000030800820fe4000dc098f580036311dcc001a1f8358003c08006172a0ad0801808027b900874080284e4890005633cf34003a0abc90001a0808ed300022c8004614c1c005c080052f08e7ec80ac6eedf400060834ed300013880ae08020b9002ff48048080055d01f674801a22b7580028080016100d54880140fcda000180800bc3008590800a0800665cde294807e1838a0003c08704990001688044080bc030084208096080b8bd00589c80220803653017a90854c082eca9000498809c08034910044a08036084c3070000fc800c0800f4f00911480083d73b4000a3502680002,
  0x800b9b1ed50c80e413704c00144bdacc003c21344c00344629cc001e137bf8002c1dbe40000a080032908601c802c3e000c001607b04800c87fab48001c06516000aa080a49b00362c802e036450008605165c00040800281142efc80606abc54002033d45c0274080153700342c842654d4b80270172b78000803b52800a808265eb00011880040812943001b6080420800f4701640480360472b0001408012df007168801c1e3db0002408000fb34cc08805c08005c9018f108012083285500007c80160800025080015b18a38100aa083802f000064800c081ab010012bc801e5588f8004ca98fc0003214b1d4009608720e3000130822c8d421800328d6aac0006451988004808017a5142e38802e080001f183ad480b605ba9000361cc904008222a5200018235a70004a08001150ba6ec8028,
  0x807baf000210800808005cf02b180801c0800301080098900520900442d674000240813e800060200bc011808004cf0800617003a5d002a0679c801160819213000d0c804005e884015208078a1000c8880d0c0e658044008051e300558881a4083bedf000070807008216170006908014080af7f006f68803c91f2d00048071f60000c153e08001c0800c2500b79080e4080017f049368800e08001390800251020dc5001e02a730001e9b401c003a375300002008000a30697c0809c08c1b8005a61e96400160804f09003ac8803c0800283008fd080a80800aed040920806c43a8f8000c58557000480801655001020801a17563c001001f29c007832ddec01860eb7100050028fd00030080017f00cd90855c081aec10006d881940811179000430801808000596ea200801e2655dc001208002810678e080160800151d9890c808a08002e702e4a080140d9378000a,
  0x800fd10d6c2080300444c0002a0a569c0032818ea8004cbdc810001233404402180817a7d000134828e080036d11230081c803fdf0000a08003a9008a24801208068d10025c880268a122c004608001a308001c10320a1000204c654024c0976f7100001480ee0933d80020217c58000405052000120eb29c0044095d3a900001480720800f0d154c90803a08d1d55000024801e142020002a08074dd00045c8006080285d000f008026080010d00fc4c800a05742000b0a5d64000a0219600024c209fe8018c08011a10187b084aa06d3a40062080076d00e3a880220c9984004a080015101012080160805a1300120c803c0801ee30038048008080091d002bf48046054960006e080042d01edf4801e08750c70000b8800c1dc2700012087a8c100013480060804be900964080040801ab9005ad8803202b48c0034080004f080058104778500aa0800685155d388004,
  0x23994004217890800380800805dd7d188168080a985000848817a081f0b5000ee4804c303534000e08003d100bc60803607b4cc000a080062305b7a0809608016091f6a4c8030048bac001408011c303730c803a08bf2c300001880540811cdb001710806001f230000cb2f90800483226c800960807a7d002ba4803c080a58b00a16480a8453fe4000e08593c9000218806a080003d05b98c802a08000dfc2979080843e50680024120de000440800f0706e338802a0e40ac02462221b8001c0803d6f001e0080ae081355300045c801834b8ac004a0800679043060800a080aa170011dc802008001fd08003b300b25500961159a0008a352dbc007e1059b002ca73432401680834c4009c080afa300595480420a420a50000108006062764002818c93c0066152268007a080254f00e3b480ba080094f0047e08004080cabb0001c8802403c6900018,
  0x804409000470811e02001c0002053dd0000c0256880108144ed800180800dfd002c98802408000bf024b90810608002f900fbf4805a037410005008489af00005080ca082a1e500009c815219a708000c08001a308001fd04e56100d808079ff005a108018080008908001253d24c100a60c234c00de0807d8f00025883740804219005570804008001cf080033503db91001a137bfc001c04fecc001208001eb06dec080843ada7800c01bec5800a4abcfd0017427567801bc08a63690000d0800a4cd2bc002c01cd7400340d401c00120805c09000738802c080121f0b134080100202200006080bd1d00351c800e080772d00915880102ac8b8008008233770003b8802806f4f8016e08000d3013764800608042550003608042133fbc004e0808bd500090081641fbd5803b425e73001ce081ca7100145c80041fc7ac00360806c7700594080480800907003ab08072,
  0x10480000c008002ab0d4f80804e0f806c0024080387d0007c4800408aa3b300009c803208070ff01381080220684e40042080018507aec8801808002699bc4d8805001c47800160800ae500d59c805609b3c000900a5d600172256d4c00683af414007057ae5402a20351e8021c02af5001da081411f00278c8036080069d0673d0804608001fd024264803e0809de7000d18809c08018fd01e5f0801c0800709006408801e79893c001802832c00420800bf50575b8803c0801d530506d0804802850001220231a400464316100108080120d0025e080560fc364002a0801127255ca08070023c40017008055f3001c6083d00660c000600803a6d004500802c080121d00a678802e31f1ac00180800cb300969c801e13abe0004a0808be10005d480f6080af5d009e6080220812db500015c8044161a3400160800cb52c3958801a0800b6f00f5248042,
  0x8009f72ae3b8803c0800dfd06e700801a03d2c4001c0801aa70f6a8c800c1e84fc007e36c180006c0842b77000048806630260401d4080946d005e4480780801529003eac800e0461f800840805315003c208078083f93b000310800403f19800aa080a24d000314846c0526d4003e0801b2f023680801c08837c10000788018083a0df0000488026a9c1d4010608003fb00ffc080cc0809f4300c138803e08021e906f25c80ac08003ad00813c8012082156f0002d080140801c2b003188801c080201b03003080320801f67001f84805208001a345db48802c028bb000cc0803f6505e59880fc08060f500046080462b2654011008e7de500005c802e61cc38003c080017f5c26e0801e0aef840002113d20008410001e700f0e880160816529000144828a083d313000688851a080a7450001a48050081a57f0000dc804008059ff00125480300f4f2c005a14805000120a6734000e0801d35003eb08018,
  0x800133080013905367d0072ac5ae0002c08019db0b9a8880646cb04000b4080904300d8a88308080071300c5788024025780001008002f501266080200886a0009c0802f29048ba883fc0800373008f3080ac0801e2b05d4f880121aa45c001a0239c00040ab7ec0000608416b9000324809cbecddc003003fe34002c100001399b7ac805a33ce90004808003b30f3c80806c02b32800581128a800ea095c19300000c80f80803daf009d34833c088da4300008c804808864c001057cad4001e08003e5006750806e02ea6c000c080066501a234808e48e940001e7bda94012222b44002460800347018b44809c1671dc015c080c047004c248004be785c0030080009702c0c4800c076344002a08074b7017a30801a0803b3900044c801c08005a700ac748056131968004008d64800380aa74cb000008802808bf7650000488012080618b001e84807e,
  0x8097cd00ce04802c1e3ab40042080745d0115d0803a08225fd0013bc801a080015102fac8805a0800c830021448022093ee450000308038869f80004e9da3cc00780800815054a64802a080017500c1608006a4428c000a08004a30cbe8080200505c00030080408704af60801212d244004608191690005d0802a082bfd300099c803c08003d1384ec4814c039cac000a080392904bd08809c080006708000e5036781023a08182ed0001148032082ab53000068859a0801edd0031dc801c7d3fac004a01dca8001008ccfc100007880800a1588001008610e50001088024080010d08002f900f961003004b84000420265a4004e05c5200026047cd4002a0ea70000a207541c002802265c00540a0434003208075f5001ee080180800e7d001070802e08021fb04ac94802008008db07cbdc80222230b000421016ac00b40f66e4003208001c1076700805a08001b70800427009efd0004,
  0x804e4f01633080d2068fb401c808003df02ebec8042025d080028080003d04a5c8829c336a90004cc474480096022dac002a0800727075a08809808034bb0004a8800a226404000623578800d208024050244bc8006080169f002cb880140801e0105f1d0804c080c3010034f88012023a24000c9552cc006c04691400729cdc200050081ce050001008010d217a00036081a43d0001ec80020801b0500ecb080100e97f000020843fe10002ec801e0800071080049d0288b100ba7e85e4007208001fd080037300c869004c593be000380801fa50a42f0802808002590099608012080863f011bbc803803f164004008010250021cc80de08016c30dfd10812c0806f1f007758800e11134400601aad5403700802ea30136bc8306080013301b330819208000615137a480542890d4001808001754535f4802a04cfe0002608007bb073a0c800610000a302f8d88024080098502eb80800a,
  0x8004cd01ebac80c603a48804b8081058f00039881800801a8700be4880d809440800480802531060e088016080cbe90055ec8006080110517007080020800ed50148948042080476f000c2880dc2433f0009008000c7080014b0159910020a3de7000280800d2d001aa08042080021d0084e4806c0802029002304802a11e77000f2bf16f400100b390401380e310c01b0356a84008c1cc2d401366e9bf801640f1930004008c1dd700003081be045974002260123001b80803e410004a08024033ea8002204bad4001a0800da3007d208004080123701d568801a0811167004e7c805408177a70000d4803a08026c900d63880980c7fe8002a07a95c004602ef38010a0816589001964801e080041bcd002880280871c99000078805c08004930645e0801208006df1fd95c802802781c00a208009356648a8804e0a323c009e0339b000421000053073934822e,
  0x8000d3080021d100bf100200800f6b24a9d080900802581000850814e08118cf000114836808003a100641c803a5f1750007a5293e4007c099a2c000c07191c00140324c4012a083bbbb0001b082ca08057d3014b5c8062080e431006658802871a7c800722a2cdc000e083b285000248803608018a70120bc801c2b0674002a0802011020c70803e0469fc00120800683016ff0803c3ba688001608000fb0ee95c81460800175747e8080e84b15f001460830b1d000214818608000611e5e18809c2fd3e0011808003590087308332020a74002428519c000608002f501d64880220800b8918213c802c0800e1d006ecc800604291000220800167060bac8006022500001eb14aac004a40b8b0000a79d0f4010a07a6a80028024498009c08001bb080020900e58100c2080c3830002548036083bc330002b0802856afc0006c02c358000e3311e40064,
  0x3686e800081113c8000674977c003a0800a3d012588800c0802e5b02f340800673779c0026b07508009a7459d40062080a6c1000910803009f2d85000010801e334f9c0060080560f0004fc803a080871d004c208050080019108002a5012681003c08004cf00375882fa4e3a0c002e08004c1363558803208176b900044c80520803c85002070800c020478006808016db068908800a0800ac11ef4bc8036080016f14dbe8806c02cf10005008006a17e0e508030090cf79000010809a3f35640002080563f00122881f0080077301c908818e08019b50049b48052080113901e348817c79c16001e4080308502f5c880068becb400320f2878008a080eb3f00518c802208333fd000330803c1b02e800260800463021e6c801c583adc0078882b1c00180800fb31cbf84806e082ed2f000058804c0805297023580810408004ff03d6b8807833c39800cc0809e170004d08058080033b026ac08048,
  0x23687400f20802e3703cca0802a0807741002444800a080100f00130880ae08000e508001bb04e6b5002a080102103f408807a08018710054dc802a07d9c0001c08002ab79dc58803201af8c003c084d11d000134802a08091610120f880880812ce5000d988324320b80000858b4d001e6080335b031fb48006080130d033fc8806a9b99340026080ce7b0071688010594438005a08922c9000114801e0836a25000138801a08011f502b7b4835a0800a81002d8080dc0b4fa800201ceb9800720834e9b0000bc80420802033029ea080220801efd00c0fc801408cd4c0006075238001e0c7dbc00341f32e40014a7cb6c00d0080e2cd001a04804808051df0004a48110080b573001184816c1f54a4001e08005651766e8800c080041b0727e0803210499c000495dfcc00420b22f000180800515156cc0832a020dfc038c6b126c004e040fd8000a0802329013344801e,
  0x8053f3004f38803008004fd007fc881c80800649002bc880a41534900096080b22d007c6c80604f3d74004610000177291c880f851342803300c3e08001808010e705b9b881ae08002a171a30c80e4080657d00030c803e080092500428880101449180018075c1800660ed71400080945bd900002c8016080ed8b006b40806845fc700006080060d00821c809a048510004808074a70005a0800c080f5d1003738807a08b8ac00f4081afed000534814a02a5e8006e08000bf12e764826e080094d04a2e080cc1bf7f80054055fe0001a37a3740006080023909f92080a8bb77d0000a01fe6c00481342140192080d2170030a882241be18000665a2a14003408045610014f480320803f5f000458804e67d54c00340a5ffc001404acec001c08010a3110d5480440c7c7c000a03f04800b6089dac000687547001f6,
  0x8005a70ac054806a08003f1080041900f72100f809bdd5900001081180824d0d000240801a0270dc0036d0cba0004e080044503517481f2100001160bd2081ec06a888003a08000b3071fc480de085a84700007880321f2afc0022084f34b000090803c0810c9f000468802408001f70847b080180803e87002700802c08006cd00f818801008011470011b8820c08004bd631630800c02b408003a08007574a39ac800c080312100099c805443944c003203c74000ae1f3e1400100804d4103480c8024030804001e082c0c30003c08048080351d0034b0803003f1b0004e0dac3403da080052f382a80804c868f0800440800b29002920800ac1cfa4002a0801ead0a4cb88018065e98006c080286100a1d0802a0fc4d4002602ba30003008017cb007a30805266927c0078081069100333c803808005d502ad4c8072080008b14c2288030080010fb4dd68803a1176540050080094d07dc748016,
  0x800b3f175dd4805208016e501f440800e08103e500174480ae0800de501b7a880340bc2e000060212dc0044084566500009480f00867d4000a08005e708005f3003559004a0801aff176324801207ed6000220803b8105a7ec812608000d302a810806e080028701811c8018087c5910000a480e80827d370001bc8062833930016e06022c004c85d81400924b48580246080cec9000a54828630bf40005685346c00820800a930046b08024080098502b45880368cf724000606e37000480810223002640802a08006f101b1bc8050080141b04f0ac80180800359032d04806401a6f4003c0800e2f059334800208009ad062278806c031d00007e0800f4300a32480e20800fd304614082484524d001c008003d7007a10801ab16244001e080064925a8c0801840c39000160803acd00287480060f8778005a082159b00038480d40806da50007b4800a0939d8000609a1c40014,
  0x4cd968001c0800a3d0152708012080100f0189cc800e08000e304f030801c08020ff025ff88012081c6c00960800d85059d7880180800fad0044b8808409a11000320801ead0a9aa480640800a13011e74805608065110020f88094080080501e210801e08010f309201c802a08002cf120480802008e9c0001028c320000e18bb6c01140800b15070de4803408005b30066e4806608001610cb7a880560804451010834800c2dd1ec0034080032b0800581007bcd005608006d90301308048200000708000257a3141008ada3f6c014a0800329090e78837e0837c7f00004c8016559b30001a64d444007690fcf0000c275628003e08027af00083c800a08cfe8004464e1a00070051b40003e07247c0082080028d294fc08012c9114c04940a0cb40010080723b0002948012082d9410005708054279f7800081a2688001c15bf4000660800089080010d95ca55015c080a55b006864802c,
  0x4b078002c08001010324a08004080018d084ca880323e938c00240828d51000394800608010691cb56080840801d7d0300f880480801b7f13e488801e08001cd03625c80f40802629006204800e0819675000cc8800cbba390005a080009708788c8024033f7c000a01ffe0004808014cb11c07080ec1810a8002e080021d036d8c826608014bd00cfb080160804b65004e0c859a0800427d03bf0801208003df8cc8d48014080114505cee480d0080763d002d3c800e042278000606f16c000cc8541400280aae8c001407640c00242f5cdc006a08003fd0051f0801208057ef016644805a20d19800320800709b824e4800a059220007e0800b993e0dcc80204262ec001608e65f300001880440cb750001c08434d5000048805c08006df015a4080e80807eb9000630801e08006d902ed04800604add800d4ae6280013e22251404de089358007e7741740002,
  0x42aec4016c080681100054c8182080c3a7005a38806a095ed4002a3c9390000808042d30006408012039d1c002455a264005a33f1a00046134cf40096081354d0017b88078080243d0198d8800e08069c10035ec800408066b500216c804e79df8801d4755b50003e3236ec016c1e7ac4012823bb1c012460917400c608006fb0063d880020b218c003008010a300134c805e0800b8909496880aa3624d4005e086e4350000a8801e0806d99003d44809cd07754000e0801c3d0019e880be0713c401080a1d5400d8080201100e5a4801a080035b0466588004086b485000060801a02447c0012791c78002408005cb04b940802a083b09300008c809608065f3024f40805e13efb4028acad3b0030a081d4050009e480448dcb74009408028970009cc81fe0801271005250800c9a7a18000230204400d80802add0015748016,
  0x8024f70b5ac88022a7bcd40008037b7c003c03b984000443cc5c0006367068006808000c110f2588024026de0004808033670051d08028142a4000060f312c0014080061f3b583480243eb2ec00287cfadc001e080ad800560fed9400848b55a400164c5df800bc0800c25008c2080ee0801c9900387c80123c4020002a08002390079a480324105280058080019101087880140575b0014ebc7b4c01e808004eb0083a481a816a03400ea01c4400342d6d3ac00500461e400062f09300028cd5cc0001401c088002412ef50005808000950800097060a21001a082588f0002b480540b4734004e256e08004008010bb02365880bc08005a700ad3081060802a2f00bde4804208045af0005a08014052f5800160807183004df480563417e0000c0802ce902f7888136d2b2d400a4,
  0x27950c003c08003e501507c804604e3900002d59a9c0030080664d00484480040809caf0002ac800e080328d001958807e0800853004bd4804e08008e901b9b0802a4252e4000601d51000124b43240082030b580074b39fe0006c0c68d8003402862000ae02445c025a204590011808000bf0800115156c6102661cb9c402ce0800d8d00256880501c24b8004cc2d540002403da88000e49147400b81af85c007408003b900dcf48036080f44500018880420822d1100029c804008058a300237c8002080014b16ead0804055cf50004875dc8000200800b8994274080420800f0701b3ec8082080d69d0015d880240813447000150806c714678002008005cf00383880065614f4001c080a7b900075c800e0804fff001c2881d208004fd006c6c802a10c20002a20e2d6c0556040a10002a08000c702496c807a08003ad11d1488018,
  0x80363b003c90802a08030fd001c5c801e096000000204f00c001e1733c0008e0801813027624801a0804025057fd0800c2a14c8005808011d700e8088008022fe8006a18bb4400500803a4b00052c80d00803f41001fd480500802d0704846484120802e1900204080240808939003228801e1ea8840158080b795007ed4802e0801229001ef0800808000bf06a2a080181ab150001c0800685008d18804a097594002831445401e808007c30020ec80c0080538f003824802e0258780014369700001c669ee800060484ec00e42039dc00b00804c730036bc80701cb27c000e0800af1020728800ac22b2400b401e0cc0032080050b0a3d7880b896dcf8055a080138b00fcd4802a072740000408bcf1500001880081cd0a80010039c78007e476fdc004ec267f001f2341f34003c5bebf4003e0467780012,
  0x80078d002808802a080010118e9c4801e02e5480050080605301479880042dde00002008005cfb3fec080360f9e240076080065301bdf880a201b054000e4bbe18008408004fd003200802a0802ea300a484800a60c8e8000643f9ec00542f3a0c00741b0de4002e02ade000260801e17001264803408444e30001ec82a20800139013198824405d42003720b4dd400300801d09000e7c8006030ab0007e8d9ec400b608000df080028105640900480b59d25000008801808003f51163788046a5be7400748c5d740024080024b37b4dc801e01d470004e0cfeb4006a0806401000240801e09b75400261cfac8001208021dd00233c80542f438c00b231cf3801e8171128023208007cf0a886480c0dc2bf401460809feb0002f882d43960600008040850001208129af001144800a0800d13002c88808c034e400058,
  0x8004c700b95080481cd6600084080247f004e088036ca762c0010083e7e5000114803c080011b00d17c801e062d4800381c9dc8001c05de7000900800a13065010806008000b30800151091471002a423f240108963f6c01e008033670009fc81a402f0040302083a0730003e0808208289cf0001ec8008080607900182c809cd3088c000c080118d0033f480720800295008f1880040637b0001806066000380800515cfdc708046031944004a080344500143080280db900001e7814c40008468ebc001c08000c508001a50d0fed000c476bd4009e08228ef0002c8804808151150002088040080003d0d105880328a3e5400544380a400be080044903b4f080aa0801981000b7480160812b570000f0806208062e9000934805408020110ce6fc84560809a570002d8835856011800480804937000ca880140ddbd0000a083fef900003c80140acb34007c0803eff01401c8012,
  0x8002ef084418801c2f8a10010408e9f33000038806603613c000a896a48013e0802983010ddc800208000ef018c6881201d0d3802200817a13000a9880f82c8c880030079708001616e5f4003608004cf048900801287f71400a208000c70800419015379001408020c500d6f08120085e4690000d0802a13fdb4003c64b4e4032a539b100064d5c2b80026080025108002ab0064e5000a0804fa50372d880380800f5b01857880040802755022770803e6c9004010c0a5647d00000c80560803f79013130807c0800985001b7880322470dc00100811b1300381c80660800fd108da68801e1ef83400e466468c01d0a060ac029a0cac3002e608095ad001cd480200809ef9002f3c8012127960003c7b2fc8002808006650043088012063e04003e125a980012a0e184000c08b7cc003a08027370197b880a2081b619000294803c393c6c006e,
  0x802cef002fb0802a956704008a01b35800120801c4b0074cc806408007556a5edc8072197cb800244c8510005a0836e710000b4800e0822f9d000ac0800a08069890018fc808005435c001c0801e2f092d24803e0801e2b024c5880160fa58400240800407006d74806e0805d79000d48802a1bff2c002aca310000100800095027420800824b2f00004b8f158003075a96800480ef958012008ec38038c105e80002aa98ae400725e4dc8004c0800d87005190846e08001df05820c80780802d4002c080022d022fac8046080003508000a3103e0100140802e3f0a8ad88004939930000605a354002c0227bc0010080062f009bf48032081cd9b000658803602ee2c007608010930011d08068091eafb00004080302c69200066080145901c36c80240803ee7003b9c80129c1e28005e373ddc018c08000c12b769481a0080349d0076048006,
  0x80089b00396081320801ec5000bf480c008043cf01041c80080804a810285dc801c03315c001aac58c000ee08188a700144c806e89e4d800a075a5d80044080c731002bc0803c62798800be080031d2998d4803e0801e07004d5082a0080058f1e5710803024ee90004c128898000c080062f003480805a26ecec00500803995025a44827a080016f011a1881ac2d58a000760800f95004a4c80300802867003d74811008003a902cc54802203f8700054c28cf80020de186801600801c1906ba18800288261c000a08044ad00093080680215e0004c085decf0002288006098184000e0800ae500296080b202b74c025a080535d005a58803a0cc57c0008080077300620c802208000430972008026347384007e1a32d80118080091d001f08806e33b00c008e0811b310000f0806e080028d22112c801c080f3410009fc81dc04732c020208001b77df4c08158,
  0x8005ab0cf0e480320542180018745408003608174d30005cc809a080975b00ea48800201b50c0042080059f0084d080940800ae53419b8833e081e2230019cc81ba08036bb0006188062081eaf3000094800c029c0c0004d3d87400260a90053000008800c0858f550000708030468d70039a08030bf001314801a6ea2f800280805713002418802608276e3000ca4801608001612d5dc0806c080006702a888810a09730d700001c800a08086f500774080122c5eb400560800de7004e108042080006d075f14801c01a49c003c0803e630006248038080585b00761c800c0579a4009a08006fd369780807208030a90016ec81460800883007010801c08016cf001b18810a082401900010c827001f7740192080010104334082705062a0000c02e298006402b200000c08006c50034988080704e2800b808005f30063a88012080023b1eac7480ba916e60003e08006b906bfe4800a0802c09005eb08018,
  0x4d8dc00280d9044004a139cd0001e0868f390001ac805e0801763002fe8806e08019c7000ee480644c25940140080151101ab7c805208016b512d3b080b6084d2a900019c803cd891dc007608001752f5800803e2599e400940800a3d0023dc817033beb40270361a840006935ab000040800095d9be888012080003509ba3c801e924e8800ae080164f01f3a48008085dd7f0000d4802803e07c00620800097217348800c08009eb003f10802855f2c00012080048100378c80f80803b5300533c82020fed78004e7d11bc004429125c003c080282101c7e480c4142b6c00d20482a00008080017f2fbbd0800a08152c9000dbc8006087fa23000030802a08000970ab6e4800e0806fbf000340838808006fb0ef61082dc5211d800983895b8000c0800a57078c5080180801af300b78080220800f4701338c800c7b85d4000801a06c0064ab3bac0030,
  0x1000065d56630811c08011a7090bf8805a059cd400340c3a2c00320f3e4800540835f83000070806083a2b00010126e7000020801e490007cc800c0801bbf0050d480120802c0f004ed08024084b3801500801e170042f8802208028db00b0c4809c0803b030041c480440888cbd00004c800a080a65d00a170803e05f4dc013007b8640354080061700a8fc80260817113000b80801e082f4fd0000ac801e08c5e800467df52c0002083f0e5000208803608084110140cc801e02425000240800ec30b5b0880580804561000888804a08032cf00502480520800035080003d83c221001e6a1e5c0054082f0ed000504808408003f58a9c9c80aa081b9370008208172b1b64c03e00815c3100046c801673149000180838dcb000060804208002cf00f9cc8026092c5b7000010807008002b301551082880842a1f000060800210ce5c002801cadc008c538abc002808003fb011694802c19d36c000c,
  0x80385f02007c80061e8ac000b40430f8002a081807300024c803008231250000b4800808009eb403294808408004eb080075100544d00c07d5304072cb7d5d4000c0802897030cdc801e080486b0168a0800a08034f1001554803c0806fd7000ce4802acdae8000300800fef12282080800802fe701556080b8080071f015690803c08000b506eaa8802a9231e40006080080f04a17880181e3ac8004ebd7bb4006215be1800360841dd700005c804c02f2ec002a07a8b00122c6e5ac0012225358006c7e325000340800be9003a98801808c388000e026e240004182de4003808174b5000374804608002bd0286988126088afb500009c8690046b84004201da4800500801777007c488010021378001802f20800060800cf1051c54806836dcac006608000970241d080340801229009978801a273c64002e08000a70abbb8803808004450c5c38801c,
  0x8038b70447248096081b5e70003f0800e0898f4001ec997d8000a080078d006444803e080cbff000aa8806c0836dc7000070805a080031303400c805803a2b400020800a13001a38804e4182dc000408006f100b10c800e32d7e80010c8ed28001a080094d006e3c800a080e4530001e0806c057ac800185693580062080bdeb00017c80a2724c100028080018d062d00800608012c10332dc80380801a3504e22c804208000a3080040f08fc01014210d994006c161bec02640803f59000e64843e082c5ff000c6081b0080094f2d000080364259ac006e0f1288001e08035d500fc4c804e02a3200042bed8ac00280829e210002ac80021edef8006c06e1b000248b2398003a243e7c0044b9233c004e0800b230025708016929334000c0804c550004d480501aa7e40078029a3400480c7ebc0072083cb83000068806008001f7072d8880be,
  0x136f9400101337dc0042080a74d0088b0815811a74002b60800209007a6484b008006170029dc80260a6ce800120bc8dc013c080017b0edb7c801a2a5fa8000a080f96d00021c803c0803bc300201c8002038168001c491d30005008047e100acd08028260520003205f924000c084fb610000a4801e06b6c800520800d01015d5c80423b5ec000140806221000b18810208015b50010ac802a01c340001208310130009dc80524e4698002a63c0fc001208043eb029b80801408005b3003d1880d208029030005b483ea08015170156a0822208009230a7f9c801e0800a21004b2080340801a7d00a1b8803636efc4005a0801de1000ee8801808a7beb000018800c08008e9705b7080f008012df0417308072155d3c001e10ef9000240801655092a18808408034ff01e6c0809613ae7400240800ceb003f24801e110bb0000c08d66c700007880485900b80006,
  0x8002d7009fc4807008000e30159fc81200800d8b2bc6a48192080fc37001e1882ba080045d0066bc812608004271600e88046097c32900002482b8082ec850001a4800c080024b186fcc801a080006d080033b0cfe210066080c9df005fb4800408001d300c9fc805608001b7008b6080220f2b74003c092ba400442e1ac4003008013df08ce4c8028080402b05c094806e934bd0000c080010108002c500fd89004865c4880012081db790001b4804201f940009034f06001c00800ef9004ce0831a080121f304c1c81fc08019c7182b5c800606ded8000c072c90004a08006a3046e8c80104f697400260802ae3063d708078019ee001e66208ac00540d4d7c00180b7b2b90000048046649d10001e5b5534003808001df008f2c80287f6b0c00244e74f40026dc8320001008000df087c00801ec76254002a08007610eae708012080038f0800481005c4d0020080021d00ce2c802a2e4a5800d2,
  0x1739a00030d06200001a1da32c00103bfa2400547dc84400b408000490d121481ac0824acf00038c800c080166d002e6c801201a04800de080102100aacc805a0a943fd000008801c564060003e08029a7006bcc800a5a53d001020b61240060080023b006d2c800e0a7d70001208000c11a7a84801802f5f400dc08011d70b558482b8a30944000e0800e2f1633d88268085f7bf000078806eaee41c008a0209f8005208116b900038480623433f0002a08516910000dc805e080008b0cdf2081ca08be007000034801208045f501a7e880360b83dc005e1dcc400020080002b169400801c05f268003e100324001208012b301da08806608000e91695a4801e043760003c0868f8100002880340800cb50045c0801a1c23dc0022224058002a0aab09f00000c801808004270197ac802a309030005c09ebe8000c09b64af00002080ba,
  0x8004070bc468802e11676c001e08388bb00027080080800dd500c5c080585e13700008080007f080019104bf8100164c728c000e01bce800280503b80062279044000c3e0414003608008830079a08046083ab7d00005480069452b8000608148e700288c804e080082384e460806661ac4c00088cedfc047a1ccc9001e40937c2d000018802c030650003a08000df0435e4806e05686000040367f8001229a354001402d13c00ba0ef57800ac080044352e900801819e210003c08000590762d880e0561a18003c092f6000ca0803d8500d0d4803c08023ad006c0c80a202ed70001e080346900600c8026020cd8009a0966b4100000c807e08004270170e8806e0800ce30083a482aa070938002a0559d4005003367c001e2ec7d80088080005957d668805408047dd001500802c080fa51000a1880e208006832fe35c8042,
  0x755fd0000c062ec8003208001a308002a1021d3d003c095c15d00001c806408008f90018e480c6080010708001d30147a9043201a4fc0240080003d047f7c80020800185205ae0809c356b18006608000b508003ad06a07d00540fee4c001e0801297246268802408018d7001db0802a08d62c001601e450000e19d3d40022080077300ab30802608dd24007235b8e00040d278600020081aeab0000a08070080127d472e00803c080008908001c9150529002422a340002a0800fa3090aec81020802a6501bf488006045a2c00060800971092e50808c08bcc1b00002880789b1518000c14cd700024a791e8000c33ef500078250760003c0800cb573b608807c24fa5000620803b71018034869c08be65d00007c80640804fdb000774803c080980500050480120c5610002008070c7011cf080220800b4701005c80ec05142400824644900060abeaf00018b89440002c,
  0x8008270547f88026080554f01ab34801e233c60000c082d8d7000238807ca469d0001808010a530bbe080380800b9b0014b0801808435110002c080240800a8104fa088042395a340012246550000619b1840024080069d226dbc803a0d3368006e03ec4400a20810e1d0001e8827001d16803100800cb301e978803e080025903029c800a080015b021828801e7b354c00ce08000e507760080847704380198141ab80252080618b00377c8010082a2d7000b7c8020080201d00130480300e743c000a08005b3072e70806e425c0c000a5c8aa0000e80768c000a0815401000330802498f418002a02372400784df0c4000c0802f51021a8c801e08006c5128c10801415d7480046083a00d000144808c03039400240815b1d00150481c247d99800642dc03000022fdfbc004c0804f3f0018fc80840807f6d0044348018080023b0074648006,
  0x8204a700043c800a08000616abb288018080089f0097f880140b1830003a08000b508003550995ad0036ba5d30036008080410178b081ec080003d0800049076ea90048082d97700055880620807d530010cc801c0845ac000e01acf0009c08006b90082b880040461700014080025100b8b88012080011b080018d0156bd000c0b155c004c080e3c900588c80900800c311beed4821e0805efd0005f8819008000d308001a301ae09002c9e17c0000608004cf0090d4804e0802eeb0021b880ba033d3c011a147cb000cc080118300143880a651039c00840800071080042d05091d000208001df0a7c00801005ffa00050080058131b8c080ac08012b90050b8806c07d550001e0b825400142773c40094050964005c5aef2400b4080019900ce5480a2080157f00d76080be062b2c0006080008905fd188156020a6c0438080491f00378c802a080af43006c7880080a1f18001c0801327001260808408000b3b3ac188018,
  0x80af9f003558830808175db00090880060804d830011ec804208001a57f0aa8802808003730415c8801e0830c470001a480200804445002084801e080004704f6c080ee0800095acb69c80986781dc0016177e580086247a44000a081fe47000858802a17d0cc000208007db12977080c60de6d400b40804a4500067c808a0800ed1001048807c0802ba9088410801208007eb00eb148032082adf1000988801e03f32c001e0dd630035a,
]

theorem S0 : RSFrame.seg 52999798000000 52999798997752 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514100011145145555105145141515555554555545555555554545154555555055555515555555105155155555555145545545145155555554155555455555555545545555155554545555554555555545555555155555555515515555555555555554155555555555555155555555555554555555555555555555545555555554155555555555555555555555555555555555555555514555555555555555555555155555555555555545555555555555555555555554555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999797991808 0x0 D0 7668 = true := by decide +kernel

theorem F : RSFrame.finOK 52999798000000 52999799000000 52999798997752 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514100011145145555105145141515555554555545555555554545154555555055555515555555105155155555555145545545145155555554155555455555555545545555155554545555554555555545555555155555555515515555555555555554155555555555555155555555555554555555555555555555545555555554155555555555555555555555555555555555555555514555555555555555555555155555555555555545555555555555555555555554555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999798 * 1000000 ≤ n → n < 52999799 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999798000000 52999797991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999798 <= b) (hhi : b < 52999799) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999798 52999799 RSData.cov b hb hlo hhi
