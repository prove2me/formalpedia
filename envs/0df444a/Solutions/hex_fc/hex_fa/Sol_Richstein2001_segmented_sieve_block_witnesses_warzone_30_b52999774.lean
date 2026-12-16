-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999774
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:53:45.192488+00:00
-- url     : https://prove2.me/submissions/08593267-96a7-4123-bd90-aa3e10767c64

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999774. Every even n in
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
  0x100009db9e33082e808004190800463013161010208016bd24538c802aad1ab8000a20283c008a1517a000064a2c1400140800bc3002eac802e0804a570017d0801808124b5000ba080060800199c5c244801e202668000608004a9005c1c8020080baa1009f1c801008136f10001ec80480802a97068ed480e415c4a40122081568300017082b8c23aa0002808000b3023d908072080022d53535c804808c498100003c809608007e100d8908096059a2402060801b590035a880ea080701901b77c80060ea0980046080035f0931bc803c080085f674a84802a0801a11007080801808003f500471080140338f800b854ffa800600b239800060286a4004e78f8d000420d5774002c069ebc002e1048380018354b5800029246f4000c080055d00f5a48016080040f0134a0803208069b5006704804208024850042b8805e087bce5000084801233b688003e086b5910000449632,
  0x8017ff018d508038088825f000040803a0a9fd4000c0a7f64008a0800425011be08020080dd690054e0800638a8ec00ac0800e5d02112c807a119218014e08086630005ac815803c91c00d808032f9007ff4802234b7f800060801d4100a5e48054080058f26bdc480da08001c90082a082dc427708009608013d90e61ec8034273f0c0032049cd0001e0800c25001a1480280800517068c6480300800eb700912c803008049df00dc8c80f008000b501d6dc80122fd7200042080024b012b94809c080064d013e84809e080065500284880e88842f800de08001b108002b301a37d00f2067508027408002234d253080f207e38c002202f1d80020270bc800340802363118ec080500f63200006080146f037114803c16f1bc001e46a0e00006080103d0026cc80224bd17000480800f4312c000808006f500000a08001bb04adb48036bd5e80001a0c160401ce,
  0x2f811c001a2daa98003008001610276f880c4291ab002400844a910001b080c6162c0c0020080300d00920c806c090d84003c3c9be4000a080080f0402c08014979cd8000c080c499001480804e080184901847c800a0802849007f50806c0831511000078806808c1e802f408004694c9b40808e080011506a44c806e0804a45000e6880940f5fa0002c08054550029a8803a08000530800119062605001a080007f071da08046353bec005608001e71c83e88060c1932803340801183007bc0803009e3a0000e0815061002dec800c082b9bd0000d4801e0803983015fb081d208a9ebf00003c82ee080013d05c2b0802a0804c790020ac806c203d0c0008080c43700055c803c08005cf09ac0c800a0800aed003528803e08006cd03e224808208012d100a9388008050198001e0e5054025008023b1000a148014299a14000408000f1082b84803664c0e0000e080944b0005a4801e0875a8004c,
  0xab2e2700000c8024080008b7e1c7480300805cd100402c807e072f300024881328000e08007b5019b1c8078080020b138a848094080116905052c802408004cf02b20c8014098494000c08685d50001f48016080150b002640802a0801c8d0026c480304b660c002408043eb000414816a08113590016308130331b30016808006fd0b2bc081f80801609001290821608169330000e482a803ac9c00c40803139000bc4801a049348004e08979400a20805c870088888030080b3cb0097e880060a259c006608000e908001cd0c5f81003c08001b70f61a8800a08000954069ec811c081c40f000c7c800a028ba8005608004eb27f7cc801c08004a301203c807808002a50065ac8020083a55b00008c80ca08053ab000900815e0800773560bac8148136884008c90fca4001e08002e706aea08064d9555800481ecb58000c2b2cf00060080107900555080980bed00009c01dd88024427b340005a,
  0x85b0cd00002c82400800239013de48016080044f00aa8880060800bcb0015b4802a0800b1101cbd88036080004f08003f511e6d5003208019c7032968820e08005ab005514806e08002591023e080040808e8d005568803008d741100004881c2081da610002f4806e0312f8009c439e20001e0800cc701a984800a021c9000720809ba700680480060845a0000e75a5ac001c4457dc03980d8e3c0160081c80500042c801402d28c00120820717000af0800408006df373ab8802408001392b764080120804bcb00114c80203b81d4009ac64668009e0803dc100059c803c02352401a208122b30000f080723f246c00120801997064b4880800800641009bc881ce0800d85002524806040dc5c00340800d2b18b49c804438034403ba765c98012c0762b0007e18fdb40004023004002ad30f380050082bb71000088804c0808d9b00960080120808eeb0005ac801e20e9e00006,
  0x807cf700e250800234a0ec001c080015d028d4c80844f7e2c007408008db02d58c802208000c502ee60802405665800484b3348000c080f7870012f08018809c400084080a153000ac8813407f330065a08097d9000efc802808012310032c4800805e3fc0030960ab4005808003013bb77c801e1bbd30001a1f6fcc0004080445301488c802474c13c00300801297000fe4810408004eb0033bc800a080118d015210803808006df010280825c080f94100292880300801ac9012138801e080017f1dc25c800e1dbf30001808b6e49000020801611439c002619e638002a0800133080045d011f6d000a08001f70800265017701000c0dbe2800b605d824025801e45403f6080142106dea0801603b75400a808029e3011bbc8002080025f423920802a08012b50201f4803013ecdc0034b1db84004e1d93b8007808052a5001ba880360832dd100015c8054080317303270c8038,
  0x80062f0039fc8026082e0c100039880540801675008470801040eb10002a0d41e400c608010f3040470854808006cd15380080062e98a4002a49c0a000942be4f80020080332b07bb38801e0b660c005813452c007e080061154ff908012117f3c001a080033700a04880f6172edc02b20802e030006288058741a3800060829cab000084805008030710026b4803402ca24000201af6000420803c170013b4801008103a3004e3c80240800f7f00279c80660800905adf298803008003970bf38880540801ad50146a0807202e67400f62ef11001fa0800d8102e96480dc080295d06e24481708ba51c002813c5e400060837d8006c08005fb144450800c0804325036e28800e080592100e6bc8040080a355008ff4801a08146e9002e5880f62ead7c021a0b21b8001a0218e4002e0a7568011c25e140007e0800e210b95048030080035b00ecd4800a,
  0x800ae53d1a6880c408571000120801dd7000d8c803c063d8c00d2068e50006008095bd00045082c6c4d1ac005429e8ec001e08002a1477a60804e118dd4002202e140003c0c4a58008608064db019ea480109be83c0018209034002c09cd46700001c800a058f80005a0fa14c000c01b4bc0042080015b08003f503057100c806112000540e26480022080052f040ee480fc082e3a900074480b60ae610005a081466900010c802e8c3dc000028209c400340b019c003e08026830027b884d80802b3300dfc880122e490400083d7df40078315524019e1eb458000ad74b3400380800e1700e18c802a080474b013ed0810e0d702c0114080018d046aa4802201b5e8001e080801d003bac80300c88d400f008008cb037cbc8048143c1c006008008ad0f4fa4802a081af030018d8809e10ad1c0004,
  0x3177c00480652ec00c6080034701ee88841408006f1173850833c1fe3a8000201bfd4003a08009350dcbc0803c5add58004e618654000c08c9dbb000024801e1913280038080e53f000fb8804204d524005e113238005008060d9003388800c0a4ab0001e08001af21f0ac8054250994004202b9a800280801a23001d88804a08143e100050c809c01f61c0022dc4fb8005631f04c00841c06cc00300577c4016c08ec5c02189ab10403540847b5500013480e4082f3d5000064807802860400046437f4006c08027a707d034801a5048d8006a080007f29d0fc804e08030d1047628800ca13490001e0b2c5c000608002d70800371010249000808000b30299d8807c08001610800167012241008008001517d8340800408023590022f8808c0ccca00040081f69300162080560e6e3c00a808000df080015d0363c502460800871032e488180,
  0x84c24900004c8018081da9d0014748006210c4000400801a8704dc408018082db65000570800242047c00d06bb79400ce08001070d11d08018080836f003620805802da5000200804c21004ff0801e08011d1001984802a3e33e0002e08076c300ce04805c051b1400120f00280054156040000a0813531000174801e08003291df7f0801e0461dc015e0813c870010d88018026cf805884fce580022095f340068080402b001a0c817a11e09000180807415005d80805409cbd80070080011900f8e880121f73c4008408cbae500003c800e080a7b90004308010337890004e0e2e6c00540800ce50b148c8056081b27b0000e0805a08067df00050c8022080017f08001df012a090014080037301ee808016080083f006834800608394330000788062032a4400ea01c15000343c7ea80012080025115708c800608000c508cad8801a080064d014d4c81720800581030f008006,
  0x32045800100800557115d28806201de7c000a4f0da0003808028970d0b508088080016701cf20802008006fb03a1e0802a08024bb00203c804221ad68000cbea5100024080052900335880480800a7b00fde8800a0815b0b0014dc800e2ebe080042080392500247c8028081b1ff00030c80080800b29273adc800a081e3b9000150801a0807133019a5c80720b0f48017e02dce402a25922b80490285b88007408001e70800397015bf1002e08016b50026dc800806407c0030080676f0174bc800c080094d00737c8042080009d2056288064084245b000060804a28cd540034080161b04032c801e092e6a5000018800606f5f4001801dd24007408139130002448012080011b080040f0175a1002a0801f4b0133e4807262cab8000414ade00036091e0c00440814f8f0011448256080018d08a54080f2089bbf100006484d208001c101933880ea08065c5000a2c805401f314000c08439c0014,
  0xd42474002e3176b800540275d0001a0800f590f88ac802801a55c004e08003550085b08014080321d00069880280800301c230e8800208ac79f00007c80d608001e72d418880f60801efd0010148116081f49f00011080580801b3b07242080ea0801cf9036f548056080006163a6a0853204743c00180f8cac000e08008ef00439080062e9e6400e4080085d0a62c4802808f1add000024801e0802923078b70800801b580000a08009891ff194813a67b298001252cb5c006624c608001e5c1964001c07746c00300812d1900012c80b408023530f7bfc805008c72c10000148028bebedc00300803b9b000f9c802410aafc004a08012cd016ea080b4b2d348005a6734ec014e0800cbb003c1880ba08008cb11154c83240805bf3001ca4824608014330019e080d80802069033db08014114bf8016812ffe8001c080004908000a71f26c1000214ad8400400d17e40032,
  0x800c0712e58c800e036ef00048080478302882080be08003a14fe96c80120800065055a40802a525bac004474f3b40060026cd400400801529003744800e038938004e1c25b4002a08000b502b98880be01f23c00e40803b45017304852a080007f289c0080280800e35030270807443b87800240802aeb00058080240800779aa2738803605a20c006a0230280008334418002211034c0038037fc40010080097101a064801a0800f7f0ae92080ca0804c2d003ec480a20c7ae80024080025f02cc4080260899fad00005c802808000df658e5480060801a1103ae48809e8466ac004608007cd083970834408360d700009881a4080010108003cb02528104ba098f04007e096270008a08035990057b480023689c80022080058f09c09c803e0800125131ac88016094adc003e0800dd5005a10803c0805c47003448801e080c4f1000afc802e080004908002b30a66810018082db4b000330800e,
  0x800cfb021cb480080802a010ce74c802407fb2c000a08016af02fd9080629b17f4004e08018711f8f10804e216784006a08004cf0b7a80807408008dd01907882dc034a2001ba03b88c016e2000003080007fa0ee714026080078b0cb5e4819c080128f0100a48014083956f0003ac80540839bd70000ac801208005d50510f8803c0ebc6000760811261005334803e0875a0f000158800c08004eb020de0801c2a9a38009c06def000540853f80044063880000c080013300f3288010080a5df0040f880200806da500084880484d72c8000a03bc340044080622100ab2c807601e3f000c20369c4001c0813f6d002ae481b2080b32700017083240e82e800ac29cf70000c08003f5574fc880200828057000238803a08005fb0515348198080024b1a0d9c80f273a89000dc08017ff0477a8808408003710495908030080004f282a508026692044003008007cd0132ec809a0802197019e3080a2,
  0x800b991f40c480240800841018864801408001b702764c8078127d3c0012084234d000038841a3d424c01385d188c001e0870e8000a01a724001a08001250631f080460802bfd0032dc801eb78dd8003c02fdf0002a02361c00129412680012056ba40014080028301edf4805e04d4f0002a4d10540042124f08001208000c701bad4c06e080184300383880f010589801ba1e69b4017c0204040028081a5010005648014049d2c003a08016e5098ac0803608424d30001ec801a1794a0007c3f2dd800066604ec000e080025708f60080105ab2e0002a100006d7d3d5480860804be3003b8084cc101778004e0800a490017ac806cacd7fc005a0770400014082784d000148800c97fb800064ad46480020081181b00164880120bf284004626f8680050080179f012c28811208403190001448024,
  0x2be1c0028082161d000564804801d7e400f20800265011e608082080132d19aebc80a4081fef70000a4804610da7800a20800119b61c3c801e267ac8000e99b06c0004080285b014a9c800e08003b9054d28806a4026cc00ea08000c1475320827c0216a800320800d2105894c802403b8c40060080250100c184801e0821ce500118081a8130ef0034837ce60002c0cd4a80022082afbf00036c8044bc474c00400427a4000e021a60003606e8dc006a3bcee0001e0914e6300002480560800517010fe880300817daf00023880660805abb001fb480061d5d80001c080089b05d768800ca1d51000c804376000a0080e9d70001e0800208058a9004bbc80640800dfd0452c4806208008f9556c70801e08098f900049c804e082e4170003f8804208064f90178fc80d858a00c007c48765c00bc08016d327acdc84060800e1700175880020d234c0004,
  0xc52168016e05495c004811f5c403720804c7300992880220800611006714805a0806c7700225080364b02340006080416b0003d88084023eb0004e04467c005c08049730082b480366d1510001c0800a4911d648800c0ebda000680801c1300b5108028080031d08003c700c78100720c3c540012080004708001c10376690086080dd9b000214802204cf08005a0305dc001e0834681000888802a08023590f2b5c808c080002506cdcc805808001332e500c800c08000e90358a4800e1278c8003608019330288ec812419e98401ac9dbc4c026408197bf00125c81b0080d3fd0072f4800a025b60001e080503f02c424800608004c7004518800621ee8c001404aec4007e080595d004e9883d81d9998002283490c003c543f840002398ed8007007ebe8002a026e5c005a2cd0f0001423270800040804541007ce08018a781d00026,
  0x80da3f0005808010080080f03a9e0814c059c1800480209f80016080422300045c80260813e1f0005c0802408017b3008308800c066b20001e07993c00184281bc00580801c4b011b2c801a09301000700802f29009c9080683ec3e0012c081e69700012880e40800dab0016c081ec0800269acc508807c08007c96be0508050453250002a01c4e400820379380014083087100005080780808dc5000460806c048928001608095e9010fa4806c08003e5233f1c8006080023328ef1880a808006df015fa880a260ea8402ac080049d03536480b60800b2301fd60800408037df00af68801808018f5000948802a8c06f4008a0800527036480808408001eb00787880de080abdd008e14802008000c1030c34804c89e98c003208093a7006680803008e1f77000020802e0833409000054808c1bec6c0216080474d0074808112055764005c612cac001e081d8e50007288024080002f2e6ee08054,
  0x92aad500002c800a081cce70000908030217b9000020800bf501065480460804f7b00342080ba06d9bc009204d9f800100da95800d40697c0000a85dd6c006c084552100003c80200ed2b4000c0801eef002bdc80640c95ac0026080036d60aa3880760800b2d111e94806c08024b5061644841608030cb006a788288080044f018b4880a80817b990001188004022170003010ccb00038080021d0073c080ea0804307031354808408007e101d0cc8144081cdc500032c803601d5d0000627fb0c00180803fbf020dc480281a75640030026d54000ebedf68002224fc24003c359c7c00208277ec0016d356c0000608000d32d7c448006c3d5a8009c0800e2100c3f080a236e184024609dfe001b685d46c00980b9a621000004805401a104031c08007550175bc80e404163400249eed4c000e17ecb8003c,
  0x1e938001e0801b5900503c8018080051b02b5ec802e0801387298a10803608017b300ab6c801a080e90b00055080520831a390000fc800c0809739003954806808002390107a480ae364d980010cd34b80006080402b00fb1c80240800c3108898c803e080319f001118801008038b70019f8805ad460f4000c129594001e08035bd00de308078081db1f001860800c08008690034c8808008000ad0a43f8803641c5fc007c04c13400cc0801c550009e4801e0806dc1019d1080240804025000a98800c080003d08000e3098671000206d5dc001c076aac003028eda402786b7344000a05e0b0060c0800137015768800e0801e2b18133c8006027530003412d3380008348038003c080130700272080060800223080028d00749d004e01dd28007e08034370661dc819c08007130b034c8012c2dae0000c08000431dca1880209b38880010054708002a0868f6b0000b4805008000976a26c48048,
  0x287f800b208082fd00498c82ee08003f5376d28817c080037100ac008048837250000a0801d6900d494801208000fb01a9e8802a0800649108a748020022f3400340bb6bc00740812805001aa4807208046c90032b080960649f400460805c2900085880364f0b24000e0801b2302f8d080fc0800b6f5e9298801c080001f080029544940100020319dc008a1e53380064036360013208104390000fc822201b0780288049788003e080165500356c8054028bdc0034080028329502c83fc08b2e3b0000b4800e08045110118b880180eb08800540800b57089750802806c1200002094bc8100001c80123f5cd800067bd15c002a0800c6100138880120800161024b3c801028c104001a0805d5b000460803408370b1000318802004efb80004853230000c0253c800180801fb5023b38806e27f3ec001e080602300bb10871a03b84c014a0804a5d03f06880a8,
  0x803457001a48804c0800cb53b0ee080240806403012c1880300800fd900a6f88098d43c78006c080009d08000d301d9b100a8398e600054309758003c0801297016c00801073a0a000207d89600052080109302cfac80300801b65019224805005fabc000c0801fff00244c80be080038f60cd388008080144d0d0888808408041ef006a30808a0805d0b00ab44808208009e30704288186080969d00075c803e1a9830000646560404f670f00800360800191031d4c800e0800cfb001250803408000b301c188801205994c003208006fd9bb0c08024131a6800060820b400762ecb00005c18ad08007208be98b00001c8028278754000e0800ed500311880280803bd1002f2880c8080011908001cd0ad43900fc0800a6f5ba720818a080069d0146dc81260801d3f023040800c080006d0adb388062080517901a764804cb4b6340026080674500880080420802d7100460480280801f9901e7a4807830dcbc0002,
  0x8638ab0000288108080d021007688826842fd3800440b8a000090080193303fb20805270c5fc001e0800c310b6400801a08015410599fc802808024bb0356c48012184c380024080f99d005250802c05808800181e7808002e0800c250bad8c8054080155f045bf4807e080f0a300130880203aab8800840800bcf0013c0803408009a300c9488030d17f78002408001c964623080b02de27000040811d65000768803e0800a99008b24800408004fd1be994807e080002b080006b097f6900180801e711131a8800808009710e6ff8802808002a10184f880420ef1e4000e02d628025808440ef00029880a233027401501b06d4015c81a97c03ea08003b304d0f88016084a7010000e48006080f413002640804808403000722f1ce400600807591006144804e023f70000e0800805b36b9c80160920e8003c08b326f000030801e09155d70000248042080f5290000f0801e08006fdc854c4803e,
  0x20c66000102b53000042080080f6e48f4801a0806ef9017bd88046074e14001401af54007c0804919048744800e08003554ed880806608105a100044c804812121400420233e0007008005cf0972c080120807c930001d4852a08e32f70000288174025160001c0257880012081d5030002dc805a08003a90800449007d11000c726bb800443398f000a0261b70003808020ab015100806c08245b10008f8816e730ef4013203b60800880800355460de8801208002cfa3ece4800e0804223008998801c0306600048a6d67000120e4ad400180801529001b84803c559d6400060276780020082899d000098808a81059c004608011ef125e088030080009508001992255b940ba10e1ec000608006a105f02880547e98100012080051b0383f4802a0b0808000603eae4005c080102100232480ac0800d2b03c09c844c08a71cd00002c804c1f4c940032,
  0x8003b912bc8080101f48e0001a08344c3000074804e08002951811b08006792f7c006a0803ae5003e7080d8080001d2a3000804a420bcc0060024f2c001208217b70001a8804808006fd004808803007fb68007e54d3c406e808252e500027c803c04b054004208012b500219080600950d000c8080c3e9002c80805e080069d9630b4801a0800d010cbef080240802fdb003868800a080254f0031ec800c055c8c006608019fd0024f0800e16909400060e71b800ba08001a500dc648004114bdc008a51dc98000c08000a308000ad043981004a4a45cc000c0b471c001e0388d80118080a289002f58847c0981500208081b79f00132081a40bb84800c8a32688003408000ef015ae080200273200016082df9d000684803008004698432648008080114700ddcc803a080f661000810808c0803067013798802a08021e50088548058080062302007c80020807c310074908048,
  0x80fb93001b2880781aee0800100b24b800ba08009ef00614480300801bbf010f8c800271e5d000302d5d100034080059500d548802c08004e1004450803ca52398007c080092b37926080ea08000fb541ddc82b20831ddb0004f8802a0819cc005003b464000a4e6de0009e2ddae4035a080401b012430826a0b360c00340800337008fac803605e3680012080413300ff54801a080002908002a11207d1007e21656c0036080032b00551880040800397470580803007cce000684659d0006a300c3c0012044dd8003e0800aa902cc54800a26ca78004408002f90091408006b583ec001c0800fbb006f9c808a3ec8080144080175d136fe080421c70640486080047f00b7f081500801877018c30800608033cb00a80c8002080003d080079f05296100d0080386f0007808014080ee09004df8806cb66380002a080b999000d3480b206ffd80038275a98006c,
  0x81d789001158801e080006b0cd71c805c1190bc009608eb967000058801e06892c001e0800095078ce08048030f10004025d3d0016405fa68064e08230400a6080002b2d95a0801a08002ab080033500814d001c08047bf04baec800c0800709020b5c800208019db035618800c08112990001c08004080107900436880060307d40012080004708000ad5c4709003c334a100104c2681800d8081e1490000b880540930e0d000010801c24da88005aa43e2c001271d960001e0fe8d4000264da2000340f75d800960800c9500f17480140803079001ce480ac0c92f400120803e810275e880129495e4000c35a20400b620b10000400800c9d1ae08084fa3b72ec000c288e9c00a608000ef07e018807208044f90017c4801a080050301fbd080940802c09000a388086080c21100029c81a23a58b80018170b6800080802d43099ff8803008001e707d8e88030,
  0x80013d07b37c85da080074fcef5b0806e08255f10001c4806033fbd400640f0aec00bc080131900101c805205bbf0007208003a9004aac8072080017b0173588038080023900e2e88070080184903f138803208000e302b19c80b80803d4300129c80440801ba7001da4804608002ef4718708084080517901e97880080800cfb0aff1880700806b8008c08000e9051ec080068acf14007c0802a01004014801a2ad258002acc8644003a56acc000a402b0d8003a052914001a866570000c084e2b30000c88012089054004808004bd11f38c80ea1203b0000a064aac003208579bf00014884cc0f83a00308613b50006a08028970b6f3480061a9af000c8080a9370035208082080293f022c2c800c080095511dc3c8074069c8c00040a811eb00000c804208003590562b08020080214f00d750803c0808fb9000a7880120818c5b00016c803665660800d210c81c0076,
  0xe8f9c00420407f8007e080011b094f0c80460800641089df0802a080092f38fc04803e45d16000a60803d9d0056f481762c876800ae0800a61013b4c84b00812dbb000fd4811ea44b700198028440000c10096800060807b0100585c80080801e4f000f7480225ef84800500814ffb000568802a52183c004020ae340002080a6ff001a908070080056500d17080020285d4009a080351700301880b00800fb5003698804009cca800060375240126ced300007226013c008c0ee24c015401f16400ce06d0c000360800cb300fe0c827c4c4c2401a40800d4f0168ac80d8c738ac0082080077900ca2080367061dc000e08001cd39d978802e09867c003c9863340020080397d019244805e18d9980044080259d003680804c08008833a44a88024bda7a000388aa750002808010af0776a08066080202d0166748008,
  0x800b1b01f3a0819c080141b03e02880ae08002bd03af14801a09a82800ba08002514296a4800a098a30000e083d80d0000ec802422919c01664c0f2000ec01f438006a0800599067c8c80020ae1d0000a02786400b601c67000880709e0010e6429cc000e962a68006c080108706cd70801008002410225f0800e08174eb000bb4801e080f01f0041f88094080002f2cec5081bc03fac8000e080166f003dc480ae1ac8c00012982a9c003606bed0003070591000240800f29017cd881d825f96802dc080349106a7a080960a527c0156081cb43001008804e081f9f7000174801e08025cd087510801423e058002a0853e7300019c8042080675b004c908072080359900875c801808237c50010b48006684f500030023ad0002a272d34001008000290c5184800c1c155c0008603574000c080136d00d0f4801cd2963c0044,
  0x257dd00174080412104aca8804608151c30001bc80600801c8d00084c80241e60b4006204d2f001c253909c0100080df5b002f4c814c26ca8c000ca1d964003a089058003208008ef0029a48022715680006268ee4c00520c5268000608000a32d34bc80cc0ce7cc0024081242d00012c801e028f500018026940006e05c5540060082c531000424805a6c2f50033675f8bc006c08003d100611c800405685c0018080028d2aa01480ce080008b0226e8802e0817f8300021c80020801e3d01f80880760807b8b003c3c82240806c97009c7480d608029d70461e880b604c0dc0012023428001c080008907689080967d1c0c00304c206c00240243e402240cb38400be94b7c8002408001f302c370800616b15c001a080025764735080303340d000101b5970005613a59c0106830cb8026c,
  0xc596d0016808000e30d6ce0853608002690c6d94801208032f30012b08058080002917d720800c063d9800020974ec900001c8076090b311000018814c080026b475600800408005cf019e48807406ab70009cd2e4e800308b9df800a20801e6d0860248004030474000e08004691ddd9080349c6738007208051f7000ccc806208008a5001c00803a080021d08002e702c5ed000808037a30019c480164d2a10000c21c94800740cccb00066080047fcf3b2c81260a2c08042a5c02ec015630f198002608117df0047a4803a7fc008000e10dd2c002408140fb00034c80be18a608001a50b3cc01501c325c01741764dc007608104450000f0804e02ea4c002a0801ab1001e0080120801bd10def0c807a339a28001e0803e8100d12480401e366c004e0805c7500093080500816ceb0002f080643aa928006203e3b4017a0afdb001b0,
  0x2b9614009c391b3c00420800199063030801808013d51c3200800e081f7e900065c803a08001190149108012080819b008964802c01d0e40010ab27e400363d438800aa080a5a9001954804e080566b02fa588030a760780178089bb1f00001884c40fe2a000be083994001a0804d65003d90803c0803a5b05c288800c0801025021be080606020e0001024a080001a0801df90ad1c480580801a3f00582c802c0806b950003f4804c828294003208184f90001e8800c0800133726910800c0800407004c5880420803c4f0042ec800a08000bf08000fb13e1810014059ae8009008031090a2da8802403d430009c0800b65023338802208036b900f80480020808eff00505080d60800305458a5480300890f4011a112ad000c60f1494000808000ef012034801820f12c002e08087b30137b880024abf9c001e045b18004c08007573900908020041c30002a0800779002b6c8076,
  0x8032f9009abc8012651168003e0dcea4000608010f30791808028100001d080011b09f33100120810ca300042c8020062f84001808090950001fc800a02c238001e080da0f0020f48092cc6f280022046944002606ebd80082080036d5f837480127bea30005a080002b08003c71ac55d003c080d03d00380481f20800a390611a082706af980001a0802fab08dd7c800a41d738002008011a5003ef8802a080065b004e14808803972c00d8085e2cd00027c835c0802c1708944c8010151cec00200802d9d003d848046d3b0c0002608023ef0095ec80120802e1f0542b08046080146f2ac5ac808c10000137c3ebc800c01a6bc002a63acc000480301d0006c082692f000068801c080067f175020813a186524008a0800bf500dfa880101c282800ae08753a70001748038c05b7c01ba18b5c800080802e9d006c2880d207220c01a801cbfc01220ef4500082,
  0x803b390027c4806c2128cc00360800c91003bf08070b3241000420801bd90035ac803cb36604001e0806c8f0035e880cc01f6e00024085158d000168803601e27c0024080009708000b50320dd009e03b28801260e2904059208009d900991881400bce8800783ef2e8000a1ffe54002a080079f9a10a08014084efb5000208801802dda8008a080061f002bdc801e4ccb28001c21ed0000480801ca303e55080140d20e8003018f08800e8080004f080006d8e67b9000819430800185463f8007c0800a6f8f30a0801a659df4004265b73800fa021d2c003204579000280800773027d8080a20800b1b001b9c803e08002090b69c0804044b2c000860c563ef0000048472081e9910002d0800e080004703aea4800a08018df0028208038080298705e5b0800c084bfa3000128805a080021da88e94815c08018ad0017848192080016f038f488256080335f0939cc8018,
  0x85fa0b0000d4801e080011b0535b8805a080e50700034c800408ccac0002080118d001018808e26105401520f7e6801c20800f2500646480460800eb1001428814c08031c3009a0085c408008cb47310880467be5d4014a080047f76e048802c0afd00000a08007f70a866c800608000f1080020903b0a1001a08033350051948028c8a5040012159a680008bad628001c25a370002408005cbc6e9e8803008024cb00a2d8805c09bc8650000108060073af000ae020dec001e10767800280801051001008804208c4fed00003c8018080170904110c80a808068710077048008080025903e40480180801091014534803c1cb9dc004e080701f01e31081360815749002034857e01aea800ae3dcb94000a0802b310246188002080048137925c80580ab27f900000c8008836e7c012a0800a31154020801e882a44000608016ed00a6f88116080541300115c801208037df008228801808299090002c88042,
  0xbd148009a15a8b4015608ec195000048801808ce16d00001880ba06e7b400620800295015bc0822c27e47802b22cb68c001403bf84009a080038b003eb8804e0800065080006b13d36500208fcedc000a022c3800300238980002080058f013bbc801c280000399c7bcc014080170f0a3d5480c60801979037fd880e2089c20500005481ee081bab1000218800c08012af059dd0805e07035c000846b3d4003c08002ab971d5c804e3c7210003408001f3080022306e5f905ee08098870005648102891918000c240db00050080023b007c10805a0804e6700323c80460800133053070801208077a700389480382c8de4000a098ec53000018801e2cb74c001408001e72e102c80ba75adf0002a080ada1001e94807e080109300164080060800a57006b0c8010114324002c9c8c740042085bebf00002880160233f4005008043270042948066029de0001222901c000c,
  0x2a7bc00ae229dd0001a087df4047e08008dd08b500812608004bd004f2c8030981804001e080106903220880029c68fc00060802a6d07c0788004080007f3f5a00807a332d4c000408ede51000024802a0ad430000820b2e00064119028005c5d052000460800823001f2c80300802c35055dc4801a0766000060235b4000780800397115df08046684174006c080092f0ebf74804a047d6803ac08068b10039008038080b7cb001d908004080328d00ed1880323aea4c004e0800af30141688136061fbc0212a7db1800ea080018d43b614806001ea640058081a6ef00026480420421500030baa89000320c47a40048080028d3ae37c804c82f104019a0252b000e4080020908007eb00a3d900520800fb50ada84802a0800a9f022ef08012080448f0005648048622d4c008c078cdc00480803d03000784801c080018d42eebc801a,
  0x8006854e35b8801408003f5522100806401c9080066081977700066c80d405e32400642af27c001a081192f002be8803a080026502298c8006083c8ff000048800ec7169c006a09c3a801080800751090c4880b009fb6802c405002000a004c560001209f02400140850ac008a281ec00070080064d75756080203a3b2002580800a2101fc9081ec080999100125880460800d1329031c8024080172700846c8036080326f00bb38804e080357d001854803e0800ef90048408046654b94009608000c10800377017cb90030049c38000c334dd000320254e4002408027c5012afc80401626cc005001d99c000403db0c002012e4a401fe0809cfd000c80828211648c00341ca75400120800c9d2a72308038045c80004c08024c50835c880060852e4700012c80080803217002d048034080033d08daa480120fdec0000c5c8ed8004e,
  0x8028bb000790803408032f30008e8804a084f9630002cc805a08aff2500002080040801697140658804261bdbc003004ef540006444ca800e63294f401bc6b521c026a08006f101a1d080ac0800823051ca880d8081f11d00187880180801b83014a48806079a808003618afbc00441f4384009008002a101687480d809f2a4005a080024b7a3aa0826a23228c0018080042500e134803a06a3380072086dcc001e13da480012034b24003c3e511c003c080d6430009b4800c15132c0026131c50001608000ad080011508f965001408169d30004ac80be03fcc0004a080bc3b0023cc80222121d8008a153b64003608051b9001b18801e098c340068027374008264885803980318b800280800c5f01fc68815e0546d4007e084669d00022080460826c53000c5480300802bf30009cc8066080009517dd08802608005030f155c803a,
  0x530aa800129f015c001208002f506b1c0805a088609b00003c804e0802cff0a27508084080035f004e488126080e3270002348038080042d023d5c80e80803cdd000cb4821c02fe74002a0894aad000090802c08590930000b8800622f9e4003c4136d40036080136703a79880fc08c230000a08005db01e564804e0800049080010721a8610114081cebf000f18818c0e7ea0005c0a4a3e5000008804ccaa430002a0800ec301ad9c81100348ac006c0d078c0190598fbc004a081e661001190801c0284e800560696640006825c20005801a43000f808002bd00d840825c08000fb02d1388056080363b001c0c80660bd950001c3f53b8006692dbf40066083032f000540811c08042c5001288810608008f9abc8f4802008c3ec005a08017c9000d18804208058ff00322c802e08004fd1d2548804a0801147214ec4800a11bf800018407970032608089ff000754805a,
  0x411fc002a080009787e460806206838400600800773011dd4802e0427800158080e1bf000cb08042080738500601c803a0806f65007f988080439a68002a484e4c000c2e4abc001233609801ec2a6a10000a08758890000548042020f58003c5f4f600054188268006c1376a000bc0291f8007001f308004201c9d40032080397d0004a0804c0d594800b0864ea8007608020770d00448038080417b000554820e09dad002c00916100198080085d00698080640800fa3013668806208003fd5c317c80340800bfb00144c802008010874ca7bc80040de414002a170f7000360802b4b04b27c80e408072e3008c04803808038210004cc80ae0806fd7016f70824c0d5778001e08047ed0003d4801c082f15b00039c802c0800097038dbc801608015f7000c60805a080022336c1a4803c027bac0030080ebb10029c480440804b0d008f5c8022,
  0x80258d0c48b483f2080686900044080662840ec002a2cb520008204c104003008010c100657c80f80802821000d7c801e080136d019c10807229068c0028260de40116c71410004606c174007806bdb400800d4464002e070338001211769c001a080005908004c7075e0100522171f402c00801bd718ee3c80301bb46400463faa1001740801f4b001db882d00800955003cd880a80479e800080859d110001b88012051e84000a599af0004a081693f0008b4800608001f30321b0804208006fb009b9c802248748800c20b90c250000048012080259300064080180801ca5013990800408003ad2fa2b8805a48a6a4005c413584009608002a5abb7b0803a080062b00321c804808018770615e484820803635000b788060bbe2980058080035502fdd8800e08040db00a694802a29f008009008210f100023880180800dd32361c88070b39ec80012,
  0x10a80c004216f1a800100417a80048086c58006c02625000303ef910002a081c6750007bc80300287ac009048558c0026080972b00019080223e8164000608037610005a08012081caa50006e48098955a7401120a6548000808001510185988082081992700009c801a0bed6000480800fa30f5d708028080093500f7808096948b9400720ae270023604f40c03dc329d5401c414314c00dc07568400485e968c0038080042508e4d4800409d7af100000c8006276828003244d93400660800fb5003728802a01b4c40064a492a4006e0800815017510802403510800280ba498000c06d1a0007202559c0042080006d0cab48800e02bbdc00460801159001170800848f70000240804e7900902880420807c930011a4801e037f8800f00e6e7801cc08005ad02a48080ae,
  0x8009050c53a08050080a5c1007e40803c083d880070cf739800b60f6a9c004606f33000060800cfb80532c809008016e1001134815802311400a003e85c001a4c1f2000c40808a5f000348802a080e7df0000fc801208156010005a0803677e4f401620800a9301b33082640502080044080061f17506080700c68400002087821b00004c802a080146f00cbd8802405afa000460806d990009248002080aba7005b30804808001bb0a79008010082cdd10005a0800c0800949004638808c0dc2500058849900000208018eb000ca48060080b249000f5c81cc4f1664002a080ab0500b310800c08006cd003a688002080719501346c800a262860010a537794012a1084f800200800dcd298448802a081556b0002748024080017b00a88c807204b2180082083d8ef0001d483020aeaf003e8019fe000020800fef0020ec8028080067f00255c805608003d1058de08012,
  0x2f084001e080059900a5f8802a5a042400160805cdd008f5880b008002233b0e788348248368001836bd880070b1e26800120802fa500de24800604c9f8003c10bb400024080046307ed08806e0812f050003a4800a0801591013758806208a65c035ac3d4300366080122b16d44c805239f5a000200808fb30004a0800408001510c5e9880180813a3f0003d8800c0801bbf02367080b008009d96928f0807208fb71300001c80588da68c000c203454004208000137a7600801e08050d50004ec800c257fac003208004ff141398802e04dab40066080176304f92080bc08004a35164d8807e0aff4c003c0800c41504c6480100800b2d7f209c803e0812323000298804c0414000038063e50040e315a1c002808e53e7000024808c0cd63c002e1d9e50005a0801ead040cec800e0802029001e20813c6cc2b800060800fa300cd2c8054cc3fcc002a,
  0x864391000074802e083b219000078823c13426001cc0800e75001008821e40419400040804337008c0480720800a5751f120806c08000950800097d551d90030ae8898001a08020770019cc8036092ed8001e7093cc00240801aff000f44808a1b6790006a082a18b0001d48060080ca7500042c80080809737002f54802e086d12700015081680804ac5000ba080f608449ed00033c80ce08003cb02636882f217951400ae812268003208025f901aad4801e08011d7019a98803605b9ac001c509a9c000208004eb8c635080820801d350012e4803e3b0690004608642790000cc803208000a334b460800a080147105c3948026080012508001df067c4100060810e890005848060080279d0185b48046088b5230000a8802608013f3002b04800616e710005e08003c700903c84101f595c00a27fa450001e081f2bf00038c802e23683800800800f0d19b398800a1969bc001808017f30031d480200800329122abc8018,
  0x839a4f00006c8060082be4000e354eb00184080089b06925880720895cc50000fc83bc0800b2900607c816608005d50137a082760800f530293f4811a080bd67001a408044102cf8002e48df2c00a830fe04000832e57400160292b000500844aa1000070806008108050008b0809008003d1891fd0803a08bb3c00360801c8b000ab08008814ae00030180000b08000298c78010012086ecd70001c4802a047e280030080051b096ba880220c324c0038093cefd00002c804208004a30bd31080b40b492800e205f424044038a1b403ba085030002e4cc3d4000e08010fd21e498801608050350009cc80423a6e4800120800bc300fabc8002037780003c0878bcb00002880460347c400a408001af18d3cc80100800455020b5c800e08045ef0022588022080a42100e9dc803c04962c003c0297cc001e08137cf000b588024b4c0c0001802c19000ce,
  0xd5b468004c04fa40000602060400269d70a8003038df88008a080ce15000db48052080004f080011511337100aa0803d0d008584801c0238bc00020970400018207b9000100800b570e5650800c031ab8006e080052907f1e4813211cea805e2080059f0060ac81ae0262f80038082b2a9000118800a0807039000654802c03aed4001208128cf001af8802865d2e800a83a414800480800c250023b88008080df5b001b088004080063d002610804a08a153700004c80060fdeb000542229e8002204aafc004e08001df00c918805a2010fc007202bad0001a0b467c00ccb003cc010c08009f70b6ed4800c0801f67002c348012761eb0000208013f901b2d4802e020c10003c08000d308003770340090012080033b69c1ec80bacfa0e0004e081ff8d000084806214aa00004e0800dd500577c802410324c0028083d9df0002c48030,
  0x8003f5007f4480c6374910012c20ff28035c85d020020e4216a400866a644800248f4bf000300842dff000130804c080075700e5c88036092caed0000248006080cad9002b80800c080062f03ce88802604898c001e16f5a000069d90ac006a0802a7300b400802c15eab800880425b8001812274800900800053080006103a129000e03d0e40012080085300264880667aeafc012c08020b1004ad4802e080115f391218801e080059f03d4f48002080316101ac48805a09b03250000148016080279d00109880de08009ad0037a4835a0f3dc8037a18ba4c008815464400020804a390027108016100002bd3f59c802401aed4002008015c52652dc801e02f30000b421239800768f241c001401d3b400285c7fcc002a0800175a109a0801208f3c4003e2d3d40007602e074000e3bd598004e1621dc00a2,
  0x8051c100223080720800e9b0011cc833c891124005804449c00320863719000080803c582628023e08000d3292bcc807404a32c00de0801d99002d288064c2baa000320800fd104de5480221856e80044080005305ce108030089a42300005080ac080064702b5a8800c199b60007208002951700dc8048080015d00dfd4802a080130d008bf8836c08001070b3e80805a0822549000174801a373a7800420800aa901d524805e08141830025c8800620000058dbf4c80201a647400780800d1f086e1c80060eb390001808007bb3bf9e0804c080072768938881042c554005020800b9b03cdd48008cdc664003c08007cd6161d48042080033d065410800a08006f100b1548074cec2640004195c540026080022d551560801c0999a8004a5d3d6c0006080012512da6880480805f11023c68801c9ce640001e080402b005d848048b94a5c001e48ca6800b40801085014f70826a,
  0x1374f0006675300c00060e8c980020080c2050049488018080ea85001fe8806a080f535000384806c08548bf0000fc8006080041ba738b08014ae06380010063768001808192370007c88014080051780027080822a0fcc006008001c908003c7018985000c08729b5000024808c0231c400c041e55c001e0801e49041ae0800622e91c005208027c1003d50801e0e89d4007a08018ad0393808010080004708000710baea100300804bad0321008006080434f0042e4800e080392500a5e8819025d388000e61e53c001c0801cc90a2c24800e163558005e3a40c40038726a0400780868a170001dc80a60801ca5001860826c080550d002a0881bc03d25000be080496900a40480060804c4b0119b8819e8c58cc005acd98780006080028100f3fc800e06427000300b6e30002e080215b000ad4807e083d6870001f88006080316d0704f48026bed56000400800e710468608038,
  0x802c930005a08032080018d00bedc80360801763001bb0802807aa00001e08030a302307c809ccbe13400f2310a0801f20822273000f148070082e6cf000114800c1325ac002c6b3be400363f9e480046050364034e08004bd0064e0816e080ce4d000f0c80cc0262ec014a08cec470000188006080006793a824804a08008c301ab48808e0807e9b00dc1480082043f40006080016fd44d0080060805d3101273c802a7d3c60003a08063c500774c8086086e5b1000160801c01cba80014100003508d5c080060805ca700142c8060080b21300235c802e080088307d988805a080028d0092f4802c080009d080011967dbdd051c08001eb0b54ec8016080074f017aa88314080016115b000800a08002ef148644800c06d824009002b434008c080409100064c805208004eb005f2880b49d05300048114f00000c08004d5113448801a0800cb974999c80161d1c48000608018df0309b48014035f9c0052,
  0x37bb9802581f787801802e0c88000a082c9db00006c80060fdd280014080097103a69080100c6b10001231e54c003208046c7001258802808037a3000a08800c080003b0d61a080120810efb000f548060080141b12e52c81be0b3ec0007c0d9c6802d808002b3007cb880c60815bff0027ec80340e979c00420800c61032d608014080a423007a38804606987c001e082d977000150802a08005cb02225480300a27ad700000c80324f4a08000408000e51ea110806c5de9b8002621877c01aa982e8800040807243000210806e05f82402620800377071af0812c2b6cc8002c033ac0001c348e88007808002839f89b880500801f510052a8848008ff761000038803c036580001e16aad4000a080015d080028100ba31004408003f10214a880702c22a800060ef304002a08004cf009fd8801808000a30cde48808a56d8c400a835eddc005a,
  0xa2ce0002a0801ead00ab64802e080011b125d90802c0801885226838809607cd2c0036081d429000380807008000351b1f20803e12b47c0016080ed95001c38801ad4105c002808001337793f48180080077902780480c202d170002a08216ef000a6484cc01adb4002c08116410002fc800c1b67f4003a080eb01000120803218e35c00120bbe68001608001cd080045d025df5001a11dbc800640804243000ab0802c08006d3081a58801202033c003408022870f9e0480f6388260002c185518002808004550a35d88048080330707c72880da08001c10083d480f6021f88020e080013304836c8146dd7b6000822fea04000e05dd00000608bb6400168a070800261fb8140016080036d0990f0804e08000fb85cf8c80ae16b2b8001e02ee240038080705100779c817e08051a10030308042080a8c7001b9c80c208072d700942880b2080120d1db71c800e,
  0x257a18004a5130bc006a08237190005408026083e840058080016f0b9e74804429e1d4000c20ee8c00ea0819d59000110805aca1c4401da04284804aa0800115066f14801001d49c00380cf2e4016e0800e350010b8804006c258000801d468001608003a9803754807e080295d0d6830806c79d118001e144d5c0002080095f034fa880280841543000078802c0811225002d10808a1893c400100895740038080260501e82480106633840066cae1e0000608001d34ec51c8036080cc61009078809c08017e9201870806e0d678c007039662400a401c5f40058080046300ba6c80140c19291000004831cd95294034e115d4000f608017d5000b7c800e04fd480022080ca5b0003cc80240800b65a7102480ba086232f0000788048080019900a6f880260809a550007e4807808019791b0a1c801e1838f0000c25ce08003c,
  0x3488640012080f9b9001b90801e0d6044008c0800d030063bc801c0810b7d00102c804804c67400260e8e6800f40800065598c8080240efbc8003e11904400060f85900066366d84002a08037a9001550802408002a1020d88803401da60001204dff4002a08016bd0b2098800208201790002a4801e0800ad92ac90880b408003a108dbc08070086421f00006084880800509026a5080120806d7300086c8012056c48005a080d495000154801c8f6f640002086b2800460881d5700003c801e0496b0001e1f9974007201b69000a8080008908002330a22a1002a080a223006ef482701c8774000e0801069000dd0805a0267d400a8130ccc001e08000e302c0b080280800305118c80800e1c64a4001c1651bc00bc0733fc003c0283ac004608004c100a410806c084e7a900022880420813dc50001ec8038085bff7000154805a08d7700004,
  0x801d7d0109e0800c0803ebf0028c880320a2424500001480e8080575f0043d481d408000e9072e348032080e951005488801e0800373d1cc0c803c85df54001c1503e4001e080685d00042080a40bb118001615081c000e1302100010083f1df00045080bc08024a10064188550080063d002e0881b008383f9000768804204af4c003e3a926800120bcaac00120e4d700046080d943001404802a0800185080069d012751002c080095500302881cc0800017458d60804208005f32f9bbc800e080d1590058408072da7524002a080049385d3d8801c080a90003e1039ac00405221a4003c45f15c001821bf1c003e064eb0000c08053b90009e8822c0800eb90216c08014084ba5d0000688052095fc400082718dc002a0f19f0001e04e6c400b43996bc01aed3f1d0000c0804b0700031881e80804c550003e880ee155a24006e08002574e08b082fe,
  0x80c4f1004ca880be2e308c002006ecfc007e080136902ec7082640a08bf500000881d2050f34000608047710446b88018080e9ef000b88806814de7800dc5db34002c6081ad19000a54803004603c00120800595006d7080060bd73400ba08000b31312d08036462c14006407988400120801a23001d28803c01d8e00038082e82b0000b0804008001b706dc5080083b1fa000400254a00032080349100346480dc08001f300b13c800603739803d40801145001f90801e0824ea10001cc8070aa68d400080800161128d4c80040801c4b00867c806e0801d3f038380808805e470000e599884003c080050302d34c80f0796bbc03ee01cb6000b671930c000a01e660006c89c718003e0468ec0010bedcc4004a0281c800160800f4f00be44802c0801d990a7c2c800402d2c400320bd95800a00801ce1000fd88024,
  0x800f47001f74801408004cd08004fd00b4d50016044250002632d784001095ee240032083ce000100804e05010a40808a0469a4002c08840bf00013c802e08003b3004f0880020802f5700baa4801e0800d3d3b43b880300808d0d005bd88064767a9000200860cbf00005080160802e9300d554801208046a90195008026080a5610009a4887c06025c003abc63e8000c115ad00036080835300ffe480600804a8f000654801e08007bb40acb8801e080033b0191f4801e0802cb7035f70806269bd040016081538f000960801208000ad02706c805a082123f000eb880060d27d40012b81568002a080576102382c80449893e4005208000c5080034701bb290008080325d01a288800a0bd15c00500801169004c0c801c080003b03e544802caaa5240030080083f0169e4802a1428100018080124701ec20807012bc4000120804f2d00e3dc80ea08008710084188032177f0400102017a4000e,
  0x80eccf003bb8801e16625400200802ae30bd4fc8012653ba80042a659a400120800611050810804c02e668007abb56ac010e1dfb7800de080078b038e1c804c08007c300a7c480180802e790670ec80023a4f6000463de39c002608001750c92088088080221b035fb8807808134bf0032b8806e2d892402be0a44700198080051500fb8080240807f6d012e18806408007579bf7f08050c93af0004c03b8f800680802bfd0012b880060800139080041901e35d005253dfd800a808000d31215d8800c01e090005c09a6a8000a02a564003c080014b02f60480060801cf9000f00809e097ba4002812cd44001aab58c0002e08000ad0210fc8018080fc4300141c801e0800e352da9c8805a9312e403260800d1f01916884600800617740928801408a46bd000050812630512c00362fccd8013c0800445026b20806e6da71c001c08015c10042e48024,
  0x12bed400c008001cf00e64c803e01c870000a0e3f7c003c08cccc500006c8026080020b1ef6c880160809c0100815480380800a9f0054ec801808064ab024a3c80360b7a40007c026478000808004270c6ae880f425a19001d00800e6b0044b081ce0802ea300071c84800f7d0c00460803f3d002838800808002a50cf5f880120818f11000d9c804608056710020888018937ae8006002833800a4080118d11e250812c58dd68001003f348003c08018b90d66208042281d54001e03cc60002c080871f000358801608000d30c4644808c080665b00b41480280805701002f1c815e080015d02b40880f408a982f000090809c073b1800a29c90fc018602cb08031e361e24004aa913d80004080161923e7d080020cb14c00a00800a630125348090080149901fe54800e0802a550a9910802405b558001c080052f00b9d080560801f51002f8c80c4080099b0e7abc8072,
  0x816b0d000e88801e2a26dc0014080247f02aa948022250c5000b0084721500005080460221dc001e08127130003488014080070900b680801c08001b100bcb880a20c97d40036083a62b000048801208012b9026c04801205f7300020080009d019630823808001c18741a0821225178c01621d66080012088f60300007481c002b67400e4315294016aa486480016359cac003c0800f31001ca4807ab38f60000a095d8400424976b8003e0800b6500e554800c0801e2b08e5dc803c23b5140004080980b00066c8038137f0c006408007e10067a4804aa0e1e8001804b4480010a9a20800560600c400120816f6f000598806a08948ad0000fc80de2613a8022a0d7ccc022e0a1e07d00000881aa08036cd000a94828c08002dd03267c8068081254b00133c8030080365300100c8016125dc0002408005db00d0988018080001d2cc028807e,
  0x203700038222680000c02b798002e19368c000e085f9ff0000708010b2191000480800dff004740802c07098800ba080051500544c800a0800a67318120801208003e529315480320850a0100006880dc08025e100372080540680e803901001e8013e10d4e4003ec9e860058622ce6c0006080063d065628804a0dfdec0054085b7c00300801b7f020e0480663c0860002a08009c7001dcc801e3602f0000408014b703c378800c0808c3b0048308002023e7c00ac080259300177c806e08007cd0035688042033b6c001c080044395bbe48006080013d71ca90804a080163901ebfc804066b2a4007e17a42001fa081debd000a9483060c386000d60802f7503fc24806e08017b3003308808a08001d30a247c80e8080062b002a9c816407417c003c080028d079cf4807c0800407005094800208709fd000038800a100004383eecc80da0800565539a70801c,
  0x809eb30001b08008080015b08002c50133a100300913c0000a08008adb3c4b482de2913d0001c080145900112880080800049031a38804e080493700c6dc803c08000fb0d10b4805a4aec600018082d2510002508028080457d001b608002080115f0034ac807c06258c002c080044f032fec8318022e7401f814b3640022089b06300004880064eed54006e03554000180804a23003dd0800c0800d130df2688046b6fafc0006020760003603e67c0006080021d0bc868801408001bb08001eb0224c1005808000bf945ff080320678dc005e5dd3500006084e68b0002c480b607569801e006aa6803d61727ac0110080040708ea5c81aa0801763000a2880540d885000040800e4b19003880c20800cb90011b4800a0809a8b000930800ccc87a8005a0805cc9000a748042080032bc9cc00803c08006cd010608801803460800120c7644006c081959d0001a4801e0a12200018,
  0x5147c024c080003b5c54a4804608007c90025f8801e0802ff90016bc804abded08007808005ad005df881140845800252677fbc010202d2c8005805e7b80018a570c8000626550c00180376ec003008001b1008dfc800811121400220800617a0dfb8801235f454005c13457c004c15084c0002025270001e08322f100016c80ca0800bf571e740805008069a3002aa0800a03dc1400ba04b8e80012432fcc0018026bbc004408030df00c2248046080dcf9000690808408006bb00a998814c4472b0006408008e100ba78854e083ad65000194800608076550021e080040f9a9800140800773b03890804c080022d02db5880e002fb18006408000292835f0800237b6ec00580c3e34006026121c008481eebc0156080050337ace8809c080550d016fb0801408000a308001f704f209000a080b087001e54803e08007cf01efc88004,
  0x800b7b0029588044080030100b0b080287c55a00014a3f288000a080c54100020480140edb5400f6080d3fd00011080040809ce90082088024080012508001b11500c1001406af88023e1a0ab40038080060d0045d4805203adb8003c08001c9017250802c080c27b00045880060800ce500125c803a025728003623e4640006082af4d0006c0802a080024113464c803e937cf00034080013731f2a882e4024ac001da13b92c02586786c401f80800c953ba514824009c6a4000a0800295047d788024080444501395080381dc8600016080082901d8d4802608016f90015b8800a019e24002a8844c00012472fd4002c53e66c00040dda24001e0801ae3004680800e6286cc001c080ce99001b6c8018067d4c006c3ac1dc002a7a44b0006c08d651d000018803e080082700296c801e08211570001c08006080038f11f60c8052080015d016c508302,
  0x82237f000f84800e0d652805a608671b10000ec8180b5542400288ecd34004809b004006818000111355b4800a99cfa80038083eb8002e080000d08007372400cd000246c38800162aa464004a58dee800222214e40012080422f0020d08066088952d0000e4802605c37800641f473000320800397080055100c31500b2080434f000918818c080160f001fb083f602229c0192181c80000c02806800aa028aa4003c61b92c000a082d6110002b8803056e848002a08069b3008ab4801a080025965f7a080c008028d900fbe08052080a56d000c848122080169f00164880be08000f10589d480209bde3c013e08000b3042100804c17fd48000c08007d347b530800e040a8400460457f800500816dbd000188805a081034f0000ec8040081270d00059480ceb587a804b00800ad9026a28811408048b9011710800a08005b31ec8dc801e0803c01012de08054,
  0x8022b700334080a809de8b90000108042080146f0023bc80aeafcff0005208009499e5aac807a080013d080025100b5d90028105ca8003808022f70052488084d083b0006c282718000408003cb0048f0802a080017520dc548036080046301bcf08362084571f0000ec80a880376400840981bc001c03099c003e0800be9026b40801c08009e3268f38806c080089ba032f0803208001a3080033701ad4d001808078970004f48022784608022a080250100809c813e08014450044988046195b04010e7162e0014a08008c3011cc4804808017092b878c80661a1870003c0815daf0025688038113b1800c608066b900cbcc800c2e7944001c08003f100bb5c8006069ba0000802d790007609621c0108080038f00d4ac81040803d75004954818001b1b400060801ec70d0000801e08044230004fc8040099988300000c804a083674b000110803a12c5dc00360804723005850805a08005810048248054,
  0x8471dd000128804e96bbf4000a080060d652b78800c08091c1004980809008005f303d9e08014024b380064669f300164060988000a0800d21005cdc807ece8038002a0800617032e1480262d9f38003a08000891940dc8048080042704a574800e080042d169168831604c8fc02220ffe88006c140b5000360800dcd00251480262c16b8002a080763f0003dc80245810cc000c0801669000cbc800c08064850012ec801e24f710000c08007790053c8801c08051f50199808062080002511bcb480760c6bd00266d35c1c0028b743ec000c01bdec00140820ed3000b3c8042080085300361080120802063004bbc804c08034c01320800c0b449670805a0cbc64013e08000e30c88e0804a0813cc9000874808a08000d3032618803008006a100b8a8814e21f144030008000e3080013302621500f008012d1033edc80020800e350183288030730f780028089ddb10000788014,
  0x8009ef004d7080140801f9d01328880040e1240002a09399c00080801a21010ffc801c01a70c00366723a8006e08046c70007fc8010080004f1b4464800c0814b4b0000fc8006080078b078738801a0800e71008a648022080116f0052e0809c01c698009c12fed0002a2720ac000c080445300045c801e0802e930033d8808c0801807018f7080100cd410000ead743c005e13cd580036080076d02f76c8006374580003610cb6c000604ab9800320813a3f000a9c80186b90d40076020508008a08001a300c144807208013ed25245082e20800c77004efc800805c18c04c88f114c0016080009704d400800630762c00680806c2b00099480ae4d2738002e08000610518f4805012bdd40054083db970000a480ac34fb0c002608047710041808004080013700d158801408012df045cb080420b03a40010cceb8c001815ef34001a,
  0x8122f9000d0082740811b0d0034c8816405197001bc080021d0132f880d008006bb015d3881b6735c3c01da08001df01b5888032080321d004324807001dea4005a0812c13000ba080440a7f380048081c583001598800608001c90086ec8018080142f0018648006084b049000140802208004a30592ec801a08005bf0359088022080159100a6d48060071ebc0084080044f0193bc8336054ed0024e6432c4003008016cf00100c801008001c9038cdc800219cc10004608003ad009894806e0802eb70015b88084654ac0001e488af4004e08003c70221c881441e2b60016207996c0022080ee0f0008288006080cd3d00129c8006022d40000e0802875000af4802e08000d30a4c288036080024b0b5584804a76c268002e0800f0b694a34805c080403f008a5c808208004b1004bf0805c0adffdd00000882a608dc5d30000148186080015100e42083605c25a000100800061080006d301741006608001af08006d900f8c50042,
  0x4b155c0022173df0001a080243d0058c480100c06fc00140820dc100035c800c0808fe10002b4806619ca900022081cb3b000bdc8060383c64029a08008db022f38818849983800460800e5700bcf4800c0805e8b00177c8054080b32d007c44800e29ccc0000a0b0c64008aa9fa88002c056fc0003c0800653023068803c0801bd900101080280800655435c0080080837b9b0000b080165ecadc0096080038f018d688050080d4930004b8807c080153709f900822803ca5001f80800ec30327c08008745df00006080107b3cd79c80f60c9ea80004036390017c0800a81004918822008009d9001998802a08002870068ac803c0800bcf006ce480a438207c0010093873f00000c800852e1f4002a171fa000125030ec000a062fb800140800ed118f280800ca5d9d8002e08000bf20b32c80020801da502fc988042030a0400180e2a9c002a,
  0x80166f019338801edc1b5c002408003f101d9dc80540872793000024802008001cd038f2c80040a025400369a741800901be9b8036c080136d0013e0800e2eba0c00060400180016080063d0095c480960800265010c208032d71cac00340263dc004808bbb1300006c801e0803865000f1880c20a810403c408007f74cc86c80260800fa10109f080b20801da7010524800c08149f30001a480963c9858000804b30800063a8fc4000464b3cc0020bd4a5c000c05b5ac0010080577d0153fc81261f0ce000dabb1d040052c41358001225d49c0054080062301341c808c7c6354004c080028789c9ac80860802cb700524080d61043f4010401f5ac00d608c441b000060817c01eb4800c40803d750158a0806e08001992550c480180c76fc05f8080470f00fb04800c086a6c004e0803cf70121b0800c3ae6780002,
  0xc97a500012080159100413c801808001c902a20c8040080156501563c80020d3a68001e22306c002808034af0048e4804415277c002868eb6c0068c24ddc0070085c62700027c80780801813005754817008185170003f4828841071c01c608008f51b58f8808a0b784c02600801ef707d4ec80340dc9d4005a066888004e0d677c008a078a38000e080220f0136e4802e0800d1f0039c0802aa7637c0044852d4c00060ae75ff000008801e080025f0ba82c801808221e30000ec80240b54e40022083cd01000660802c0e2768011e098d540122131588070e08016970acb1480300804fbb00031c804e4e83b00004a9fae800080803b45068cf8802408020e30b6a7080280809bb70009c08006067d6400260801ddb0008d8804808003372055b880468a4fa400126fbb3800240801db300162080540800b1b002748803c829bc00024,
  0x8027af004cc880c208216b3000e14825231a7100204318b1800cc3c0a1000580f4740022414f60800520803a1500120c80ae0815e9f0006a88074324010009a0806085026fdc80060801a030649b0804e18c7bc00060289c800a808150650020b8800808022bd0129f880126d9e7400066d025800583dd928001e080463300531c808c08004e1686cd4800c03619400885818bc006208010930012588142a34d3c06ec0e1944000608023e3004ac080040801ad7018be8803010114800320801f851828c4803404773c0026080c8ef000140804e1655140042227ce0000608395d7000154806608001510296788010080063d14fb38804201bb4c001e080c0b50003188018080684b0031688098046ca8006608129d300354480e20803901041cb88246080028110da2480a40802e0707064c804c0b61840054219dec00680ffc340072,
  0x85ed2700027c8002089968008a080b051004954803460b9f4003e0809cc1000260804e08016ed003a8480220c0fc00050081b2d50001608036c5bbf40004080094303ab0c804802bfbc001a080acab000758801e1390ac00d618018000060305ac002006d48c006002f1a402ac4367e401a205a708000c033b40003046bea0003e1c1cb40472080074f475e0080ea039ffc0018040e54002008c0b4002242091800380801981024608803c0ba77000840833bed0009288016080af430001d4803c12ce340042080073700f1e080c2d5d624004604f5f000560256ac002204e120000613437c004408012b51d129c80280803dcf0550bc8018080079f00261c80321c4b88001608018eb0271ec801e080048113f980800e08009fd00d60c8010080024101d3648054074cc4005c06a00400d6,
  0x8000fb02a63c80b4080321706195c8254080741b000cdc801c07284c0006068bf800321903640016080006d08000b5583f6900180804f2d0012a880140a23a33000010801002c010002605c5fc0028080a09900131480de0800d4f064cf8825208010852c3afc800e08014590db9f88078077c38000a0be6ec001a080684500502080180287f0001802a740000602915c000c2d80fc001e1749e0000c03cda800a00c0e88003e08036e9003efc8054080110b04482480280801f0d000cfc81d60800b1b00bee881c610356c017a0800c7300c0a88066054c2400a8080033514dc3c812608005e7708c0080c80800841001af0809c3f5228002a0801517006f4c803c08002dd007874801e080098f001eb0800c08331c90005d880f00503c8006a08478d900003c8018295254001e2354580026031f34015c1052fc028c080006b08001fd35513500262ed8d0003a,
  0x80151f00fc0c802a0800e21001c0880300805c4d0011888002080138b001a74803c03d3640046082a0bb000420801808102bf0001b0804808000255870a0800e04a84c001c0808d0100024c803803e0cc0028080009d0af65c810421b80c006001f8ac014e030eb8008c080035b004a5080480800641005000804e0c064401080801fe1042f7482680800151017bd4807207ef60012c9861180164080004304738080ba6a811c003020747c002e08022910050d080480802f570369c0800c08007d30064f8801e0695c4004808001bb08005570150fd00120801efd00fbe8818e035a3400460886f050000f08048084446b0001808008976f300022082a4eb000c84801aa739380034080024b12ef708050082942f0003d080d2080014b1a8f94800c1e7d540022080008903837080500c7270000408028810661f88024080281b0e9a008132da2ee4027e08012231d37a08066090ae40004,
  0x800119180f608066084486900005480f8080035f02803c81f2080899b0020c080be0361a400ae6d8a680062028ce4001e01d1c800a00800409073488804a080093506c96482340816f1b000254816834d054003408090b900f4ec802c080078d026464803004e53c000a1fe0a8001e080047f00caa480240b7aec001e0831a810007388006080f5b10013d48054083a1950001ec800c080acaf005c9480266606500052082156300065480b40800e571e4efc803e080121d0265a8800c03ef90000a08024290bd504806c01eb640042080007108006d303204100420ededc001e65cd0000c617eeb40032026f3001680800133017e408334080003b080006744e60900c608000a70276b4816204fa28000e08011270092448004080395b000684843a08f95000540a9f48000c02d230000c0804d9b0018588010181e180014080e0b9002510804808000a708000bf75a6c100300801de10043a08022,
  0x1caf4002a08033a3002e688014086a3a30001908064080037337dfe8802a085b25f00006c805a08125e700024082c40880680020080268305b4a880241eba70002e7dfc64029c081261900121c8246080205100335080d20808b090057ec801c08072430145bc8062080018d05fb9080220807e350021b4804a63924800b40811545000790802407fcb800222f700c000c4fa4fc001e2cf790000c080094d01bf1880480811c0f0010f8805408011fb01020080320800a571e0a3480600e209400be055da00102de22740212080ddfb00332881c04c3f38016a25c15c0034020a54009208007611e9da8808ec52014016408015bb018e548046080051b1303388050034808000608006532bab64804c393474003221d7c00166a8df14000608a26010000188036080017500be5c807a0a31d8005a5e95ac002a2eca00002804521000a8,
  0x8009a30d698081700804f63003b6080ca07bd7402f002e88c003c05a704001208009350b2a30808a08075e50019dc8094080038f041f04805008008db08f59c80cc08001cf01fafc8114088a7ed0000bc81ce0800aed006608807808013d912a408800c080d28b000c1080280800d8d0105008006019f2c000c03dd4c00480802b97054864805008040f90003bc801c0800eb9002ae4800c080090502382c803008004cf2dd494805c5cfa74009c041f6c000c0900d170000148004033bdc00300812dcf00351c80de080161301035080800800949004e10816801f30002920cfc9c01ac08192590007dc80720585a0000c311c1800220801e0b13317c8042030cc000361f1d240066248448000e0817b0f0024dc807207fef8026408005d100e740801c70d1a8003c08536030003308038135f20001c080006d08001c90b47390056664f6c00dc080adc3001d34800e08006c5c6f518802e,
  0x5a310003408cae5f000078800216610c00340d128c000e161f00004808004a3cf9ef080a208017b90b33fc80dc06897c01e20a697000240d248800ac08c8741000090808c0d0cb8005a080042d01dd5c810c08706bd00012c802c080335b006994803c0800cb300808c805e0850cf50000608054019ea80008086be73000118809006f80800be0800e87012f248170080175d0bdea4806a089fe80042080f95f00183c8012080025f06cff080121fb0e40068081396900014c80427063b80052080141b08d86481400801bd716016c84ba0d3e6000b40813e6d0012188020080139334a57880220800949002b2c801a0800b9902444080ccb7bb5800780d9628004c091620001841d870001a28457c000697351000360202b4000a99315000440800133da87188064080020908002ab057ba1000c1465080086080267b06811c800a08000d305b8188054,
  0x19ec58006abf2e240012080003b08001fd04af4100500818f490000e0800a02a7a400923fb04800ac080b7950011d0805413438800680bd6b800900809b590019d8800a03227400447bd25c01121c21980512a2a09c034e979c88002808000532267e8803230409c00247b60bc0022090138002408008e900fb1080080800685006f208064080490d003cd8806007f1b800541979d00002080215f06c824801008015290534e48026c6d64000040800527004de8805a080422f0004a4805a0427b0002407e0d8000e45587c009c080ab9d003e5480100800029080004f05fc05406c084a95900009c8006022170000e389b4c003408056d5013314805a080366d01da4882240a8df0011e08002d7006f0c82ee029a7800cc0eee0001ce409d1c001a0801a0500a0f08004b5b9d8004a59b70c000c26c6a400c6,
  0x800aed0223388036080004708000df053d0d00d8071d9c00600801d4100ddf4804e0dc650036201e61c058244b3d8000401a8e000188e5cf0000c091fba5000018803808004450089a8806c30e9b0003c511718000c2506c0001606036c001210002ab1b4d10800258711400420801087003b18801621087c006e08425c3000320806c0800a630870988004080a7d100b700806cbce3c8001408020c5026c008004814fc8001e08002bd0819b4801a080006d021a488004080010f1fde80800642d77c000e0819867001918804608046d3044c1c800608025bd0012c0801e08008a500bff48030080160702d36c80243ac8cc00a806867c004208004c701db3881a61e4d44025201a99803e801cb18004e0e8d0400d408053fb005194801208002337e6860800a10dea400a80804fa9035fac8030140214000e0802a01066400800c0219380018,
  0x735780050027d580028083be5b00025880500ad6d8003608008f9033f748010039ef40012080c757003438800608001cf481a94800602a4e0008c08feccf000028801e08030b900eac483f601b16000b201e9cc04041fb09400040815bbd00264c804e037650002a0800f0b1525a480ba08001d30272b88002080189b0056d48064080b0bf0017c4803816c6940010080006b0800083041f1d003005cf4c00780803a310017948020080265908dc7c8022d011a8003896f1e8003a080bd6b002004800c0805c3900045c80420800c41003048800c0801c2702acc0800808009a907ea908018080004708001af046a8100100772e0007a080ce4d002644802a0800b03004528803a0683dc000c180cb4004ecc4230007a08411910000ec806c08004073399948058080129700e31c8050db165400163865c800060801237000c84805c0f3bec001c080017f00ca2c802474694c001e,
  0xa1afc00560802e2d0949d0808e0bf6ac00c808064390005bc8120164cd401845cdb4c02f02b0ebc00180830c8b00007c80640801541032034801e0802e97003fd8801208008cb0109a48012080329906ebe0801458aea800281c333800bc4c927003c603e95c000402486400184a7b7c004808000b50800409049a95000626d270002c4227e8001c0800f0704110080140806a3700e3c880100899bc50000a8800236ca7c00dc638a6c00720ae5b8010a080e1ef0003d480720802e79008fe0812608563b100007c82224c651000284b7d4000180254100002080dccf001c848004082f23100015c8036048108000210d72c0004100005350b59c805a080111508d19880c26cd2dc00d60800ce5003678803008009070354a8802002b1a800d808003fd04ab18832e08023c904ee7c80440814f1500058c80129fb7b000460eaf0c0066,
  0x8001754504e080ba0818d570003848018208434001a2b43c8000c080023900afd08010024e70001483b7c800be08054eb01aa8481a6227860003a019ee4000e0930df5000010803a08005ad00e5748054080083f02d93c801842759c0248113a9402500800a93002664818c08001af08001d302c13d004808004d501b4ec806688c4a000540801ecb06c8e8803208821400789a10d40024ab516400301861dc001e08059b3001340802a096fd5900001c8010080107300198c80500815869002134805a094778000c180002509f820802808016090cc2d0806c080002508000df07bc790192080035501547483080d2ca400640908aaf0000548108077334001a041d8800c496c450001408000df016b3880ea0800af3006584811803bbbc01d608326d7000358804c0800e093b1180801408033d3001ac88018b3f1080042036cc400100803c8500bf7c801e0386580036,
  0x83461f0001c880120800175080091d00cabd003e084b37100005880241d39f000280800053080055d03af81001e1fc98c0020080329f00fa64807609632af00001880180801bef003168801402e9c0001687984c00c2080c9af0021d0808208000c510ec3c808407d6f4030c1a1e7c01e80805a9d000fa480c0082292100076c815405d69c00b609b8b801ae080035b0057248026080009704ff6080701000013080003b330001003808012d107ae1080062c062c0064080019105b71c8026080083f107e10802a080a3e100059c801c082515d0003b48002083ce9f0002208028080b66f00b3708078161ee000080800067097070808e08005f302db64801a84044000b40800755002dc880040800fef005d3081340801511371ee8801c090c9000120838887000204807208000e90281e88380192578027ca8ea7000820364a400081e628c0034080011901f9748044026ec40048083f2a10000f480880f57e40036,
  0x801529000e6c808a09d3d1700000880c02926280418086c1ed00013882581bbb9800da08000b5102304801e080189d0606f8800c0800509002f6080128ee2d400040800ec3001494805a046a400024080321703838880180d6398001e08065b9000954801e1b11d000065bb68400a831f8840090089c04001a08020e7001660800c08001f300d3b880840818d6900010080e2041a0c0104140edc003c0ccfa401441f501c05a0080055d007f54805208000fb039ab0803809c2200004090441100001880b4080015d08002a502faf100240801d2306a7e880262a6bcc001809c94c000a0aaef8005c080144d0108a080067c0dbc002208001191560908024081008d0001688020157fb80088083e2490001c8802ad052dc000c0803b890015e4803cb94d5c02780803f910005fc80ea1c5b5001aa021b6c0118085f2eb00006c807e0801e2f005730800c,
  0x8010e700a6408082082b98b00012c808c0801bef09f22c8144080099b13de1c824c24c3dc012c080023b023a4c80a808000e9080074f0141a50012080521300ed68800408000b501b6308066080029303d53c800608021e50007088090080015b7ecbe88060080078d0192a8800c080094f614820802a73efcc0036080008908001a5034fe1003819dbd0002e080201d003bc4801808010bb01d4e480ba0851d1b0000f08086080514900129481e408b3aeb00006c80146e2874005a0800c89157900802a18363401ae08033f1010d1080a80800407231c0080960801b3100749484020802d490471f0804a10d4a4006a032fe8000e26f554000c080316d0281a48030080005909abbc801e08011d1344fc880180804d330027988034080307d0120008030080074f0052e080664b3bac000e08015cd04cbc880246601f0000612091c01260805f99005018805e080038f1692b4800c21a6ec00a408001253b09b48010080055d008dcc80788b55c40068,
  0xfb20c0078080d69d0072ec80360815d9d001c28807208e73c00a07fa5ec007820def40014080363b00de2c811a080050b97fd38801e08062ff0019b48022080069d0028688018081d243001a28803c080e171000390802a0800133118e24803e08005296e9840809401aec800c008ef81300004882000801549001fd880ea0bf4d400ca082dad30004b0800c626a7800242192d000e0246430026a08164fb0002e4800c2dc2b401f608016b5022f98801e098f36100000c803008008f90132fc80084860d4007c711324000801e8b4001008000e3080058f02e04500ae08092cb0087a8800609e01ab00000c801809f7ec00060bd840001e0800c6d4d97b4805a28ffb0003e0647bc00fc08008e106fa9481a20331f8002c52d5c00028080024b0a28d080720802d9d002f0480020274e80030082154b000998805ea4c6f4003c08086390028a4800cb6181c00ce,
  0x2f8bc000208061e1000320809ac7e6fc0014217904003a08039af000930835c1def8800280800e870012188048a53e28000808013ff05ad28802e310f44000208000c5016af88082193674006208016db08968080880801d5d04bed084642ce61800480806869001888801e8d7e440034cfec4c002a0f52e000e0a7abe000780982300010080153707311080922ad1540028027a74002008016e501268c800a0936a8004808000c72d82088030080032b01f66880565d1d24001641514000540801ec701de6880180800a97001de881fa0f17ec00460810b89003af88024080653f002b20803e7b53bc001e0260c8002e08000b50fee8c80c00811a1f0001a4830c08064c9009f9c819e08001cf00c138801413d27000d60e1f9c0048030d2c005c27ca24014203ded800c608000c122c29c803e0306500006,
  0x8004e100f02c802a08005db048580805a03486401ea053688035c05794001742ff9c8007808006fb357d78806030abe8006a080778100042c801e0800bf500229880683519380052080e52100693c801e08034e1008b38807873e498011a0800cc76a0ac4800c0252fc009c0a116c000c09182400740425740004080b7d1002fac801208000430daef880cc08003d1243f3080081209a0001c0802f110008e8800c42b3d0002008075bb00f3b0802838e440005607f51c000a080033b0d9800806c61add8007408007130821c0804608006f70610d4804203b1f0006c0800e090536b882dc050820027e094fb2b00001c800601a618003c4b632000780800049042470823807a4c001d60801d090bb5ac80168b8d98002cc9c8b0002808027a70f3cc080140e75c800a20803d91003b9c8004087a7cb0000e480500327140004,
  0x295cb8004008001c108005ab00b419007e080289f0050f48006185c4000c6080867d00d7ac821c0802b27064a1c80509b06440016625a7000360809c4d0041c480328beb20000601f1e4000c080013311af5c80525ed71800e0081c1b30003588028080030103a5a880724ed23c0038049024001e1246d80028080ba29004878805464d280003e08119750016cc824008086e900033480be0800fd100106881a608026810096c482260801a7b03585082d24b31e4009a080745d004cc880180f27780006163464001a222c0800280818afd000a38800e080080529afc480041717ec00da080030502e90080124bc394001023b104000e0802aeb001060800c1204580082080fe6300486c80300837f4f00008480f60480180030080043f0149e8801408003ad00dc30801e0800a930859c48052023130008c08003f101b20880241a63500022080280d00b544802c,
  0x8014cb09b78480260890e5d000098803001cd1800c68d0814001008c9b590000848024080a6df0001a480c01097f4000618ccd8002005e1780040179a1800a810e6a8002603ba74008208011d103c7f88096080094d126a748156083ece100009086240ad088008608015b528d6d4808e0800239025da0800e080ea43003514800a0800b65036f30800e080143b00536c8016080112d348ac8800e08b5bc0024080049d0090ec80ee08006d312b5f8800c0800e59003390805c07c798005a0803a2700445480b49a3f0c0082080047f0068588038103a48003c9bb210004c080004308001610364f900684b0cc80142143dcc007a8e6c300006092058100004480180810d0f000f348010080204d000aec809809b47400340800e9500d1648014151874050808002096b57c4802c50b6040028093ddc700000c807e080110b0d70a0800208008ad00db1c801003183c001a,
  0x800445010e0c80740804c2d0002ec80280803d97065ed4803212a2b00024030d18000c105f7000240804bbf00a808803c085d203000070804814014001e008001b700fa0087500801b471b3f20801c0e79780044080007f08002690226610004af924800245258d0001a6b3464009a080041b0f3678803c0c27f000065e44b40014140b9c001008000e9016ddcc01e08006fd07fda08026afe5a4001e0801df9005278800408037610095708014080035f0116a8803408042dd0048c080060800b4709bd0c804a0811bfd0001a080541d0dc8002808000b51605d880de08005bf00c2c4811c4342f4006a0311a0029c0eaf080408708028006c080083f023ec080100803b21026e2080180801fe100baf080063fcfe400420821c01000960801e0f0dd4006c9b99dc009008001eb030c9c808c08594bf000284800c033344002808002b3009834800e0802cef02af10802e,
  0xe0e3000280386a0000e081d4e90000ac801608058c700df38805a3628bc00080803f0b000934830008013bb27734c81ea0800d2100d98080e40800c3100712881080879def00004881e808001a31e6dd880040614d00008082085d0001c08042b2fb1c004cc333e4002c0801b5901cc4c80220808a77001008803e080e14f00353c80720800683783ed880101784e80044081484f00020080fcb06b28001e0818d5b00018480540671fc001601f608001e080013d2d8c64800c03021c000c081967b0024b480c85bb49c0060080e3510003d480ca0801051003ee884a408001df065d60828e080097700aa4c80360800b893799c880061e91d4000e8f3350001e0c7e34900000480220920d0008008071c3008110813e042404000a08026ef0019e0805c03a2c8003408001251c00808024110208001a2b8d0c002e65ba580026a4fc840018080018500b86c8010,
  0x987ff0000e080b9a700287c807e288748000c080073712f5c080660b9253f00000481a20867900110080047f01b070801008806cb0000908048080006d08000c13110a100260f85c400720800347009730804c080019905b21880b614ac4402023e6718001e080151f034014800804db1c00100831e470002c480aa0802bf9058da8801007a748008c0805e45016f9080467aba64001a082bcc100023080900a69d0006aa3bdbc00de08002d722f8c08170080011b01f72080f401dd480014080051b199d908240080026b01c930801c0802735000b28800208051790004248018078e44002208074fb01c9e082120804c8d01300480480ca10c00489a9bbc0094080157f0ea4d4804a0801d9501d66080a60802d07096294802c080031d006764804610ee700008080136d17b8a080a0080393d02bc2081be08006d308fb54806408016550009fc801e33c96000184ae5f0016a080040f02dd948036,
  0x8007ed008a08848c7f7fe0001001ee40005677e12400a8080008b09115c80280848b510001d4800608004b102bba8806c1878f0000605300400ba080049305553080320834d1b00004c812608000df0ba92080f00807d8d002200805408103630002388016c8bcec00360800277b5b3c0801408011e7003ff8807e080cc9b006b0c804c080078d01ed5c806c0801b4f14eb9c800620b56000321a4074002ede22e00096087d72f00003c808a50e6e000060800b3f0061a48018627e7c002a080014b08001e7028d71008a080085f003fb4802a081fb3d00025880c80800053080025904562901ae11efa403ec08005ad01c36c806008006fd001fcc801e3fe878007802eb08001c05ae4000de081b4870005648002ccc380000a19b18c01dc28e1cc002e2eada8013208000a711dd5c809830b9cc001e081643f0006e880107d0c88002005f2a8000a0800ac1003cb48012,
  0x80708700042c80020802f1109d9d080e2a4694c002a05c0b8006e1b8a44005a0800049080085d039099005a080067916fc3c803408014e3005d248062226048001c08512b30000f0802a1e67bc00608e89b400c00b0004012c0800cf10345e481380802afb0746dc80240800b9303b16c80180810a1100419481aa0801ad7036f78818c08009fd6199b0828e086f565000084802c0801f7b14a554801208031a9054308809608069b5000fdc8030047294002a68f588005ace417c001c08005173fc06c80740c7c195000004801838210c0072080015d114e90801c080006703e8c880200812a370014d88010080009508000f11e69d90042083379700081c808008008cb0020cc800a01abe00044095b28b00002880b40812dbb000190819008099d70004b08072080023900b6048062387f2800520801f5109d68c801a080071300f7d080ac08007371022e8802008027950efa58802482a7d000189df540007610431c012e,
  0x1beb4004201bee00082080128f33ffcc80362660d0006205d80c00345d0504008a08002391099508276282e1c0146324118000a05b29c000c287f9400200800089080092f020f85001c080013962acb4801206e850003e0802b270a738c803c0802f05009664802a08029470987b880fa04c0140002ba4390024ca81f48013215eb34007099a3a40068080730d000484800a7f24b0001808009e3280b00800e0801a050044ec80160800e7d0ac488801408fffc5000010800408000e50376988048036df8000e080044f0754b4816e08001c105f50085040800515985618801c0803c85047340807e080f22700039c801845deb40042080067f0141f0800e466da40006080e23d00047880a010822800180a27680048080146b0609488050087a58004c08112130000f0800c08006b93250688042a2bbd4002a0822913000b4080441be4f80022,
  0xce1db0001a0800e7500ab44812612c2b0016e052fac013e0803637000ab885ca190bdc00220800c413d1160807a08043b50083cc801c092db40006cfcbb800360aa2d5f00000c8048d84f8c000e0815dff0000d080e40862dcd000058800a2e47fc002a0807f31000f6080060802bbd00092480320801c5509c1308022365a84002c0809095000f34805202b4d0002a1db29c0014080042d0c6604803a0804d3301fe0080180801fe700e670808a0801fd30173c4812808fe39f00004c80cc21ed1c002e08025bd06b178800e0ebd54001e0841f810002e0802e8c9d84002a08015bb0ab630803608013270abe34807e0800b3f48eec8839036448800ce3b30a40046080023301104080ba3f29f4006803a294009008001fd016d5c80d001af7c00b6080316d004f3080a80801b651aef008082080018d57ba0c8002080048b568ef88006080164500103c8016687540000e,
  0xf868800180247f8000e0800445aec5e4800a08002c5244068805a0a095c001a08006a1006020802405a6b800181029c8003c05c690016c080fc41003e888144022a7000780812ac700426080260802ff902c16480040800e6b0024e4800e080060716f43080dc035d48002a080279b0005dc8002552820000c08bcd800b408058ff003e20801e3d13fc00360858c8b000188808e0800053098cc480fe1364e0013e5f7b3c05faaebe900048081f8910004a08046080c3c70053c4804e080006d08000891a7679000c080609d0004208074095fd8001608002c50f752480a2334c9800fe3e0104000408021b5001c2c801e5c3f58002408023d509d6808014022e580070080348b009df8803c0801f39124800802c080615b0003688010080010f02c718807808002a500f61880180801f7b005b08802608032ed02fa64802808009fd005bec802a1179d8004e68ee3c0006,
  0x12e284009a08010033ae2a0801e1b50040044080326b001bbc8004100001d18df5c8012dbc150008c6a32880172082b1930003248156080c3bf006498807e6ff93c0032080006d06bdc88012081748900010c80607252e4003c2cf71c000608003ad1b0800803a3d2d7400020800269018ad880123db34c000628af38004e08003290235fc801c0801e3d0010a480140800fef000f14806c0800b8d16ad3480a608000e903a4e88152080de9d001f1c80a001df7c00aa08000fb08b90081aa028acc01c809d73c004608001f7733fb0800e073d240108080036d080049d00fa55010cd63fbc002c4bf16c0004080ae61000894801a114268006a083406900030c80540810d3f000da48006080004308001a303c0f1000cd48c98001a4c90fc0034080160f01dfc4804e0802bcd007fe081220809faf00028483222db478009608006df0311dc80c6080004308000a74c0aa102781887100064,
  0x1a485c001674640002a8166190012c084ff3100005880d003c708014a080685702079c805c0c8982f0000048012079a68001c080020b006e70800c09652800444e6cb003ca080100f271af48036a57b9000980804291008bc0801e0802c870543648088080413f011db4800e08002f9370ec8803a08313010005048002082d1ff000620801e0803c5300ba8c802e0828973000168801205fcf400329103400022080876b008cf48014964d84001091ef0c000e0800c5b015cf884a40800425008a70810e83f4640292246390000c029dd80044074e9000160800e75002b5c80c03205d400740800137080055700be7d011a01c4f8008408020e3027860801002bc8000060800dd545990c802407be1c00140228bc0028080eb5b000a148054080260b00084c8006080013708002c5015901000e0801f85000d54801e0804333000d788042d4696c03824b0a2002c6,
  0x485d0003c0800c11009ee8800c08001070118e0802007fde00018083247f000070804208010a301eb9c80763eba4000d21cefcc0012082fd4300007880aeb72b14014608ef30001c17e7b8029011612800b429e510019e08000e9045994809a080156b05f220809608004eb0bf6dc802a082a665000060803c0800449006fa88030080143b06e9288024023f4000ae5e704c000c22e774006211ea480016028d94001a833038003a08064270006b4801a080008908001c90b7a01003a08002a1040e3c810a040c28009c3c7240007e080198101066c809a08197b10001b0829a0800347010eb48050080047f0163b4835a08010f3003ec88090a1fd58009c080013908001eb0330b1002e080016f7dbc44801208000f10139b0806c0803215012f48806608000713f88d48006080305907dd0080b008000350800595065aa1005e0803109041694800e081622300012880100619c8003c08007eb02f3d08002,
  0x8001751f73b8804e01f97400323967a8008408028db0252b080660803871002644800a0802aeb0007508066366084006008000a308000f13663fd0054080006708000ef039b050036080adff006330805608017d509edc48010080dbc70002948026080723b000308801008001e700ece880420801ebb000bf4806808026b300103c800a2442900080143810007608004fd04061480140805a1f00062c8022080429d0168d88030082cfe30005b880120803ca70511bc804a0803d91019f60803008c722500004080ee0b160c00020800805006e608118080010f0273f080ba08005db95186482fc080df3d000af482ce06a6f800183d98a80008080017b09bd288084080707500056080644e20b8001402629000100800509029c70803271de140004081b6230005f4801453b424002e0800d8d68d8a0800e08006231c969c808a15a690001008001c901a2b0800e8b88e400fc0800e7d0af59480060800469b0d830800a0800593010c5c8096,
  0x22a11c001e08080db002d688004080006108002410ac561001e08074dd0181ec802a080019900e19080c8253100025618f57c00082507740034a6f22400260800fd301e9b0803608059b3007a3c804208001673b696080280802e97000c3080300801da7003a508054100003b472a88802a036aa4001808708710001bc8038038534004001cb0c00b402a84c000c19c6d4001208002a1021b708036053ff40006080033725e3a8806017aac801162f6204022e3894b001c608001333f036c806224e2a0002489868800660d6de4000a08027c1000ca88066098095500000c809e080064100ca3080a203481c00420800be99d4588807074efc80012080006508000e302b6a5002a36c81000300808ad7000ed0802a08dfe6100003c80621089880070081dbfd0000788014bc7af0009a141dd400b40803413005dcc842844fc9c0006b0b3480010,
  0xfbd14006a0800b1564bed08200083a9bb000050828c080374f000c1882ea08013c3009c9481a4083388100004c80340800305008cdc80200800269018ebc80480817e150005ec800a080b500054082d8710000a8801a5d3514004608002ef0165788024080029303c78080202d8b4000ac08646750000a880380806b59006e78804604c644001208001b70a5288803890e3d8009a088e20d00002480ce080011b0266788004060480002c0a1f86b00000880d001ab0802d80831c870000e880c408039e50358b080145c3798009a080009702a57c83e4080312700582c80c80800dff00398c800408164750003248018080768b000b948012080189d141cc0800e080015108002090cabdd004208005110631a0802808026cb0020d080800802d9d00b0f0800408012d1357e2880080af348012c0821e00084649ec8016008083cb00bda88006080554f004e0c808a112db8005a04a1cc003e08bda2d00002880720f18ac0540,
  0x80402500a6b0800c3f82c80086068e7c002a080041b01029880180801f9700e3188010080513500aa28800e0801aff002b3c801002664c000e8a5470000a080027704c0d480900802867009f54800e0824d0d00008080460801583000aec80380808563001d8c80360c7558004806b88800040800bf500a6808014840a48002e081014b0005f480140ca4b4000602dc08002a3de46c009c085ab230000ac876e08058f10003208186080042d0b5054800c0801a9302a0c4801208007d3c938a8802808020c5030b8880980336b80046410d5400480290ac0090039e340042028248001e0800a1f9f9cfc80060807f390004b0803c080043f01c1888012960f6c002c3c45f40058082f10d0000b4803ca9d97c004a0805f63008ae0800a080015d3289a4802615f580003a0804dc9001644803e0802615000b30813e0e158c002a080563f0013408006747c440018,
  0x9e1bac007208000896510008020080033733304080284c6bf000440210b80006080b5ed0002cc807842e59c001e630110009008001bb02213080240912a810000388034080042500e2e080aa084ed2b00006480d2080011908001670d937902440800d3d376fe080260807ca300269c80066b24c8004c599bb0004e0801433005a248050080006102b33c8096058ee8004008007cf0fff18820008016090029c88220081d25d000318803c08008e12c4e108056080775f0016ac800a080170f0864908038726aa000a045006001ce5045dc01d408029d5002e2c803208002a505f70880300802329001dc8801e08108cd00496480180801a35004324800605c1e0001e0802d4d0404148022135360002a08000fb019374802c122584007014a0b40012087fa0b00003080d4166c7800186153680030080b6870090b8805208003f109dc5c80f6628ba8061832cd7800a8084345d00022881bc,
  0x8007b5184188800803fe48003c08062d7013e40803c6d6b9800540802363019de0806ca5c328002a0802b7b0019ac800a08000e3080026b076e6100080820a19000230803c085b38018a2b926c01b2045860004022e4e0004208005bf318b6481f813812c005093285400dc0d4964004208010c901e5d0800eb5fbc40024082705900018480360ee24000160801d4b003d448054085ad2d00018c8014082f3ab000124802808002510074ac80380801d7100998c807808009558491ac8042080ca8d0009b080a2080019108002ab00c02d006c080016f25f6ac8012bdaa30005408038d7019da880a8080fa21000578805208041ab009504803e046b5800d05917c803d2080350901fe3c80020bb130000c020398007c020be001380cacb0017c333358005e1b2e8c003c081f5cd001884802608aa58005a080368b003fbc81320804bb5000b20801010b84000ae,
  0x80286700689880060809cc10002ec804825a4f4002a080146b0f0ef8802408004b116960080844198a80084ae2ad0002a0805b7900074c827003ea74045ccaad04001808005fb003d8480040800199022bcc80c6100005964bcc08002150064000637f450002a080591b023e4c802208e40a10000188072095f9d100000c807a0251c0000408008cb9a4aa8806034d118000c0800905007560807e08001c9080026b008c4d000e1c69180066083ead100020c80d00800aed006f9c8030080224b000a14805a080747b009d088054100006b0b0460802608072b3000c8c808e080009708002390387a9006eaab45400243a99cc001c6d2d44000601d7f00074080025703b2b880580803e2f004ed88192080038b0086c483d40800bcb009c048078080944500076c800a08001e708009eb0081d900de977f7c0002078418001c179a90005a11a99c000608054fd00033080f608020890009e480682f6f8c0016,
  0x809c7f00068080be71d53400244d1dd4007208e0981000018803e080166f1a1a94804009f1b1500000c8008080247f0025f4809627dea0000a021b94001a08597a100014880700800c770054d880180806d3f0005e8800608cf39700003c803c08000fb03843c801208003e52f4d2080380818b650005b0800a083787d00027c805a08018430c649881620814ea300014485e2c511e000360895dc50000cc806e08001c941af9880100801645004db88014765eb0001c0801dd7001cc880500802d1d00ccf8802e08000d3080015b034d35002c14863400a201e680001c6d9b48001a0827415000c64803c708344003c1844b4000423b5fc00060806d00066081384700012c8032b38760008e083be450000e480620800869002800803c0800595002e18805e0803b1b0018fc8008080fd7b0028f481020800a63003548801c080016f199980800e08023c90006ec802e1c6968000e552004003008000b324e654802a,
  0x17de640008033b7400040801d350286bc8002034220008808009a900ba9080200804e4f011150803a0822c5500012c80140800f431833148012082b855000070805e080042dbf5a4c802408007c300ea6c805a0952f800560800e270ed3c4803a08001b1019b7880a808000f1071688801e080032910773c81d60800af303b7408082080080f009bdc802c7feb9c01d20843c870003c08260080027700f580800c0b0a68005e080f29300294c807812d86c0198080118108742c80780e5f140038bb47bc0010106b3c000608075eb004b00800c10a59800b650231c001e332140001c2c3dd800320de53c005a16c9d0007e08001cf0c5bdc800a08045ad032b20816408010b109096880f6082772100094c84c2080356500383880ac08001993b9bb0808c0814e9d0002a8800a0802e1900bff4801401f16c004613a1f000b608152a500128c8028023004001407b79c0006,
  0x4235c00a00803d9d00282c8014c9ca3c00460c39480026bea294001c6e241c000c0800199080024b00b34d002c11449c00060802ea300c5a8801603c3b4001403cd0404900b44ec026c08080a5000ab4816c5df0e4001e08e3af5000018802609466c000c04997c005a080d50d0001108010080004f62a570800c06e1a8007a08054c5004424801e03e6180004080051b003ea0801808016cf001470804208048010392f4803c05532c004a080015b324fa08030080025900adc0803608ee12f000044805408061e10048ec80482d9ed4000c07c52c000a070590003c080035b189c18802078407800761f3c5c001415a754001008002a51109c48036080b855001878811a0800dab00621c81ca08015bb0334308084dcc708010c080122b007290855a727744000c0800313011384807e080001f089be88048081ca470007e8803a0c0e7c00b4,
  0x8009f5038f0480080800ac14655ec801e140f9000720800d87001864801e0eed30004604056c003c54f8dc00f2022c580024290ae000721c0544023a0800d8b246bd880e2076f5c00266b0b780028047f880060628b78002608055b1013564807e179fe002680276900006090d44008608008db2fe4a880040a395000320800cb503aabc809ca22b0c012a0800737002640809e7775cc00280800e350cc36c80085f2b440004080290500fb3480120802e5b02c178803608031c70008f4800608001cd0f78008050080018d206b60808a0f8104007e18c710005855c0200062080ecb900328c83e25a277800c20800397301aa480ac081295b000384832a61ed380158081adeb001078800a080743f004104803004029c0044080677900418c800408019fd00338480308c694c001a6b2360006a08010852db31c8008,
  0x232e802c40803e87002d4080a80822e17000550807008a2a9d000090810a07daf400f415c03c002608025cf0007a880e402c480001e0800641033154819e6000580042398fe40046026898001e080277300d554805a0804e9b007f688006816114004e080ade70013e0808a080062b01cd7c812608103e5000300802408011150019c8800236766400060804fa50006f88028080062305d9d8800208a5f950000648016080b573000eb88116045b3c01060804b0d013e908500080061100adf080303cc85000180800c41003560804c0800347324fd88020080144d001fd882262934e4003c09dc26d00000c801a0907d0006008403bd0005b080601da830009a33adf4001406f3d400248ecc04001e05a5f0000a0875f1900012c8018080074519155c8024080dbaf0004ec8072324fc0016e03995400321a8880005a08005cf080072700402500164026600012,
  0x39d2cc00b40805a4d003774800608010f311bc80805c0803d430005788022080387d008184826646ddc800b40356f00034080227f01b558805c080102b0178f0801614ada4003001c46400300809d01002d3c80fe0fbee8003a08000e90d74e4802a467b80001e26cbec001e0cf49800360a312d100000c800e080023937d08080066bdfac0006080bff30001a8814a08037f30050bc80306db184017e5779080090080a1ed00058882ee76586401b00800a8500210c804802589c001ed416f00050040db0004808036af0051a0800608007451afaf48064083646d00021c80f033e76c0036057900000808005cb082b708030080f02f00343081020801e170dab54805221a4580032080189d0b593c80461213f800080804d51002a6880240800ec3001460803602c35c002e08455390001f8800e6c943c0006a44d7000240800061046e388090,
  0x80179f002714816608003370306d88048080096b0029588002054404004208003470d142080120e893c00420803c71000788805808093d70072a880668184fc0012080d8fb0004c8803010000a30ac1e8802c08483c50001a080a00800b5100156080620800bcf3063a480480bd0cab0000048082026f5800c808b2080190b5d328010a0809aff005c6c825c89721c0054bfcb5c01080806ef9006fe48056080026b81b1e8804008c1b9500004880081faf680054080061f0072d0802405372800460651e40224082aec00b408008271bdc548124080051519547480020808bbb000220801e0801f5100075480345f0ff4000e08414e50001a0800a080a379007af48098c9cd540016089070007808618e300024080060665f4000c08002412c6a3c80fc467664003201d0c004da080601101de4c80ba0808b910005c88028080f017002238800e033c8c001001bd14000c,
  0x80e70500087c802a08000e902d4f8804a0803fcd00040c823e0801387009cd881561002b40036080127d0021f0801409e588001801dc98007869e4280010080070971fb98803802f7c8003c080139f0015808022080042d00531c80920800295009c28801c08007db01e360806e02f36c00160803dbb006bb880260808747003964804607500000c80800a8b0b3f5080e4085797100011881c6055c5c019e0803af30142e080380682700018080048b00704080060279c400d2031e1000d008000b3bb6290809e080802100265c809a080d513004f808050080018500b8a0801808038710235d08016080008b1f78a4804810006bb0033fc803014850c0012080029501d91080ec084fa05000268801e04582c005e080028300a7a0816a084c8df0001cc81ba5cb1b8010a3414a40096085b61300003880461998540072080083f0748f8806c08002330a5c30800c0801a93005508803808039910044a88342,
  0x800c6d00e624814407ef1c04ba01c1b8014008046390063c8804c08000470e9af080322d4034003a096198001a080d7cb001444800a091dd000a20800011143ebc80440803b2d03493c817408000e308001512e43d5000c248914002872599400120800de50f00f0804e08128e100135c804854cc0c007205c400000802eaf0004608011ab000d2c800602cdd800060872dc700006c8030080d0e7000edc80b4084af4100044480440803f5f043bd480360804f6d023f9080040800d0f015348800e08005fb080067f003935001008000df03201c803208058f900fd2880160811d250021fc804e080061f4060e0806619422c002048629c0030080246b05bc0c80040801dc500eea4801a10f978000c080160902836080280800f67001c5080c808003b3011480803485b4c8058a080cd970001dc805a0800551003df080520c3f24001808000890300cc8006152eb00008081b1010000e0800608181250002748004,
  0x80a5c10003b8803608bb42900007c80240801e3d0020cc81bc036464040035ced4000613e5a00006032994002608008dd02b28880ca6d33bc001e0e3f88006e0438ec00400800fd90041c4805c082fa310001cc800c081c9330000a4800a0287b800bc1642c000780801e4d193750801208e6240046081973300012080b0080247f0e83c0809c080025f080035502fa5900361d541400100800b470ca83c801808047c3001ac4807e1d21d0005a08006f7da6de4808038ed9c0142022c6804080804a23007038814c0800cc739e170811e09300d500003c808c08030cb0058fc803ace73d8000608000c70fbb8c800e08000890cc400803408047870005288030dbbfe8007e0801f67002424801e8b9e0000360800b8d1344cc801a080bf330003e08004040c380014083c7cf0000b080de0820e85000244805e27c078006208d63400fc08065c500e2848028b6d6240014,
  0x8006410f979480360800107192b68800a0828c3700027c8038026d1c0022080009d0402c0800c080a74d008fe880200938a0700003880460b1bdc00300802ccf03f624806ea31560019e8e9394016601f878006008489650000d8802a0807159000c6c801e080003b1b406880c0073f0805e208002e708004c70131350048080c317000dd480140800097080015d01f70d000a080036d0b1cd880502eb50800120800a8b016acc8052080004746b270803231f8940036080015b121a80801c08001e754e9b8800220d6d4005e216348008692f26c00346e916c00121ac850026a080139d00d41c80200800a7f00299c80125337e800180809829000e08809603722c00120605d8000c08139c9002ae08010c2a600002c080016f36384880420800db7195adc801825afcc007e080249b0041c880045d3930004a44515c001e08003fb1a58208006a91f2400120801367123610800c,
  0xa6e28f00001080820800ed5002a24809e0804a5d009290853208000df160d648050363e54005808011d14618d4804204d5c8002643c8f4001608024c5075cc0802601b01400640800a9f00687c805c4627fc00a008051e30009fc8036376de80006080b041000174801ea3a28000680800fb30016908024bd53d8009ad8276c01b80800c1100179c8072493ee0003003728002e63e5efc00c0080006d080010d0665ad00c6db0348005c08000e301fdf080183cb6c000040f9eb800480801327016488803c15645000fe083fb1d00030480cc08057130011a482bc08eb81d000024803868417c005a08068ff0030808048080011b0e33f080345aa638006013b0a8005417e6e000660801915000b4c803808017b308807c8048080277300dcac814a080013d080027702194102d00801345006da080700809d5500114080120804307000aa480380803eef00046c80640827ed70001448038,
  0x800de512dc6080a80c47f000ca0803145065c4c8248b7ae2c00044ae4c4006205f32000180a409000124ff2c40030b5b54400761c7b8000de0802069000ec4800c0803ebd01500c801a6410a800181159a8000c0d9eb000400800f950086d080020801639001cfc806608059450015a0802a0839a6f0005d4801e08037c900b170808220c364016e080013900f4b081fe0800611986b7484bc06d47c0008274dcc002a0806cf500f1d8800a0802881005d3c801e038598002608000c1080010f03aafd002208000e502b878802409de9000021704140100081393100126c801a08002cf04b8088040c5e038001a2f1eb4003c20aa0c003042649c00dc080618b00090c8032694450000a080366b026e8c80200b585c009c0d0c3c02520800dff3e99e080100800049995ac0805a02ab3400441317ac00220801d530bd6c080c8,
  0x8669af0001a480480c825c00120bf388000802e86800220824fd3000234804e265638001246b12c001415db2c0016080f11b0004b08096080547100fe4c80480805897000354801e08006d9095688802408001df0a53f0800e08331a50001c480120801f51090f108036359e3c004c08007510188948032080374f0005788126080131909c31c800a0800e350603488092080008308002dd042875000c0811b2d002ac481f001f71c066208005a7024bd8801008010251b9ca8807a9bebdc001e0804c6102b77880040800989a7e050800e02a46c0022064a10003c079818004e080011b08005cf01b775002a04cf38004e08003b95e635c8036080083308d5a080740803fad001e2880120804193001b64806a072e4000380800d2d00c490800c06c328002a04438c000a30f8d0007208363c50000fc8002039788005e41721c036c08003710e41ec8108081b34f000354801a08024790009108018,
  0x81b7750006fc81140e56ec006808019b102a484802a0dbf8800fa0829a830005dc803e1bc93801e00800bb9946ef8810663ce3400b00d8fa4005a0804d81008318801e0806ccb000b5480462b30e000020226ac000608045310031f08046080388f00045c801406e70400460804c01042210812623bf8c000c048d5c039e0804b25000370807202ac8c002808001330514ec80188892b4001e0800a8b0017108036080138b030aa481521b184000b20801a7d08bf1480740997c4006008286d500060480a00801d8709d7c4800808030d10039a4800a621ed00006080a6ab001bcc801e2366e80024080183b00b04080440802ccf00180880a063d2a8001a080072710dcb4800408206f30000cc800e08017bf003fa080d208040a30526e480103a9b24020c08346d50008ec85b60802be70051a881520801fd300bf8c800608011c5000dd880101d3208000e02fc6c0070,
  0x87be0900003c80ae0800985003450804e0800bdd00f96c8006030ca8005409fea0005c0686f800420800e1d00de94803c08052ff036efc801e08039af000eb0801243af8c000a1446a8000c0803e4101f0e0804e0808c5d0007d480aa080024130ad508046080061f5e5b9480920801c3d00a7c08028417270006c0800161060828800c0800af3006c008012080298700c66c800c0e9a540038cd8304002801a96401b00800c0b020a248048080057701d6f481b80804859002da482f2027fc0010a08245750006dc812666a22000340800d2104daa8801208005510072cc802a0806d9300ac80800c080336b0036788042080833f00153c80200800fad011e0480580804261039a2c800208004c70dfd9080280801087345120805008007d3501e00803c0511a8002a0820b5b0003c480600802d71000d64835208000a308000ad06ca5100e008de6ef000010800c02382800420824d6900015480046ce76c00387f5ea4001c,
  0x802a65000c08801c08014cb0bee30802c575588001e080d141000194801640f2f000600801a21044f708026080062313f784803c045ea4002295f238001206147c002a08008dd0025b0800608001c900f804802c082d78d000134806c08002e701525c80901ce9bc003619ded80070080043f170598801e080006592160c805a5e05d8008c08031c3000aa0800c080477d00441880480869f77000068801c0802e030113408060080028d00678081260810f570005f481560801ec100f828825209533b300000c836c1864bc00120800b89039f4880f20b27cc006a914970000c0817aef000678803e08235cf0002ec801e0d0fa0003602bc04000c0802f0b00166c80660803dcf002470806008026dd012a308016081e26f000384800208073df0150a0803c8f9e88001208220df0000dc801255de6000040805d0500073881b8080033b080068500963900c40800119033660803e06269c01ce080924100410883be,
  0x38991c000603d5f000a8080a9fd000240800c3aee5800080803119002c18803a01b864004408031610056ec80100de05400240b52fc000e06090801bc44e9a0000660053c00541eda24010608002c50e15a08048080181d189030801e081dd370000e4808008005cb006e8c80704e867c008a08007b5149e20802610a8ac00d22f2f3001ea0803c43002de481881474f4001c0f5bbc014a0824ddf00030080060c435c00080209e400be628ae800660ba3cc001808000a30e499c80540803d3f012504807a0b963000060812943000104800c31f0f4001e93efb0000a080260f0b922c800c49af4c007e082c74900016880086acbc800100f508800540347d000d8711b40033e08699c0054080949f0032cc800c08010a3007364802201bcc000e401ce180320029ae80198,
  0x646840001e0801a510023fc80420803c4f041780801c08008e10a4f5880c008016af03bf888050102fe8009a0394440032081842b0009708018080031300632080a00803383078c60800c0802a4f0017e880e609e38f500001485f801c9d4014c080009501dc5481024d43500042080052929f624807e023b9000120800a9f01987c80526c0d68002c037750001c081167d000468807a08002f500622480820801279067560800828b4d0000a021d5c001e2be78000140801c2d001918803a087d6e100003c804a08046b1013a30800408121210001f88006b1ed0c001408008ad01db54801013421400c019677c00240808b13007374802a0825595000078803ec5c98c000a3efb0800ba3f8cdc00560802e5b024808803601a0bc00be08000ef13b2408060081d57500018080aa08087bb00025c828e0646f0012601f1fc02140800371031284815e12fe600022,
  0x80074f004c5c824208014b11337b082ac0704c8009a080169f001b548078cc1344000c01c854003e69c9a000240cf278006a081316300015c805a0800e9500e1308042075d14005008029f3009efc800a080051b4297f8800c0802d49001080802a24c54c0042080904300ef88801802e3680078091a83b000018805608016a9000f14803c08017e1019924804e0800943001fd880880800083037e78808a1abe3c00020817f5f000b60801008006a1026e80801e03aee4002a03bd9000a808012b3003a2080480807aed000b70800c08133790001c8802c1694600018678350002a01d3fc001e0250a0029208000e3270f0c84528a79a8004c01d28000500f43a000240865f57000118802818f76800a20800f17551e44803006df740008080f8f900164c809606fd5800280800da330e0b8805616bfbc001809d12c00360286100048,
  0x8973d8003208035e7001d6c8010027234001a080004f1a55e0800a1dbcbc000208052090117f8803c2e2c70001c08000fb0128b8802a08236470007a4800215958000960c70ac010c080980b0001ec82543157840016c1b49800c208001510fa5bc80280800139080015b1201d50036083558d00079881aa080a8c70002c484b008e9a01000054800e0800cf7013f28801808069830035f8801c0800dc7107d90802c07a228001e0fb9fc00460801ad5000bd0800e08038d501961c80040882993000024801e0853441000210800808003c708005170087a1001808020ef005bd080069a0b8c0036080450500a6788012080063d041374800671a39800960814ee5000d9c8004023a24002a4cbf00002403cbb8005c0800cb3955c008150890f2001fe080655700099480c008013f925fae4800a040bf000080c524000cc24ba280028b53f980008082bb9b000208800a081e58d0001a480c0,
  0x81cbcd0000c0800e0831f0d00065c802e0e9118005a08022e5009fe480360800c6d008e988024084798d000120806808008f500d5d080060800713061d54801e07667800880800053042a6880ae08077f900072c80320800b5d00be18803c0800503139900804008023630c9d80800c0a705801760b320c00042545140050071f6c01b008014bd20c89483b845609c030e09ea765000008802808007b501a898801a08013ed08698480043b11d4000e080004f04c940800c080a6490007a88030080c5fb00102880a04aaf18005a0813b1100261c8014b161cc008e08001fd0b6490800e08030df001274801ea5b198001c080006b02b500800209a15400120b1b73d00000880525192c4004408085a300910c809408013c30067d481220804c5700154080ca0850e6900033c81b0080809500060c823a080cd0900211882ea08293c30001cc809008006ad02dfc4801816666400ae3a8f880064084750009c,
  0x5ba0fc00dc080033502d894802a0800a85001bc080561d60b4000c082f69b00014c803a08002330125e8805008001a31ede58801c080564d0146d080141418f8008206afec007410768c0088080127902ad148018121404030602469000b608000fb0d28d480220800959b804a0801a080074502a47c803c0800b2301084c819c08005f30039b4828a08015370173d8801ebe367c00d00857f9100003c807201d05800560dbed4000c08052c30021a4804c081568300306c8020081016b0033f4805428e88c005441507c0046bd40500018343740000208338170007f480f02a95140018080166f2d02d4800408003c700cdbc80120807ce500e100808401c6f8000808b1e9b000028802808003df025b48800808381d900074880be08026d50067a4821e080903b00ea10866a0a6eacf00000c80620c1e08003008008c30495b88016080f1a5003ad4801e0805d19000ff0800c08006552035f8800c,
  0x82998f000160800a0621fc00060800529080058f008b81003208001af19b59c808808073bd002d0c803c3f365400080d40ec0052080b6ef00042080120803c4f002ab480f008006412834c48002080078b015808801842b4280016080c6eb0061448030082a84500009c801a08010391f5088801e084273d0000ac801c023d9c00740800443024f8c80ac0800ffd131fdc802603c41800461a193c00a205e21800960841c8100003c800801c25c002205ad080092080a6990001fc81bc080017b049ed4808e05aba001b2080ddcb000d3c807e08000a3023a8082f40277180048080060d030d7880160801541005e8c80ae0ae780002a080285103906c80365ca24000261f0e7c009408030290288fc80e00c9f8c0054080738d009d3480160800c950070088014080909500037080460801675070ddc80781cd78400a2080f0a3005070809607f82400800800161176a748048c0275c01a4,
  0x8018d100735c8078766b84006e080152b001648807ead7d7c004e7191b000a8080014b0ee8e08028080006b039210807a08000df04578481b008a1e9700005c802e0800029643b6085c03c90e0003c080041b08004cd0104690070081f4c90006d8803c03d350002426c6b80048174528001208005db0238d4800867a6840024775964002e0803cbf003de08096075954007299915000061ba38c0018170664004208009250019508104080835100ad4880160499a4001404d014002808012970d0d1c8008080e1fd0021d4801608006fb0d70e880240800a2100ba608006be22f4002622caf800160f180c002c1060cc00280803f0b01164c8042814dd0000ea97ee40036080b4e50002388096080ca01001d6c805a080930b000448800a080075123736c804e080020b1772588048080f413002c5880123ca6a405a28f80a00376bbc2e4004a,
  0x8099470028e4804205cdc8007c0808b000900803b450036308098030d4004ae1acb1400180803599080d6c80240805d4f0006e480420cd2480078080011b05b30880080803e41002d988262154aac013802e104004e95acd8000801d4980054839fe00004154c68001a092a5af00001c805a0801ba70010108076afb834001a1b4cf00016080038f00c51c800208627a300016080661824ec00120800dff042bf080ac080286100eef880d8244ed800140b2c00001e043e7c00b219ba20000c353bf80012083f44f00033c8036098358028a08b45404028ea72001122932d40062080006108001af0387e900a8b951f80016080112700acbc801408080410012ac803608015d7001498805e6d00d40072080092319c158803008004450605b88030034ba8000c1536f000080801a7d15f62080100255000036,
  0x1000011904e6080d47cabd802b8c0c8a8003404de20003c0446e800421a16cc000c13dea4008a080736100ad88802a0289ec00c2080006d08004cd02ab61000a02ba4c00060800971410a0080b608002c5042764801c080048b0059c480da0495c8000a03eeec004208023030315308026080110500154c813269332002b8444430002209d842900000c809008060cd002acc80620c12c8000c0809f770004d0800a080f2b900032480623dcd68005e32439c032a0806f1f001bd880860b986c00704a084400140852403000104807c08019ed00885c816e01a5e0001408d6571000028803a06fa740020080042500431c801e25b368000a08010793d4c948068c45704001c0a1531500000c803e08008e90088d08030080d459004eb08118650ee000c0166ce000c81282d00072a3326400ae67cf30004e0801cb500224c8054,
  0x8004cf008294803c6373fc0010a14fb4000802f9ec00660800a8b014a50803408019a90904f880140817bcf000200803408000f108001fd04a77900120805003024ce48008080201d045ac480120f19c0002a1177cc00d208006b9002f0880181397f8000608062a50003ac804e0281b0014a1441ac00160800a611d6af0805c0801e2f001118802a080609d0016c483c07a63e40442084b86f000360801208011a502d06c806c08020b9060054800c08029650472bc80141701940016081d965000a6880080807663005008801019a448002a07e8c400180802a130822cc803c959d3c006808339850003c4804808122f9000a64800a0568380012080065300c48c80d20801b23000930802c0a06c35000008816e080178d0ba4f480e806de84008c080cf370001f4802801d22c003c08024b500396c803e0351d00226022aac000223c5a0004e071c2c015a08107290006308018,
  0x800ac14f46a08050081dc890002c08028d38090005a08008f900258c80d8080c41f000654800e08006ad0233b080060800fef00319c805e0803b03003fa880060800f5304581c8066bfee900048081e92f0000c0801e0804357051654803602a0780036024ad400200800517330c04834c1281b4005c0c461c0028080093503375c801871bc74001a0804a0f034b98802a2f4344008e1e2e38001a31c96400a208009051ba00080060805a2900039480543f3d34007608015d712912080800800a4900a16080040800d8102deb880960800617018504801a78369800340800aed0d8bd0800cdde8a800a808000975c5b48c2166aae4401e6080032900cf3080020834b8300077c809c080555b000cac8022080191b0027908152084a4af00008c80f40800b990bdf3c828e0800c61005ad8804808077c5015e288014089edad000050801e76a8cc004008001f31661dc80600852e7f00003c801e40a538004a,
  0xc82b2800ac8e84b00126c7c1dc02c60274d8005499ca70000a02dc24003c0801813000a44802a4abf5000440800d8b003748800c10351001129576cc001207d628030e080253d0c2dd48012136cb800240800e3506afc0809c08107b7004778803608023030090dc80180818ed70000ac804c02df6c00540802e3f04cf5c802a0800a9f584c28801a0800191080035500f2bd0004075c6c0090080106900827480320801c27050b288054082b500178081675d000300807e0be374001e0802fab002e0880240800a7f0133808044056168002a06034c02a60802e1f00f83880ea7b4dd401d4083433d000104804608003d7029a9080120802345049224805424c9b40024080042700426c801e0800827023400800e080028d041b9c801c0800a9300a08c805a0801c190b3178806e0809d15005b04813e080d0810002e0800c1075e802160832e49000274803a0807e9b000dc88084,
  0x5b73c009c0800125632c14803c080052904943c806403864c026001f74404e008630cd000064801608010b10524708030495390001808008510031208008080009d03ca30804608004a39a4c94801e080ed55000138800c081b70009c0803857032b6880306f6498000c467940000c0c3468007a055d24002401bcec000a0845e2300034880188278380030b7e9e8001a291b14009a080016f0800251073561000c082303b000288812c086250004e0803b7b019d04806e03bca8002a08036d100892480100803d4303825c803208005d502756081120813c0d000f6c8128167aec03a6ac16a0000e080893900a16c802adad6d0003608010bb002474807e08009890098f8801e035854002808004bd113c94803208035990023c8800a0800c250db54c805a08003371f0ef0806e08134ff0009748054080152b2d6fc4802201a4480006086cc7f000024801a80a3b80030,
  0xa7b500030a411b000da01c37c0232099c45d00001880020337b4002e08011a5024e28805472f450002c080094f00867880700800cc7051c48803208011d1002a1c802a4f9120002a3dddd4001201a5e8001c08023c9022830808408000950723488048080b807001f388024167790000e24bc140024020a440028083c8470000b480622deb5800ae084e2650003948076080035f004290800e97537c010c03be4405460806ddb001410829a08002b308002e703936d00900800e6b0058a480380b734c00180805c29003c5c803a46ca5800541201800026217f0c001c08003b90e39f480144e208c007c080281b087f248018cb526c001408006bb991c84800c080085f00215c802aa36e58000a080178d03cf2480620807ba10017c080cc080074f002a88806a08000ef653f4cc01409188df00001480180800abd603fac803a0800d873d66088026082a13f0001cc81d4,
  0x802a5f0007dc801640774800261000047138a0c800a08bec61000048802c080023b2c8150807e063bd400c49d51ec00f60394e001040802da1012cc880ea0801f0d0258ac81302afe1c0014023cfc0070085ee4003008289cf0007a4801808009f503c11480020807f3d00ff5880600823f15000e38803a198d5c00180800e7d02c97c80060800359915e2880aecc5c64005014bfac0046252e100384083339d00004880742b65e000280802a8300057080204fd21000129722e400463403e0007a0ccc2c00a20f36b800ca08007db6aa7cc80e04df43400de084e643000118808408028bd013c108148080d8110003c0800c05d16800780844c330000488026080050b12a5ac8012080c3d1002ac880061df47c003a090407100001880145a66a0001092a600000e08019c704affc85aa080004308000a70632d1007e08024d702eb24803c080086900789c8006,
  0xc62580000c1f9a2800365c6934000608032630004b08008082fc4b0002608022080040907a25c82d2081410700012880c40802fd10177f081d402ba88001894cf98000208035ef014dec80460800b6f9c95b8802c08009077d959080880c0de000c20802f4b0020d4816203b288017a08062ad000a64818002767c00242000005925934800c0800c8900c77c80766a08d8000e03a8140028080184d04ea2c80c65a83a000260804d4101c78c813026ef14006cb62f4403020a4c78006a084dec002c081590700212c803a08010af049db88018023f880030022c380042080112700293480c80f551c0006080026507c148803a088f0bd000054802a08004fd19788080540804bbb0013088126080023901a64c808008003df00b57c81a8083e6dd00032481be080105113394080cc1fa37800280512880090219588007408004430176508088080133703ffc08026,
  0x80062f0098c0800c1138e800280807a9b000618803208314030000dc8066065a58005a03eca402463b213801980800f43005c48804e0319ac004008004190062c4800608002390073508050080011501a09080342b39f8000c080c70000e0801e250186a48064080089b01d49c802a270678008c08001a32b7320805845cc30007a0800e9b004c7c801e08115f1003d40800c0801d75056df8808abddcc400040802c230165fc802c08010af003fdc805201aa9000c008010a500c9f08024080033d1942388024020100009c16da780068080a1b7000338814e080076d11b79480ea294a38065c0c8a50001e05120c0028080063d8c6964802608010c1022b6880368d77d4001c08009f70c6f0c802c072e4400760800e35330a50802005da30001208037010080bc803a54c108000e080594500380c800408019a9016bcc807808cb38f00005480a408103c3000184802e,
  0x80f8b30002d0803cb03358005008006230101a8802276b99c003808006b900b66c806470a90400fe08001df084160802802fe50006c01b1c8001a080010d14842c80161113180174080010130207081a06770b00330113a7000ae083f46900005c802a028460000a02f544001808003d72fdb9480a82bbf5400020801f75002258805e0800d8d5feaac8002055f28001208000bf0434e48046080609d0010088018058f0801020968ac00da080026b08002830173f10138080316d001cc08322080380500048c80260801877000cd08016080040704f56c80a80810a41000ce4802a080047f1897e08020080004903616080422a8564001c1a07b40096080296f004e7880240800de5017df0803808003370f1b8080185a49f0000a081fac9000264803c0802c2f003e7c805a0800265047cd08050080512300e8908046584424006e08006490839d88166c778d4017c024c4c0042,
  0x2707500018080028108004090229e10042b0a12c0006080040f0800557008bb100440812619000968802e258444001808032350261fc80ea08037f30516d88012080026501d6dc80a815900c003c08085a9000b64800c046d340008082818900082c8006264ed8007c5a621000540800377065c28802675f7c4012a2e921800180854c2f0000d88048076518000608000a73f519c801e0800515008700806607554c003c1628f4001e0826aa3000180807e0801aab003144804804bbf401220842dd900023080c09c2ff0012a080254b005d8481e8d7df0401da04f7780030023bb8000408672a300021080540800d2d66d5d8800c08002d700a9b0808401a088007a023c8c00f60800d2105bce8808208057c5000ce48084080044502d264812e188aa0007c08077e10056288054080edd90054c0806e08018f501743480480800c830bab8481da0800bcb00a3a080fc0800b2309b84880dc,
  0x80472901b880800a47eaac007abeb56800901620b8000a0f492c00540818775000504804a4e23d800461ef81c00240b8b54004808001fd10b8dc80480e8e8400c8034c8401aad04830035e08000590800287098ea500a208001510783f0806e080163d18319c80c40498b4001e08017d507eab080360800977003aa4805c116644017808017a510ebf4815c080017b1a05ec8074c10eec0028080222b00165c808629168000ba0800b99009904801e08000c53ee430801c0800eef002b08803c0800ad902dae080060ab33f300000c805c2e86dc00520801a3f1e8d78800204843c000609a08800484cfd980028081746b0003a8804e0805c47000f3c804e080f74f001110806e02d2b40318081c4bf00017c82a60a6003500000882b208008cb00aedc800c0803b2d0047a4803412e61c002605d818001c0fe130005a840054000208007370361288004,
  0x1000047514a64808c071df402ac0883deb0000ac805408afb2b00005c8024080244d003f2c801e08008f5089830802e0800095784b3c8018acf23c003c21eba4001e0802eb700dad080a8d90fe0005c0804d9b00b63880c4080062f005be080264415b4018a0800f31002dc0818e08021850054ec80fc40486401cc03fa8c016a08020e709584080043cc76800020800e2f05a9ec802805cea400440803029003a24802808022e5001ddc80500804115000e3c806a08001eb035aa880ce0f896c0004157b540024080009d865d1c8002b91d58003c0880eeb0000d08016080067f01c044816202ed400020724480003c08102df000a288154080003d080008308c4610162081e00b0018b48014089fa40058d59e4c004208004a3338ac080e008000255918808250080208902a7e0806e03673402c420476c003056ae3c00040800137012ccc8032080bfe30048b080100514500008,
  0x80fa9d00021c80300800c5b005ff480320801e9500ca60806a08116f300015c802408001cf0507e4808404767c000609bfd00002087956500008c809a028e48001a080d4f500779c823808088510020dc8014080902500c52c80160800d1325e18080846e245800060cbf1c00181dd5c4008c08000c70203ec80280804799007ac4801a0800f0d148be08024280558000a08001f70ad8ec801408005035e825c8012080033700a7d88012080142101769c803608016f9000e48805a99d31c01840800175080017f04758d00200800679016eac80c424b6340252080026921edc0806285457c01481a5eb403aa35b4d800721785ec008a0823a8b0000a0803c080f44b00048880220b060400300ddb8c00b60803e2f0058b880400800b47002388803e05413c0022081b6a30003a8804a572c8c00041800011799d9480b06b4f8c00240d1b7c001c41cdcc005c023efc004c,
  0xda0f001f640e924014008029ab001c5480c4080001d08000df1469650186080001f0d4850806e0802d4d01cfac800a02850000e00800a1f01d54080760800cc706b0c4802042425c002e1bbc280026080664d0006ec8048080008b08001df01ca0d0034080042500732c80029c63d0001c08043af0003d88008095b28001e09fde4003a080049d0d9ab8800e0860569000284804c08005518606ac805c080166d04487c8048084ebc500010c82da2d154800020800b650023cc83fa03c51000560c9d0c001002352c006e066b6800249f6820000c08009ef001708801e08087cb011c5c804e08001b707dc3080580c2dc000140427a800540fe3900010086355900003080540800ddb01672881820929a4000610003b90fc29880240800b11004e7080360715f4003a1722900020041cb00028080007f030ba08042177ec405d20984b8000a,
]

theorem S0 : RSFrame.seg 52999774000000 52999774997372 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104401051100100455414550410454500411155540151450414414100400440010044410514511410010110415454005515114544454514514010551451510515114541541404554551445554111555550511455555455150414511404414554011041415554505554414415055540501505410455554554515154055551515551515451451555555154555554515551454555551511445554555511454555550555555511555554550554155455555455554555555555555455555555555555555555555514555555555555555554555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999773991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52999774000000 52999775000000 52999774997372 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104401051100100455414550410454500411155540151450414414100400440010044410514511410010110415454005515114544454514514010551451510515114541541404554551445554111555550511455555455150414511404414554011041415554505554414415055540501505410455554554515154055551515551515451451555555154555554515551454555551511445554555511454555550555555511555554550554155455555455554555555555555455555555555555555555555514555555555555555554555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999774 * 1000000 ≤ n → n < 52999775 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999774000000 52999773991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999774 <= b) (hhi : b < 52999775) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999774 52999775 RSData.cov b hb hlo hhi
