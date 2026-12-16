-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065225
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:39.143023+00:00
-- url     : https://prove2.me/submissions/abbd6c61-afdf-4e0f-8b45-a2b0b358bf3e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065225. Every even n in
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
  0x1e606000264b2684001c19089c004202d3a8001408866710000d0802e088736d00003c8054080119b003024806869e4dc001009102c00440807385001a848076080095f00caf88030080187d002b088042081397b00225c804a0806c7300179085dc1d88e8014a4c59d40018496aa40046084ed55000138800c7e35d0009c0802f0900070880980947ae500003880280206b800243a7970003e54ff4c003608001af08005cb00a23900061602c4000c0802d4d000524803a0800dbd7ef090804e06cb7c0048087d39500003c803608005c93723d88006080044f050d0c801e0805fd5012570801e0a701c008a0808785009900803217548c0066080131919e3d0801c11920800480800283075af8800c0800fa301b390804216659c005408032cb00fb94802408055970064d480245bd3dc001a080007108003730efb01001c0807b8b000678806008085eb0018a880920805c4702a4049636,
  0x8017f31277c480a20800b290016f8800208003a100ba1c803402d90c01f24272d80354080657d0195308006149b14001208001a3d9ed208054b985780050029fd8001c09bfa000200855aa70000e08012b3520400c6757cf000420803533005bb480640809589007e0c8024aefa74002c0800af31bae14801006eab400500bfbe4010c08008a508ecbc81620ca0c8009808002e30077f880120858b0500009480240808f2300163480b40d723400060800c41002f68800607329400040a4f1c00063d993800183a8468002c0aa95000a00800869054b1080200840be900023080b401ab58066c202d5001c27ce01c001801fd8400100800a850035c48024830e1400200801d53064e1c8010080122902b29c80aa08a3f5d0000208016201d2c003c16d7e400d208007b50211388078799c08003c08014210ad0708048,
  0x807f6d01526880060800a9fa0ac84800608002950fdde0802203845400560800593009f1080220800a210037448056082b40000c083040f0001d880ba451abc00480fb1bc00180801421004b5c8012087d3000068380940034082e4ad0006cc800caad5f4000208025190031c0801208437ed0000948046081087d00225080f00316b0012808003fd0312a08022080229100cc84800c33fb6400860805b3d024cb8802e08056b1000324803808004630216c4805e028290000603c6cc005c0802bf3000b6c80a00815ed1002b74808c080387d03160c8016080045d00e4a8802c08011ab03583080280b988000d8074a30008c08ce71f0000688096080316100055c80280801bc50d9b24802c0def7c001008187210000e4802608059b3000b488064080006b2fba10803c080064d02f538801a08a781300005c803608000c7029bd880ac71814000ec022268014a01b47c0162080c9050003108022,
  0x800a57d69c58800a05cde40036080015101a02880540800cfb0127e0802401bca800aa0800241102c4c80522ef4a000e0080074502a1a08198080085108a97080240228c80018080cbdd007d988010037db8005c0800397044de0801c08006b93841f880ec0803865000ef0805e08006d30079bc8312080076d597ab081b601aa6c0074080035b0135f4802a0790b8004061c2a8004e0800409009da480120801a3f001248800c08018550a3530803c08a6d890000d880443bd530009640c8c4009072edec0088080280d01325480cc088fc9900006c8038083d69300026c800c18d744005a100001d3ea4008006080031d00acac8054080539f00ca5480b40800e570017bc80480836c6b0003dc806a08000fb01338080c60800071080026907347d039c08029230028ec834e080061f002e2080180804c5702b3b0806601b57c000e0805c290003c88060be6ac80024080002f06a90080a2080008b0236bc802ac311380018,
  0xb587b000481d5ec001e064050000200801949027dc08046303c3c0020080222b01e5bc8046080277f05a9a88050080136700135881aa0821a9100026c84da08005f3024c408064039b58002a61a19c009608023f904f1b8801401e85000b45ce2c8000a08059e9003564803c0e166c000608000c701437080305d2310002008013af040b508120081a0a70012b080ea0de484001608004fd004d70807226502c002c084ac5300005c800a080033528e1e0801a2b42b4007009225c003608000df04bc60805608006cd021d548016100908004e0349a4002a0800c110babe8806c08000475d390080c0080146f045780801208199bb0000b4805a0803bad004a88801808001995af94880623a339401de0809f610065b8806691679400800804c210006a48016024c0001e0024b40015c080013708001c1048379000c08005cf005a9080021850e400183096dc00ba,
  0x110394000e2bafc8002e0803d91000e1c800201f388009655210c0028019b54002a0800ac10045188048080274d000a08802c080025100cbe084240802267000978800e8ff77c00c4022734013a0800f0d009580811808039a101e090818c08148af000d688024080075509f630801a08046f9001d9c803a173b98000c0800b9316c290801408001c9243b78800a08000c708000ef25eb95007a0800d79504d00801208027c50133e4801e0800a9f7b926080043bcf88000e08222bf00029c803c0803e57000b1480e80800af317c2bc801822080c001a080e4170021708064396228001408a50850000a08018066650001c08003a908005fb008dd900c8040b38001c0800c6d194790806e080071300242c81c01ab6bc03083f742c00720806f2f0024a0800c1e7cd80018080c307009fc8801c0801ac9001e60801401a7c8003a0807f8700bcac806208008f526b4808070080102b002760803e080228500344c806a,
  0x800139015be4800408297a100009c803608061ff005940800e08000350800301097115022e080020b38a7e8802813f3f8005a0803db50006cc825a089bd0009c081b671000838814208016cf000dd4829c08b5ead00001c802e080e705000240803808016bd0347b080a204438400160803d0d0026a08030080004f0800095053401002a2db604002cb41d54005aa6846000360800449005edc80e20800eb9007a708078080007f08bc80801e0807b1d00147c80481c6fec00020805639007db0800c081ee170007888054043ff000a0146d9000320801f0d016cdc801802ba24053281f5e800e6080bd4f00a72c80520629b801b8036ed80006c9deac00162d86a00006520f14000e03596800a20834d400060804601000a78800a0809a1300128480900c708c005605aed8005e0800d0300804c80ea09c9e17000018804a080007108001751298fd0034229644003008005bf188cf48024,
  0x1c79c0040080b50d00054c802a3095280038038ba800ee08012b900213c802c0676f401020800c41365a10812008004931be47082ac080481d000688804c0812d25000e4085662591e4003015fb9c00424e6e9000400db9f00014080625f003068804608013490073bc800c1bfc9c001208bf287000060800654d5b4001201bcf0003808002a5085a808004080c857002e0880300312180018080e9030012a88006117f24003611ff10005a12ff9c000e080161b01f5a08028080136d04cdd0800266236c00160800305080065b00ac21006c080387d0082c880360865c77000144805a080139f03b1488030080010d7fc548801261f8b40018080020b3c19ec8024080e28700021c8012301e7800200800aab013e98803a03b67c000c208a64000c03c69c00600a03a40006080035b015d088024141270000201991c004e0aa230001e,
  0x80221b00e008835208002391a3dfc813e080003d08000e9055b190048080302305ffe8811a08001390334ec80ba080020b8ccd00801208003c73436d4802a080230b0010688062034a14005a080b80f001370805e0807d3900084c80ec1fc964005a12d168000c03f25000b206de6c001a371e58000402c130000206b56c001616e2a000620801cb702bad4800c0800ae71bc2d48048080061f2f8da4803c08006df3e27b4810808045a3003e3c8100080046311b5e484ce080121f0083d08290080006703cd70800c1edbc800300601a80046051c8400785515a40030026cac0042080269f0c3858802c08009f5009800800c0801f91015428800c081e07f0010d080700802dc700d6508072071d6c00180d2e6400620755a8000a0802a13000b0480500978740052080316701944080fc08018b30e07a880261a692400e209ce6ef000018804a080c71900098c802a6ff4100072,
  0x820e970000e4803208006833b3c3081b4028d88001208037a3031f448050025fac00420804bdd02848081f0080100f15dfe08036117d74002a081da6100186080020804783001804800a0800a8105362880623b7bbc0072165a60001c0252a8003c08128bf00075080080800035046d2080480803a6305275080782fb5e000c655ea240016146f58000cc91e30000e0809e870019c48054242ddc00dc08000a7018ffc83b668595800100800c2f00c4388002a1aa7c001c08030cb00840c802a0d045800180802443003b28803c085e9002240803d43000538813e083a04010608021dd000c0080480db03000140a5808002808084950004c8801e080010f02a57c806808005f30615dc8004080380500a9a4808401ed74005408007570c1464800e08004a9104198800a080005303c714801a0802eeb066050807e099730300001c8018080079f01c43c80420743e000e4,
  0x8049df0015ec80280800b65281ea4802a695400002c02a998002e03cbdc004e08001b701737080d2080067f437acc80ce09a93f3000010842a080173302daec813a2eb8f800368b2a0c000c08000a3c8d36482041ecd3c001c080143301542c805c4b0ab4001c0803d2d046a94813a080046908007130051810082d748ac0066220770002408000f1145758800e08016cf00476c8010150f54001e08000e5018510808a080047f012bf4802a0800047080069d04f999011612aff400fa0375d800d8082569f000198802c0802d6100466080e80800a21006270829c18272801ce080078b0020bc8022083d663000138801a080aba700071c802a21f05000a8c0b020001c0e8d88001a0f301400120809539007790802e073e840084080045d08666480020800199072d488010d75cc8002a16e3240086053978004015c6a80072080e81b00168c82e201b30001b6,
  0x80da23004ff08004080026908006d3009a9900c216a84c000608021f100d1f8802a04336400540800083046bac80402ce7940072085843300010880c00804511006ca8808c01e2c0031208090530076848072867cf801fc099cc000e40802ba3007ff88036710604001208009a9008238800c75ea30002608d4cad00002c806c08009eb05756c80762160c0002a0804b590039e480660805bb100e820804208052730009fc805c0e71e4005e5392c8001a0800d550033f48012075950001008058a3013770800808002c595186080ac08002dd02ad9880bc07381000ba53fecc016e62b000020801b0f000f836da00009c0801c13052868813219789c01aa0804e8502963080e4080121f0011c8806408000b501bd80c024083118d0003a8801a08002870592f4801c04e7a4001e01ab50006608012710016bc803c0803daf0208148096892ce000321744cc000c,
  0x80aa8300a350800612f0fc00140b3b3c00720800133288698840e8b12dc0142ad062802c041e618004208003a1012754802e119dd8002c092223900002080460801b371c31ac80a80801a23030e348048081b34f000f6c80260801297003338802e0800cbb0158dc8002058fe800520811cb30012b480aa24c4100070085fa3b000270802c11ada800526f4794000c08008ad0b02ec806c02df3c00260802cad004fe8809a080463d0120248102080aee5001e00800e080161b002d3480e21ca8e0080c16a2d80012023a040006b7ec78003619124c00100a11b4000e080641501e7f08022080040701c8e4808402346c0008080008b08001bb01f64d003a7a74200018086eb0002c080006b07bd58800a0801c190640ec801e080aed1002c2880601adb88000e0890faf00001c80180800af10025cc80fc08005150234ac801202fa20003008205c30005008018,
  0x49e008000c02414003000800d0f00154080a80800959003b908016082d78d000744804e01a868003208008ad24bb048054080023303673c807631b0f000c251e2dc0120080085104523c809c0c7101300000482620800097d67f10800652d2d400440800241080026501abad00164ea0b000060a995c00022541e0004e0255bc003a081799500021080ec08031d50108088006095e840004038e74004208000897ace20803608a8ac900006c8060024e64011c0867dcb00004480cc08005fb01b13c84aa083e77d0002b0815a080199303927c8074022f54006a0825a290001e0803025b90000240800b231a4df880300808f230031f8804e08000834bdfd4804e0804a570004e0803813efb00030080013900fcb0803c0800bc304bf6881360800eed28f70480143918ac0006a6d9080004080881b0008d080980834f730002008010080004f08000650acda100864ff994002e08015170022388054,
  0x8002a127ac68800c8bd8b00002080899500037481545ddf5c00c80c57cc900000480c408044450236f481a4029964004a08057b5000670801806b020001809905000126bfc74007c0806b8700081c803608022090e20f883800251a8007c0808bff0003f0803c0a1fe80014081a0ad0000d08004080772100049880300801c450098588134080025f062c8080c003e8000208098c10006c080064d1ea188803cbcc9a0000e08019c71236f48016d4a2b80008897778001608000e9080011501b805001803e5a4004a100001fa9c508806651a0fc0024c6a9940048582dcc007e0a586800b8080035f1f1a18817413d52000320801345131404838808000df24ff8480481965cc006c1465440048083f48d000384800e02a758002808009e36e1df88006080637d00030c8026080010701fc90805a114e6c0016080199911af30808a08012b5003f3c80f2,
  0x81da8f0002ec80240805341000f34806008001c90ccb14809408004c76b5ca48590a93ebc00340a14def00000c80900800af326bfbc802455a7fc001e080223100eac0804a0807beb0007b4800a0816ceb0016388084083d2fb0000f08084080aee30022f8803e080403100632c809c47a34c0232080008b080012565dcf1000c0bba88002604b8ec001208001d363f8f8801808026ad0156c8803a08080470018fc802401c5b400140826677000a7c80600881adb00001c806c3abd2403b40309440028080a7d100030c806208001f75d26c080e808145c7000870800c43756800024bf5540006685ee800160802b3f003d14801e026e20001e08050ed0010ec80124560000068219bb0004e164df4006a1bf3c0000e865444007e29f5480054b4940000100804fb7000360803602634c0038036b5405042ba98c000a49cc6800240800a39006660800c,
  0x80009701e938801e0801d7102b5ac80160805ad3008460800c08013bb0069188044080718300020080120732bc002a121c280034c920a001760a87e401b013612c008202a3f00002024db400b40804e4f0006748058160b0c000e2e94c800280d8eb800320801ead00497c800a021f90005a080202900a6448038080118303238480400801e89029cdc817606d34002f208002f518ddf4805a0805111001fc88014b3d9800010285420003808d2ffb000070802219028402120800d1f6a21b88130080026909223882881f6878001e08617870000b4808c2dd0ac000c0802e3f0134e4804e034d50002205a42c001808047a5015984803e08184c70000a0801c470718002a08004cd08f82c806e0801e0b00f7a8801e080010108001250124e501fc4d91b400a4096f7c003403651c004201f770000808003594a1040803c0490180096,
  0x7a14a0001e080194501990c80a0bb3c8c000802d794007208017c905b3f0817a08b1bdb00001c80a81a66d400468a6060003c0b191800c008091f1005358802ad066d40072080004f04a6d0808609ac6c001e0602180372080366d00539c839c0809f8900050c801601c020000e080085100244480280809c6700867c80060a25580018748278006c0800b8d24e9a0808a080009d019884801e086103d0000f0800808008db077b408004082dfc70000a8809614b0d40030080b2f900074480080800409be271c804802989c005a3183c8004039b35800320808231002c8c805a21b0c000720802b31048e44811808082bd00323480e601bfa0004c0800d810ecf888074485da000160801a350011f480b60218c800580d1e0800660814c1d00257480c604ecc004b02ea160000812fbb0003c08008ef006388804601e3fc0122,
  0x83b28500005c801e03e470000c37f6b800045ad0b00008080058128a7408042048b2400220805fb3000288800c06f12000801000059244b20801608136850003cc80560812acd000b68805814c5c8005c08545cb000320802a0b4c740094080128f02d8348030091a949000024804842363c001408bde3b00001480221daf180090068f58001408002d7010a80804c09b8cbd000018801e080059f00636c803c082b23b00062480e63f6f28006a33318c01ec02528400ec8ecab400c41f577404e00807bc70013bc801401a06c008e0803c43026988801463ead0003009b8d0001208002772dc404803a075b28001a0452bc0090259354003c04173400040800e9b647034802a080a2b3002370801a5049ac004808720fd00016c8010081db6f00008480200802d3b00242c801c0d743c0014827824000626c3800030,
  0x802bcd02efe080080d9c70005478e42800240756a0002273e084000c4f422c003608023c50a864880380802a970143d8800a08006bb56883c803208002653d1f5080040801a1701ef48808c063bb000ae08dad6100005c801608211370006488006080138700ba5480c20820a0100026880600f2918007c080002506f6008270080015110f3e0839008000170ea600810e08002570800397007315009e080277305060880180802923050318801626f31c004e4c76700014150128001e021254000608eff9b000040804807f490001e168dfc00120386f0005e031bcc00620237d000520800137bd1a9480e408000ad080024b06299540863505b8001c0803acd0004e080080ca0d0002211877c001278f0d8001a080049dc3772c804201e770001853b3c000180800125066f10806c09b9d800c60809a75002b6c84963e5e0001e20800d8774f50c8108,
  0xa2d5c4002e97e07800028c5fac005a080089b001a2080d0080018500e100801408004c76e3408800c0810795002840801008a92730000608020089a70f0000a0800c601e080042d3d324003c0829dcb00029c80609f200c00c60867c61000100815008107f9000160876e0802c410005148054081ac1d0016c4801e0802861038660801c05c598000606e97c009c02a5dc00620489a0003a080007f08000e91acebd000e08003df15f9d080040803ff10013c8807e0dd91c001408072c70008bc80228987a000180f2250004ec68694005c13073c0124082874700009c80080fd5ec001c08013451142ac80300804dcf00450c806e183250007e0b858c004c0800a630e3184802a17ee48009608df2d3000024803c0801b0501016480323766a0001c08016d3001608806608007090075cc803093a1ac01a414cdb403181f77cc03980804897001a44803a,
  0xf4ea8002a30da04008441ec14001a068f6800160c34ec00bc063e3c010023a81c001408001670311e4834c0915cc03d4080855d001154804208031a9000f68806a772eb4002006b91400a85ce16c006c0a9acc002208002ef006228803e08003f1007da4803c1f397c000a088f50007e27b2bc002008018ad0132d48052019ad0006c080006108007ed03634900140295d0000c0dbaa8003a0840ae30003b4807e0487c8000ec73b7c00520804bdd000dc880180811e3d0006488090027168003e080184300677c81000804e2b00119483f0080016100bf1c83e408442ab0002c4810208003290fe2b0801a3283e4001e080134f00178080063791840004105dd4000c081d0230000b4803e08001e7092c78802408022b7018d90800c0801ad502be5880340804adb0006308032082e7a10000c4803416cddc0096080008b273bb88032,
  0x704eb40190080005304464c800c02d2ac009c083a1b900059482cc080061f0104bc802808003b300bd54800e0800065080006b042f710010109a10001a0d65740012080f87b0001a880280800101023628801e578acc0056080023b049fa081e6080a5dd00049c804e0902a8008e0855a1500003c803e439a60006a7db9d4006808032ed00ff04804c08004cf0414b4804808023c901296c8012080ce47005bb0800208230d50001cc805e08001cf08003710129f100380800119047a40809012586000d00dda0000fc01ac5802ee387d1400fe02f83002260809c9700159c807a1678300022083aebf00006c804e0800d3d00243080121625c4004a082e3ed000158804e08bae5100001c8030083a9690001cc800c08037490048c48042080c0d90001c0807e05b78c00060800517198ef88082c6b40c004a0806e03001420802808020fb01e81080380803b89064fa08004103158007e192d8c0012,
  0x80022d006d80803c5ca67800b01967c8020a081c6a300008c84f899ef5c00e208001df03fd20807e087777f00005480061051f8003c1951e0001e080009708002b304a7cd000808009a371da3c80160799c8000c0800d852762108014390b78000a034b9c008a080265300078080a808002a11800308036081fe8b000144809605efc800080801af30267c8801808004ff011458801e080223900761c80b40fcb1400241e01cc00220801f1b0e5f68802c0802acd01537080a008009f5001830832408002812d34c88026080046315bfe4801208001990100a8808808061b500262880185292d8002ca6f34001846f30d8048c080332500b8e080f803fef00006117d9c001609f4980020080082700e878802e0801709012dec803208000535a0e48803608006f70096a48012080bee50002a8803a84c6540002080015d0cd2d080160a79c40020080059f0493e480541d8a7401ec,
  0x80017b9ac04480260818e29001dd8804628c9a400bc21493400286507e40042a2bb20001265631c002a0822409000a68816229a3b4007a1420d00012363524004264f1480012845c540006080218500ea5880040e331000323b233c006608011690f4d60800625a60c00221452f0001e031284007e0800ad903a7288068215a38054a08006c5005afc80380802777006f1480420802a13005c8080481c8e30001c1171c8000208a17d30000a4801208000e5a26bb080520801871000fe4804408009f50e1dac80a2092f6000a00802273000de0800208008232854f4801008022a3009dbc804e13f6e0001801b690005008003e500b710804c02980800020801229043d8c80dc1471d4001208125d100088880600f31c800540802897009b1080140ac988002808009250439c880d408000c7080028d024ef100cc0823ced000098801c,
  0x24c5c002a0817591001168808aaff12c0052884df0000c02c7a80026031a8c0024080017b07b1f480c0080003562a37c801245fc8003ae08115430006f480480805eaf00dba484a20245d0002c34b808000a08165ef002514803c0c963c0056080166f00374080ac0800577014d4880260fef2c00040800dc700939c8002080032b26f5d080300ef5d0001c08035dd0008e8803008001d3a984388018133338000c10cdd000060586ec00861d15d80042080076d22b1cc800c0826b7f000454802808050ef0010ec802a482b08002c080179b017d20804008008290088208014029818007026944800781be80800f60800493006414802c08000fb087c0480040a3f3fb00000c805a0800aa900c2b884461b4e7c0154c373ec00240711b4007e08000b50241b0808c0b2cb800300801df51761b8807801af480076d31094000c,
  0x80d4ab00140480d208007cd00af38800c0800dbd005f708012c4103400080d267c001e0966e0007803c19000d0080bb430085508006850f440050080163301f94c801808058c10123dc80660814db5000898802a04054400760805c6f010ba880c8416e2800cc05840002ee028db4001c0800d6900320480841172dc000e08007511daa28800a9d355400e00ce354004e08020e3009e98806cd41680001e080387107037c802e55b378007e08000c56b0f1c802c86051c023a080057700a8e08030c526c000a80811aef0016d08028080044f3d22a0804e3961a4010e49f12801c8060df80006087516900003c82880da5a400422857c80038083e78000402f340000844baf0000a12df5c00aa080038b00a08880820804be3000774805c0af75c003a08a168000c2dbd0000542a9918003e,
  0x250ff804220800649005d4c8048080220300ee84814e08001b7024768802c0411a0009c1e7388001e051454002e1cb330001427fcb800400803a8700a188805408d780014a086dfa90000e480e0353c54001e0800a670066708016081b4b700039c805a0aa7f000440816145000128800c0877507000170801c11b878009c04500001dc5f459800a008007db00307883d84366c8001e05756400240805c2f00041480302efc74001a0c2cc0006608037ab0117c4801805884c00c69f284800121c2a64006608013d500b30880460803b030004bc802608350e700005080cc08b70801ae0801229039e94801408067190145c4800a02ab40007e080175d00be148008cf307c00ca080b791002b20818e0808b5d00c19481da05fbf002fe080177b2b65b480900dd2ec0032065a70002e080930100039c803c0801069473dcc8018,
  0x64394004e086d67900005080ccd287680196080048b08a53481b208023e3028358807c080007125953080e66a7984009a08011a5018690803e080036d048c1c80240f5bf4008a1c64180010080497301c39880a40248f0015a0802e19001df4809e1000011080005925258100300215200058080035f005c70800e179c440042021a30002a080020b02301480220801e4f0291d881b6080306700054c80380866d3d0000948048080130d0100f480160c19e000e40804c0d00ac0881b6080544900035483480ee01401bc080189b11f9ac800c0851bbf000054800e01c5b00018080139100100080060804333004064801811f924001208000b3014aa0802853f43000bc08421800c0080310300c148805e01ccd4001a080006b4af7688018080010702aba8805a01dee4004c01a694004408012bf006df4803c778ccc007eb6a5b0007c027c78000606b6c40042,
  0x80eb3100120c802c08e8440012080a0b50093b8804c0999900126080071300399c80020800aed07a560809c080244100101880540809749000d00805819f2f0002008001a503b8f080040803347000498801e0800c419ad8d4800c0ab57c009608000d3080015b1ef529003cad7870002a08011450cad7c80bc08005d1060ff48012034820000a203a9c001a0800337023d6880060ff244016208f52800a0080154108db88801a9b5f6402c40889fc02e8080018d00ced4800606cad0000c09fa88000a42633c008c28bb44003a0878ca7000048803c083a795000600803e081052f00283c801e08019ed11253880a00800773006b58808c09e390000408023b107e9a8803c0800e8f01a0108012080059f00351c80a2093a0b3000018804e0807f31003edc821c27e6dc000c087b923000084802c080251900b34480ca080305502d690812c08017b9281298800e58fc0400220b35f80086,
  0x801ba70365408006080275502d90c804a080039701e760804608003350a935c80120800a1f007530804ed246d4002408020690024fc8060c54504002608000470800233069e01009c0830a2700015880a808011e7031d18835e3ea14400d8080014b00b0f4806c32853c003c080050b00c44483120800aab0084d880140800313006bf0803a0803857000b94818208174230005f8800a08004a902f40c8036080b659000b2880500f873800423241940036080007f359df8803a0800a8b01a52c808c080625f004ccc80220806073005328801a0803517000a3c805a08007130a537080364ec47c000602a5a8008a02f9ec00240804a7d000ae48010080002b08006fd05bfa5005a4a45e8003e080075500700c82389eee5400140eb3340028080026b034bfc808608004cd03050882b60801a05007d7c8074080f8d700299c800a05ddb000ae2aa494006e080026b04038880481383c800340800161011b8082fa080933b0007d48024,
  0x80ca250005dc803608084af0078c0808a08128cf001254808a0819309002058803c08008153f6ba080ea041c340024131b2c0030083499300045c80540969b40026081516d001090804e0e6254004c080465d0003b481aa08013ed000f7882f60ae83c024a01b1080012020304000805206c0004418fec003008004e10053f480b001c40c000c01adc4001608236230006d88014080574d000340802e59f79c0018080130d0085a4800802af9400340807f1500141c80200cd81c000608000c7247d9080523dc65c00fc080b2a90007d480129607b0002016a090005a01bdcc004222c748000c3ba460028208001330312ac822c2e2174000208006850032c0804865c150029a76b7540102080055101c46881e091e4d8000c3e026000160800dd30676a480060804445001578801e04da0c000c1c5d2c002a,
  0x12a5b400fc08016250def6c80de08085630011a08032a014940078088267900013c808a08011692281e880300273e800040800cb51d69708024031ff800720995c4001208003e525e180803e10560400840daf4400060313300012080139100d13c80660800c830a96008016a9a00402ae01bc08009aacea440048080e0d5000984848c08019ab009444802a08268c9000258801e080033504d2748014a75c24002a2acc7000c402125800482d81d8001410e7d0003608bf9400125275c0002a340ad40028080004303e9dc8042021d68001401f6300012080599f00cd0481a8080028101ee7c81520806b750003e8806608001e7007a8c806608008ad152ec081980377f002c47a9518000a0b807400182ce6a40044080c31700076480480504bc002808014990fa77c8014025f3c009c56be7c0028,
  0x803143054de8802451ca700076095fb4700000c800e080cb5900105880160800101080015b0432fd0006080003d057030803c08018b90504d88026080b66f0037f4802208001c10800283019d89000660ef040018080004f033f84807e0800821024e108054086e38000646a55c0002019c5800520849af5000084812e022f18012008024f507ef88829208000f108002d7019885004a08098c300340080be080108502c7848068b541ec007208000f1027490844401d64800368fb3dc00420800d5500941880224bbab4001a08007f7277a60801c080064705a0d8800c0bd210003c058c0800300906d8001224c9e40002028b50001c080a8fd001c98800808033fd000778802e05d4d400b40800d8530bd9c802c08000971c4b5480100ff48c00187c08fc021e080037300ad20841e080006108001df06bafd006c080211300333c801e01f7d0001207784400260801a510603e0804008041330125a08006,
  0x125d30000808008f90047e0801e080e0b9001784800408002dd3f25d4801808001cd072b34802a722388001279edec0024080954b004104801a083b6210001b880581e89e8036008168d100271881ec0803f5f0009f0801e08023ad006174805a1000089bc8b00801424acd8001205680c009608a50800120f0d840052080014b08acc0827c08003a105d1f8800c03327000260801b23003cec802a08006f1143e308066080020900d84c805a08006b903d51080127d080c0028085253d00003c8008081d1fb000c348016080002b08001cf48c061005007b5c0001808016e100ef90810e7f68340040b2700400c20800a97296c50800c081ad71000188809c08038ff000be0815c080094d00edc882dc080009501d8d0800a05a21c003008330610007d480421fce48000e0803cf704768c800a080033d004878802408003f5052a40806c08f80e1000018811668351c01920e7d2802b259acd400de,
  0x80ea35000adc81980800a1314764c827c081b0b9000a8480288ac8dc002408020b1000e4c802a084c597000030806008006232f7210808c08009e3002678800a0809f8f00081c80320801b7f0058608022080481d0035048030755274003208007d3868508802808004190226c8803ebc92dc001c0ed06c0050374254002808001f30800649008125003208005990050008016082c3db000234814c0c025470000048238096beed00000c81acb99024001807a11c001808335110001248016080035b013f38805442a74001501834e0001452c2680054080203301cab0806c0c3b38001c080025f01eb4080660c666c00780803e1100192c805a0803a6d002130812e0c2e4c01f249c610008202e1c40008080018d00a8ac801c031a34005a08016bd00b61080560803f3d003014806020eb1c000a082c5090004b080860809f9500645481840815e210002c4830e08002b30111e080120800a492f701c8046,
  0x8002d76c7b188062025e9400c4c4df7c0024080fe6900030c806c10b96c0086733d80005202da2c00541df25c001e082c4bf0005e880720801a2101398c800c080005308001614d5ca500120436080008080cc8b00110880460801181047a54816a08034bb0008a8809c1b73f00072080159b00200c802e024f3002780800371007d00830c08000fb0800293030fe90280083d5d9000168802c08db90001212449c00161da3c0003008000a30904e0807a0800db76af5ec801e022bd0000a0800df3012c5480620a050d900000880240801e010344308042074a34002808079af00fda4803c080501d011fdc80061b0be8002a080036d9a488c80120800ffd0882c080360d365c000805612c0094080001708001b716c525005428845c04109368d4006408008bf20be54808c08008e916b134805e08003f51b11e88002080238f001964801801f96c0042080035f08a70080122e1f24000c,
  0x7f5450001a08a86bb00001c802e08000591177e080140dfd68009a080034700fb34800e038f78001608046e5024c0c801e0807d39000f0080440802b6d006f2880180801ce100a918801c080003b1fc2f0806e97960402ec151e24002a08104bd000f78851c63c03000f60800c6d101ff4801a01987000160a380c00380b8f18b00000480181550b4006001da1400a23529600070080183502eb008080064a0000040b8638000e491a8c000c168c1c007c04277401024949e800845889c000ae01a2ec000208011830204e0800c090f28004208011ef31a5b4807e080568f00e5e88058080008b0796c8800c080008303060082840800aab00bf38809c080025703bfc080b421e0d802a4080008b080009d182e510140087f50007241fe84000a08bcbe50000188060080015d00e26880300804283002ce88020080109d0d4d28803cd208c00064,
  0x80b377002d2081ae080060d003f54825a0804d83001030800a08004eb02193c806208001e7080025902e4690030080046302181880b40802e93040f10806404a8f80372026b8c0240080009d080045504b895000c297f84003619f6800042080033b01bb34802608032c900251080360a6fdc000608041ab006278801e089624000608002ef00a9d08046080546101373480920804ccd00334080164535f40098062e24001e42c33800100346980018080283f09241880449a651000281c1580000802bd900888035c60008a0b914c001e08034570035908042087f76300007480180b8ae8f000004803c68026c00c61c4968003408000df0a3290800c080625f0004f8801a497924000a01c6b00008080233305ba80802806d230000c08005170071e8802c01b34000a0080151f00138080362d53c4002a05ba40001e0800a9900387c8018082f3e30000548072,
  0x1000029a743d0826a08016e1004f0c803a080067f0246a88018545988002c0c9a6000ae0801d210fe05480160800e95003cd88014047230002e080526100a26c8012081e475000090804808018d1062ca0803c14f2f8001e60abe400127f696800b40800199419d60805a0441fc002408066950006e4803808000c7013a7480a808001bb080025f00b45d00820bcfa00056081dce10001fc80460801bf70065e8801a58ae94004608002b30064c880360abd28100000c804e08015410613e0834408017e10bd868803448567000900803209025f5080360800e8700ac1482ac040fbc00c6080015b027d80804e0807d3b000714802008006c500341c805402458400360818cc5000a108048696400012402eb78000218bfcc009a080006b316080805c08008510311788012080f941000b44800c080028d011e7c8070080042d01461c805608003f54d2a00802808052a500117080023579ec001829531c004e,
  0x832e310002a88018087251d0000b8802e080f9a3003b4c804420d05c000656247800400800d3d1372c8801aa41cc4008209ea00004403bcd8002a5bb66400a60802627000bb880f80a5568007822e448005e0a6a640152081d03b0000c8818602b73c008a0805c0b000428807e08002590167bc80e4ab7d5c00280c80c4003c08016bd0038dc80140893ec500010c806403bdcc0014718ea400e4080195b05873c80340802dc50009cc815c080939700038480a8080ac4500027c8078d8102c000602c52000ae351a140038104bdc00e208106c9003cf080720c11f4006808538d900014c8036080137b05d3b081c808000e9041ea0806a08166c010a08037a300f488826208002ab00a8fc802008024cd065524806008001a301b374803ca8f1fc00040801c9907dbd480060d97280074080a56d0007c0806c0c54f8002e0800ce500c38480ce,
  0x8001f7036a74804416e88400360830ebd000368802a08002c53a83bc80c601e9e8004c08010a524b10080de08003b30cbafc80026fca40000c080177713a5a880b408000e9080028101244100640a4d180080080044902a2188166080760f01980c812e7bd550011884402001b8025cd0012a0418d4004e08109990002408006bdec0400080743cc001c05bd4c00260826c530003e080a230c49c005e1ce660000e11efdc0262be3ec0019401dc0800122add84000a772fe0000208063c5001174804208ba0f5000038804608000679c4fd48018080067f002f4c81aa08047dd001368800c080035f07f8f08044080040902066880e80803ea100052880366f654c0026051fa000420afb1401060807d59001b30824c0811645000588802ac57dbc000820000079349e4800603eae80060070148007c0f9e100384080033b08006170046690038,
  0x800da314a9b8802408001f7080040f00f1f100340800b5d42e118800205420c00ac0800aab15ca8c80260800851006e20801e049d5c00c68f45a8001216610c00840800a9f911cfc801e0800139068dd0824408024cd10c368808c0800089019ff080a004da30003001da30005c0950d801ec04ece002fe179c3401580cf784001653e9380008072b08006a3fe8a4001808000c106384c80569ebaf8001e081a981000d3c80100811db5002fdc800e082a271000110801608001cd034b848008080065b05b82c804c0802e93015dbc80c8080b1b90044cc8126080069d005a2080040800f59006f48802a93633c000608007515ff98880080809a9100f698800608006c5021404818408551050000cc824c080abaf000294823008016150030d480dc13833c013e04b558009c080002508000711c97d1001a08007c301c1ec801c08008c32a96cc80b44d3034010e0323400014080d6a5007f788016,
  0x8002a16b1114804a08038210081b880220521dc009e08d53f7000028801e6676640064080000b2e296c8012d8d800007aa2a10c001c0ba06c0122080e1fd0014b0834208c644005a080e6d5001f78803049e2d80004040410003208028490547fc801c08559ff0000fc80200802e33000c0480060801cb5046bb8804e08003f5004e8c80b860764401161a7e3001ce01cfe4000a080275f004c20804243ae44003e2986a0003a09f112900000c80540803127004cbc804401ba1c004004e54c004e080132d0068a0802a40e7a400a409725e300001c8004080079fa4f5a481ec99197400367d90580264080002908000670926d1016a080314b01edf4800608010a303a3f080883f6e40004a080036d00b2c480480202c4000401ab2c00140800f7f002a04809054514c00a00801475001aac80900802a97000a5c8192a0d5f80006080003d1b38ac8002,
  0xe853000500eed90000a08000e5095d6c8014033e3c000a08003a9006ae080fe7e1b040202063660000208234e3000adc801c08019db0020f4800c03a7dc001208836800140801d89005ec0800403061800780d8dc8004e420b1c00bc080051700d7e4806a147660028808f601f000030806208002d74be7f4801606936000480800bf50fad10806008027e308b290807a3ecd8c0006080553d000350800449a3580048080e9ef006228809218df94009a026460005a080093505c5a480868ad8a000480803bff0149b0802a080017b080064d01621d015c01b9f402bc0803b2d018f24809e08012b9030c108070100001759f3d080200800fd90a9e108064251ce8003208002570246dc803c0810631004d8480d008005810066e480540311c401520807c07004ea0811e08013191ef2f482486fd15c000608223ed0000b8802208022ed00a374807e080064d0173288006,
  0xa1497f00000880280803fbf012f18800808001e708b8f88094081012d00171080e60801fe100102480f401e3b400300800be109bb2c80860802c3900e41081a4080044901707880e4087144d0000e08030085017f0002808058080092f011d3080f60840e67000084806c306ce401ca08001eb08005ad00d409004e02915c00e801aff40012022b18003c362f1000421d0bbc00381e90ec0064314afc00a20801d3f01fad0801409e4b8008a0800649318814803408008bd012b3481880800e95020d2c831e940780002402132800820801e4d0278ac800209a8d000ac091a569000018807808045af0212888026029a2c02dc08067e50147f480a20814011002960800a6c39e40006080017f023280800801b0b0005e8b3e3c00d20806b89000f90801e08001b70089ac800608008e93847c8802c0390700034078468001802599800360800b2d018564802a08039fb009d988024,
  0x46de84000a0800b1b00e8508060080c8950073b08054080058f01ae08802c100006d0ee85080520843e1900006c801a0800713002a088048080786d000218808a488014009408011a707884c802c0d0b7c001c0800a61007d6481220873aa1000028800c0800f7f11f7e080ac08014b10036a880600800301012b888294080011502f3a080a80bea700006080130707956c8026020b8800520811d8300053480086d151c00d808006d3188b1c800c080eb810001cc80960801d210038908046d65a7400e60800bf53444c880280865695000258808608025190007b4815408000c708001510175bd00900b7fe4007a0809ef5000460802208bdbb700009c801a08009eb0032c8803009ef1801260803d1f004c3480e40803463000604810608003d7080040901456902e2080033b0312cc80f80801ab101cb94800a080079d155e20800c08000ef8ce21880200801cf9013048808802464800140800a7f00cbf080ac073938008c080021d355a2080340800dbd05c6588050,
  0x4c2b7000720801d7d002ff4805662a64000f498fdd800c2080602f002a7c833aaa856001d6708fc400068f31280036c9355c000408000e3251e14801205aff0000e0c61d590000048004195b4c00de06d2900020080b3030004f0802a08000b304e374804e08002cf00c9808012d182c4001e5798600028541b9000ae60f15c00a40c4d8c0100022c8c00e0128a44000a19f308003608000e507baec815208018a702e798816c65fbb0009c1b7b7804e0081037f0056288032080279500f0f4800a1c350000060220a4003808028ed00503c801208001df311da080060b7544001e08000a3080018d262fb9001c02e6e0001e08000ad166ca48048027174003203f6d00024080f38b0040d880900b2a6c500000880cc7670b00036041ee4003c118b74007608000c508000df0ce9a1003c0804e170043088152,
  0x44e4c800100c09d800180800053c4921880020802a6d0072dc80420818a9d00023080d6080177b002c648036080183500df3880de3532d4009e0800de7002900806408013270021188038c9a7180042080a30100cddc804e080388f058b58809c10cd3000940805eb7001c0880e605fd7400100800d2d00207c801e08002a500a3e0800c080016f080017f0451c900203b34580024080002f08000ef06da8100483a48f0002808000ad08001af0817e1003c08092d5007e18826a08007736267b481e6112c3802d80808867006548816002eea800f608107a500495c800e365450004211c254008a080102b12f9288006080205f01018c805801a0640050080a2f70087a480061d5eb0000a10aae4000c08017a500a6a4800e080014b2bce28800608042230042a4801208001d30e85c880540804681027f50803008025cf000b908030057970004608007bb33b574802c082361500007c80880802f5700563480cc7e5b2c002a,
  0x847b0100033080023defdc002804dbd4000c0801f3908f1548006083b255000048807803cbe80006080082303cabc80060800b2307e9f0803e0800ab5002384803a080143b000b40805408037c90004f8801a3a924c008a0801d53000bf08258088b96f0000e0800408039dd00e838803008013910e062880e4028470000e0800185052a74803403c39c004e0804ffd000db08008aa1f40000408081a70003d8806045bd4800720872cd300014480cc176964013a243658018c4592b0004c08f7d1100004880300825e11000108802a98b434025408000590a0c1c803a0802a73000888801806a6c8003c0800c2f42f7e08030080204d007f8080080823d0002a19dad4005408059750009148004080103d008874805c0809319008f5c801ccb160c001e0802c7700054080480811351000a5081ee0288dc019e08186b30016888322c0d3d4006e081b2a70000c880340813ad70004508014,
  0x437dac002a080e73d006a30803a19fefc003811ab24003608018ad0068e0803008001e7058480807804abf00004080a6df000c78803c098eb00008106400005abd6134007e085ad0d0000b0800a084be270000548038021c34003c0800cbb42f15480220801ad5001cb08018080fd510013e080920818ded0002ec80d88170ac00761e6120001208000e9d9326c8036080178d00ecd0800894918000241b7438003c0800aed014fc080160808af100aadc8086077cf8001808019cf003c88800c01cfc000181a0530001c25b10800380827523000838802408012fd006ce08036035a1400362d968800a84d7f88012c08001eb21b1a0827008001510a00408018787b10058208154ab00025c8036080033d0057a0800a08004071b91a48012082920f000258800808011590207088028060078001401e560001808000b30d46b0808208007d30112d4807e,
  0x82930f0002c4803e0801d7102af08810808199450008f8807e034774006411f2ec03c20800fad09b75083000f7670003a08018b90064ec80320800bb903e7c8802e0818cfb00011480a804a4b40024080025919680c805a08008ad0038d080187e68400008080024108007c300acd1000a0883740054049bfc00321ffff0001008003b93b9d90806e196ff40028080181d004e0c800c08e2dad000054803c7455fc0024080041b1968e48032036ec8004027ee68002a080017f2ebbc480a408006119238fc80f0c50024001e080031d019c908010325a70000e47919400164d6c2800021d1034004c080040f00411c80780e4d5c003608009c717c970c2d0b16630017a080010136c2ac802608007db0047f0801e7cb40c007c0800133080031d015a45026a0800745002418825802f32800440800641004930801e02e124007e86da48001006ad88007a,
  0x14b134006e0a20a0004606201c001a0803413005720800408084110022f880c06ec41800d426ab500336082e1ef0000a48244080b21300165c816e02dd2001f208066890004a480482d3354004a0806629008f08806a04b1a4000c080020b0282fc8020058114001210b5d8008896c948004a0801e95067d248030080011908001370c90a5000a08017271f2ed08008198220004836065000180d256001180800c6d33cc9080385000002c10462c064080002f080006d3013f9011602916401084d5ccc02143c49bc012069be740056088fd8024a8601fc01682d108c00560805077019208808a080166f00fddc8054080a6b50008a4802a08077030016888004080022300c840801808003131c5e10806208004091e7b5c801e08086d1002f30801608036ad00117c8050072a7c001c084f93300003c802664b4c0000a6bf19c002c0722740088,
  0x8002a5005400803c0800b6f8dfe88802410e84000240240a800e663a0340316061b0000a408004279eb198801808000f1225478800a0801421004b6c803c0800119058a04805a08b791d000018805c0804133024eb0801216a614001c08003fb02259c8050082a2630006f48034080285100144c800c100034701841480141541e40012b44a48003c1b9b90000a085602d00005480120803841016e1882841d1df0006c4e1d78001c08000170e5b008014080085f0069c88040026d780072192e4c03a80801459003d5c831208002331860008032ad1484000a1c6038003e07283c002a101f78003c0803ca70004c0804201dbdc00120651b80034360e7000480800f0d2e0260802620c2cc00541d049400b202c47800b016ae48005aa26fbc005a0802f510a2680803604b914003050288c00180814bff00052c8004,
  0x8020290032588074080244d07da508046080062301953c8002bfd7c0002a0800ae7017404817805d00c00d49b08e400c608bbba3000028806c0807489018a3085f42629b8001e036df400066a15c0002208654590001448002019ef8002e080080f18531c800c09453c003c080227f0030248096080042501aca0804231a37c002a08020c50700f88066080019108003b3030c250042048408000e0819d8f000224804608003d100975080141a1ba80010080016f032f5880500c90880082594f5400963642a8004208005a71a7b04800e04d7b8002808b22bf00001880143acea000480803a31000410800a080f9310025bc815c0958c3900000c806008021fb0b8ee4806c02a3fc00124eadb800321020ac002a0805c4d0091108016020214004408043eb001de481200800259008354805409303e500002c806a080062b0504608374081bc730002688006080bc6f000dfc8016,
  0x81771100046c8060080c2cf0003c4800c0802c230090ec803a0364080056080062f009cac80cc0800c310bd7b480a22f9c20012422a38801f4042bf000527cc9bc00140801b9d061f5480f4071bd40002799118002208007f702b88480082f98ac0052080051b0045c0800e082559d0003dc800489b37400260807f8700eab0801e2a9f2c0120044e540066086449f0000c88040080006b023868809c076e300500081023b00019080e808002f500c000801a79fcb4005e0800167080022d01eed1006e08109630050cc80060801b5907896880962fc474002e08001fd00702080240800b031ad0d8811a0605dc003808c2b6d00001c802a080121d191ae08004080068500d338801801e3a8000636b87400081c07fc00060fa30000520801d230076d4803e08013190021e080060822d6b000094800c08002ab334e4c801e01dd8000fa0801115062214801805cf0400d2,
  0x4e50b80006033da4001a0608d800180800c9521735880540824c000102000003a07be08122080002b0dbaac8162033aa80064c89c7000480805e750003c082060f8bfc01d808089510001a48018031eb40032349690001e08006d943627c803c0cbfaa3000004802208430f7000228801e080b8cd00192c80a20805f09008598800801d3d8003c1709b000820802b3f0051b48068080d0a3000904803402dd740062080008912277080520801d631b5e74813e08cfc5900003082b808000890576608078080ca9f0001508006055dc4000608001a5080026b054c19002c57ad8000a8619850007e892dcc007e08001612e3018801805cc68001807b6e8007e08002bd0078d4800608060cd001850804c0800c410027d8800c080127300786080083f2e10001c08666ef0000d880d80800b8d1590a880380a91c80118080d94f0019c882b208001eb031f74804404aaac0054,
  0x2a210000e06406c001c08009d910d094805c0800e3b132ddc821c083e4a100025483426bfac8000c0821c530009b0801c044a18000c080a5cb0032a0805a079c5c003601998000381630f001c208009fd36660482ca0828fdb000418802e0803be30008ac800c080041b005364801e0808ecf0001c880120800071094b9c801e02f148001e08000890236048062080020b042368804c01a5b0001a494bac007c080103d013d6480124dcd000008105d10003c080819b002a08801608022a300177c81281b4744002208006d300a548800807eab800580afae800f60801ad50459b480780aa9f40012081b18d00067882300807897001c7881680801db31aa718836c22b6100034222a6800180800acf01d0e88024068970001e02a9cc003c03f53400681174c4002207d658000e083f2b700014c801008011d1008d24803c0817c950001ec801e,
  0x83ba4d00009c80680801aa71231dc80040800ce506dbe4802a01b7e000540f5808001e0ab74400c2080025700a238800a5c1f6c0032080151101a3c0806008d191d00008080100800da30644a080120a0cf1b00000c80060801c090134d08060080c34700459080544e34380018080ecdd000138809c08003ad021d20801e0800bb700de24800c0800347098634803c08000b508bd1c806608d06c7000018800808004bd04afd88046080009d01edd4802a086d2230001f8801254ed54003638caa800380800a3d155108822e01d89c01da08022ed0cf68880a608001c900ecdc803e080217d0ded00804e0813c7f000f7c8006123ed80010080040f00e628807212222c007e0edbe8010e080243d034b0c803259e1d800b8080094d0804d88164080ef9300082080b806e0100092798524000a0800f3112cbb880120974ffb00000c8038080052f042fbc806a2e5270009641337c00781acd5400d2,
  0x11285000100da67000600800e1d05e0b0801408018d1000c5880be09aac402b4080022d0800527007ff50082080089f1489e080ec1ae738011e08003715000f481aa080824f0025f8810e08000c51634c480b4080002f08000593cb52d006e02dc5800300800dc70d39e8800c0cbb600070080002f080007f13668100742414780036552a040016478500005a084a55d00023480780800b510156fc8030067b0c000808009ef079b9480120b0458001803b9c8001e0580cc006602eff000720ca57c01260806c6500e660819c08010af008d488014137b00000414383800421f9b0c001a080036d03a840800c0b217cd000008804608005cb0745ec80f208007cd00fb4880ea080177700322481a40820e1b0000948126080247f0111b082940800e9b163978807008002f904bd68808a0e46b4000618430800840800c5f7d3520804878471000300800fa100a230800e93c0dc0064,
  0x109fac004c080eab30001bc800e01c568004c08005990f7f2080f60894ff100003c83d2080058f060c30824e08612cd00022c803c08002ef0102bc802415f7b400181291c4001e082f53700083880e2080254f00c99c806c080177b000a2c801e080025f424110805c024f880010080005308004a30d19e9004802293800205db24801144359e001b0082527d000b80802a08024f50224cc80460802737000f60803c0807441000a9880125b8534008a080072706009080320801d35021ee480e408046090036ac80461ad9d804c40813241000670803437be28005a0801ddb010a048036047418000601a16c007208001fd03c7c880c605f2d4002621656000120801fd3161d5c802808002cf0800373013c1500203fde6400460821d550005a0807a0819ad5000094808e08002bd035910801a382c6400660804d0f000470800a01fddc01820800b8d0013a8800c5d7be00036517de40072,
  0x80008b08000c70b8129006208094e100374c8004080336b0132e48008081458d00067c80be144c900110ce821000661e519402a60f3758000c664ba0001808077ad000310803408000bf5b65a8801e08001bb02f364804401dc240004080006b169c7480660afbf00038727f4001d42f6eb80106080778100873c804a080017b0328d8801817e258010e045a7c002a08003135ee368804e0804d65002f84810608000e5604f50806c879be8018008096a9002b38800c086340003008009a3078de0805c0806bbf0166888004080277f000de0803e080018d08002950288d5002a063230001633110400da0800329945470804c0801a051c85e883b001f46800a80800175080041b00a8e9010608424bd00006c810a23e2f8000c08001bb1f7b1080364e200c0028080159b0010148018020a24004a02f47000108b9b90009013e0f0009808002b30da9008094080d8fb0001088056,
  0x9c3e8005a080003d18916c818c08003f102b634812c0801fff01f4bc8016445ae80012058e0c000c0824269000294807201eb28002608bc07700001c80ac11ffac008612215800ca080062f9d7f4c81b008001371cf1f480020800653025d208006a1309c0082080002b1247108048bcf640002009e50000060802d71036a9c801e080121f0091788052572064013873988403600bab64000e081688900035880300800949008728803608184fd00052c8042091523700002880940802089003a508096359e8c0002080024142cb60805a08003e50335cc8054080f72d0001ac81260531b800b8325788009c057db0009008003df102db081e835b7e000ac02af78002604d56c000a08112a9004998800e88201c002808007cd4b912c807804845c045c0800025ace66c8014080013d6be43c812a0802f7d0083288032080385f000a6c800a08001af43b4e0800c,
  0x81945700033c805a15bd60002008086a5000260804c8472180036915e0400060a1c7000180812f710004e0802406781800260821691000f44800436d28400060614e800b6080997d00049c8028033144000e66f520000405530800ba0802c39000d148036080031d00b3b8802a080184300b52c808c123eb400fa3b689802b40828b550001f0853205abdc02764b7ce0004218fe4c0018085aad9000084800808670c3000064802a0818b9300024880240ef180000a0576b4000e0801e3d187930801008005d501461080060808eeb008ed4800e080354100da38808412d400001214fc9c0034080067f8f0d548008080284900be24809a0801433063f908024033af8004a08039eb000644800c08076f1000c5c805e06408000320818e71001184802a08015430337e880282223d8002c0800935001fa0805a080122b00468480b2080078b03da888488,
  0x3e9b4007c0800c7703444c802624ec8000040800a3d002118804e2adbe4002421dc2c000208000b3060a908058204d20002c0628a8000c487df0000a0800c410ae4148026080f21b0060708372022c9404ba082bc2b0002e880080811d530009e8801e89edcc00249fed34000a0812253000270802a08042cb012bc4806209b4b80054053650006406e1a80026080004f0bbae4813e0804de1000a4080040801fb502b848803008003594b97688078080429d001068802a08000c1080015122d96500500800e7101cabc8006080128f0032688004085864b0001208020034f60000401ee28000c080077901d1008078100001743fcb0c03c08000b37522688062083f6c500013c816e048f88039c08004ff005e4081aa080031d02392c81440806a8d00f07480780801a7d087664800a2fdba0000608000a302541c808a04a7c00030d30fe0000e0803a79000904802208005c948a2008036,
  0x4cd7406e808015370169d4801420cd04002a08035810030708022099d8c100000c800608006a3761880805414f7d800260e456c0046080cc4d00810080780807a690003f0800c0812e6b000be88044081a0f3000650803a0805413000a148054080316d02f94c800e2d9d28002e4001ac0038081c2dd00148c803a575958007a08003df01c78c8022100003d2c79c080060438b4008407cd34005602a2000016081ebe9000834803e080e43b00012880962fd5ec003a08651cd000078801e0800bdd01a964802605d9b000340260e804f808000df1515d880c0082187d000228802624fca4003c01b64c00340802d9d014634808001dfcc00420800e4b41fc18814e08120b3000144815008013ed002c6480660b36a000260800ae558570480840803995003d7c80c00196c40042080cb6500038880248639000006066e2c003c080085d374bdc8034084aec0128,
  0x8010f101090480a003b214006e01c19800f607de1c0046081d6f9000630801e16c9bc003e0801d230041c8805408189ef0000b08024082f303000118800a080004799dbe4801808017e9001494801a2cc1d0001e08000f104414c8004080006d1b94a4807209f970f000018801e22692c004a05189800a605916c02ac0801381013b54808008003fb0190b480b2090703f00003080148e18d800400912219000048802a22323c00563cac58003a0800f6700260483a4102304013008015f70736448006080bd17004560806608077b900d11c8050081ccdb0000ec80600801c4506d49c80420802dc50b5d30806c86f158000c0326c0001808a1f0003c01cb9800100800ec30028f88024080016f0555f080145e6a78003411fd60000c0800b2301129880d22c06ac00aa08037610018d08024020698002208103a3000b9480240a7274004a0800cbb01ad988006,
  0x221b800123d85c4005008122b300251c801c038a3c005601975000a60f22740002029740010c49ac2801380814503000af8809e0a4bb405c208001af0691f8801808036d10004c880720435b400b40803b59000b9480260800611423790802a8190dc0030486afc00e41e8984000c6d8a1c000c08a49c007008009f7476fc4802409d0bc006c6055bc0086080c811002cf8801c0800029080044f0b694100084cb550001608436a90003fc800210000351ce70080840800313017f18823a0809cfd009364801e05ffa8000a08020b10011648060128c34001408015bb0d6b8c80460945c002fa080038f3e049c83200805dd3000b9c80600842ec50000ac805e076fb0002608001f300c88c800a0c9f90000296bf8c004c09c33e100000c80320a5bb00046227ed4004807d6040012080004908006f70470d10084080031d061e188002,
  0x22c2440124081a23100059480363d585800cc092d2d3000030804e0835a4008c08009f739ec8484866c4b5000a00800283006ed0801808007db036660803e08be14001e0fb498001c0e87d0002a08030a3006114807410057c00180805d41000b1481d44afe9c01500800c6149713480a2380e78007c3882000060080010702f1c080800801835007b40804c6e16d8000608001c90303cc8012080085100559880980802203009308801e08024af01147c800a0808f3f000258801802a6780030080028700a818803008dc48007a3995b400848f1014017821465c033608000e5079e90801a1e7dbc000a08011830695e8803e094ac590000148094084a48300005481fa085a50002408004cf2bb6c88058080092f1a6bf8819a50b71401241074e40020b7763c000a0803ebf007f38808c02aa90000a0b5c8c000608005e70d7b5080cc,
  0x4147400b80800c2f01823483e4182bbc016802fcc4037e2c7618001808006cd029118800e03581c005803ad04000ebe5ca0004e877d84003a08000297d7210800c08008db007368802a0802527073f2c800e0802c930b0138800c025210001c75aae8001a05142400180563a4002a0816f61001900809455f278003e080b9ad000334808208133bb000348800e084e7bb000134801e0b3c0000429b6b1c001e08003f10411408228080224b06f4108132254dac01560c09e0007208000ef080022301027d007243ff7800d207ccdc00040831397000684800c028cd40018090cb4000208008e11aa4a0803a08003f50038ac805008006070883ac8052936b880014080008b0800185425541007c08082310011b8816e0800595037a6480d4825994003408010bb03a62c801808001850fabb4803c1ed07400060806ca9000b8880064b74040020,
  0x800d8b0039608020081e5b3000460801808c350000408025f901f0c880d808007d3002c588054948ab0005c080044f1380f880120c904e700000480228f2bf0001e08222400140fa2dc01688967c4000a1f87f80008100049300e3a8803a32f70c0020b25ebc00161ac028004405a730006c08076330002788028080065b0030a8805608092f30005a4804e08069bb002e0081ce0620140766022c08000208001b10125fc801609498250000188042080bf4d002c048020083fd370001f480340800de504d8ec80660e81d0001408005a70800679002b29001e0801777007b7c8018022ffc0010419424001208006f7002d18801e77cc7c000c08004bd08cd54800e08111eb0004a880be0638dc002c10d53c0016702d6800441d1b20007001efc00018267f9000024ff4840036362a20001e0944ec007e08000f1014b188096,
  0x35b7f4005a08004cf004ce0803c1b29e8003608052c700404480600804fcf029d24802c3e9954001c08171f5000354803020628c00260803ee7002500854009fc80037211269401320865741000028802201c2e400120800b230035d08042080595d003c6c80021e4588001208540cd00002c8004081c217000174801208013d525f78880180231a800140808fef002aa0804611b284000e048308006a084f4e700009c80080800b5d2cfb1c800a043200006608003fd20766c8056032cf800520dca4c001a080156b002b90801e08009e3004d8c8004080005303042c803002aa44005408ea4c0054081ec0700084c80d41eb054008e02dfa8004439c0100046227694005a070710012608033d303e8bc867280ee0001a40800359345d088026080545500173c801e284bd0000c0242780004695f70001a04322c005e,
  0x3ac00000c02b3e800660808af100137c8022081c7d1000228804a08000e509fa3c8046097cc8055a0800199080024100e92500ee2064a8000809bd52f00000880280801f39003168800e4b6c64000c0f50d4004608014cb03d038803608018ad003e04801401a834002435a53c00b808074150002dc803208002bd08003b30083f900ac08000110d20008072081996100096c800e083f00001808026590121d0801229d4ac003c5b0694002a7a3660004c080026b00aea8805c08009550088908034042ac80020080183b003c88812a3e2d64019a080445302b960826a080154905c9cc832203ade80066888c8400240801fb5026ebc80502022a40034157074003e0801591055db080360806521011b9c801801c97c000a080003d0fd800805a08002a10bf33480440997b4001608523bd0001c8807a0800599005a048010030bc4004a0802cdb0131b0800608092470112248028,
  0x810409000b748036785698006a080149f0022448038080096b06cdf4812021e69c00be080353302c118803c0800c4100378080140807dbf0159f8801608004b12ee564813a0802d1f0047c8804e14cd2c004c1d6d3c014608090fd00044880060800d01001cac80780802fa500cd3c80ac2e8da400120dbd80002a2d78e400380800d1301f1fc8046023d900036080454001a16c430001608002e308008590051550086081698d0029a880066a057c001c08047ed008b2c809c098896900000c814601f13000940834a230003788524883460000a05b6740026080dd23002780803409c387100001880a422ce7000360806371008ef4804808062fb000254801c022d4c000208013c327711880280ad388000808031390991b88006080170f001a4480400b8644003207824800e2266a0c00fc028794026408017c91940f480120800ddb001c20801409ae98003c,
  0x800a67553994801c89a8f4001e111e28001e080326b000b9481080801a2300a2548032023128003c0869b57000070815c023708007202864c00180854a2b00013c80460b8518005a0829d7700081c80540801c2b012774807e022aa0004aabc58c00c402000400ce0800371c9fc28800a0800a930ab45c876808001eb0bd54c80a801f6d4000e0712e8000a0276fc001417d7c4002408012311283fc800c0800aed004ed48004207d8c00082ee1b4008e0803fd303c318801e08003a92d2394800610c5c000680805803001bb0803608029bf00195480460804219003e2880922ec49c00540cad5c00ac028e240014321194001208120d3002978802e3450fc002608aa60001008005ab43a640801e0801993067e2480240805029015834801e080008b110e80801e094aa1b00002480e0086deb30001c4806a42e130001e08102790000fc8488,
  0x815b80018c08182c900031880ba0b94e4009006ddc400023711d000480803a2b00044081960800a7b10413c802406c06c00c26531380046080f847000624801404a5f4002a71e94000340a71d8003e08213fd00059c808a08005f3015f288048080181301c98880065f5154004e033eb000220805bf1008c048002084313f00017880286c904800262a482c003c01e2ec00460995c1900001882060a247c01600327cc001a0819b800060801c55002d4c801031fbb401560800139192f90847404528800120800acf00dfd4801208044650004e08020080006702fda0803a01c59c001a08015f71ec728809c080120d2675008028080003d56fa9080120801e8900234c801a0818c710001488078020278003c029cf000309423b000660804bb300545c8022080b2bd0058808074078f58000405b3500066080e7c5005d84808c,
  0x803c290543b880060800e8f009a9c8028083666700047480fc08005936248ac8212080007f04ada0819209bc9c00646363cc003808037f300b3ec8028080008908000ef02ad8d001404a02400b8026e14000608007f71950f0803c184638000c080003d080058f0bf4c1003c0806253023fb880780801d350767b8803c0806073007f2080cec2b0940066080f2270004d880041bccf000421000013080006d2f1e1d000216c078009624857c000a5fe60800420aa634003608031c70314b88042080120d04e1d4807a1f70c001ae080258d06318c81b60800b3f010848811c08003710127c08058107d90015e08028df02ffe4823208000a3080022d151c510008083904f000460812608000ef0376b480100860d8700003c806e08002c5021278804808000fb0684388042080b40d0020d48010080037701fee4802605d6080010098fb80014080012508002230d57d1002208006df106e84804808003710fd38c8078026484003c23dcfc044a,
  0x8011d7004f2483880f204c03d46c60f401b601db58001069e778002a02475c0032080df870029e0803c08010390c8e88800a16fd640012080055100ddd08006603bc40036169038001e14e5fc003208015290010d8803408001b10800265041eb1003c08002a121abd8805408efb0008a080049300b99480320f1c78008282812c00aa8e964000b40800af300203880420c5b60f0000048234102244015002d37404c60801e8f029040800c6d6b480024037620001a060d0400fa405cd80024080045504911080303479d0000e0316c4000a0800abd06b520801208001c1013434800e08001b1017fe081a80800115080015b0b259100500824fdd0000d080242322280006080017f96f8fc801c0a9a1c000c83cb74003608000610269a08060398820001e08000a701836c80320afb40013e086cf170001b482bccdfc2c001a,
  0x10ea78003a080ca690001bc800e0800313010c78808436a490018a16f2b4035c0802dd3026cfc80288bece40002219cb0001e080877f007d3c800a080010106b940800808007510022d08040080023b00e4f0803cac9bd8004808006fd29faa8801e08001c1040ecc8044c2f2e4002a0800a930015b080544020980046277a64011408368150000fc801808003f5010ca4803e9c6c88017a080663b01ce2c80ba0ce4e001b601e56c02b01714d400360801a110010c882e8080f421005a4880060801d4b062ea48030080254f002ed480200924f400040800059080006d0788f500de08021e90462a8807a08006fd010d6c80060808ddf001198807013ada80026080127100ce9c80480309bc0048099814002a4b5948003a0801273015dd4800c032fc401580805c6f0005548084080011b08002510b8115000a0800bb70775b0803608000b5482c4c801e08008db0594a8801408054b3000ce08042,
  0x810e7f0005908016080003d6128dc80e61a5e58005420def000220800935038cdc80e608003e53f31a0826a08000fb6586dc801620892000380a6b7000a60ce9c400440801faf03061c805808052ab0032dc803003030c003608000fb07632080420269dc004867abec00866ce180033408031ed0038e88102080121d001344803808013eb00df9c8010086b5c004e03fe88004e02153400440806421004e44802a08e23c3000050801e08006f700215c808408050ed005f8480421bc698000a0ecfac01820801ce1000d30802e080006d08000c702d21d009e1be12801da0803367027e2c8082143640003c01da48014c0d537000460801ebb001ecc801e033be800360800ae718b04c803208001af47cb48801e0810d230001c4803c02fa8c009602a4e800cc080fa0d0024a081421725cc01e6082c5210002d080b40800e5d031d58802c080815f0058908024,
  0x80187f00e164800c35f8e4000c4efb2c00060800139039418803c29a8b000a0080017f063e70824cb86ff802840ceb9000243da558000a08000c7080010f38559d00b60809539000fc8800c051110001c01ee88002a2e27bc001e3ab6a800980ac568001808001e7016fb880340a9ec0008008006410185c0803c02279801cc08005b30149708234080a9fd0097f8804408c140000a08001851f77b480ae080023300ad1080080800c83059840801e04583c014203fa80010208003f540fe9c81f2080797300c198809608001df0ca74c80080801d89013b748084080089b76735c801208347530000708018120b00003c02fcf8002a082b53b0000c4805801a5140156028bd8000e06478c0006065e3000241e22d804140818f590014c080640817549000e28805a1ac424007e0800d5500f43880080800ed55d62d880521896240002,
  0x800935006d3880a40806f1f008ba0804c057af8001e080026b7ab1c480260b59c000460800f4d00f45c8024080062b07d9948006080042d07a760800808239590002508022d4b104010202302800666719c402d809844c3000014805e0295b000081752400580520440002c0704c80006080078b02fd8c803a0991c80056872234002808ad411000054800e0800bcb832630804c0800d81013ed88024080010f080037701aa91002008c030000c063568000a9312540030039b7c005014b90401380863ffd00003480a6080083f005e38829c0a2430002e0809b170001bc8038080006b02d42480168edaa8001e08003cb00f93c800c08098510001ec804a100001735d5b0c0a608469c00f00801f7505906480380800ec300373c807cd6ec8402e8065e7401080806c29000fe4808a96f1680002298144000605b8c8000608030c7000c348024,
  0x128504000a037230001e0800be90036248026080195b005888802e08006794709048014084294d00005c80220800277080036d01f9e10002082f07700008c81180800241016a9483740801b4700947c80040801ad51feb34803c08005cf004aac802a0744f00086a3990c00060800295034468803c08005170173e08030080032b00c2c0800a072c0c001aa9f838003a08003fd0d1cac80240e646c00786c1734000208002b308003f500db89004008008272a8688800608013f90c2cf480a4080af6d0014bc8010753ce400482671ec0062022100005226c454005a0800f2500445881281a1e380070080009d0687188054080010d01d67086200947ae100001080121ad8bc0070083413b0001ec801208000c5074298806808b9b03000068803a0804d83006bf480260237f8004808015910f51988010c24f18000208062a500c65c801e097a180016080a13500200480440800259280fb48022080042522aa308024,
  0x81d20f001614801405650c0130060f84006201f2200090080001f08004eb11510102b8420ef000040805e0d01fed880620800bf502e82c8046081036d003738806e19f354003423a684009003b49c00503edac400040800b11015ccc80920fe978002e080031d02acb48018080875900adc480780802ba50010bc806072366c002c588ac400820803925001dd0801e0800d3f846684801ad63400005419e3c800ea08075e50022ac802a080184d00689084540867d710001088122080041b0123748024080e6630003bc8004080002b0d6eb480482de1fc00e0d1402c03e2080015d03d7a080120b96f4000e08004bd0039a080042a23280050075998000a0b196c00388d3f8c004e0804f490019a8804e0800c5f04d134800a3ee9c80014027b0000120d05f40052035688003601d25c051208023ad0021f8800c257ef00006,
  0x8001b111c27080184972a000060ffe2c00120653500078080e6c50014c080460803e2f02bc7480427fd3d0006e6742040034080033b33c35480ea2bd9b800143fc8b0007c2ec69800680c55e8006a02c46c00b62595b800520800d810021e48296080007106f5a8801008000e50800125108679004e0803a15004a1c80e6222a7000245f208800100800d4f2797c880540f768000d2071e140012029da804040800067080025f02e311001808010a5006f8080d603fd8c001e0bc3e8006e082515d0000a48016080215b0adbb080960c563400140e12e400181caa8c00600801a9300094c80541f6f0c00220801147001560802a76d70c006e1404100028088860006c048e88005a08008db09a1c48060080394d066fb4803808001a50821a4831008006cd0b0e44803208001d30c5720801e6aba4c002e0801b9d1530d8804e,
  0x800fd904397c8034080097107995c805608005cb010340808408005770040d8816002a948001e08027d10079148014171a0c002412f0ec001e085907d0000b0802e03372c018c080127923abf484320801369009e58804208000df080026902097d0048080064711b5cc803e0d173800ae080017b08002a5016d5d001e08016eb000e5080400802cb7000990800208004c7002fcc8030150a6c001203b998010633791400da025418003408054130008a080f67d9f1c0086035158000631d7d4000a052e48004a1ec55c0088371d0c0042032ca0007837c590059a080fccd000da48048043e54004418a1ec0018080383504cae4802408008cb3ce324807e080032903d7f08004073ab800de075594004408005ad002f248018081316f000254801c08000ad080051502001d002618aeb0004008000e52334f080020800989002bf48150090704016602e5000038,
  0x80db43000270805008022b7062d108010081742f00021080065d33b400f687106800eab81f7c0042080193100474080bc08004e11da7288048036628000a0833245000834802c080416b02be34801208006650070d8807802ba78004203fc2c00ea021e2000e8080039702235080d208066f500024c800e0bdcb0002e08000833b303480cc2e211401ee080098f0f6980801c081ea0d000078802aa8caec001e01ed68005a08004cf16502480f2195d60015c12f23801b6080095f2a18f481e008002410067fc801630ab90001208009a3007bfc806204235800228494bc00021f77200058615c300002197ffc00face4c78002c08023950426a080b8080091d0095d0806e08000f101dd5c806408d444300002480120800d0f12b448801e08046a90006cc807208073030001f880c20c8a77d0000048108080ef45000164812a080001d080002f0875a100b408008c30050288032,
  0x8065a5000c6c80440a109c00345e62e400d458d08c008882db14001802019c004408ef6f900001480b49f865c02640808bbb00112482ce08000b5080015b362bf900260801387048964801008028030271bc803608007e142af808024080099b00c70880240803995006f9080540800199026058800608001eb171204802a590748004225ae14003c08001fd019cec803ca5f8dc001408019810f3c5c80180887bc00642a23c4009e0570f8003a01e9cc000c08062ad00029480440801b59001924820a285d7001660800419008f64808c20c41402760801021014ba0805408006d9148c48801e0801d4b0cef4480103c2304003e63a7e0000408004fd01f218807e059844015213e3580010032748001e08007b500252c801207c96800249f4d10000608003a10b55b4809e08173e30003b880a608087b3005b7481d608000a308001bb01cd5100de05855c0232,
  0x73d5a0001684cad401020802b970009f08050082451b001030801e09f944003a087026d0001e0800e0260b4002413557400040aa062b00000c82720800c610052d0814a0800a8b214abc83960800b2904cc10802e05e4940006183738003208015d720982480641da63c0054080e8ed000204800601bdc800800802fc302f7b880100801e010042a880180c16c800de08023b10044ac80f003b7540020894fac003c3786a4000c2165a400180800c8902275c8022080298f002cb880060801085091f2c808451b1fc000e16e35801900998815000018815808017b30092d882021b47c4018c0811ae50001ec804a081b1b5000278821a1a6d3c001e0800971009ee8800e09d64c007e0801855168820804008e44310000608030080177b01074080440800cfb0099e881e00815aab0001b88058221b98003e2e29bc000c2dda74003c11a02c001c,
  0x80cb29000d0480040803e630592bc80503cefd4007e08001df069ee081d403f0b8019c0800101080025901170100240b0ec8001408001b7032050808a2ba59400040800f070055a480c6080edc500421880cc6a899001dc0a6bf8004608a240300003c8020082c04002e0a143000f687231c00c60818613000888803c094c80013259a9cc00b666c7900034403c68001213095c004a081a8e1000e9080420825c63000064801208061e1000838802401cd20006c0872f6b0000588016080013d00bb2c80060801d23000ff0803c080029300b478803e0805afd00737c800c03528400d20806c29010fa0813c0812fd7001518835a080d0a300117c82a802a5d4001811f5dc00608a278c00fc29bef4000cd781cc000a080adf9006e708048ab42c0003808001d30892108048335e400064086e141000048805a218a6c000259a2c00030,
  0x800dd3001b28802e080048108006f1003ec5003e080004908000971b93b1004608000170f59c4802c0800d8d0d9ffc801e08039fb006d7080300553f001de0b3c0403c808004bd2625f48064139344048808083ff001034800408028bb001ca48008087520500008c8004080101f157ecc8006080024113c86080180808cf3003150804408033c1004cd8802408020c50034a0802a08001c108003fd0239250064080062b742854806c7f6464005a020568001a08096d30012ec8046086445d0000a880fe14633c001e080f0f7000100800a02db64002c0805ffb0027f4803408b92c00440801565000ed480a208002dda72b20813e080040f01fa1482d612ea98033059156800f609dc2400d6047dc0000649634400360800b473aeb58800808b2d7d00005880160618cc000e08000d303563080220f294c000c022584007202a870003c0826a3d0008b8800208002e7160fe4800a08008713d9320800c0cc5b80002,
  0x8008710b1504839e080028101dab080dc080416b006978802008098830002d8801e08022250467ec803a4a116800540449a00006080062f11a60c804e08002511963f8801e080033d00c12c8018102ef4002008021dd03ed04803c081dcd50019fc805a01b5e00024021fe8005808002330c2898800c09e9d000080800dc73a324080965ac16c001804c0e4000c063c7400a808f524016e08005ab03c3e080402fdde000bc080a379005c0885fe08004630052a48018171ffc00020800e0964b608802808137b900043880182a29b8004a023464003608004e101dd888006502144002808006f70038ac8038177544005a080014b080077900b219005e429684002444237400aa08906001a808052c702b95081680806a7b010380806608007731efbf480140812761000104800c080be9300425c80100825a6500054c801408007bb06ae94802208000fb08002ef0296890008080207d0319e88048,
  0x801c4b00e850801e080144d1a85fc80540a050c000c05c19c00960814dcb002a488062080ff710051bc82e608185b1001638803c0805ddd01faa080b42672b800cc0f0c60001808003f142ba90809e5873fc003c081ba090001cc82e60fef7001aa170fdc00240800ed512c78c800e06a138005a08854c006603fdb8003609011c001c0880c2f00002480380810cd5001b2c806008227650002a4801c04cc1400420801675044cb880384c72d8001c083dfdf0001808092084d02d00004c824602deb001cec7742c002402c6bc001609bdc00036446f1c001e0807a1b0026b8806208022630bbbc480060829201000c8880d637b5c4005036a324000a08000b5019c9880daaa1c5c001608002c508005db00568900380c4058009c0270e00060185f6000dc0812e690003488048080ad810007c8804e0806d2500ff3c8048080010f0a829482a0,
  0x8005cb6f1b9882ce0419dc030608bf569000030801202612400120800241389aa880429a36140008080084106cbbc800c83033c00100800095027f24803205b018009008015d70012688018319b28001008000e521ad2880685c114800240bfed000760801807001a1c802484c8c4003c08301070000cc8084087d3e90000b48078080055101217482bab5fc18001804619800100800a8569f228805403ed6000620800a4903c424805401cfdc0060021d04005a08008bf00f64081560800f4f1a33ec836601f43800a6091c2c00060808e15000270803608002ab03278480362d99a8003c08027530917a080380447b0002a064154008208000bf080041b046de9003608001d3021f54801808041090100ec8038316f040058081fbb30002ac802408183cd00018c806008423190002c48018095d09d00000c801a0618b0009c1653280078c982b8001c,
  0x3238bc0066065d6000080800779012830801021ce70000808001070800185092421004225dda4005e131160008c080240503c9e8803c0803401018d10804e08007bb002044800a1b5b2000180349b000080d4e6000100372c00042080130d03303c801e080004708002b3054a810060080bd41008ac0800201a56c00607723dc0024029bfc01900806295000ad480120803c0d0111f0803e080070906afc480420671b0005a18cbbc01cc080567102a2c4812e0f6d2803ac0808bd90017d0801409da1800300804c210023c8801c08002776a0e30802407ec1800ae04ccbc00320800acf3578c88040080023b013758806c5ef47000d40802a5f012578801c1000257087ff080140800a7b08f9a8803c080ca070032508036034294007201bc80002e086d58500009c8018080193300bdfc8014086db5300014c803608f6911000020808e080020b54c63c816413057400d2,
  0x80191b038e208006379a94000208028ed01e190800c0316e8002adbca0c00300db9ec004c08002570435fc800c08008275e12bc800e420fc8006408352930003308032c1303c001208127c90003b8800c08f39430000108054080338300218880e2352ee4034403500c002a0801b73048538802e2cb5fc001408165650002b4814a0831663000070827a75d314007e3de240002c01e0f80138080056500dc588058057138005a08009f7003a2c805c08034a502631480300505fc00060f461000d6080094d84daac804e0800049080049d0371b9000e0800f43002324801813a7bc00160ea330000c0800257006df88084087b9ef0000308062db43dc00840800295017be480b20804fbb000ea0801208000c101e1a4823009f7027000014804608034bb012cf08018084165700006080060800c0b0c62dc8072080011508001af0aef9100600800685028d70862601a5940024081391500256c8058,
  0x804ea100174c802c03f61401188e82640018080013702e2b480fc08001c908002cf01a2a5009e044590013208018350033bc8204080009708000c10993ad0546115d6800065373d4007008003e5011bec802a1cebb800060801a1101c5fc804e0804a8100075080200802033075710805808487d90000c0803e1079e4007808002cf01183c800a080094f015540803c080003b0524b880487570f80032080b2ff005f44800a0800a210479408012d5779400180801ab90118ec8026080092300f52080341b53580044129250006408095e90006d8804e080069d031ca48012080048100fdf8801408058d300c50080821cb8c4000606e430001e08070ed003f3c80420800dcd014eb08026281624000a921ab0002a7d5014023c086949300007c833608000ad080031306fe09015a0800e7100288c801e01dda8000e070c54004608014b127840083120363e4000c03218400ba21a6500018,
  0x8009ad007a9483ea254d900014080e2cd002b7880600eec18000a8ed25c001e0804423002028807212b07c001a08089db0001c0800c0809b590064288076146ba400020803c01003728800c0257200042082e2f100047c81f0080801d00176480bc08073c10032fc8082a1c040000245193c004c8ab13c000219eb6000e8080afa30002708018080035b021420803208016130031f480660859fd500023080580686400416d961e400461619880038969998000ca275800006080003b09b6848016188328011c080063d0040d080581520a0014a3f5ae401ca08a6f39000028809a080359900b2448014081a9030000a4801208013f300576880340223b000600800089080018d023af1002608057c5003a3c807008024af062c64800e283108004e0451840030080026b0531ec804002be54004408005c91b4994807821cb44004e068c18005e,
  0x810187000108801a0814b790002d4803608016af1173888070080010f08932880140800425023f00801608033cb0021cc80620802b3d00f730801836482000040801d9f007d588006062c1c004415a484001c8345dc006208047e10096f880240804a390008008040080001308001d31d9581003608331c900006c8030078c6c000e082545f0009b88018080b7cb0001e8802a08bb15d000014805208005ad4aa0f0801408025b1000db880820ac734006c580d7c0002081259f00015880ac054270033c08021d70210a881e62c4bac02f40806c970119dc801a0800b11ae1ff0802a086d24d0000a4801608010af154770801a08261eb0000dc803008011fb011e34803c0b7394011a0812701001f90801c0dd238004808059210006188036311dcc002c0b849c00060800f0d0a74c8806a0800f4f00210c81b8080008901e884801c069714003c3a6314013a0298700070080051504b9f08248080495500b380808e,
  0x34594021408009231c9d04812005ef74004e030d80001408048ef00ba588022080048b08005cb00413500665ed4a8005a0800119080014b090b1d0026080bd0d000868806c08010a500efb0803608009fd1a5fb480580800d0106e10c8056081f2af0011d8801e0804219001dfc839a40b618000e0805111004e8c80dc08d1c71000084817a08060bf0008108038080061f16fa00804802b9d0019226755c00160301e000440801855031798809c9e5ea000361d605400e408aa84010808005d508007f7003a95001008166e1001734802a0802c350114a880600803e2f001278807277a32400380867d6500002c805212d9500014214f58001e08071fb00611c8012080a4c3000c9880a60800f2925b90c816e577ec000443b02a8002808006f10981a880ec080c27b00029083780802335006ca0803406c978005a15f6cc009605b81801bc08002a50059a081ec419bc8001408038470262a0801c,
  0xb2f1c0034082c11f0000e4804e03d4d0004208025bd026004809006e90402a608062d50005a0814c0831ac3000248803c71d610009c08024b510e4b88016713f0400861a73a00010883b000008110650000a560f9400b61ee0b0004008000f1040e30809e07884400240800599064594815013de3c00a608000e3080028d029b8102c4080cabb007248800e0a536400424753b800040807ca3000f908006080013d03558c807202d120003809d2e43000010803c2b51a80004082fb00008081e20005208239e9000114801e0800d81008880801e7f6824007802246402f003c47c00360800133018d18819c28a5500084080e4eb000b5880080823a0d00020880960806e03000dfc800c08034570013dc801c080472903db6c803e3fae40000608245b1000074805457bbb400705d338400e40892fbf000024807a0811f8900035080f6,
  0xa6c05c003c5e554c005a10f9c800320814e490012d4800a08030d70010e0806c0800823b8d4a880026909c4016608014b7000b88800606a8e40042080383300ceb8811608002dd006e2c807805165c00242320b4005e08274150002b8815008000714e5208801e0802f1106dfd4800e0800a8500473080060802bbd00087480420801a89217f0080a0178a40027e09390a500001c8022872e80003c08007c308c4a88026080b713000adc800c049b5c00b20801169001a40824808093e50002f080a00805527000ab08032d789fc01fe2b6e10001c08007bb001db88080da720800a81775d8007838c338005201dcf4002c04e1b4000408a2b47000024802c80216c00280a610400320b6d08003499a620001209cec4008008007c9090c2c80ee080246b04d520810a3a9fcc00c4080c3cb0004748158080fbb70005d48076d0ae9800aa,
  0xabe514000808022850007fc80360811ba50037a880102c4b5800364ad084003e4ec680007e080018522345483040805a4d0143c48174080035f005454804a0d5500000c080163901ab58801288f21c0052080025f00b220806c137448000e089e9b300001c803c081b51500057480e208016c3004e90834202688c01a66bf660005ed5f1d40048af9ac4001e080abc1003c78807a053834002808017f50038648014082e2470000d4801c08078610043bc802603fed800ac08065570011d0800e309a4c00120319d0003408041b7000af8802608039af0003f48024341314000c080035903da54800a08243d7000348806208d2b400520800a7b65fb8081045861c800be0407f400c2163e9800f4080015b019cb0800c089c88004a0a906c012008007610031fc826a2b8e5000961cb3bc004e01ce2800dc080076d002bb08066,
  0x808b5d008250803e055f84004cacd5bc0038028094001808004e11817248052080189b000e88800204744c00820801d7b0021f080f60802c0900b2ec80320846669000080801e17108c004c08029110173648024082239f0000b4801809fd5c001239a3b0002408040f7000c78800c08000118ee0908048512e200048066c30003c5e7f8800180801369000fd880c20803191000d3c8012087dc003c00811abb00064080ee294e9400b01bfe0c021c0800a9f1b518c80900811fdd000184801808093c010022c7dc000e780520007076d100004213700400300801b9d06c50480600801115128f4c800853f90c001ecf8d100028080024103d8c080300800125080031d01c7a100183aa850003c3988f800080802737000a1881549f9300017a0800061282b3482be0801f8505bdd0800808007db002a80802a51b00c001e08002c500f3b08076,
  0x914d4500001480180802329005d4c80061402d0016c0852c7b000138801a0802af1003df4801e0802abb00156880fc08001cd014a708178ca62600192080121d01f11c803e08ba14b00004081c8894c50004808008dd4db66080a831e9b001062337b4008c08001c900a604803a0eb0f8006e0800407003bfc80040a84d4001a304ca000222b54d4000c4cf2e400d20e7c600024164478003608002570a401c838a08027c1000708800e77c9a4001203daa80006056c3c0048080095900454c8028081695700012c80b60801eef0041c081240809a75000b288042080252700369c80a408009078230f480ee080002b08001911d13f1000c083cd090003d880560a3b74002808017a50014dc806808024df0025b4806c0821bc300056c801608b59d30000a880920343640004461664009c08010c90375b4816a7ad890020a9deadc03300803e11011224800a0801aab02d528803c,
  0x823e2b000f6c800c20895c001a080022d01af688034080037315d1d0808c5f3758004608001b71a487c8096c0ebe001b0031e00012808001b70106d083dc08010b10011e88006080314503e2a4801a52839800ae0803517064d24805a8f5ca800060bda4c00e87031dc003008084a9001a048072080572301a808800e080016f01fb34803c18a864000a0800fd109d920801a55e1ac00060800f7f04a7e080700800aed014f408002080076100202c80040a9cd4001834c23c0098037814009c0800527005a8c80d6343ef000e4081cc510010f8805c10ffd0027410be2800e407ddc0015c953ce801ec0a3c50000808bb3ed000020804808007ed055550802808109030003c0800808010fd0014b0800c770e4800460803d33009d44802c08bf6d700002c80360801e4d0016e8807e081df750000d4805e2f1ff00036105024011a080149927dd108092,
  0x80011b01a5b08006082019500077480440800e2f002fa4803a0803f8b002328800808002c500731880104d5908001e045f84001e100002f08000c50d92c1002403cf7801b20625c4001c1c53fc000608017b306855080721bcf6c00320800107080089f00ec09005a0bd020d00000480dea84f4800220800577034eb4809008027a70ac53c80020806ff50006d08096944ca401cc083b31500006c80fe544ab0004847ffe0001c5a3618009c0817e430002708074a192a8016627d3d401be06244000580807f4b012030808008001f701adb081a237cb5400323107480004067320001e082ad8500009c80489e880c003005b4f40050030dc40138080139303112480100809215001eb480445642cc00540c4394006c01df2400460800dd30548d080b60800283a4ecf4805a08044db004b1080100c51f000720817e370012cc808a08000530344b8802a,
  0x1d76f8003608056710030bc803644b1c0033a08000fb0e07fc817c0801b31000cd4806a080007f040b00805c0809d9f000958800603b98c002a0800fb31ec9b8802210662c00b0c4ff5400121913e0000a082a1550001d4801e05ec50005c03fb38001209d1ec03063ad4b800a80800f29282a58801c08298d50002a0801e10000f115528c80780805047000774800608009e30238388018235c38003c89a7800018a9a3700006033b64002a080085d77b7d080a20800e6b0073bc801e0801c2b002610807a03809c014a0806b2d0004e88150080223105c3c88102069994000a0801145207690800603aefc006008007c900ce04809002d57c0012b91120005c037d6800360803acd0004f48064d1a2c4007225aaf0018e08003ad01ab948408080169f00335c80120803f0d0037008034080047f023cb8803c0800ed10025e0808ad71414004e,
  0x3d60ec0020080503f002074803a086bfab000030801455eea8006679689400180e87e4002402ac7c00760801367008d48808408004e1252210817c080b39b000178819621744c003208005f3027da8803a098dcc007ec512b800d2074a84057603b838003e468a9c00309aa4dc00120803463059a888018026588002201eaa4000c0802285007224802611923000360818e63000df48006080010f0800727013239000c0800137089440808201e8ac000e33a1e00042080026b04e944800a080618b00c0a8806c17ba70021808001e70800287008381015a595254000e08000c108001fd015ad100541f78880046080658d005ff48098080395b00044c80280d884c002a1a4138025808023e30007388006080274d01c3448014080015b00ab1c802a08017c9002d5080040800577137958800e37888400109cae8400444e7714007e12d1480048,
  0x9f4a1400b20800d3d0db4208002087e440066080008908001670865d100068e948c006c03a81c000c04de7c0048086e3bf00002c80660800185095a988024080004f04885080ea64d26c00dc0a3e41d00000c800802fe9401ec0372f400a80800133080042701ab4d00160828aa10005408056080045d00feec805ed88928002408008f50285f0802a856fa400240804453000ccc802008005fb028ec4801c066144005007dcd4008408021350a605480fcb13734007e01e5e001f606cc3c000e0844cbf000388801021af98004e09e8bc0054085d95900005480260800ed10e15c88064080001d0b856080a8080fe75003e1083a402a00800cc1e4d5001f07183b00014032258001e1339540070080025700b6c4804408133cd000244802210b54000440a08b8000a08009c70019a48032a8c740004c08010a32db6b8805c4b4b500016,
  0x800fad0bb250801e3a513c00400800a61007b5480064ad07800380809d610005c8801c0239400006080115f00113480181bb6dc0078021d14000608000d3aea638803c08a0a9f0000908032a49efc0076083537d0000c080960803e2901fc748114083598300041480e008030e509532c806a0800925018258802a080545300099c800814f32401240800607003da483c0067494015219d8e800100805873014a188012080041915cdec80ce0800f3100e34880100801e130017b8801a06546400186244e4000a2560b0006808000c1013e4080cc0803d03031028802a08012d13610c480a006eb1400320821b5d0001308130261db00354080061f005f2880360826aeb000b34802c01cb4400720803f79001300801c0813fb7000258839c08048310041d0808a10bda400300881e2900003c804e08000a3057480800c081f163000258802c125270001808008bf02b46080420c2350f000004806c,
  0x8756dd0000b880700800751019668832c0800d87002d4083b40801391012778800c0817c570004c080120801127146dc48018128954011202d558000c0803d37003ed0800c55e64800140801669010d50800a080003b080026b04f0a500420803dc103e1d8803c08104450001208086048dfc002a080aa35001d00803c0800a318e97788010080012508002510201490012158e4400188aa9ec00483bddec0008058b04007e0804f2d009838805208016db0191048012109b3000020452a400823cade800184fbf1800182f8db8002a222b1c000c0802c2307da248066080003b080013d5d411100e008003d76684508570080094f002710812c08199e5000898803a0802e570162b480065aab4800180805aa300c70880181531f80002080f31900587c801c20cd0c008408011ef002e1480309d949400024a845000181264a0002208088eb00930c80240800f0b1632b4801e0800eb91b72a88074,
  0x80067919fee8802a0800377034c4c80122ed4a00070313bc000a80812b81002130800c080569b0010688012080346300dd64801a0801619001100800a06098401260800223930de080ae080349701e63c82460812a01001c68854c0785a0006c076c980074080264b006a6080240f39f8001ecd2e2c0016080719500ddd080604bf510001a080236b018a64804e0207a0000687b15c000a3e9a0000500288a000ea2d09a40024042a240004123b4c002001feac003003507400820800a490228188048023628000e080154902e90c801023d9fc003808002d78bbba4806c087895f00004480243955ac00287cc3bc0008af7bf40066855d30003c08000efdb3e788042cb492c00120c81d0000631285401bc0dd6d4005a022958000c08008cb232b20803008392cb000340814e0ebb240056,
  0x3beb800c408000430800049092941000c080f8cb003b888048080167503d578802608035a1007b348028080023b233a8480300813edd00090c80b057610c01000802fe70013ec81920801723001848825e01d7b4002aa96b18000210dce400160800f670111a8801a34097c00904f02ec0018084098100005c8060915d540012082b84700007080ee080038b02081481d4088ed2700008480860ce1e000c60342ec004802b0e4001608193310020e8801e08004b10319bc813e080009d080018d02082100121d89a4003c5c06ac004408a164003601ed10003a081c495000e4c800803691c0088081e7150000cc800e0ed9200066baa07c004008018f5037fd480368250a800740800cb90df880802408001a508005cf01a51905c807f3c800ae04b27c011c85646c00c008003cb02fe54810e062638000c69a8a00006080327b0009dc800a08000c70afec08014,
  0x80026900a818801a03be4c00183ef39c004608022a300154880d20800065631734800208001cf05dca08090081edbd000d0080640801e71139b48800622329c004e11d450002a080abb9002454805a035d18000e053a74001c0800b7b1d2fd4800608001a30800209060f790032b0581c0064080083f0f126c80180813b8b0002648006080010f0800239027e410098180002b0752b085220800a570044ec805808005d515171c82d8080044904ff4c80340808333003aec801208007eb02b3e0805c04bff8008e027b7c000608002a5030480802a9fdd7c001405c074001c08014e302d30c802039f7ac00821c6488000c085c4a700009080380810a75002800803608000530fec84804c0804423017d548032041b1800046390f0005021d6f000b28fd354001e0805705000d50802008023e3015530800a01b4d400123a43580032080c2e3003fbc802e08035510005e8800e529924005a,
  0x552e8004ca0ac4000080800fb3008f508066019d6c005401d1ec001e1589000024080087101ab1880040413d0001a080018500bf84800439dfa4000608011c3000eb8800e1cb2440070080003b050eec804e080000d1a523080b60822e19000104803050f174008808003cb004ecc80c808141d300276480460800923006ac8804a25022c001e80646801080808e630013788034080b1dd000210800e0800a9902bdec804205b1b0004c02d078011a0800fe9004dc4803808009a300d7cc800408344cb0000cc800680ac600002080025f00c31480286305c400082d1d8c00220801d3f037b78800201b6dc002808099c70007a480d2080008302dc0081dcb71bc800ea0804639003374838a0ec0e001bc0a30d310000088198080017501b158801c0800035131280802610dec40022081f3690000908012203154002a080008b1cee58800808053f3000c088058,
  0x2b81800050080962f00b4a0801c64d178000c0800a1302319080266e9c24002e0f30a8009c0df6b00044080052901e77880480889cc30000c88030024a480084926cb000460805cbf00d1c480146b3794000a08047c3001158800e72cc7c0010080008b0fbf0480fe0825feb000430805e15c654054808006834e7e74802a0800f67116bd0802488af08000c197530007c09d9080008898018006a093e34004a08020b1029fc0800a080707900090c80301000011b988cc8032080017b0283e8805203b01c003c0800ffd0010148020553ccc00100800985007a1c80b42296ec003008006530037d48078781fec005a08020fb049e00805609980c00220806a870034b0807e10cbcc00ec08032ad00085c828008001d300b8ec815c0800acf007adc80a2080003b069b408054640e48001e1673f4017a080848b0003d8830006f1080008,
  0xf441c0038073b9400cc615d2400061375d8006a096d5c0072034ce0009008003d700af8080980f8750000a0809b930049d4806c08008510151ec8074075cdc013202d20801ce080285100c0f4812a0380b800c201c60400220800cb52d12608104166fb800c40825dcf000930825808008e95d636080140802807003d58807c4cda00000c080064101105880020800f43001774800c1b92140006056540009408169b10001f8801e091b3c00720809509006fa8806c664860002c11c7280094085793700006080a8080067f1477b0800e8b4a7c001e085c4800d00801f670008b880bc083fa45000320804e0801b8300469c8388047ba40084081b7d90012e4800849790c03d00800607979704800208000532c99f8800a0a2e0400c25d74200040080ba650003608092095c16900002c802e0de4e0002602080c00ca,
  0x80164f011734819e0803517005ab081bc0a07b1d0000088034080123117193080120803bb9028b6c8008c7bc440142080017f00ac9880422e308c0018080bd4002a037830004e586d040084324a2c01be080004308000ad9b98d100dcbb465800200801b2300657880880800985112068800e04aa7c00100805afd01989c80483e15ac001808000e30a064480180aca7eb00000c805427309c000608006fd05c74880866e399c00b2085bde3000078806c08001e7010f80801808003a97b83d08048059940001e080193307a6dc804a0815c41001930800c920a68005a66227c0072080020908b1c080280fafb000240800a315312b8803608150a700014480c802a0f402fe08001d30e0f10805c9036c8025003181800380801e49010bf880c083f07800be21d4f400da080038f01268880a2041fbc000a75ca20001ad8191c002e0800cc706db308072,
  0x8015912af2a0804808000ef1b9090800808002ef17c48080640800dab485808801a02f8940040080080f8a4cbc806808039a1002a1480100cbc94001a08013d9007820802e0800d8700a17c800c188bec001e10bdb0001e0800b150019a480081b09a400480801da500cb8c801e3914680088080026508003ad02b2a90060021dc8003c0809bcf002b50801808040f90007208054045d68008018f17800d2080022d0080d482287e6524011808007790052d480bc08091bb011d8c81121a3208001408001515e60d0804c080977f002b98800c08000293e2620809c080499702035881ce0804c67029f7c8174082072f0005ac802608004a3736ce880042edfd0001204adfc0026081ce0001e0d1e340072080098900d3c080120886971000044802a08022bd0092a880a008003fb006e58801e08003e503ff5481020804d1b007fc8803e080440b000bbc81bc08222d300025c805a0815745001060808e0459fc002c,
  0x801639119c7080140800d3d011698801c0ba9900090057630002408001d3017118801a083186b0001e4803a2bede0006e030d3c001608007c900af68801208c393500005480bc1e8ee400520960de700001880140208d0005a0800305b46b0c805208008dd0d42c882220800b1126f21483540800a7f001a4c830010fdc4007a080c289001fd880160840951000054804a18ecd8001804a1680030054e98003c0800209159eb080487e5020009408004c1130128801404c13000cc08051230003c8802808000c51327088014213b00000a028fd40030862a3400560801b59086960802a08104f90002bc805a0800fd3000fc880220803a03057534801ea25e38003c08002c50319e080360dd49c002c080f637001d8480f07fcdec02880800d2d0516bc828e080392501025083c0083f01300007080460804e0500059480540a6f4400062463300012100000d512b148006,
  0x25cdc4000e0800527003620800a080254b00150c80a2083cad9000078807808000ef30b178806eb484440046080004308000a3379831005465f71802240800115016340803a08000a708001fd1273d5002c91016c003a08017f31b600080f208002b30090ac803c080a7d1002e0c818a0978f00048080035f7026008008080283f000d3081f0c60bd000060800b290f576c803e097f58000ad9ec6c008a07eea0000208018eb02d0c48046080006d0800139023f71005c084faa5000178805e4fc4c4019a080492b021a1883403bedb8000808011c30034e880369a8964003a047478000c080824f003d20805608c93c005e1c609801b072f4380026082cfc300005c803c02c62c0046c8f17800440800f5b0055008004080504501b1f8814a0808dcb006264804a0800293735e5081b0089d5002520dcc8402400812dc10001cc8058081645d000204805008613df0001948006a361900010,
  0x805d9500488480300802ff90079d4800c08f01eb00002480420802beb0196e080140817533000cf88058080201d000fd8801801c3f80008288868005a08044db002c9c8012054670004c0802c57000df8806c0800373008400825a0872e470001ac81a2d74f7801ce245ab4032630f52000480800ffd00c950802404e6f800ac08024d9009c90800208000610403b4806001d29400100800fb51ce21c804408006b900d8648016723f4800240802a83000ff080081d7a0000060802773006fec806c08001a500dcf4810c080290500ae24800c0c954c006009ce7c00ae033030002608010030085ac80fca1a01400de08027370027d082a4080006b05a4388180080004915abd882d89fdf2800060804c4b002a748066c43600000a07f56c000216b568006a20d324000e07d818004c1ef8a0007a584f44004646e7e0000e09c0440064,
  0x5059000224e8d84000c08030b905db4c8020080184d00d67c81428ee4b002f43e33e800500800751005ed8807210676c0010189714000e080352d00c208800a4150d400080c12b050000048046aa9d180024081b3830002108068a9b980001c0801471000f7881e21cf24c008eabc46800140800af10fed408028080d171002eb0801e082eb40032032fb0017806fea000620801511003c3480720246c8001e786ddc00ca080002f0d168880060800eb108f304801452c7a40096080022348b458807212d81403a60800233042fd880720802ae300a11c808c91264c03300809b35000314800c08001330ac634800a080016100da70809e080050900a64cc06a407dc00012080683b00174c80440802ac500080c803a080186700eee080020b75d40106080f12100171080120800ab503a3a4800c786a5c003c080062bd813d480380807a05008c848088,
  0x80099bad5f54805208000836d89c081e60800bb901f11c85be1222f8009e75f6ec001e40aa8000220dc23c009e0800251054100805808e9cab00003080540800259319398806008096fb0001c8801e0801f6700539480660802a1d07ab20802602fc0c0060ce7ae400360a878d300000880721136fc000c082fdcb0000ac808808002950f083480140802065000e748018098f75d00001c800601f38800540811ecd0002f0802244376c002049f1240078cb677c008e6e0040003e0800cf7023cd4800605c828001808a7651000058806a08462cd0001a480120a3a10000619bcb4003209b72000f415cdc800a4087170007e03bbe40036080029530e368806c080001f2136d082560800aed0a3cec802a08003c72319f080fc0802e07000b88810208059ff00056481f4080433301345c80660e9c800024a475080024080f8ff00035080940876fdf000048805c,
  0x8088370021fc800e08181f1001288800608134350000dc80166b5ce0001205157c000e34282000d201edcc002e080003d08000b303c1e100260802f29013afc80283913bc0002083602b0002808070080148d00b8e08048045f30003808026290636a0801e080064d03109c80120921e0d000040805456a39800ac080052905e2c0824c0801421004e18809851a43806360810f790000d4803c8141b4003c1fff6c0036080043f00535080102033d000420843721000294801e081b9dd001950804a080399b00e234802402c3bc0012081fdad000310800c361ca80082080874700021c801804d34c00240801a171dfcf480080d7684002e13e990001e0800397007cbc8012080001d0c41108012080247901dd6c803e110f50000a0802c09002d6c809c56f01c0014454c94004008007ed7384a4806207e3380022148194001e08018b30022f88038080050301970880a2,
  0x13facc001208023510023f080721715bc00100eac54002a0803ba505be18802a027fcc00902b68fc003e086464b000028803a01c77c0056080075709d9a881f80b02003000008823404289001f21c424c010c0800da300260480180800f6b04a78480125dc78000367abfa400ea0266400050942220002e3c4224001e0804f8501825880d20804e8b001e0c804208005cb0d1e2080020800611b4fcac8060080afb7000c1480ca08002930800355010ab900481d47f8005a0d7a24003206b560002a271d8c000a08a8ed100001880121777d400b0080071332bdb480180332bc003c08005030167bc808a1fda380064063ab0002a080a09d00024c80260800be101937080e4746d580178147fd80032080684d021634812008742810000c486a002ddec000205267000229a10ac00420801ef70057a8802a032ea40030,
  0x1d6e5c005008046e500095c83be080001308000c50ef10102b40868a59000148804c0806c650003008056088364000608009a938c5e8800a080063d1e8c6480500800151087e9c807c080006108001b70252e50018080100f01238480241a2e0c00320800469013dc080222cafe4001e0800053a2744080b60800a9703e42c8016aa62f800a808046df0009d88002080031d3678bc815a08000c1020e2080488b047000300825bd3000090800c08009851e8d18801495867000e8761b20008008002b3a7ed60801809157000f05ccb30007608b1a7900002480ba08005bf003870800601974c006e04af98004e750214009c080082101e8cc822608001990a018883ba08239590000e48098150f8c022c08000351f7c648002048a18004802ead8007c08006bb1ad4e0802a26460c001208021fb0059b8800e1cfdd4004e7dce90005a8ff96c00760801127006210800c0800fa30011588002,
  0x3395401761307a801e4071130015c08096c1001518802a0803995022f5c801a08002f908d3d080b80803865001d40804e4bf834000c1b8de4000808001b75a66948022029bc8004e03099c003e083e6a1000260802e8c8944006608f2a73000018802608004690f4484800c1684ac00b401a4440012c2ec2803e20802e7901062c800608009251a92f88084080015d1980f08002453394004c080044500c4a481ee080a41d001e38808208001370245c4802c41fd7c001e1577200006043e74002e080013300bb08802c08092b90018e0803a2a76a40096080018d01a94082180800269014090809c040328003cb161a000120949b4900001c802812261c0024b0bbb40036080293f01a2388006099c75700000c801e082e5b50000908140080247f0414d08174042f68000a08040b10053ac805a08000439cc0c0813a08010510031dc80280801c2b004df48030,
  0x5fdaac000a27beb0002008091ed0017908030235ff0000408000670f6b888026081649300142c803a080060d9a2e28802c080183b002bf0810e08140f3001b8c80a008004a3c05a8480122358f0003c08012cd06fb8880083e2f880090040ef8005e08001eb08cd3c807a08024dd0868a881fe08599404b008173330001548054082734700005c8010081b2950001a48012081d5d5000ed080140fd238001616fb84003633e9d0002c1708780018a079780088080520900364880020836ec9000104800415f03c0018059364001e08095f90002a080aa08038ff002f74801608001157922a0808c080220f01e578808e08f7cc003012c0b4000cca40dc000c0800c25155b8c804a03255801365b3df4003208027a7003ad88052081181f0012848012083611f0006f0803608d1ac1000054803829a6a400720238f0003a13d97c015e08001254eb240814e,
  0x80b813000294804a0800a810d5a9080400806ac1009d508018032160014a1ba4ac000208000470e273880040806b950093c0800e3f0cc40076080051b0d90f8803204ef5c006c1bb5dc005e08000970252c0803803a2b0001608005b302ad8c804407d47c0156081626b001310820a0800cf10016dc8300080d4c50045ec8048099d3ad00001c80420800b9b00c80880d22e2b6c00100800cfb006894800808016e5016f3c802e0800107012f188072080041968184c804e08009c7038a1880204a6ee800b208011050257c480364bd30800501832c80060c96e68000c268c900082080011b06b12480440837def0005b480220800bdd022140804e081bfa900027c800c028fa40014407c3c004208003c717c1e0803c088dee700002880160801a2f03dcec80d20354d8060c080749b001e0081260820c1100009c80180821bd50000fc800e08006170564f8801e081003f00027480be08001c10088b08026,
  0x80665b000f6c80380c574c003c3dd1dc002a0800a8b00ff40805a08003a10766e4804e8059d00048080fa13005fe08060080cf550021e080880cf9f000180807e5500036080180858ce7000030801a08bd87d000074804208003f500c748801237e7fc000a16d340000604f1040006080c0050023e88014080016108001a5014b01000608005773a1efc800408000591760ac80e60800101012820804e080351701bb14802a08009a3061cf08018d918000016090acdd00003c800c250eb4015e08002331ded0080520800d1302aa2c810e2bf440000808059ff000dd08010080009701afd080600801997202e30802cc307b80006080010f0f5c5480e4920a94001e23fd08012408000ad080064d02f2e10008080124703e4d086221862dc0020082206100020c80d8080059501589c80341c7c04000808011a5003fd4801813201c000431332c004a055aa8002a0802b3302a2e48004080059f0043ec800c,
  0x8ea488000c080130d10f0f0803608006411368ec802e08001f3016278804e0f1fd4002a080c1bd008058803224c6f400180b04ac003c08016ed013f8480967826e000646ad8380036080010f96a23c80c802ec7c006008008c3002114809c0800815026aa480061530880016047c6401be22be900664080055d019788806c080058109fff080427c7214003c2e16dc0002394bd000581472a0002a255bac00126af8180014092d8000cc08089fb001d98806c085e89b000190806c081c6a3000278803608052ab031e7c809608002d72e1f2080120804787003e448016040770001a1dc4c400244c4b3c001e02b9780058080026b0325688066080056511ff4c8026084ecdf0001d080a60237540018043524046822a66403c008003350272f480860800cb5001c888006316514002a0623d8003001ec08005e,
  0x27a0cc001e080323500fce080a608345f500030c80020831903000070801e0803e11005d9481140806ff500a0cc812c082c347000584800a08001d302d9c080060801ec507fdac80ae08004cd23b27880b6089e2ab0000648216080119b013cc082b00800ae72cc0a082d61cb26400aa0804b3101c0608042080d6af005804802808012fd006c54801e082aee30009908024033f18004a022ad4003008001c101de54806608074a7001b988012087f0570000bc8016080062b089ce880061f3ca40026080e54500526080420c16ac00280800f95045174805402d2340002d274e00096176344001c082d6a30000cc800c080234500549c800e21adc80150080170f001f18804e081e0cb00007c80c00458e400fa0800fb3008ef880c86b19f801de180d2c04da14ee48016808009ad1c6b78800808009f702fc08800c0807f19005aa0803408035d5003438806e0e4d0c002e080044f16f2c08020bc0200000c,
  0x8003a908004c100858d001a3e6020006492e66800480802fd100a8188012080082700288c80208281fc00f67e5f0801c60ae06c01b608000e309060080680803a4b001df080047d1c180038258e0800040f5d90008c0252580034080a7b9003cf0801481cba8004e2cfe24008e4bb4f0001208007e19df64480489459e400184ad0540030080038f00840c801a2a97a8008808040870040f88302080017f157de480fa08000e59155d0800e77390c00ca1672e000aa0825c2b0004c480c005644c003a77e90801b07af4a800dad21b940076080002b080064d06e1a900560805083012dac800603502001300806d990015c0801208016d3000bdc800203a918002808005ad00a5a8806c08000610a3dd0801204958400f203738802c82b849800b40800acf0393308006717384000e0810ab7001af880040800829683c408092,
  0x248dcc006c08015bb13fbb48008a0843c00720801b55020278801c5a5a000018251df000240809d9700949880c008013df0c6af88012080276d0c5724800207192000940825cb700052880da09458c037203322003400800b6f3985e0807a085bddb0001848012031ac8000a0801849009414800c0cd77c007e08001f32cdc60802a0842f7d0000fc80600998c4000604854000bc02e208003481ada00024216a38001e0cfc9c00a408174c500061c801e1310f8016e0801039019eec80160800e4b3eded0808408000bf7f4898801e0806b050031a4809608005570177608018064e900038080017b0ac340807210945c00de080033706202080c0784de0013e3fe15c0366595358007c080004f080025103ada10042081348300198c802a080092b00d0688012080224f00e04c800eda60f800580820179000e28803c02dea00012225b640054,
  0x8010c13dabe4802adbecd8003008001d305e8f88034080009d0181e0805608012370b2f2480660800647079928808a080103f196ab480220800175b361f08062080a26b000c1c80120817e370025d880840802291031060803408029bf00058882780801c27011ae88382081c62d000aa4815c0823add0000b4800e178690002215c744005a0528d8008c0801d3500b7e08070080018533180080660dd9f40014081012f000a0c800608001dfbf170081440800c0b003038803c0d54000010a126e00014071578000c080280706c7a0800408000c70223988074169090004e0800d8d09b18c807204f9f000ca081a9bf0000e4808a046d2800d40430a000640816a750000a8805a705f54018603f6780134080094d0c257082b8082a5a1000380808808037f700ca508014088ad0100009880460816595002d0c806c0950c5f00000c80020800277080045501076100185ee730003c080365901f44880480608380052,
  0x8001b10800337015889003608625090001d4802402dbf400303081cc004a1bb9b0008a997a3c003003704c000408035810009cc802a081dd370009c0801208009a900ee8c8026082997100019080300800cb50012b080160800815006d7480a83da5ec0084080f04300056480360e310000b438a9480068287c4800480800301183d288034506670006208029e9009844801c2dcbc400180b784c003c082dfd10000e4802405a324000e0a1f5f5000008803a080c93d00012c8014081421f000424801e080259d03b150800408000672592d88054080a60d000840803c02a1f8015012ebc802f40800067d69d4086240801bd104fde88006080283d0024b48074080359b0062548054b081fc001008017f5095cac80080ebd9c003408032770004d48008081415500086c804813b05c00120bce00001205c0e40046080025f019410808008001850800557009af1001653b2540014,
  0x147c5c001208006fb00c550800a08000c7033b7c803208349a5000568806c346a2000044ba4b800c20808bfd00ca64800a080068571d600803c561018001a0800a7f2e2a4c803601fef80010081c1ad001458800e0435ac002a5a08980052080a355000a7480980203bc005a5911100286081c83d00099c8062be9000057a080075195a45c80b408072cd0134ac800e0800f670016e88006059d4400040802e1901992c8062089d24100007080469780b400420800a8b00162080022b161400163beef0000892f4a000820d61dc002a080019108001cd0979f9003e083ecc001c032304001e0c3b58001a081f9510010e480240801feb033574800602ebd000a0080103f009ab081b20808ba30007cc814408f66c00480d8a54001c077ea40272027ce8001c86598003b608015c500a81c804608002f91ddb5880660801dc501806c8042,
  0x80118d0e208080500814ad30006a08016b4d11c00308c1abc0032240d300210080d523004970806c0aba4cd00000881f68b66a40012d03d2800740c3100009a1145c40024d6551c007808176710003b481ac02050403f045c34c00040801bf700336c807e0800dd319f668802c08006fd53e000800a081705300264c804e6c189000d40a7398001e0801a51001bac801e01b9b0000a5b93440024084af9500003c806e450448000c031960001c080010f08001990407b900129bdabc001856736c011408010f300923480c866f86c00180d1ddc00160258c00026169de401369e13d8004e05cd3c04740800b570ea024857008002a53be6a48026032de8009009d1731000008800618914c000408002f5a4396480141ec37c002808017f30039fc804a02556800101f32d8001e0806d7b0028a48014,
  0x77207c00121954e80022670d4c002608007bb009bc88090080405d000628801e080006102f98c81d408006113bce9c82fe069738000c080080f005640804a082c0d50002548010038c34000208022e1001d7880580808041017598808c02ef4000640800a138da9c8801408001cf0800293022791000c1796f800643ca950005046b910004608060bb01409480440800bdd0887848040099654000e03b32000780801169034f70802e0801381344334805408002e300f93c801808003976341ac8042080a1530001c880920800d85001814877a0800a490018e080901a83c00034080a24700484880440804c4b01e43080ac41ef6800380f5c08001c0800e1d172dd0802a0800097080040f03c655001e5265c0003c08002696e8ea8800805036800b808461800020435c400c4730a64000208007d300258880780206a8002e0f7d04001e12e610000c0801349078078800c,
  0x800cb5794ac0800614a2940008080227300bcbc800a1e97b000660800a8101ca3480300806629004b9c800608014b700b808808a020a0c005001ea9c00580804ed703b934802a080048107e7e0800c108468003808006650752d8805a0801183011b0c80b20804193007380807e08c56cb000054800608000a33b46d8809e0801e4f09551c80400bbe84003206f2c80016cb49fc00ceb1d4b000040803ee703805880360854af9000264801e443b20002408726a10000a8802c041cc0005e0801c2b00c804804408004e11b360481903829bc006c1c548c006e0800dab003cb88024080243d00d42080280800a39bd339080f6057bac00080be93400040802ec100ecac803c08018eb038fdc8002be6b10005e05c3ac003c0807d77005fc480b603539000280a33e0003c0807a15000258808a02223c03187d562c020608023530c1d7880220802b9700393c8044,
  0x802ecd01ae6c8006081e60b0002008064082c89100010880c008024df02c358815e01f1bc008a0b38d8002a08003ad09275c800a0800083080015b02b981002a021f6c002008120d300055c802808099470017dc807801d73c00065f8b60000c0989880002c95ad4004e083be33000068821c06fc1002f80801d750009c08080080059900334080e8b3bef00030308a900012080521900c834804a0821b4b000ab88010080069d007998800c0800a93a1a7208026083dbc50000ac800a1e75c00036080128f00ad04803e0df678002208005d1015e04800c080386503080480b4c9ed84000e06c66801f809bb78015604a9fc0174080332b0030ec816e080358103689881260808d5f00874c83cc03b12c002e08001bb00aed8801224af44003e070288001608022850c9fb4801208003cb8f8d88800c080204d014f70800808001eb08006cd007e410034d80558000620841c0006,
  0x229104009603cf3000de2cd2940068068f2c000c01fa2c0034080235300087c80141c8b54007008042530042b4801808063ef0002f480aa7b0b98002805e4b800e0080434f019a9881d408011f500a96080783d4690007008001a3c2661080503a441001188aa14000c008040b10009c081640c0c3801da51ad6c001208101c90000e0801c0807beb0003488026080033d0174048004080341900063c81321272f0002c082ab510006c880100800abd0051d881b0c77388000c08374950000c0801201c0d40026080491f0237508006cd7984003a260550003202d3bc02080800359523e8480f2455dc8002408002e33d4f50802808000a308000fb25ab21002a110c94001e08000d302ddb0804808000b30afd4080180f1350025a54577c039c0241dc01480801b3117badc804492ae8c002a3a2fe80094046b900002,
  0x80102b0027dc80360805c39016930801c28cff8000e0305b4002208d4e8d000018814008007db0e7f888022080017b03f5c48030080059902b14c800c08006f70074c480320801c8b003718809c34040000400801bd900f180805a03527400300800371080055100b1e5000e049b70012605d93401a45db00c0070084c7a100012c8020376e7c00280461dc004808019810c723c80242b500c004e08004fd0031c8805a0801cf3040df4805c0b7b24001c051dbc00540abbbbd00000c8030080094d065bbc80d20806139000528853c118c30000c01bc68001c097a40000e0809cd9009c34802208002e300522080140832a770000f8800a0802b8d0010ec809c91398c006208004490064d88048080510d00b3f880100801e4f00ccd8800e43205c001c031af4000c0253a4004208015050191b880a20800c5f12471c8026080149f3476c8801e306e84001e3bee800052,
  0x8000e32440e880460800989002d9c842eb83010008808000ad175d4080c60893bb9000084801a89ab80016208004558a9a4c80460803259031c50802a0800b510289ec800ebe36400012080696500149c806a0817e97000138805474682000060294e4002008001151cd98c805808000ad07950c807a08000610ba590805a086373f00006480a20800e17023ff8803a080010d19f6a480660a73b80006080d15d00273c803808008831bc2bc801e08016132cd640812ab5b4440548bc3d0400100808d85000b7c808008022b7005f5480b408037d500112c80644e7d7c001e090da7f00003080180800ceb3862e080480800bb70f4710801808052eb007e60807280deac00120801421006888801808002691a27b880180813559000198803c0800bcf002a00801e5cb9d4002aa92bd00080084130005e0802a97000ad4802a06b22000441a9cc800460801f4b0019bc80305eade4000208004270039988006,
  0x8008bf79c950802a0801693001584806c1c20fc004808001331fae448042080010d138990802603577c01da07bf50003408007c39f42d8801a081b6d1000104805417743c003a1fbbb800385af69800060809665000584802808008f59267cc801808082f90068ac805a1535b80006080152902c244800608013ff061e90805c2982080066080066500647c809608029a7001060800408045a3007248802a529cd4003208000c79485e0801202c69c02d60c8e3000d00808c0b0018908030378930012e72e284040254b750000a08d2c400aed07c40004e08196610006cc80120815893000a8080560651d4008a0800133080020b010841009c08047710088a8801608002b3221a3c802608017b902a7908018080411500052080b2419a24002a023b0800244601a000c208012370013648006080118d0a4030806ad462ec00240813895001914801e01baf800e0,
  0x800d1f0109f080520800565035454808c0836679000094801608002dd007e48801e032fac00a84b741c00062cd750001e05466c003c08023c5057c8480425519580060080035b0045d880722cd45c001233c15000242eb7f800a4080007f01d18080840a2aac100000880ba0db5ec01261ed378059a080109309fc5c801608000ad08001190d7d49403c080060702ec20801223103c0086080094f05a7908006080a2890001fc80c413ad240018080023301ef2480840d4814000842b234002808154b50001448066080193105cc888012080732b000324802a219e40000c0806ca1000a38805a0f6954001e08001cd01e3d88024080100f006330802008016d303e030812c021bd800b808b725d00004880320801c45004e8c80040d96140018100001faadb7c800232bee800100866e15000078801808022e501ba98803825799800d0084931f00013882960802f83002b3483d6,
  0x2e22c0054080363700edac8012c59c480064080067f160260803008001cf05fe808024080041b026f888024080031d08b0b080300804c57002cd0800c01cae8001e0800b29001cd4800c5ab9f40008080cd9f000bcc807c1ccb6c004e02478000480ee95000300826fc300009080c608000950b7084802a080dc9d0028b0802a08004552bef2480501051ac006408008210e62a480060633a8003e0a23d4002404939403f63bcf080010080316d00e4d8803c080085f0b706080560ac5dc005e0800cb5009b88802a0800107011bd4800c06cfe40006080015b0168c08050080178d001b2080220801df90df19480a21816c800e40801f510db030800805104002be438f5c01e601a0c800100801c81000fd880127e8c4c0080551edc001608005fb04dda8800820a4180004351870003008062170007b0801a73f16c000a563988005c,
  0xc8dcfc00686698840028093241b00000c801e080064da48890809208ff41900004c81ae083cabd000090801a0800511005a8c801c0e27c4005a0bb6b0007202ddbc018e0800a6f1d8850807c281b380366080940100113480420818da500106881220522ec001c080011900ebd48024bb947c00260529e8003c2607800028032f700012080105100c77480320860fb5000118805a02af1c002a08089ff0094a0800a0afdf4001a0dab58001009f2e4b000018802c0800f4d0029608006080b85500038c807e0589a8003402f1f0006008000b50800209015511001e08001330f64d480660800043080004f139549001408002f902828080b808edd0004205a21c000c080645d0002dc8024736f8c000e2bc3d0004e69759400960800ce300890880fc0404b0001e0801d6900103c84683328f40078080006105210c83cc08012710035cc800a0801241008c88801a,
  0xb0178001a08004b103b5b480060800abd037dc8802208028d50044dc801a08000bf0a7ae080220a2b39b00000c80fe08000ad7580e0813c080292102a2e881be0801183003814801208012fd006b68800a024abc004e0afde8002c080019100fb00802208401a70005ac8092042d480030076bc8003a080030500d1c480200800b293bd874800a0f3f900038102a00003c0871c7b00009880180f20d8004e080283d088c8482740254c4000e1ba0e800520812143001f1480540801387000ffc8048080035f01fcd480d4082853d00007481a2abc1b000aa15cc6404560830e27000190803a08022870d4d84800608033a107be10801a0802353000cbc80160821229000090805a99b784000202d0080022080015b080035500c93d00144ed4ec0036537e800012033b44006c0802531001bac8004ca314c000608373db00057080d808003ad4cf8c0804e08002cf0129fc81040921dcf00003480e8,
  0x668580156080224f00696c80240854f7100003c822a28fc9001a81aade00336080e1830001a4805a13e0c00008382df00018063d00001001a0a0001408005c90179d8802a589ef400160814add001758804807a2f80014080080f005d80800608000e901048c815603eba80246080f35900038c80a86cf88c002e08001a508007db009691004282f464001e081e7790003f08018083267d000060802c084798d00006880d802f368000c08009a904ad80805e08074ab00608480b49e61e4018e8e5740006003c98002ca01a0d40058080004f328f5c802a08035770610c8803e10027c001c080036d00bb7480240886bed00006c802408020ff02ebb4802c08006fb0025f4803c080654b004a8c800a047340003cbe708800060809535000b6481680806b2d001104818c0800139012da4801409607cb0000148054080e6e3000784803a061fb0037a08005030593248082,
  0x80280709da1c804401d99c0054080946900280c80f6080c14900017083043ed618001808000ad01b7688026080014b02e87c80a615bac0005aac43f4002a09fdf800260741a4000c0802fe7005ce48016083d4b10000d8801a440644006408056f302c694803e08000e503985080640800a750182b8800e082204b00050c801c7f590c00aa08003cb2f61408048080de4d0003b0844808008bd7ae8608026580934003608004eb003de880ac08c6be10000308186101cac026608000e50768c8804c08001cf1af760803808017a5000b9080182b648000403e250000200800c110e2f40805808ae8c3000090807a121bdc003a1add6800360800eb10245c4801208012470b146880024a20b4000a39fc00002407540800140f6070002e14baac0026c889b8002a0600ec00962ef7c8004e09c104006c09473c002a090021d0000208154,
  0x23395000f0030ad000280805507019c20801e2444dc00180270b40044100003535b90c8018208d3c01da08017e10847b880a201b634008e080028ddaf448801282a85c0050080038b010c8480040800bcf52656c8008080a79300106481de081604f0020d08066080428902328c805a08005adbb47f0801e08001610800335048145001434604c00100d3e0c00961e8d60032a08000c72986ec802008c6e27000064816608001cd02e8c0800c1520e80018022f6800500e34380060080040905fe88801245719c017401ea640064080085905fab4809808013d90020fc811a1f56e000e204a75400022107d800d00f52f8004a080649300263c808808000b503267c803c284c04008608001df0845f0802892a30000440805aef002a888016080092500744c80720800a3d06e38880ba0803fbf000d2c83600801d7104abec804a080038b004660801608063c50050048024,
  0x8008dd0039a8804e0276e4004a081fe3d000d58803a0802029002724803c080064703e88c8086080269b022f9080460800935029db4805408003713bac8481c4080cb17000154804e08eb3800160720240054705744001208003b9003ea0806603d764000e080332b0160d880d60212f40048080720700597c82ae083600d0000a0828e084128b00004c803611945800100800649004188807208080f5001e6c80480801733001a7c81220800611007300806621f10c000c06332c009a080065304b288800c08013f9000e1080120800035080008b0e7bdd006e08017c9007010801608001150b87f4808005d6d4000a080259f02fc70808608024d7001024807608002590099488014081650500235080ac1800017399af8802a080064d004aac8116061f28010c0800869026e80800e084f07f0000bc813015495c00420803b03002b80835c01e2d800224fb2f40078085d33500014480601b305400720369300050,
  0x31b4d400261bb4f8009608008ef905984800a635e980018078018001208001a517547c808a08001153e2290804e08b082700006c809c080315d078714801802e4f4012809c154007208000d308007d301304900d808015cd1614e8814a08121210009f48006108e98004e47896c000a0802b33016e48800658e93c005004fc240012080062b06f3288058080003b03c8e88030081798300019880c22a760c001e082905d00012880de0ca73c0010563f4c0008ce9f0c017208006d908008ad002779000207a42c026411539c03900802a550646fc80040d4c940024080023b080063d00a3750092a6349800e807ccc8002008677ad0000388010,
]

theorem S0 : RSFrame.seg 52065225000000 52065225996742 0x410400000114500114044154145000455450014515104105114451151515415544515155505155554555555511455554514515105554144551554505154554554555514514154554515515555514515554515555554554515515515554555514514555514555555515514554555555504554554555544515455515515555515555554515555515555555555555555555554555515555555555555554515555555515555545555155555555515555555555555555555515555555155554555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065224991808 0x0 D0 7632 = true := by decide +kernel

theorem F : RSFrame.finOK 52065225000000 52065226000000 52065225996742 0x410400000114500114044154145000455450014515104105114451151515415544515155505155554555555511455554514515105554144551554505154554554555514514154554515515555514515554515555554554515515515554555514514555514555555515514554555555504554554555544515455515515555515555554515555515555555555555555555554555515555555555555554515555555515555545555155555555515555555555555555555515555555155554555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065225 * 1000000 ≤ n → n < 52065226 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065225000000 52065224991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065225 <= b) (hhi : b < 52065226) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065225 52065226 RSData.cov b hb hlo hhi
