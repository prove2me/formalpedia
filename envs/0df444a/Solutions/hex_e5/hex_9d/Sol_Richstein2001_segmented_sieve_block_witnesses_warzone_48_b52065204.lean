-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065204
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:46.430479+00:00
-- url     : https://prove2.me/submissions/b0ef4447-048c-49be-827d-481c51fdbd02

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065204. Every even n in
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
  0x28f20003c08006bb02d8288032080158f0078a4802a4018700012bf1bec0006831c4000e21000067946efc8008415d2400229757f8006e080c06d00059c800a0837957000678802608012fd013b1480180b1c1c0028080083f05c64c802c080016101c5ec80400afbe4000c08352df0000e48024085698f00012c805a0805585007f808030100010102826080ea08010f137ab5c818e04d5d0050a08002570431848106089c7c3000030818267bb5400720800e750020d88012080038b02132c801808070c7014614801222dc30002e08011c31b404480360800e3b002dd8801e03d224001e080020900d2308012604bcc003c1cd964001e0806bdb0027d8800808004ff0a5e78802408000c70ac7c0801008021fb091aa0800233ca040030080032901a824800405eb9c0012080036d0046b0807e8ff544001e0800107115f38803e3f26cc002808036bb0007bc803004a514161a,
  0x84fc55000044800c086b99b00007c801e0802eb70025f0801808000ad01d26080040800067059658806c08011052bc8c08030080008b1c8f60800c08009552b1cb8809608006474f7ff48012080de77000678805c0802eeb001cc0803c08008bd08fbd880520800de708fc7c80060801093004ae8803e0e3404002a230378001c113550002c3a3738001030c078012604325401620886c17000048805401a2e0059408015c50034088068080c3650004a8804c0800053053d90802a0ceb74005c28db9400f42977a4000e1588400042282f7c005a084036f0000e8800606f604000415a23c0042c374d0000808008f5019b20803c0817b930000988024acda20000c49ffe800541dcf2000360800ab50b0a94800a029e200024be52280050080793900899880220f7adc00a463ab7c00d0080007f059b8c806691998000020800239223de486ee,
  0x8a5e4003611b58001b41abd8801be094f3c006a08119e7000d9880e00757780006d7ed6c00120808ecf002b888088a4dd9800bc081d9ef000650804e62dfa400220801f51008370801808003df08005a70054c1000e08eca3700002c80300800a930098bc802236af80011c0807e470002d8801024d4880036080737f005cdc800608010910bffd0800608010c900477c801208003a9008580807e58818c02060805c0900a828826208002812814fc810a01a2a00114080574d000728802238000039e8684803208005cf54b770804608045a302dd2c810e08069430141d8825257738c001a2dea50001008003b90160b080240801b410090d8800e0372d400120838d73000188802e0732b4002a0803029000e888018080959f009b88800e080ddf50001dc800c01d86c001c0955cbf00002480480802383008ebc804a083c421000098824045e188048008000e908000fb10c7f900d215ce240078,
  0x2df0b4004a2849300046531aa4004403464c010208001e70098f881f20e7d54006414c7e4000c086d4d700003c800c524f64003e0921e000880803d97004650800e08cee40010080128f1c89b4809608077f9000438800e0800d1303a10c8004074b5c00205c4dc4000c080399100e464802a116f18003a7a9e74013e08044c90037c8806e027cf4000401b9b4008c0b1e2404541b58d400020800b150018408474105bc800120802c570010648010d40244001a080010d00eea0804e080f30b0018dc80120800d3d0f1720800408001c109a0c880382e5ec80016093781b00002480388740cc000c082e61f0000dc801c9e6e2c003c0816d3500039c805a129c30002408002e701d3e880c60801bef000aa4806c0805b49000a1481e802af4c016c0808c9f00026480b62941d0000a02af240038020a940030,
  0xdbe408003a0803a0300068480ba0805da900585080060801db30a81ec80a8080016701161c8086099d880028080abf1000378803e1d6e9400060800cbb1edcf08058080adf5000360803614e26c006c080013d00bff48188056584053e0800727002bb080080800065080021d0c9801001608218b10000fc804295ce5000300800bcb008b508078080094d8ece0080cc5999b80038077c98003616c34c001202a008006c0801cb5025c708016082edff00012c806c08017a5001d7c81fe865c5000368f38bc00120800c9d8b0b0080180801085003ab0804a080c101007c948006080159700c130801801fc00001e01a44c0048b0b6fc0084d61fa4001607c200000605ee84005c0bffbc5000004801208001613da068804008cc0e90000188044080b1e500323080fa080036d35aedc803e07c9a0000a33836401f20837ad1000138848e0802795067c34802a0802a1d000578800a,
  0x10d940002c08003cb29bbf880066e62dc00400810a2d00024c802a0e85a80044928e80011e05b7f40086282ad800fcb4ba4001ea080c4d300594c822a080860f00063880dcb45d600026080669500025c80a00862bed0001d48014080428500065c805a08128890000e880940801f01001770802c080050300d29880280800bb900187880620801c3301687480060b41f5d000008804208116450004cc801e5f3fd800a0080024b0f3d3880240801bf71974908026082a57700031c8022058080009c574e4800d424a9a002a60ecdd40010080121f00599480540804c0f00039c802c0333ac002e0ec088000e01bc14001c08134290007bc80ae036c480012080051b00552c81a0319cc403a804bd6c00100801d6902e4dc806208038dd00bf5080285538c00006be5eac009608001c908001eb00b0e9000808155890001588024042bf00052968c6400aa,
  0x800a7f003f3c801857be2c001e08012970aecf0808408032b30172f880f808132b5001d488058af1ec800080800eed028c18805449e6d0006c1b78f8004803fa8800be0a6027900000c80ce08004fd014530800a65ba64001abde3980004080015d0ae3c0800c0800b0301222880cc1987b000322838ac003608143450005c08022080074b0023f480c60800a9f0cd41080d22eb3b40350080011508003550255f5002a258f28009a3eb4dc003613ffc8006008039cd03b328801e0866ef50001bc804e0803d4300fc6080d80803ebf011b5080f0083c90d0003f0803872cca000040802875001f088006080201d125a548006159f00000e080139322d53480be0c9f78002c1ceb50004008013870045f0806008a65d3000030805008078950046708006080085304b22c806c08069c10002ec800a384ee8001e03ee5c005608013c3000c50805e1ed08c001a3395200010,
  0x8734450000848012077190001a080b1f500388c80d60801393277170801a0800641058f3c833a8b4298015c08005c901f6b0802633f2d40054795fd4004c08006fd2a141c804a08000e908001370250f100be083aed100005481b62d505800500801c8d0657c8800c17eed0007868c420001c146cb80038080ce4d00027880280801ab119ab38801a0801b23003a7c801ecc5ba80024080ab0500631080660617540042082e97b000760802486b1f800040801d350a1d30800208004b10030d48022080095f0318488092080022d028ba4817e080028d16cab880023d8634008a31f810007e06a97c00ca080e7890029408134082faef00005880de0609dc004018c294020c092344038809a17c000608013370143288006082550b00023480680831147000a048016a154a0002046ba60001c33970800120606b4005008007e10020ec80420916b910000208022,
  0x80048b006f84805a0800665018f18801e080074f0bc1fc8006068c400030080c5ef000720802a0800c738211e4804e1f8a50002c0807f15000f08802408eb8fd000010815a041a9c0122721be8007ca6c4a0004a337edc00300801c8b004c7c84a409b2640168080267b004814804208007092f79b0800a08065110071c480120809a5500028880aa037c5400e8a2d0ec0012030ab0003008002837bc870801e080344506839480145c4734004639cd8000962c1ce4004e083e8d30004988038080041b0085a8801008017b918ea48801e11fcc40086041ce0016e105b6c00aebc98b8000410f26000060800fa70b5f1480725c5590005a081f73f0001bc800608043270060f08018158ac0002a0e16cc005a213888002c081c8bf001c60805e0b352c00489979ec005c081be400d80a74d4006a59de8800d2,
  0x66108005c080030104588080a00198c000020e64ac002808000c506eb74805a023088007e0831d8d000144800c691554001208017f5018900805a092fa8d00000c803c144c8400920801da70c52708076080014b0218ac833c392574020a2173f801b003f468000e0801835254044801e0804b6d008680802808000b3049a10801e14b7f4001a080019901c640809008020330699e080280800293007d10801a080008b053224800a08002bd0a34e880080ad4b89000008808a080050301c96c809ad2f330004208005cb0970a48068080c91f0010e4805a08085d50052b880ba0820ac70008fc803a0e7840007808005ab0805b0800e0806fe9000ae480301e1414018408002f90080f481a601db00005408016ed00f54882ee08c720500002c8072080384b000ad8814a0806bdb00dccc800a1c6ad0007a01d9fc0160080419300c294807adbd07800180a8bd31000008802a36167c0004,
  0x800a9719c2e4807e080337900502880900800b8d00217880d880c3e80480019e4801b60800e09060144801e080015d00ef10806210a9740028080e29d0009848042023298002637dbf400880d06a4003208024290674188018080050334fe9880780b8fe80006080022d55f9f48046080074f099d80802408437350001f88026568b2c0096145240000c080009d7a85888024080058f0262a080640800259026598804a080300d08c4bc80400805fc5001794800e08032cb05298880a2bff674021a08000c1080040f0427b10038080055700448080902a5ae001e670e65c0246205378031803452800481635b8000ac490d400922053f000b2551f1c00180820ec900020480020800d1f09a058801028fa2800300834d83000048800c08001610277e080320807bef00107c800403f6cc0042031fb0001e080397d0249b4801e03b358010e08010bb0245f48012,
  0x80042500f6a882ba08030df00bb9c804608230750004f880501f9d68002a940d8400c455a49c002a0801ae3013458806033f9a8008c5c74d0001e0800b150b31a480160818827001f6880300800d3f00a4e88002080b82d00071c801e233188003c07ee5000287aec20002c0808ee700a928802e653c04003208023d5028f78801c08026d50150f0805a0800c319849e480a208486ef000438802a026904005c1bab4c00a81008a4008a0803a63010fb88552283bbc001208008230604a080be08001fd01bf6c800c080009d01c044804e02fdf000180804285000fc081220800b23883abc801e08003c71f8940801c091449d00001880380259d800240800dc90f45708004080030500547880842800003590ec08026080358d010d148004086e3ab000084807e08a974b000030800e5a649c0010080084100c30c800608034bb001cc8803c08043e700ce10805608001a30509ec801806f2440028,
  0x8001a30464f481080422dc011408000b5080013d01a8bd002c08035bd000e0c80820804e05003f18805601e74c000c0c2524000a41ab400048080009703a7d0808a080006502970c803c0812e8700047481040803161004844804e088c71300010080060800a636dc8d4804608008830193c88054080010706dd4080025e5524001e080006d042b80810e02af94042608001c17f142881b008081a7000968801e080943f00a844803608004ff2b975080fc0801697010798809a080446f03d17c80180c9b4c0078080224b000f5480540f4be4001e0803979001b608042025adc00860807f7900e170801e06c7fc00280805f1101f0bc809ea89878002208001eb00fa7480060804e0b000bb8800c0803edb0022e0804e0803bd100981c8002345880006c0815a21000898800a0849e250000b4804e0800be10036a8805a04b63c002c0800aa94d747c801ea252d00052088e4230000fc824201bda8029e08018fd00324c811a,
  0x74bc8004e1f6a4c00420ac1280036080076177f07c818e155d10001208000f108a56c807208538730000588016054b94002cbe3eac002a7cae7000fc08117ad0000f8816e0af6e4012408008bfad77448002434e1001de08003f50040ec808a022c80005a08001f30089dc8092080028308008dd0079e90094080028d197e80801a080335f0019f48070056bbc005a080017b01a29881e002f5f800200218c8004214fdec003cc97a8c005e0800ce5017a0080bc0961180094080018d963ae081380800083119130800c0800a814cde688062080013901e71c801c080152524fbac803608248e1000150800c08047a501486880863f00bc002408149cf00055c804cd08cfc0044d9732400d20800a8b3652c08304080194900403882480800557049bf880360811fed0000c4801eae50000010c029a0001418d5280012024f64010286911000b2,
  0x804c93007e9883960fa0dc002844604c00300802ec300159c805a0e7c18001808001fd03c858805a0c24cc000608001cf076848800e1ad3f4000a0800a7f00166880201012b8001049a3b8005a0804d6b0143ac800e033f5800280e302800186ce718004a07ebcc003408045f7022c5c8008d768b400a00800347249894c0300800fe95e8684802a08001514f222880085ead08001c426fc0000c6cbda800720803e330098dc801203126000480803b9f003d50800e315e4400ca08001df08005270135610030080154300ae00802c023218000a08001af08003a101250500020800623129f50800408bb63f000048803e03d96400400808413001bb48024080095901988482f008022250643b48138080a00d000d0483782cf5f4000a0804e950277b0804208021f50236c4802c01a924000c06d634001005777400484d35740026ac0d000004,
  0x82061d0008b480460800fb500706880a20800e8700ce7c813a03e0200280080092b010920802c16fbc800420803be1000b24803a08144e90001508006056bd4002008000e505c8dc802a0801079000fd0803a1c131c03fe0ab9800240050800000408233830002e8801a13e83c000c08001d30154b480585a4134002a08006f730e6e8808c080ad81009bf080280813dc90012c0800e082090300028c801008ea80900003c80089d9bd40070080079d011cc480722cffd0004a6c9f5c000c478a74000a0379b00036080438b0013a4803c11331c00a808060bf010584810e08496000260800bcb379de4803a080571f00f2a0800e9f6574001008022910110dc80a42f081c0034080010f080055701182d0018083bc690001ec81822b27c000b8139170004a039afc0016080009501e6f080c80cfe80007626985c01ca70d0000300080b39300020080cc,
  0x1013480004088ec00012021f0c004821d6740050081784b0004fc8028035a3c000247fb2800900800af300fe1880640824ead000210800608013ff00bc4c803c080115f3ae45c80ea080095f081798817603430400a64f3e6000181bed30000c080130d1578d8803008008dd106638805608002a500b1c48016080025f0826e0803e0800611006184801604dce80038b46568000a08002d70209f484620f2d9002fa0807bd30069e480080b5264000c0800025144f14803c25d8c4001e09a040b000020803606343c000608140210003588042080668b0098e4804e2c12180130080116f0fc6a88024545be0000c0800bc30017e8800213424c00e208001f300bdc080321f4b0c00040800a3900dcd4801a2831e0003c084289b00009880100800ab50a8eb8806c02a690001a08609d90000f4800601b91000e2052314001408048f700337c8030,
  0x802f4006c0800ed10014e4800c081eb7500048480100443040044035594002a07d488005a03df0400223103e000380218900090bac190004637ad6c0014082306b0000f4800a114f78002626ba2c007601a310002601aaac000c08330af000884802208000ef080028d0b14090014cdbb000004b9b75800500c8d08003c0800a13004520806634619c004e080028700ad188010c7afe8001e766e3c0062080042522e8a8801c08001cf06e82080027362c4012401fddc01da080004303a92084200559e0028ab2f2940010080153d16a454802cd0c0e40010080020b1f0b6c800c13b54c00020804ffd0064a8806c080059f7f04c0805805799000a408001c9080085d007f19001208889a9000034808a08001150e96b0801825b4a00004080009d0418c88036c0cb9400148e2b24002e08000c70575e88050,
  0x80787700443c803a08018d90309c0802005530000240809247004268802204791c003c080bbc90005ac8012080179524eb38809c080030506aaa0807208372d700024c807414ffcc032e08006df00a63880507ef328008e0800c2f171a2c8060081aaf70010a48078080478301136484760362200006d67564008e08051970025f8803cc05580002c0800b2d003628801802a8180004080d21700045080382bdd8000060cca1c003a080b58d00090080aa43c9c4003008562400660800d8762a680803493e6880012cc65f401fe080d7d10003a88174a1433000307b9bd00020080187f035ff0802408004c1015658800a08002ab4bc8dc80c6043ea802820800cb9002a6c821604ab980126b7b85c00020800a9900359880340801981003ea0806235b2f40030080013903061c801e02d440000603141400120854dc3000070802a081714d0000c4803c,
  0x1bf30009008004070172b080060801ead0017ac8008080062b01d38c8034080162501acac8018080c133002c9480380800d3d37f7bc845602224000040802285042eb8800608012bf01c05c80900aa5b9700000c806008032b30701348062022e08009624716c0078347924001e080082348f950808808027c5001920804e69c624001e39da88001e08bb84001268d648003e080028386bad4804608001374aa72080780d4bb00042080bb5b00174c800c08127d3000294805c03c394004cdb75b4001e0800595023a48800632223c00263de0b0002e0805bf302102480060805f33005868803c038a3000260ccadc004e08043270003e880de3b10740016058bc000060800089080013363ad9500500800fad04c41481ea0800c95004ec0826a03020402ea080388f0115d8813e2b9dbc00100a629f900000c8002080114700ce18811808003b94e5c28802008178d50002c8802a,
  0x805c4d00f2ac803005f19c00309f1cbc001808008ad02f52c809008043af000f84807408059030022ac80a6080594b00043880200e3c4802760337dc02b02c5254013e0803bb70349508072080025136a41c8008bf2ffc005e5111a0005409e8f8001408051d300197080100806139001e3080062356a40020137a74007612ef5800cc0800a8bd31460805608000e561a13480785638940052327ea0000208000a310a30c836a01ccf8003c08016cf002a90800e080f02b0006bc802a0908827000020807220c5e400480801acf1dd6ac805a081301900327880360afbdc05642363b400607eca0c00280800a9f2c0c0480120800fa70c41108054080010f080025704f609001e0801d6900b55c80149ef4ec00061d67380006080dc9300083c8004080065b00aaf4802008200ef0001048016036918001e080181308f2a4805a02fd480032080132d000d3c803a,
  0x2e4238020a3691ec00024c3070047208001df036f9c804e080038b05cf10802008001a5009dd0801602eac4001e028f980002080569b0082ac80180802d3b00e93c80cc2eb61c009626a59000422b4d74001e82d690011e080094f013794801a7d294000540803f5f0004488022081c6130000848056080a3090045b8800449c620004a0800481015b3c80280368640002d65ff8002e0800eb101a874801208000ad06a99880020814c5f00024480ea0801c7316646084b605a44c00040800175014ea4802c02c02c003c080bc410016ac800a18fbe8000c0801181009150801e03a9bc00300650c4003c3273e40042248868005a153c6c015802930c0048296d8c001e0801d1b000848800a08006d903d98c804a0c5e0001c2080e76100205481023f3f58000a08000ad06696c8012096b4000121ac8d40060,
  0xd7b990001e02f3e4002e0801e890010f8801813e3d8006e084413b0004f480160db2a000140800edb18ee1880580801c13002b08801e086be9700009c80480829b5b0000cc800608022a3006db0800246a074003c0812afd0002ec80882fc8d40036aee988001e08000ad08001b7079975002a0801e6d07c66880540c9780006611f634004e11b6c8008c080065b042a0083ba022f3c00a026f13c010a8bc49801f6080004f040074802a0347b8003004a9e8001e06398400c20f10d8018c08000ef013240803c08003f5005758801c08001c9024ed0803801cba0003a08007ed0020048062044cc8001604ef9c00060858f7b0002108036032f1c004e08000a708001cf0fc559000e0b47cc00240802149001234800a08622850000f080440ad5180022080d265000144804e030318005a08003370113dc813408009fd00cc5c804c2ed7240036,
  0x80015b0d8928843208013f334b4b4803a08008f923ead080420683dc001a309898001216e13c001c08003010bca0c8012080c0bb0020b880420801d6301cadc8026080b03f0008688024080462500e320802203de6c007808057c501ad6c8030081d785000a14808c080119b1d91748064082cf750001a4800cb642c4004808310c00300a4e8c00320801609000c408082b7fbac007e080010f75d5c081760800fa300326c8118080263b0023c481dc08009a9003544839a8d79f8004808001193d8be8803c52c77000020fa90c00046c89c40066bb3fc800020831fbd00005c804e57ff08007008002b301324880420805b0100b2ec80421432b0004408028c1000ab880660802fab00054480720814c65000cc8806008063b300b7288064080051100321080383c3160003c7e58d8001208016451cf97c8582080480100fd0082b2bcf4f400065ed750002e10c1c40002,
  0x80062b00608480064f73a00036023364007a08181a9000140803a07effc000c136f1400083b2ec4002402903c00042b7ff4005c06854c0048052f34003a08008bf070ff8804a2a8954000a0807c49001b90804208020c301c23c8002a18558001e023d7404f60800b65001d40809e0800ae737549c803014b6cc004608003a1017298803e08003b329291c803a080002f0b24b88186092b79b00000c829a10e0a80014080a1350002c0803a080016f017cf480440804a8700b75c80480817a7d00086c801e080092300249880700808465013848803c7633200044080032b061988804205c9b400225e7a300020080486d00f890803a9f99840002080002b595298815a089917300003c801e37a5c80012093901500000c801ea86918002c0800b116c4b50807e08052b100703c802a06806000fc1c647800420ea4cc00a208057af000e60830c,
  0x80127d0072d880360800cf1207a44801408031a90005a4809c103e5c005a0ea808005404ca00007662e8fc0030080a75700cb3486cc08021e5004344806c427ac4002a0b4870004a0804c1b0170ec8018109cf400340834ff90003fc8054085cb8b0001d481fe080008b04e360801408621ef000058809601e124000608014bd2416c08028080028100d4d0801e08005e706156c8018080067906f3fc80440801999005aac800c0d85bc00360356680022080854f003a44802008115d900154c80242390ec00220809b630019f8800e02d79c000a37708800d40800151080018d03ad9100a80800fd9021dc080060b7156100000480423b1410001808b4000058080003b0407108014080efad0004e8809c080010f40283087c60acebcd00000c808c1c1d8c00405be9e4002606f680003008e66000485465f00028080011b13b3c0803c08e4b800120800713004314803c,
  0x80016f15a0c880500813ecb0000f8803408002e3005cd080302c70f00006142a7c00060802627001428802a08002f501ac64801202f94000260804cfd00109480160801b2f0c118880e03168b8003a59ca0c003e080241700c3b8804608003018c6eec805a097e4800960405fc003608079a300e940830823c950003a080147100a644809208009351ab1d88004190bf00032080137b006f1c8012022858000401cb00001e0f1944000608001190800151044a490044080023b0800337017dd10018b27600001608381a700024c806c100008909dfec809c3348e400d208017e9005e2081da4571f4032c03ca34000a080163d00e400801a0800a7501048c80220fd6c8003808000b301b6e880180802903002d08801808005a700d6e8805208002236da8bc815ed11b6800307b4678005a75c7dc000408017770085a480620810dff0002f880160802419004d04800806809c000a,
  0x2e11e800460803c4f0015548020080102508c02c80c608008330051e080a20800827003704803a0a3ae800780b65f800021dc50c00060a68c800280ee3f8007804789800420805e2700222c804a023ed0000408025cd0406f8807a67fde4005e08000ef08002f903ab49023c080003b0c4ae080dc080011b0272b88464080114700f9a0800a0801ab100e9f480505839c4004001da3c00480801ef7039d14801208004fd033e5880322df9dc00180805fa100a5448042080472f007ca0802e08153e300024c815c7f9efc0006956700002408caf5b00001880607e06a8009e05cbe4000a08001e757490880020839b4007008008c3248814801e03976800265c1b7400c60801139008e9081da02ba3c03c00bf4bc0006084292b0003b080480802fb300712082ee0800c8301014481020800f7f00440080040801a21028f3880121cfb24003c2ad62c0012,
  0xbe4c400080264f4005e4e2c4000800ad0c00040080179b06714080240800101a1083880e408009d90dccb0801850bc800062025864001808009430ba94c80460802fcf019b00802440369800180800d6939052880f60834d51000834808002da34030c080296f001844846e080157d00116880100a4c2800480802ab902a198804a0823c5f000454800a080034700a35080080801645007240802e229b0c002a08000473810308014781e280028214d28002a18f14400600804423010e2480cc080a5a7002f04809c7072ec0006080721100f6d880cc055350000208043c7000fdc802a08007516b9d28801c1000007080000d3cf0014044084f74d000098802eb0d30c0056080224f0040108054918c9800060d4d8c003a081b6cb0000d88024081d3cf00090084c208131990000cc830e080760f000220801e01d824007e08024cd01e4d8802208c0ac001a0dba10003c,
  0x1c924001808058f901557480180805e0700a6fc8042d7617000400c3390006e07a45c00160800175187998800622527c005a0800871003048819a0801f8500094c859e08005510b66b883da08062fb01132c800a0800e9b0025508008db278000240754a800420834cfd00004c801c080085f004a34802455e8dc00020419b0004052557000268f3b7c001c08004bd00e9ac8066c0c3600050080044f5c95c0802e08005cb13be1c80140801b05005b3c800c31539400400804bb5001cec8012060480002a26526c012202e8e8005a652204001c0801f91019fec801e080e6390020408030079fe000ae0800ed5005c0481160800dfd0601e8856409e7a2700001081c808002d7932a8080c40be2d8003008001671ced688012c0687c001806cccc004a08001250f28308004080f44b000a088008080055700f7a880220247ec00140740740010,
  0x193bac007e293728001608001751cb3e480e6129670004e0b841402c808001fd012da4806e080028d024d88815c353b10027c08002f5007fb882520804db10003ec8004080013d0cfe34803c048c0c0078080032b0081cc80020800aa9077d20800a1649ac00180800dcd001adc802a080026b0800607006799000808000e9016688801e0844a8b00029c8028112ddc000c0c51fc000e02274800a808140d10005d8804808003770079d880121ef4dc00700e60ac003008024cb0059ac816e08000d30148f8811a080004f07ea2c83b0080d867004ad48004267e04001e024f00000208031d501444c801208055b7000f388010080198100652880ae0a8edc00369c105000d8080016f05b14080b408009230390d8802a043c7401a408005031665fc800e0892c050000e080040802b8d02fef8803202135c00360f35c800160542c4000881bddc000608002f908004630067010006,
  0x80046900fca080581f97d0009815fdc000ac080008b08001b10644e900240836b950001e08044a41f08002a50071c005a08025ab028370802a085f1c100022c80246bc4c40022080004308005650404d100620800c1100439482e27e73280286080f7910038c4802c080245f00209c80242cc834001008b5f2100003c806e0800a7b0d2a00803c08004454365e8803c6eb6d00072138c14000408464810004a480249c8e4400300808a770003248096b4cf900032080136700426480520800a9902a2e880300800d3d022ed880560800b510095548100059f0401d60805d4f0136d0802281ee2c0054031854001e085cd950001c8808408001f72195a080a40800cb932e2c8843c08014cb1d18a080b6080019902d0c4810008084e300030c8030762f9c005401de2c003c0df7f400060d2828000e089f50f000044800c0813a4002208121430009f0800c0802203013e488044080194502da708036,
  0x5b6b8001e080436900982480460800fd1016b908054080aabf003918801402a320015408013d916cf9881ee080029500c95c81541e1e84001ec747a80024080022d00f030821e08187f70000dc816201c31000c60a34fc001608046270013f880421d5e0c00ea8b45e000240844c17000078801e552684006808107690000f4804608028d50012008018080013d00ddd080480800829002940802c6347d8005407ce40009608006fb09c31c8048d6aeac001820917c01c2080230b016810802802d180002408005291ec28880084ec0380250080023b007e1882fa25f28400560a3b98019008003f50478f881aa093ff2d00000c80448f09a4001208153b90021e8802a5d01840030080448f00256c800a6b6700002a323cc400080801a690cbb9c801e0800de5017b60801208080ff00167c808268bc9800c00aa898011c080277f04b3808030,
  0x56da140006254a1800180801da7007e78802408012c108c28080f2191f5c001c019bcc001809362770000248050080648d00103c803008005d100b014802e8ce9c8003c1c7d60000c080018dac4fb8803663198c00360800761136290802c0b44e801b628472c00ee89e410005a13565400660800035251610816802d78003e0080022d008bc0801608003f12036dc804409ee4c00ba08196f3002548800c08016d3006680801c03a0f8006e03c1c4011a297c28007c2e9440005008045110003e08022080011903d9a4800622959000120811db50019ec806c152bec004a08004cf08005ab0040c1003c080051b005f1881a24a484c0032089612d000020802a0809b2f000e14813c0802c69005b2c803e900488008208003ad36fa448066080298011601d74400480802033003eec804608061090264c08018280000765c3708036029ebc00b6,
  0x801cdc0048089abb5000064801655485001460800595010204802a0806bbd00023080640306d8005c0210d000ba036d840088080052f242f1c809e0801a6b0cc4908028c619e001640801a890b918882023bbcec018e5a4c18015c0800841bbd9c0800c08000493c88b8801c0801ef70172b0803c099e28000e25f94c006a035088001a0e750c002e08000610aed0880cc01ab2001821351b4002a199ca8001c0cdb90000c08002e7008cb8802493d950002008001f3cb3db0802808003f1265f20803cc22c9800260800b6500ce4480220815647000f488092076ec4012c09b114038a0807a5f0004488270526c5800284a5818007e02e0d40032080025735c4e8801008009c70cd4888066044904006ebbead0001c578c58001208006850625a480861cf7d800b4080038b00c4a0804c022ba80042,
  0x80010d12d9148026080ebb70020e0802208026cb09d0a4802a80ed88039e0801ac902eacc8016080cd3f00042081be0800e0900205c81300b5a1c02e40844b550002fc804814b99c00360803413002cc080243f23680022080232f00204c80541e054c000c0804109000ffc801a0800097080051502d641002208001b708007610081cd00080804c4b0068e4800c01b824001c02e25400380801807008abc800c085c0db0000dc800a080010f1b3f0080680803307066430802208148e700015c808408005bf009ccc806201c8a000f47f72f8003c080046312c9c080b0024b20017e0802ec10008ac82ca0800c77001dd0836c01dda8000808188a5001c88803631ed6c002a08013c30281d88022082166d0002c480200837a9900008c800c2bf654004e080564d000b9080583e3c40001e7f5fcc003e080110b1874c880480641d8006008002a1955738800c24eaa00004100128004a0ba4743000004803c,
  0x8003a100854c800402148c0054775374001208077210004b0802a08019b1034eb4800808000a3015f2c80040806ffd00d73480363af3c800d40885bcb000050801cb7f3a8001a18ee24006c04c3fc00068b4420002e0807597012a2c803610000e5061ea88054080108507b030800c0825b31000108801a080050900cbfc801839bedc002207eb10007a080489b007c4c802a0367a80010080022308002ab0153490068ae6ad8001c08064850052808078080003b1c5390803008039ef000cf082e40216280522080224f0041d481c00801223003bc4800802599400160e8e1800685827d800100800c6d0064c8800e08002ef0f13e480580809fdf00126c8044bf60e400340801e1700093c802001bcd4001c18113400120809f37005460805a08008ef0238d4803e8bd510000a080521900072c8030084644d00003c80080804ce10007f480240804087009b4480a008000a301bad4809c,
  0x1736dc00c20654d000e81eed60003c09b1a2900001880080bcf08002408012730024d08034080064113927880360c46d4003c473274003808007bb6438f4816c08073930008c4801e080341900c48080a810ed5000960800d5538d60c826a0805a670217508002ada53c000613d660001808004451f5290800a1faa6c005609bc7ff00001080a61fa01c00b44ff6bc015c089c56b00002480b0080b309000a0483d00803c890009b4800e9ca59800040801511001320802008069b50003a080121cc9cc001c080015b0b7da4800e0800925a9a3c88004bd0de0000608011e700309c800e02e688002a099ef85000014805a08001a50d9030806c0220b800be08018370012cc801808005db0309b480448edc44008e168d68044c107d10001c08762dd0001688438080ce4700070880023328ac0010081172f0010748054082d4bb0001748044609a3c0018,
  0x805dd3000be0801209b4bc003c084a6ad0000bc801608002bd0065b8805445915000380f0140003415ded8005c6d6e20000608018e508c4c4800408bcd400620806f7d007a48806608036110096f4800a1b40980036052bcc002407c73400ce836d28002a02244400160949380092080855d00501480be080009508001a5198f49020c043d60019e52e14c009a044c100020082aa5700007080e2080020901647c80261ffca00010080004908000a3501a810090041e20003e0800fa305bb9482a6080077301aca880540806ee9005fb0801c0800bf5002f588018084ba5b0001c88056d5eecc001c0a4d240002080028709fa60801608013f901b3e4803c082f4cd0000548042080146b0013c880426e183400060800dd3007c38803e040f6c003408003d101bb4c801e10a20800c2088618b00001c804808356c3000104828006c08400c211db30005e,
  0x80680300266880100c4428006606135c009609dfe0001408008e90046b88028081152d0001c880d80833acf0001088066080148d00dd7c800e06ba70003a03a8b40042080009502cdd8801ed8260405060828f61000110831c3bf53802005000d8003a0802bf90022ec8014080008309865c8004094e2d700002480180396540002bc2000003052bda0000409bc2f5000018801e05bb2401100c7c3690000048006080358f0018b0801299653c000c080033d12302c80161ed24800140979807000020800c080013900fea880220800751009774801a82f8b000600800ef90462d0801e28731400700801a17008634800c0800329080039700e2ed000608000b50649b0800e08004bd007844801e43455800060810a0f0018c480042ea4840074080011508002f901bced00ee0801c2d0052e084b008023b1000d8082820cf3b400020801a3514c9988024096070003c071df8000c,
  0x9812c0034025c14000e08093dd000428800a080673f01ad0c80180768fc00960197280012579f54001208003350800641005701012e08004552c5844803a0800df34d79f0820c17348804900bc4a80048b28a080168125fb8000c12e880001862487000020803c6b007fe4803a710aa800560806157006f14802e0800313088770804408020510015c8800a08f391100005480c8027dcc00a20800e210037a0803008004093b8600801e08082c700022c80244d174c026808001e70ab8c4806e130c90001c16723800780801b7f00613881b20807b17006dac806c08005930036ec82ee07337001c2080480104516480a20500d8001601dacc001a080050300ee48802a05150c001608054b30291188060b0a798005c5040d000704936b00006091db4b00003c800e2217b8000a08000950d239c801e12b028003c0812e410001208014,
  0x14a8fc00660814521000a488034080040f025f50812201d41c0030080a0f1002a7c8142084ae330000488006278bd4008a0802c0f02b9c883060814d710001d4804e08000ad08000d34d508100a80805189000e708018080008308001017e8701005608a753100002c805a0800779001de080ca03294c032c0819e0d0023e4802e854718003e08066f500c634809605ccb000942d2628001808013c300f19880140bfd500012080009d08001f3120f5d001e080146b04d7b080169462e4000c0802b7b00276c800e0804a81000d10802a29584c006403474c002c5a4b340046200f1000364a0bbc021206ac6003720800f0b2da03c803c080009508001af03a46d002854333c00fc08000c708001eb1899fd0170080867500f85c80d029489400e608186d10010708040080002f24213080140805fe700399880760803acd012624802c080153d015a9c809c0ead6c000c080238f004a0c802e0801bbf012708800c0807dfb016bc08002,
  0x80914f00981c810e083838100078080120802e7900719480180804735018fcc801a08000ad080035501635900a210cfac034808067190016e482440210fc00180c1d1c002c0800b476e1854800a080095500f9008014082d8e9000088800a07307400540800029092db48012080153d0660a88054080aac90047d0803008021c10024f080920ad4a400d60778200020080195b001c6080460c309c00063ae378004a173884000a08046df023160801813ec90008c0808a7700032880a602bf14006201e1d8026402f480005e08092b90004148032080048b2e95e0801605724c001e0800049080017b071e09002a884ff4006e07f98800b2751b24015cb0028c00c80801bd7002b24812608009ad0035908010025470002a08001c148e70c8030167e1401582e67bc013e1c23700034080477d000be8801e87f00c0020068fa400101682940014,
  0x282000020080202d091cc0800a03cb34000e0331f000b808056330008a080b608013df001e2c805808001a5016ac4806231f9c00066080011902d0bc8006124ad800480800f4f00cc88802a0802ae3015efc8010a908540048080059f05fb2c800808005ad237e7480c4166f7400b0046a3c014a08027550a421880b402b2a003ae0801aad00a3948028080033d00f1d48290254cb40036033938002a93578c000a08222a7001140809e731d5c001c0273e40048080661d01c73480060802c17000810801a0807f79002aa480400ecb140038080062f0389ec804c080084100c06c8036080792b002fe8804209162c004e0800493022ea8805616578400966708b0004e0807d450011b4804c0800ac10a4bec80669cda10002a080c12b00249c8012b02f98002a0331ec005c080d8bf0001ac808a08008830021f88082080348b00150c804202f790002a,
  0x9df857000008802808dd9800240248d0003201c2d400ac080511701244480e6080813b00c4b8817e02c0340008023b7c005a1a98480034db3f6003020800c830f83e4816e378800026830bfd0000608008dd114edc8090a7fd0c004a08000bf02c050807008001f7014910800c080007f03ae488012080215b0008ac800e1c8218001208241570001b480583ef0940020080051100578c80a25d31a000f60800c9512ac64800a0804bb3005820801e0800fad00e04c801808038e1000594801e65dca800260801091004cc48028080026910b72c809e0800137080050b027a61008408004d52a2068801608004a94a1c848090081c439000abc8032080e3770009f880240800623933da0802e082746d00021c80189ba69c004208002e700c7b0806218ced400160800e1700186080660493bc047a01e2a00078023df0027c9d4da8002c0801619002920809c8dfd180094,
  0x80386f00096c800c082fec001aa3973800040801aab013980808a08007f7216a1480600801169001a1c80484d48c4006c034e3c0180081034f0000e4855208078790004e08086a2ce44001008000e508003730157ed002608000df0266c8802a08038470003ec800463d0ec000c1cc53c00441d553400c0080078d937eac80660f8ae0001608148d30006fc801210b2d0002608054e9000a3c802a080020b16dad0802a0800dd500155c8012169fd8007e11b0e4000c0802c0f00ace48040080615b014ebc8006080154300c73880c6034ee40578081a69b0001dc81f60802c3901fef080140808d91002c38801e081870d000514800c08053470177d4802a081dd050016608024027268003cc31ae000126664cc0046080296f097b90802a710cdc001208006df00844880680a3975b000008801205da8400300800e950fcb9c80400801b9100336c804204c7a00104087ff430000688018,
  0x804fa5004f048018080181301c4ec802208054a9013c20801208001010928ec8020116dbc0010080917b000cfc80ba08a147f0000d8810808002090800295023c8900140800c89006d90802a69da5c000a43f2d800140800fe90de260808408059750033e880a207417c004008072a3001f8c800e1d5648009407deb0009008012b3010650802609138f300001c8076a674a8007808001cd056bf88090035988004408016db019ae0802e7afc0400142ead7c000c0be6cc00c00805b97010b6480760800d0f0b9f2882a812dc480220061248000e0878f830000948018113824000a0426d80012080076102d384801e0250f80054084ea001760800061080062f029fd500ba059200021c09e03800c64d8ad4001e080d1d7007000803a080b8b700344480121767a80054080303709ec40801a086256d00004c80220994e3d000018812e080135d027fa480f60804d6b000a008016,
  0x200e8008408004ff041bb0801e0398c401d60a9ecbb00000880b408003c7053960800608abec000a08005ab091140800821f1d00084080259f0583b8803a0262a4062c34aa040006156b50001cbcb96800605642880056083a0c700056c800a597fa800180d9fc8009c01ffb000380413c0002801ae50003c08002d701dbc88068080094f09fa7880302831f8001e09e5e40046080022d08b20080c808028810008f0811e0803bb90006b4821e0800971052058801601c47c0020080480b0007b480220800529004ae88006081090d001d0480b01175ec00640800047080005917e1ad00548b9ddc000e0802011003c10803608008270273348048081c445001dfc802e08009550039a880440800517003a3080181049c0000a0802fa500149480d23a3fc8029031aa58019606cdbc03020c78c800880800257019a28800e0817851000d3c803c,
  0x8bbb040012082795f0000608048b47cb0007209344400aa57c1e8024a080183706462c808c080adc30003d480e4080c36500518c829e01d6e8010e0800551bc63dc807a08003b9013df8807c4091a00042ab534c00e00c9d0c001e6cf560002853b3500008071a80003a080024b08002950142450012099623d00001880920fd024006c01d054002803bf7c003e080040f011f60802e080016100a97480080a951c00460801c4b000f18855e08050a10059ac80120802b3f0007f88032285014002a3f5e10004208000df08001b70226fd005a0838ef100033880360800e1d001da4803c0803b9f008054804212f0d000c008def0005a08004270d69fc80dc04c464010408012b3000e9c8066080033533583080580804f63003480801208034e10026dc80b60803325001f908064412788001808160870003788036383154001a0838a19000058808208001b70394bc804e,
  0x24fb4006001c56c002a06dc68007805b6f8001e08026690030fc80b68dea1001c0080007f901d7080321bc934005e03cb100398080586d00160080300825fc9000b20806a02fa9c002a085830100025880540800f170a8a50803057a890003809cd0000063380cc00880801a6b00434480de08009e3002838807e08040f90167dc806602d960006601d3ac001a08b260d000020805a06d57c005a049fd800a60818697000ccc801208535d50000d880260805c2f0099ac8186248ab002ee02298403c40807e01000fe480441446a40046081960f0005b88044080043f2819f0802a080062f01e58480060801c8d01e6708090a42250002408b375b000098803408000430c4e00800e0800167080025903cf4d000408082b5011b14800608017e900a770803c08000a3086e688012098a23700000c805008e2e6500001c8076026868001258e17400a2030fc0001e,
  0x800511004ecc80c00c588c004a100010000608012b90036c4801e08001cf03e378803608007db012e5c803c08240ad000c8c80180586dc0010080491f0085ec80544df7b4007e0825aa7000330803823014000480f66b0000a08001fd080024b0384fd005c7a6ac40018102c7c000a080050b0a81e0802a080035f00eb14806208379730002988070274818015e06b24c017e070c50027c081f16300094881fa08016e50a3b34802e0800e9b144df880322905cc00a80802ec101e484811a080254f010f4080181df57000049e85d8002a020b5c0012080217d0007b0805008006f700c010803c080061100faa8807c2c3e80002a08001df7539b480421665480030080122b28d988810a080074f131b0c8018031f3400341c60ec001e086add70001e0800849d4b000368bc79c011a094be6b000010815c0849037000308801029bed8004a08210050013548064,
  0xe92a8013c0800287016110811a0866f6d00003c800c15602400b6080064100c3588010080052730fb8880a408010bb0229308078080055702f500804e08015370136f4801e0803ab7035bb88052080009708004a302427d010a0800ddb0050f08058af1ac0015008013df0082e0829c06bb1800060c98cc00180808c3b0046e4800ab6f958003cd18560007402d4e8009a080094903bb5c810210c20000fc6dbb280222080045d00933c806820360c006c3bee94001c08d0399000054801a71e550001c040d28001e09435c0014062af4008a0807a27002800801c0ba04800981e408800782926d8004603d11c00200735ec003c080085d023f0c80b2080006d096f0080e4080bb2700079881942b8d3001680800f4f04bc4080a608008db0408248014906c64009c08013f9011e6c804c0802eb706eeec8018044ab400920806d801a2,
  0x8028bb0c40a0814408032590015e88174977090010808007db002420806a0434ac00360955e000060804dcf0053f4806e2d5d38001c08018b30088808048557c700012080094f00ba6c8024338c34006614c418006c1c2ae0000c0800b5d00151880c608001a305f2d4802a080011946a988807a0489ec00ac080232f0021248050080160700ded48058020ab400060800107080018509e9410042080271705397c8012106a2800920800b99005d1c8132082735b000d1081200739f000c6030bec0022080003b0800463045c01005a116964008a0804e1d000d688002082d5d5000314808a080006708008dd0252a100b20807e2f0024cc802a042df8000c081633300141080800801d3f00349080a008013ed00c81080f0221fd000260607fc00360801b83000f88802e080440901f734803663c1b0001a080028d08003a9005c6d0066080615502875081b4080dfd5000a08808608042dd00437c804c06e124000e,
  0x8017770017a08030780b40000e0f23fc01680a09040300af040c000a07ca4000140805989000778808e080063d003fcc8050a4219c024c0805d4f0020b4801c080ae6b0001a4806e08000e308001bb04db71001c048948009c1cc5c000420800b1b02d12c80020950480238583428005c08058d300b7508034282c78005404c500000608014bd200334810402750c000408005290350dc80180809b9f001c44807e080130d04144880060800139849bac808c52546c00900800fa300e92480a6099387f00001880300d8c1800b00dd0d80024092c8cb00002080a60801b590068c4817a08110c9000120800e1208bc00100c90b400021342a0005e08051790368dc8050178c04052e08400ff0001b88016080156700572480300800397110ae480180468240024080b5690070448084063504001a1adf58003408000292565c0808c080180705ebc880e4,
  0x800e59001c6880300806253002b6880626387ec00780803b1b001a2c800c0abaac00422ce1c800400a35d8005a037c7400260289d800529b253c00204cc75400ee0800a6f0197e880ec0815fa300049081960800d4f01c97480ec07303c000c08103e1002fec802808000fb15cdd4803008000d30382d48008083adb700010c80660807aed0139e88028080089b03c34880980806c050004e881000800065022e78846a23671c0004039324002a08334bd0005e880420594840020080017b08004e1018f1d0052219a50005a621fb400080867ad50000d4804e0800ac1005ff080fa02a15c0014139264003008000a30800161042f45008e082b18900025880180800db7193a288056080eb9d001d2480be1fc020000e0803127005524802e0807dcb000348800e0808ac100158c800610d380001c08029c300ad88803c08004930047d0803c0800871003a6881bc08016390124e080f208001f701a17c80ee,
  0x80017501bff8807210aad4005808c4b4f000024802a32d7e00042b5d22c003608002bd0280b08032372cdc0054059d5c0022039ae0002408096d100118880240800859949d7080a802ca00003010ed20021c033e28048206dcdc0024792a340084935a5c006a08010730357c082180cac90000a080013d03df448038080004708002d729a785000c04a944006008068110027dc8040080064d005664800608005c909a098800608003c70220d480440800955076d0c808e600d68002c080844f0002608064080012500d7b8800608002f90fda7c80301f5204007e085a1750001b0805c3afc78005409d1f000d6168864064a080069d3cadb0804001f71000241b41b8003e080121d002abc803c0f0cbc002a080004fb6fa40801215359c0022a07868003c4cdfa000380c4bd00028166020000c19cc080048,
  0x4217f000180805e39000b60802e0c0e1c005006661c018a080025701b45081080800fe92d3d8085829a7ebc01aa4de998005c080ed370027108034069b58007808009eb00256880120b438400260800acf061cb8802e0800e35004eb4801e0801ec500297080260802e8500055480160802149004518800e5c89f4001017cebc000e0801ba70023c0801e080a2d100a42c802a424cd0001e08d9f55000014800408001fd01d8ec803202a7a8001008070f9006b5880200810583000158806c08063c1000410801808ea859000020801e02416402040803d910105a480ae080086903440081f2080138100117483fc434d44010210fea000584d5230003c08032b3004758800608140d10005c480080807e9d0006d4801c0825dcf00021c80120801a8913cf8080664433c40048080011900dbb480065dc2b8000657ef3400422207b8001e08001af00d5fc802608009a3099a0080fc,
  0x3b9fac00180801cb51b26c4803804fa240016080002508001fd07a10100066e1b34007a08000e3080014b03ca010210037ea005a40643380020a25528004c100002b3ab9c0806c0754080060642c18006c08000ef080037705dc3100060e78ac001808001c90116c480080822291000eec800a078a50005c080310901be78800c0802441000760800449f4b8001e080157d00a494801808041b700059480380201bc0048133b3400ee08030bf0093f0802ac87abc0020028dec000c0a754c00424e03e0000408b486f000018801a08001370616ac8012083f62f000040800a36534c021e90c1d002fa082c0ef0002a4815008002a10101d4804801e49c00040a191c004a080042703edd08010080045500beb080240674580020080010f0341a8810cd7505000120804859009564804a0733a8001c03b880004808014e700981080fc08006a37a43a88014,
  0x843c400100802ab9037df4801407aca400820837e13000150803602f33400200800eef34c36c82500801eef00aa9482dc0800fb300cd5c8078080bc4500086480060800a850566d080bc0807a590072988042080101f02e4fc8022108750010a0ae32c00f6080011500e8d0800402ddf8001a0802eeb05de4481080803e810005ec80760811bc7001b48813e080b08d00747c800208013eb002618810c08000c702b5c080081c235000100801a0506993080180807b9b005520803e9778cc00e402218400ca02ff58017c026b1001ae2b9ecc00e408069830019ec80660800e6b4eaf20806c01c2d8000601ebac00920800a31006f688040081e521000318806c08000fb0b304080ec25698800182ed6d802462b76b400540803995000a2480360801445031d78801e0803c17000f94803408e2e4005a0258c0003c0cce58002408001c904c680802c0800101153248802e,
  0x2975d002f017e810026805fa00000cb0c148008c080181d000c50801039ad70000208001bb014564800408000c101f1dc80540807b17002b14805408001c108001d30bb64502ba080062b2d96a08028081237f0013b0803608018d701b18c801a0800449179030801808011590383c08004080a9310003a8801e080046301248c806e0800dbd003620800a0808425000d2c805a08013bb073728800e081bf23000db4801036c4740002021e080052080074b0800821002ba500200336f40054d6c55c0022080035f0042a880aa52214c0178080007f19ed7480fe080007f08001fd050a39004e68ddb4059ab34bc8012c0800e8708f420805a10b16c00a00a86840024247764001e3402d8001225962c000c04d9f400ae0801087005970800e080264b0033dc8034065f040008c6b02c000a0db8b800ae1eb76c005608001c92021e080f403f10800a80800bdd147be88026,
  0x3a72e800580263b8004808000bf4b292880bc08004cf0191e0841a057c74032a0800fd30be8e880169f3b6400500801a7b0047e4801c0805873002db480ae0463f8005a08008c30e4d44808008422710001e480760802e0d003b88800208011f5003704800a081495f001200803808006bb05a250800aa3ebf4005a080041900ea188066038f040008080164f036ecc80181801c400060800577b39ef080100e9df0008a081834d0002ac80e41ee04c00621b761000163812c4002a0b763000240977580068ae6dd8001008a85800362dad7c007a6e1b1800dc7f14600086bd9d34001014affc00da676ac0014a0803325024a94808a081b487000d4880d6123174001208041bf02284880b4045360008c0809e2d00ab08809c08027ef015e30802426b28800280804ac3007f98804e09a2f4500000c8042080204d04cf388054,
  0x801d210011e8804a080188f0df064803a08004e13076e0801e080016108001f30fcc25001808211870009e480081dea14001617e1b8006007f4b800140800b5d013970802808002dd9d8000801e05b82400483282cc00de0513a80038da2e38001c08003fd1c7c70801a1ec664001e0800b4700446080360800b7b01906c807c080035b02f4e4800c08193a50015e48056080510b009b7882ec2f586005780800de7059c3080a0087fe110000308038087722b000040800a08002832744dc80240804a1d0004ec80020800599065260801e0802c09004234801e08001510119d88034080267b005880806e1399cc00180801d630a3b7c800a0877d130000608050080247900ee40803408017c90108d8803c0803b5f03c1e080020801e2f0029fc800a3023b80006080010780c37c800608008233a305080141dbbc8007642483c0006080004908000ef051151000205abcc00949832a40036080051b04c668802a080f5350027cc8026,
  0xa9dac0030138e04006208043250494788052b57034003c08000df0261248036214020003602940c002c607094003a18472805404a4f7800300803c0d005ef8800206252400041c6944003808010b1105fdc80060fcbc000120c026c0034233214011a683400003808004c702a370801e35b1ec003c01df1400600dc19c00042e3b540024055ddc000608041e7000b40806c081a09900082880ce27a0b4000408005c901e75c807a08000ef03b290808430bff80010845088003c0800e3b16149080020802f8101ca5c80040800a6f3df59c80260801bd702669880ba3a775c00240805da300617c806a0800595005c5880e643abfc00ae080025702e16082400cfb200688087095b0000908050126a70000a1947fc002a0810f75000198802c08045e30369108022080025f1d20bc801208013ed0c16388030,
  0x8017a500f3388048080b70d0001e88024080bfe3000460801e0866935000104800c08004550ff2a480961803a0004805a8b000be080295d03888c81d4378a140236107900000a082dd490000548014b3062400420800373015140800a1b612c006804d644005297e8e8002603148c0040629fac00240802ecd096abc807a08001af44a110800a2a59f4001212f37800a4153ef00076100015b03a0d4803208009d90029e0801835f5d0003c4d2288016608029bf00824480bc080013708003c7032a65017a08000e914a20084440803071020828800408333c1000210801e05d7a4004401d4f40048019f340064083a3c00540230c40002086eddd000028808e05a42c0110166abc00f60a4d8000360800f0b005404801808003d700675480160800aa9149718802a02a204000c57599400540381b400561768d80076,
  0x82123300006c80440802d3b00980c80600581bc00a008001af08001cf0e8e6d0110091128f00001481ec0801e4d011af480645aa614043a2402300042080021d0a5fdc805408123c0012080177b01d840801c0805ba300eda880180800fbb09f918803c43e06000bc0805b1f00587880a8082f647000938808a8f2cf400b80801cf30512dc8012080a651000c30800808002a508002ab04a661000417adc8000c08010a533b64080720800eb7021e64809008086b700e5a480de0800ffd0c540081860815da90000fc801a08005cf17c3c0803a0800b1b002d9c800e080490d001f1080d2080023b09e53c801008006f700c03c841c5f9344005e3ca0f80018080096b01a118809020000030800061d6e8490030535cc8000c0579f00042086c2ed0000fc803808038410494d48096035950000608027c100152c801209800370000208024080102100d4d8805802d858013e0814f8f001f2c80bc0808c81000d64823e1296180120080181d00c1988020,
  0x80055701020480300800bb71d241480b41e422c0030cc679c00f4080275f0045fc8296080160931102080426467fc000c05ab840010080127d01c6d480020b4fa0003a7a0f7c0050063dcc006008009d900326c804610000250a6080806e21c1b40040080097717a45c805c0d44a4000c41adb4003006e6cc0202081a4fd000bd080120385d4000806f61c01360800047080006d06cb1100689c6680001209a0840012088e75700011880de0ddd44019005b38c01f456484400ee0805383011238814008000670800329084d2901ea080033d01188c802ca7f9d4001008002dd00909c804e0306f0004a0bc55400580805e85000744800e11635000d03c8cd001ac0800335020198800c080c145003bc08010bce6e0000608025010028d4806808ea84b000034800a08000b508002330de271007e04bc9c005408017f3018e4c80060800fa7001200805a,
  0x90e7d900003880600806f65002c78802208050b7027b7c801408063c5013474801008038350004148014080124701256c80402cb7c4009c08013f9015c24813425507c010c080260b0013748026084159d0002b0807c728688002434ce3000d20800709003fb483b65f0560030c08024af002ac8800608871e70000a48036080238f003350804001ed50002001e290002e0805b790013ec800c1cca94000206fb4800229c074400c0080050b22941c80cc0fa7640026300b9000100cced000aa2cb7140052176da8006608000fb01e95480b608000430f5ae080dc08395d10000d880aa03ba140060080b47700062c81e4088ca4001201c698003e04885400120b2f38f000008803408001cf015960805402afd80132089417d000054838408024cd0015e480420fc0a8000c082fecf0001b0802a158f94000e08025070020c08006121acc006c,
  0x1e384004a0c3ac0000608154010009ec80160511680026093f44002225aa18006e15dd0c006c0803cf700145c838a08016eb2879b08028093ea000240800c41125ce88062087f54f0000448010080166f003e04801e250ab80020081eb0f000a78802808021410008e8804e080931f00612c80060800da30054c080d8080094d00447080140820ab30000c88124080062b0b00a0804807f23000da08040b10007b482f89bd1d400020801e17000bd8807e05d4e4007808001cd080031d0555150004081e1cd000ccc803008004271d8644802408018df000d74803e0800d3d006310801c086ac4900010880600807685003768802401d0100008080099b0044008006080a26b00bb3c803c0d751c001c3feba400420800c5b001bc080380806989000670807c5beee8005a080970f000f8480722250c00512080095900a6cc80220802f4d01bf1880900812475000648802c7868e0000608042910166e48096,
  0x82c4fd00006480220809efb001ec0805a0848029000354804408006a10057d4801086256c00180802051041964805608c738000672caac00060800b03289970800c0809737001648817e469044009e0c5c20001029e200000c0807b19007b48800c117bd000441ab7380052081dd2300008480020804ee9002e6080040800a6300d128801412959000420c3910500000484de4672b005ccb62c78000a081436300093c800ed15ce8001e080e4eb000404800a080177b002e98800e080d9f1000754800a8ceba8006c02a03000123c492c000e0833b230004f0803c10000610f30b8800c08a7ec100004080280815ba10001b08006080002b08000436e1aa50018080033d24978c800821cc740034080044f012dec801a180000b3ed398801826ad580018080254f0ae1e8804616f25400ec090bec019e0803f3b0150f8809c08001332f813082880800053080033d1975c10010594ea00066,
  0x8bce000202f8ba00042065794000a7012f8000c080118d3c86108014081824d000668803c68b0f0001208084ef000b44805a0804a41000e788088082e7800120ea92400c8080d12d0074bc805a08051a70170808010083d52300012080c0021a2000bc062a2803de060e24010e6d843002640800c31002d28805806463800660800cb3001284800e7f4bf0000a080655f0053f48012097c080032304ad4000a684d80000c08e6077000048802c0aaa70008e0802353021d2c80440a5ff4016e031db0003a542d6c0002080081521723880040810b2f000630802a080055701a16c801449c3ac0034898ddc0032080095907653880460803b5300852c801208023d502d9d880320848cfd000104801615e7480006080056500351c80180503f4009c6eb7dc00cc0523bc0528080276d0406a482f60802eb10026c0801e,
  0x1ca100374080008908000b5022fe900ba080340f01dd8c81900800f295d3ccc805408000c116e9e480de0800aab01ee10820c08003370d74288112099538b00000c800c50805c00086fc77c0070080154302a3b48030bd46a4000e08029e90015508012d5a46c000c080d9f70032e4801e07d1c800a0c5854802120801bd100641c80ee403c3800844be190002a036f54008c0bc54c01f808363b90000a4809c0803d43000e3c803c237c04005e0806fcd0051d8803e08002bd011fe480280826303000b04803608009fd1692f0805a0f12cc00b023f7bc006c08010b10033448090080002908001b7b0e89501d80828d17000c0c804e2aba18000805ff78007c080011b03909080180801fd30785408020100000d9e2780804e0977e400fa0221d005a0080017b0fedf0802c0809d610045688034055ad00008080011501d5a080e40430a8003a1d088c00360800827007de8806c,
  0x1d51500058049f8000060807295009c6c80260800f0d02a028800c073b7000069c8ccc02e208023f300bfc08142419a9c0036080595d001470800803d9c0002a0800989034aec80cc0814db300025c80281893e4005428523400140800f311d2a14801e089c9800060bb2a400a001d16c00420800425028d58805a08052450004a480b024836c020a732a0002b01031a0004836087000020348d400100800a810477fc804e0801ce105da50800201a7d4003408227d50000cc80d80800647130bcc805407ffa40192100003516e8b8800806ed38000610049c00241a9c1401c0080010704a97c80320801cb70fc9a0811e0310bc003e08164ad000d488048080007f0d218880109434e8005607a5040046081e18500138080540476e8005408001bb08002c504365100080800aa9001d60805a0800cf100391c801c08094c30062dc8042,
  0x3f0ac00900205dc00600572ec000ca6ff0c001208009c70b8f10c016080299b005b8c80ec4c58e40010433fbc000e080006d08000d36170f1001e080af99000b5c803601c118003c0ed950002808016e101eba08062080b599001964809402d00c00203648a4000a083e5b50005a08030272dc0002a08006df3724a48032080b82100066880727473d4011e05f02802f00800137080015d05be3902fa08002ab00e824800a3d380000ec024068001e56a6bc0028030804004a080933b006c688024353a40001c0800bf506f8e8800c080016f017070801208011fb0010bc801e0800409006d50802a3000003daada480080859a9d00003480540800b7b10f4e480c408001bb7506548032109e5800180b0f4802aa02df0c0114080017f08002f9015fcd006c019a4c00020805a11002f30801e0861e0700024480288a422400ea76e630037e0800be90191c48002,
  0x62f10007a0800a610097cc8078080103f01ce1c8046080002f100008b162601001e081d2cf00012c802096a96c002e071388003c1af91001a608046c90026fc800c0807835000e8c801e2ee310005829d060001215ae54000249ad68002808147e300025880a408008239e5ae0812a080042d00e6c481aa08002390e19a8815801eff8003425bf6000380805b0101f13080580800db703b04080e60325e403d60800bb94bbbf8801808008a50c1398800e0801ead0078a48108045d4c000c4d9cec001c2588c4003c080316d00858c80d808b53f900009c80362330880008080035f04bde8804608066e300209480300805ca7000ef4802c089304300002c80600e80fc00180bf2e4004208012af3925c0801e56a59c002e08011591b7188829a0800a8b4a0f4c810e08004e10037c8848014c568001401b550001e0800a1f08881480661fa578003a1e2a240044,
  0x80e2c10002ec800a1475e800368f151c00200805c0b00ff2c803c040bc4022c082662f0001a483d40231a400fa080008310cd40804448eae801ec0812c8f0003208102080a09900a25c802436ff6400300d06fc00280800c6d211ddc80480806e3b002154801e08001df0339d88006080002f06ad4c80840800e9b11478c80325ec3a0000c08002ef02ba18801e080e7f1001534800408008ad001bcc802a08000710753f0802c55c89800222bd6c40066164388008a0800445023a6c800c0bf694000e080038f0800833005a41007e08e16e9000014857a080e98f0009908014431ee8009408005fb03390080c60801ddb01413c81aa22ec6001cacf1b640016080006703c4e0803208000b507ae34802421aafc00402b011c00360804ded00dd5880323a6364002a0800295022ab080366b197c00400880e8d000084801408010c10262cc800405bbb400120840ae30002d08030,
  0x506a8802e208108df00299c828008006c5017ae48044080afab0002bc8070080013719373480123454680072080163300105c8024080006d07f40480541cd91c005602703800580800301004f9880a408023330263808138080682d0002f08024080075500e038801c2eb630000c080016f0c640880d22dae24003e08171bb001358819c082904d0004208024080001f080033b094ea9003208008f9034184801e2c4688006608509a50000348046080002b261a20803e08017d5055c248102260420042a0852ed900009c808c08017bf1e14cc805e080f7eb000888805a08020ff003f3c80120c9ea00090080277305cdc0804208002a101a70c80901b9984002c0801e2f07d46480400e9b8c011008006499d85d480540800305088b1480400fa3a40062080008302d848806c01ab6000160800e6b22725c801e0800dc9001248807a08053b9003ba480120c34600064081069f001158801e138abc006e094e80008a,
  0xa9587c02a80804e9b025ffc80040fc054003c0803a1f00060c80600804e370005ac80200eab8c008a13a378002a08c53c000c080066506c104802a07ead8021c2f73e001a808000df080010712fc31001a08001a50b8d8c80060800e750014f0802a080028101b46c807608000c701e2d080ea04fdc4005a4c61b8007e080195b00a08c803c08004c109ff9c8078077c7c01021010a002be568e0c005c01da14005a031f78001c01e78000080aed1000160800f3152db2c80300804eaf009a2c80fc080040700722480a80800aed89a5f4800e07fd800070080012501c560804e0800a8100e5bc8020080124106f58c8006bf3fd80096abc214002a66a8f800240941f41000010805e06d2e4005006736400600266b401c2d1e73000de0804eb3032a1480a20800827003550801c080006b5d4d2880300d4cb800243932100014,
  0x802a5f06e2748026081205f001ab08012041f3c0034a4028c001405818c005a08039eb006f28816008013bb052e4880bc01f070019c08000353daa488434080b4130005f080461a7714004802b044014a080010f2dc960808a0800251028c448062089bd80006080359903074c802409df909000014804e0b580d30000088006089524004001f8e400f008002a1168b64803e0801951060130800a0853d730000b4807a080ddfb000178800608065c50006ec80480810a41000244807c0805db9001a4c80b008012af00d44480d6080540d0010c881f463e6e000f008001af0b0c0082d04b2ba0004e08000e9bdaf1c8006080179b1edb68800408003730141f0802a4b4eb400544956cc005a0801511000c0081d062b4600088080092bacd5b0802a16c1dc002a0800071797328802608032ed01b224800a53e4b800b408003018ab2e08008078130005222149c00900800b2919238482e8,
  0x80026b25667480480800a990bd60c805a9235980008080043f0200a8805402a920001c0800407010cf883e008ba08013608138b30001d4805a08394670000d880800800443006f0882920800dab07e0cc800c3f614400260800d7915ec8080ae0819303000d7c80040819fc90001bc800e053b000012021f34000c0243a4000c0c69ec001209f7d8001608a5ffd0000548006080010127de90807a0582ac004208033cb0052b880540f12b00082031c440048085db2f0000cc80b0080614b025b5c809a073518024054f76802304797f8019c5084100114080524b002c28802003e87801423f3dd40114080cea70004a4802a36166800080808207006ef8805a092343d000044801e08012fd0053f8800a0800b4705241c8006080d3750006d8801a07d384000c03887c001624af5000620804c61005c2c803c0800ef902d65c8060080029504a23c804c,
  0x183c24003c08001cfc67884802a0801aa707284080c019be40000608008710d2b04803208002b3322b70801e0801bc5005974806409c5f400660801183004800800c024738001231593c001201f0e000023fcfbc00ca08000bf08000ef0375a9002408005c952a9408012ad268c005005bcc40006080058f06ac30804c08037ab0725888084080a0d90010b080501fb7f0004c08025e100082880420f57540054025e0c001a0921e8002213b0e40048029a54003c116d54002008e88c100001c802e0801c4501daf080b0080eb85001b508258034f40068a080035b022da48036080157d000f40801036afe0000c08004fd246cd8804e080562f00d2e480200801b550010f4800408003fd0116c48006c41328007a086931f00019c800c08009ef00178c801008006170161ac80201477040064080433900a284805c37d9cc005e080092503d2f0800e06aeec001c,
  0x8007d300348080140800b8d7f0f58800a01997400265f7248005208573a30000b4804e080016f0138d8800c0806511003de080020387ec00306cb8e4003c080135725e734803c120e6c00a8080279b0044b4803604cb50008e3b483402fc231f4c032e0802dc7001ce0805002b780003a080f79f000654801e08000f1b93610803e037d74003005fdac00be08f1d800540828667000090803caa9b3800ea35de4c01e0d96b3c003c25ccbc00502b01d4003c3d6a5400100800a9f066dbc800e3c4e3800b80846da1000048805c01d8700010080005908000670aff5101380805bfd00b940804833f6f0001a08061f100d3cc800c0ca32400821d3fa00026118e7400780801b2f00161c80580a5a4400a41da2ec021c06ed6401b0083fc8300007484500db6d400045812440026bc8d60000a,
  0x5311080006526a34037812a62c0018080060d02ef5c80500801a6905294c80460856c03000030805c08002f90151b88030c203c80016080178d01b00c80080c589400640802be7001134805a22c7a004e28bf44400100801c4b00ad04803e23f140003c0800dd31c4558801808414e5000418800a9b985c0086151538004804463800042fda200012080003b144dec807a72912800603763d800a80c137801ea0813c010015b481560b39e8002001bbd800ac08002510073e0808612f3dc0006087298002208003d101080c801e03ae480020081e2650003e8801617d444006608004cd0403b0802c1713e8006008022630274788436080049d07d7cc8044080389900049c803a0808b001a0044f9000584124a000200801837014c2080dc0f1de8003608023b1003d1482000804ed7000ba480280805d9500c06c8096,
  0x80c72d00179c80100800be11c88048032080085110ec40800617e1cc003602b43800900804b3b0033c880e80795d8008a0355a400e606851800d0080004308001e7092ec9011c01aaa001200563e002c2080564d001a648098022cf40028080146f239484808a08008bf018bb8806008016092db41880600589f8002c80963000041dee48001a08007b501f5ec805e03f948005c0834da100014081d8ab41700014080619d0004588028036d9800500800df30118a880a6d2759c016a07d0c80168c80d9800040da2800006081d3dd000bf4802a0308a00024081001b0001088024086c9cd0000308044a21808010e0bea9c01c808007732b2b24802a1e0a28000c427370001208007c3006b6c80160800cbb10ef608066089ba59000054800e08087c50039888018174ba800b2080843b00030c80200800d1f06fa848076080227f02abe88018,
  0x803e1103649880d408027e30009708016080045d0064bc828a080033b00b7d0800a142374007e080175d011ee0814a045e34009601a220019e080118303f24c80c6080090500a4e8821c080b2000060c8db40002080c54100019080a80806f2f006b0080183ed2f0009c09cfc800dc0f426000200800515003b6080720800f590025b4807208001bb211e288024c3fc10001c0800151080016f034219005a2e5cb4002018133c002408326cf0001f48156adf6900034080314300e7d8822231e62401940e555c020808150b9002f64818c16e75c003e16413800940babd00002080689900b27c800c0804879004bac8030041164001608001df07477880540e38800014080139d000bc88072148f9c00760800067087168808410d580001a08003a1009afc8096080643901c5a0805a07ea1c001008304c0014085d7a300002c802408000b30500b4800c,
  0x66384000e08030fb004d98807c091470003e15661c005a0801e4f08438080100196e0001e0800059243eac803201b1c0002a83c99c00307d2db4000a08098410007f8804a08002ab11a9c4806a63dcb0001408009230076e88004080003b1656608006080568f002ea4802010d174000a0800277007b0080b008005db003220803c0801181019498800408002cf0d4220804808007bb08c970803c1efd08001801c0f800b403bb800068a70ab004ce09e6d403482d798400240305b400040ad76c001e08a3ac900001880d808006d9106f9880140800e3b019c60802e083c0b500045c80088983c4015a2cac0000200800fa725c4c080040802911003cd8801808000fb0105d880509e7e0800400aeeb800303f1e4800080802029002f9880167bba9c000c25c2b40002080085f007e508028080dee3001b6080062aae54001e,
  0x802669000b34805402598c00143e929c00483cf9bc009008002abc96f1480c0094cb400be08045f5031a10811004ce7000a60d7f4c00020800edb0c7600801c081061f002e088020080134f004c1880040801b65000a80800608006d900297c813a080125300350080280804fbb0156f0812608599350001d4806608001393596e88098080102b024e18800c08072170002b080040823d830001f8806e080077901099c8004080159b0e4ccc80080b7d7c0012694bb000223276b404801edf140224038ffc00a0289f1401a004949c002805a93c001e0800fd100d2a8803e019c6c003c0801b230b372c803c08005bf008084805208000bf269c28805c1d85100012046714001c0369840078cd710c00320800bf5001ae08004080075701d5f880540e9850006e080678500db14804208001af023fb080060813a8f000244803a08007f70030f081b208e17407b4,
  0x802fb300afe0803c0800f3110e28880180800095023a48801e08000ef03ab84802a08081df000be880240b7a200018025410000e464e9c001819bcbc0060090457f00001c80de08000c70800119063ad9004e1c5bbc0226080636d00354081580a6c2c7000010804208020fb0141ac800608003df005c0080540803b21000ad8804c08019450123c08078114030000e08003f500e7dc809a0803c0103ee8080145e0a68008208001cf0370d48012080d2f10004b0800e0801c330068b4807808004fd04dccc804c02358c010208590530002b880840802c770232808206080ff0d0031348024d59e6c002409c9f5100001480be144a38000e081794d000134801e0911ca7000010803a080478300960c80141b8fd4002a080694f0089e0800a080009703e4e4803c6226ec0078080014b252f0c8176080bbed000188816008003a108005090046c900b6450f34029e02cdf000d4088c7470000b88028088078f0000a8801806c828001e,
  0x297300000c082fdf700007880140802a6501d740806608017f5004564807608002950c226881ec0553b0000208053e9008dc4800a0800ec3416b9880383c539800302176a80018080061f060b388028056c58004e0805cbd00623480967e360000360dc11c001a08000c501702082887bfb9001d8229f200120224d6001e208115eb00085c807008020c50012cc8002966908000a0804b6d0064a4803c0800167164d0c805a080042700c67880689e25f8001008001a308005b300c439002c08037070007f0800c080077935f72880220bee6c005a0b0be0002426c0280090081081700010880081583c80070088d8450000d8808c5dd21000f408011a70086e881280814ad30004488198074558003c08005991269d080ca080028d00690c80060803215003ed080543120a8003644c19c000c29db64001408015910c00bc807c0805cdd01e87c81520803b7b01eec083d0,
  0x818e4b0000b480aa080baa10006688034027b40001e29820c006652831800620b6f84000c080103f007eac800a080421f001c38806c0800c6d458010805a13ff8c0312146208002c1afd40002ec056dc007e09b4480092070fe402da062610021e0564a4001c508d04000e080383500ff808006080060db5430c8004080122b0028d480083116d4000a0800c61093348800c8366d00068080024b03b260805a080002908002f51a3d65007218ef68003008006d9c8a98880c60800d8102b4cc805e0d3620011a08147190036b480f005406c0146084278b00028080580816c0f001e3080ba02a14400420b6508013e0460a40330493e0c009e0800fef000f40806c0800b5d0021e880040800337126de080aa641f3c003008000c107442c800c04deac005a080e05300176080720d9964002a08007b5003fe8808a0801b650016fc800a,
  0x8204970001ec8086035c080010206f28007e08006f70571d4801211d31800a484be40010c080e7550003488264080038f14b5608032032e340024d9623400ae169ee8007e080cb9900253480700807c67000e4c802a16c788004e08012d1044f34800e09ba4e1000010800405167800aa093b24003608045c70007188058c650e80104037a50010604e45c005a08000c7029a30812006eaf000c81bab2000180800e95054a708058080002b24df8080261c672c007808008050424dc8028080d0cd0039e4802a0520e0000c08011d7002bf8800e0805b9701c4b4800a0800a93797fb8805602017c018a0805ebb029e088248075cb800d20803a7900064c80c63262480004080062f002d90802c0824fbb000c2884000ad8f80006083a7a70004bc80060800b65002520802604db7c00600809241005c3c803c0800c3150707c800c08001390120348064,
  0xe187400120930e3d00002880300805abb001ad88042081878d0025ac80060800907052e6880a003f6d8000e0aca2c000655bef0004e1ad61c000606110800540800a7b00c6e082500800025893640802004ac80018c0800ab5005128808208301a9000084801402bf1c0022dbc828000811195800b226f61c003208001cf00ac60800a1b804c00d442799400d05baf6400021d18c001620808ed300e3b4813008006d30d8b3482120210280006080172710621c801c1f7154000c080078d008394809e786ee0001608015bb0be434800608001cf061e18805a6df8e4005c03ec0c0168080230b05d77c814808000ad080013303807d008a0812e23000408800c1279b00036080080f00ce648042080023b1971c0805c0aacdb1000008801608061e10003e4806208077c500117880169661a40086080009708005d103f461000a08001f7012894803e0806443000cd0823e,
  0x803b1b00165c80140800c830064948018d7d3940054300f1400340801b5900141c8024b0133c00260801b23016bb880160800edb3d6a1c80480832f930001ec802001c0f4004002ce440020081e9d700026c803608007b50ec6e0801006bd00001e12852c003e02e508008a0c4324006c08003ad19dabc802e0802b130066008014080033b010858800408016e5036090802408001f7455838806008007c94464488054080119b02f2e0801e24911403c608004630aa0288012080c1db005f04801427ea7c00ba080039700ad78800601a3ec00761505a0008426509803a2080020901e6cc80ae080395b0089e8806c080184d0172e080aa6efa7c000c1997240072080bafd000850802808004094b0180800e11cb54002e08003d7080069d003979002008b087f0000288034044d6000800801565000aa0803608013eb26b1ec8040061a04007808000c544ea04801e084577b000318800e,
  0xb2545000380876e0003c039b4800222fc3ac00aa525730002e112d940084b8551c0056080076d110c0080160800e7d019014806208007c9158f3080063af5f4002e1128a8002002e0e8002404f22000ac8bd508002c5db41000960ad7740060080c06d0002bc80581417bc014c3744340856080025100d23080509b243000246bf1e800180812ec5001eb880a8080f2a70009c8801c0301b0000808000ad01c46080340804f0900c738803e233a4400242fc06c000498adec00060c8b200018080064d03e310800c34e8580062905e2400d011952c0008080094921d7248018080103908bd5480342ba604001e080329f01dc70801a0805f3500f53c8052080089f021a0880da01afcc00e80800a67010e24803209e1d0f000010874208000fb08006470192e500980802e9d004964808e03f180001e,
  0x81c4a70006f8807208077e90025c4807808024d9014a348004021894006e4e1360002a280b8c003c0801d090007cc801c080191b01d3c4803e08020ed03b12081327b785c018a080006508000c71352e9016201a93400fe081bb5d0001288046942bac000229b528001808006f1007538801e1fd49400480800829003df4800c08808750000d4808e11caa800f608001f308005cf00f12d007a110f78003c080005304bd30801c0edaf8004a0806e9f002b94822e01ee08001208006a10027c480b40800d85004894801608829000020804a7d0006ac80c4083dd7b0004ec80540819859001b3c801e084d1e90000c080180f0750000e03232c008a080ce930008208004080015d080024b00b9b9000e08000df05bec482e602cb5002e807b4e000b008062ad000640803404294800ba0800655021c0c80060e2008005008005db0104a880a602db7c008601b6a00024056b580004,
  0x800bcb0366f08002082413900077c802e12d8300032080c1370023cc80dcd7b2e4005a100003b041c40800c08296bd0001688054080096b2bab80804e0f4464001e08bc2c90000188006080024103bab480060a7c70000608000532e41cc802a03069000420802f7d000c54800608042970202208024080daf500151880084389c8000a08000c50800223062575005c0805c33009bb482a069f644006008001c90ddbf4815a3d0578005a02f78400420800167529ef0801e08132970004748036080397903f0a8806202099c008e0626e80042086b22d00003c806e0c0c38003c08f6b0008431e178004c0c2250000c08001d3016f08803c06900001ca08000b3027f8c8082080010101de68812805e5c80064080188f02bd708008035a40004e080129700907480160801b550050b8813e0240cc02762229f0001808003f11efc60804a08004a90e927c806a08cf9350000488230,
  0x216ff4002e080008308000a71c0801003c08015490161b88018080041b08005090090490096c032c40006089516b000060807e58a8a40014080022d1b8a1480220800841ab0498806808000c77be24880100827e9b0001c88054607da0001e080002b07ff8c807402134c001e04cdc000041325e8052e081d7eb00081c82a2080002f080013337d019008809716c7000018802c05f11000160801edd002724802a022f5000120402540026080090796be40800c080078b01088880161342d40002a734c800464da8c400140805f950002cc804e086497f000038801e02d5d4001208426890004888004080005308000610393c1006c1da6a800140848c0002a3080fc00be0819cc90000908008080022d0111e0801cced588001e0f42cc0012080c0050003788084080036d5a7bc0803c082e3b100025880c8280c5802ac01e4a0021c159b080150080385300764880fc3773b000d0,
  0x806d5d0016e88046081374b000174807403a50401bc142cb4023202b9c80068080141b001e58803c080253d0031008048c8be50001803ea40004072174000066de294001e08000df0348a880060805a85004fec80360800517b57d00804e080ce5100152483c602413800d809584fd000018801a026174004801991c001c21267c004e08006c5023b50806617bf74000802354c0034db93cc0098a9669c008823a18c003e08013070061d0801808027b30536e0835a087745b00010c803408000ef01422c806e08b81c900003880420801777000e248034086fdcf000114804408031f700125c801c53000400244489a40054091af400147498b404da080006b053890800a08007e1002634811008039ef00415c80f008d104b00002c802808ccb1500002480600802ea301250480185bfa3400241deb0c00680801bd9001c64810046a9340014,
  0x81a66b000fb8800608001eb08004e101c69d001e08383f50000a0800a08002b3a9dcc4801208007e100ce2880486884b800a4094bd001f8228920020a08004cd01106c810808000ad01cabc803a0302e80008020558003a08007d300c21c80540289a4001e080076d09a3208042080229101e4a4802a08000ad0a444880307bb4d8000c331ad000500f86b0005e810b7c00960e635800060801b05013c2c80120a486800a20b142c022a08005cb2ae800801e08101bf001844804e0800ddb25c2c8801c043ad0013a0fc154004208095bd007be880960817693001c0c806408154b7002c4c805a08002f51b8af0802a0dea14006603aad00050080073700cd1081c802bc0002da080ee4f00657c805c085854f00002c801608000430800083055ea9001a080033b118d0c8036080023b0507c8802203f924009605af18005cb2cbe00016428d54004e0800ceb05a1688020,
  0x800c89059d84803c09326400aa0adee6d0000088126080b6e30003f480540800a3100ba64800a09305a700003080380da8600046270e7c001e08005950286f8805460eb50004e0800b03309e7c802a0860c0b0000c080bc125d680064080136d070080815e1c80a4002840ec3c00260986d800422baedc04980800cb50127b480dc0802c810024cc807a115708000a080d86700273c8032ac9850000a0805671000bc4803c3fb7b4021e08083350054c8801c080215f001ad08032080c0310002b4800a09c6780038104c68000408004e10635a0802a86e47c0012080007f080055d022e79006e0809af3000d6c805a0a2b180052a72104000e08196f700218880fc082d65b00082080640800ef9001428800808003710040488004080634100774080120800097d22094800808152bf0029748034721d3401a4025c7400fc7f4de402cc08005030073348108080e377001c6c802a,
  0x3ac820000408026ef0043c880080847da9000038801008007510c08e8800217929c0136089148001208019fd009b9480420c3f300006080a85f00936c80b4080013d225aec805a7200d8000e1ad49c0082080214f000a98802408024b500348080120c10bc00481c49f4005c1798ac00ac01d6c4024001d5ec00360800283135b7080240800bcf034698800e08121e1000b1480820990e8500001880420800dbd600fcc83685fcd1c000c0800f95009d9c809c0801ac90355fc801e0902283000028802808008bd1b3708806e0800599077bb4807659d330000630e0dc004408050930020d4800a08176a70000d880060c9bac000202feb800040833d9100021080c208496b1000074839005fe24007c080020900bf1c80360800083080041905b2d9007408005d53ed5c080600803bb9006e0080a208029d702a80c800a3160f8001a08bcb2d00002c801608004c702b81880480802329000dc8802a,
  0x80043f120a08801408397db0001a0804c7297c8001208a8b350000248086084d65d0000f8802a0b78f3d000004805a09004ed000010801e08004c100d1d480be01cc680090081f5470008b88024049b900012080121d26ecd4803c3a6fbc004e0800827013a88803008c77e7000018805c08010252b71e080580801a2f06f5d080240e8bd800060bd3e4003c049f5c005a03705000bc036148002245864c003008005c9016314804e0808e25000df88020080058101b8c8803608001f7009f2c810c01fcec002049e3ac00a6080085163c2e880c8080074f01a1088004082825b0006f08590081d8af000bb080820800be900324c80560800607003ec0802e3702e4004e021918003c0b87d0009c08006110076388072080753b00420c8032211450003c08281350003688016080221b05ef74802a0853c990001c88012277f2c0012049590004204f2e4003c04e72c001a,
  0x802f0900800c80040801091005184806c0c89dc0060081b49700051c817415bdb401e2027508002eb8b32400200ff514001681b5b00048080049306cf00801808040db009090800e62e9ac003002aea400f008002efd249fc80225fc790007408075d9002648801e3e3e9c001608011153dc860807a03344c03600887ef500004481f6080028d043440800e080d67b007054803a080177b008a3080240801e13001278801e08004bd086cdc800e032f30010e0801e250040f4826818aa64000c08068e10004ec80300934baf00000c80c01b3bf400801172ec002208026b3000c48801e420a14000c08004ff022c8c801e08004a302d2e88056117c2c0036081f213000ac0804008196490000c0805c080015b080033b0140790048080325d0017188046038eec005cd9e56c00f4069da400a45e3b14056a052ab0015615f0a4001c08085fd0118d48042,
  0x800d871c026c80ae06f498004e080f01700030c8098080ff6500046c801ca4379c006e080022308702880124571fc000a0800611004ad0805a1c84d40090249e7c001208024290e1ca8802c7bd4e0005e19133400480800199718e3c800c27e7cc004808149e100039c823008005f300889c828e077990020a08073c900071c80040801871018dd4806c080006708000e910e06d008a2c84b8001218404400902ca4a400080802f7d000604803a0f04e001947bf808008217937c00d208002f978fd50801a53ec54007e14b120006c1df668006602bc040028a7940c0176080188f0018408072080095900dec48030080383502c984824c08021d705bf94804c082dd67000a74800e3fcb5000040bccb8000204dcfc00580a59e4003c022a7c0084081758d0003e480ba08030d7000f00825a03d95401c824d474000c,
  0x3f28b4003011716401980802777081914807e03cf20000608001b18f670480220817a13001470800e5c1734000a31d8e0007e0a4a54006c080534b000a44803c08024af00597c80a80800a390a710c800c08003cb00d65c8008080013900cd3c805208044ab0013c8803c08006170174c0800608002570237248018080095f032e2c8026080b567000de8823408017d5004d9082860800239011ae48192080ec1b0056a081b6080774100576c800c0800047080030105da15003808012730012bc8034080004f0905c4800208016af000c40801c080021d04fc68802a0805fcf000ccc80fc080181d001a948014043d0c0024080118301eba480360800c911383e0805a0808fc901193c804e08000a308000c501e3b100465b41fc002a08007d3004710809008163f10019b0806e635444000c0805cd1000f14804808059f3007a9c805a0801feb001558802e038c4c014608e918b0000708114080079d5a2be885b808003e506d6d88030058988003054c658003a,
  0x458db4005a080f7a50004b08014080044f00575880d60a179c00502376bc00ae0805a01003c20823a8ec46c02e640db20002a2d73a4002a08002e31537c880180803b810009a880541e16e0003c0800a97013a588056bb544c00340b47bc008a2073c000064f66ec0018082271700015c80540625bc0030064bcc0032080085d022ad880666b30bc00dcc50b4400440807e730002e48096087fd890000a081bc0802c4100222880400804327007de88020028438000a08004cf00a80c80020804fa9006e308066080039700c3a48004d21cec0006080079d00d710803608030fb0037a4804a0810f75000310802e080050b0043148096b262780018080df87000e288006080119b1b5a24805455f0bc001e020628005090b978059208012b3007cbc802c0ca21c00641fa7cc00480805cbf00026480606da754006e0904e80066,
  0x800097a52e68801e080e05300012c80260800c89059320804604c4f400f20800b3f002d5080ca080037316e714819a0825fbd000d58803c9aa3b0000c0800a610134c880a6080010d169734815602c820007a08003130800757008115001e57e93000be080084103702c802401a7fc00e608242e9000320807c1d935800ce08002f500f4c480400800ec31f8a2c80c207ee48006a0820c7d0011ac81020525900276080092b00561c81fa146f3000060273c40058080008303ca748020080fabd000284805e08005fb03f3a88014080181d183190800c08037490369e8806c55d14000160800e2f005ab480142716cc01720c0cd8017008016f9004e388034080005975bac0815e22dc24001808279f500073c80781e2f5c000a1c30500032231ecc00820805d4f0105d8801e04eaec0032037c180004947f40000627f65400ec01b0bc0046080026b621e708096,
  0x68f31c0096020d78000e0800e950130dc80760b64f0001a080038b0053bc826811beb4027c08003a91317e4819e0800139369d08804a987b2c000404dc1c005008016d900b6548012080021d08720880a208055270002cc801008ba179000054801a0800ad9400d0080060800257080095f00620d00a8080fc3700019c801e08157c30001a880220800509345dec803e0d5f68006c08002a5007070800a08025e10022bc8378080019900cabc80200800b51008a648066080010f024640804009ef40014a10d124002ca50ebc001e0804c6700993880280800bfb817bd88038033028000608dc64002e09489000080800445113c20811808009350123f08246081ba13000474800e0800aa94757c8802408008bd0602c08012144bfc0066080178d15e230800408000a3018d68810a0808ac7000bcc802a824c6000dc0800335006d98801e2e6164023c0801b2f000914814e057ca800f20820cc50006a48046,
  0x80142f001430801e0246dc0088ab980400126401a0008a08004ff3a364480ae086cf6500003087265ca87c010e0ac908000e0801d0900773c800a39fbb800140800ce500a210800601b07c00282eb384001808002391c33a4802008010390016e480169f4608000c1699e000080800f2914f2f080342ddab800609a675800bc080340f001af0800604be4400400802fe7006c24802c05b1d40012080067916c178805e0292a400b02368c4003c1418ec00c608335b70000688036275f5c00762aee500062020ec4041a3a2b78018a0440dc020022de0c00300527540030097ac17000014801e080024b149ee8803a08000a70810e4802a0e9ca000120800a7f00e0dc801a080081502a39880187b3118003c020e6001d20b781c00960fb730007402ce48001608017f505df24806c,
  0xdcd5002741df8f8003c080810500627080480800199017100802008010fd00a94080240812b99000c088028080030506a158815c07fd10023408148f3000498803c0ba03001a40266280008993a18000408023ef001170800e03b9b400783f5f8c00cc084938500034480a24955d8009006fb380034034440003e02ff8c0030ca7b6400643c2904004ea5c48000965ebf2400ec08047dd01906c80120c2d28003a0807e010024cc8062080113900152081240802a2505011886a40882a6f000050805e0b2cd4000608024d7010158800c04629000f00214b00002095514d00001c800411e50c00921377e000100800a85208c80800e081e911000e14809c0800e710030ac801808001c900d31c800a0801003005ce8802608005f3119384801e09c020008a065324005414fc2400900805e13025c7c802a0802b690b67108030,
  0xc5c10002062e31000124f9ffc004e08008db399fd08006485aac00ae0841975000088809020a718000608017630990ec800c0683bc000c08028130c750480160802a2f0338a080140a23375000008826808000c10a3f9882c00f8a080058080668900097880200800101080015b01c6590028097725700001880140803dab005200800609082a70000148070080033516eef48084080254b06f9e480365bfce00140080040f309560808408004bd003728806c01d6c0000c08067e501be188022080044963de9c801a08009ef0cb8908028080002b080008b08f8e102f0028b8000820845e2300024c8114080035f0800593005fc500c001a4b401ce06ebf800d8090b580156081110b002364802c25f8f40006080224f001b08800c0825a2d0003a08012080039716f42c802a080385f001f488006082893f00007c8004080adcb0006848224080034700a47480485271c400060800a630274f08006030364008a0a30f000f0,
  0xbf5398010a1bae740216080ef9f000ae88114b453000070080b46b0001e08224111158000a027d8c000208310e1000640805404c6480024080634f003e30804014dd5000069cbd3c001208008593b66a080500800137035780826e08001376a962c801e08023530043088072080227500c984803017e5cc000c04faf4001434d00c000a1f6fb0001a080e66f00026c801608054fd005d9080080800f47464ce0801e45e0d4005a08e372500005080b28da1dc0606080503f001e0080080803565007f7080ca080003508000710a6c5d00320800065062ae8805203b85c00320800f95006110801e080a12f00cc8c8012080010111a8f0800a08def7f00003c806208007e100506880280800ed1373e18801a03049c00282c02d40074080c145000f148028080016108003d700d8cd01743522840026080010d080075501083900540f1ed000240806f85007b9880820800427011f94800c0d3a34004e,
  0x800c77003f788006b0bfa4000802bdec000c08009c71bc70c807208127c9003dc0800424c1080084a8c3f000380801655254540804603c6cc00aa0803c6b002c608016c2d654016a088da690000208024086887500002880a208000d308006fb01a5e5002a6e4e80001e1e7c040028080087100a1dc801a08005fb004240802a0801c4f08282c8082181428009e080064703172c81da4f0b8801e4143af0001408003470074488054821560004208155fb000724804c080f2a700093c802436b49c003e11de00001c0802fd10564788026080568d01a5dc80b80800c2504e99c80260800e1d08764081120801c81001e9c813e083fa002b808be56500003080380800e3b5da7c0807653c274006208016db0014f0801e080df5b00044c8076080014b02c118805408003d70711c08002080036d005aac80300802c3902243c80340801a69001a34804e0800427250b1880500e57980006026f240022,
  0x8011a100d7a080120801c450112448018080002906dcd4803808131ed0000bc8066080076117b330800a01aff40072080229f0093d88080bf5f28000a3250a40032080020b0b6aa080068bf76c00160864837000078804a01d6a4001e085d9410000b8805e0803aa9001aac802c08127d300028480300800287006af480fa080138104dfd0821e070834038e08001af0b7a08810a09c514014e080160f00f0a8806604f89c00420c8d480098084bd270000f88042029fb400de0ba518001c0801421005bb08018271680007a080463d00334480400800761029ebc800688200000f0cffba00006069a8c0002022690002abd7e5c0006081534300041080460800aed018894801e080564b006c4880482e23a800b005d00800ca0800185187284801e020e680062080013701f26480520817063002940819e3f306c034e080073700c288827608019791488548012,
  0x8007cf1bc584800609ef80001c08020ff014658803209feec00dc08032090079bc803c080cc0d0029dc804e0800b5700b568803602abdc001408004e106f1fc80cc0800f95040b9481960806d270045c081583fa63005f2080c2530001a4801e08a93000080800a8b0018208006080040700dc4c80881205ac0008708a7c0004080046901209c800608003df973e60801a411e2c0058026d6c003e080640300cc40801e08029ed08bfb4805808014450051fc8008020a1c00c001b25c000c080efb300416c807e08014a100947080ee0801115002304802c08108230023a4808208001b1204468802a081b37f000dec801208005937b8a008002082407f0003c480542bcb3400720801fe7000830802834e1e00026082ba7d0009c4802208009a31016d081162e26440024d60aa40024080c1c3001fb487d83258540030080038b00f5648036080149f000dc880600802e250b5f688002115f84003a,
  0x8009490294c0800880eb10000669d84400161017d80044080008908001b70daad1000c59df0800720743bc004008014b10037d48074080010d0aa04480040f14ac003e08003a1004678800a01e56400e6b6c5d800b42e00400130ab2ee00236114964000c26151400be080036d081960802a0821419000234800608020ed14f280800808001eb0466708016026ebc004a080de59000f70800a033e1c0036080e017002eb081a6c86f2c0138080cfb3005eb4826a08017bf0236e080461b08dc002c0821b7500074c80880802d3b012804803c11b584001208007db8f93d080780e40600036080263f010b0c836208021dd019c9080ea036874000a0809ac3002ad880320800ae5032864801c080008b1e8304802c0801a4d03234480280801993013aac801408096d300092c800a0801ae3007de8804e080dbaf000174805a08005030daaa8803c0800649009fc08012080908b0014648008,
  0x8141af001aac802605f458000c0806e81003b00800a08279a10002f480180d4acc000e69f16000420801b7f00626c802e08239d70009c0801408020c5084808803a0806f9d000e04800c6c225c0012020b3800120800269080047f00738d005a0476d0000208005fb00c8cc813e08001cd08002f5029b3100840cc39800d207738401920c85c00360191b0001c20801b9d00437c80066b79b00058081e3b50000c0802a080011b06fdbc80620802681024c888114080045509428080a206d7a4005e0800b2d14838080120803cf700bdfc80120906780030083cddf0001c8805408031990154b0801212807c00121f5378005601e52c000a0259f800240802e93001fe08134083f0eb00006880ca08023c502c13c806c0800cbb009c3c8056092120001e08011ab027b5481cc0306b402a616974002c608083ed006e9c80b2036ab00068082cd1d000980809c064e880004,
  0x100002bbfafcc802a147ff00032025d74000cd6ad7c002e01f428002a0801cf9006ec480060805c890003a880140800d8d00241080c09a91b0003612489403d8052bf40010120fb4022a0805e73000680802e080004f038d0c80601c659c003e0800da300f958801636ae24000e0801ce1011fe0804608007b508a48c801e08010a3193668802401aaf0006c0edac8004e08000e30160bc803e05e5a00012174d64012c08046d50012d4804008010af001b248006756f48000c080075702958080120801e490044348036085bfc100009080080805c3302542080a00800d5500de6080560806a8700025481300f56ac002608027ef01a4c8803009d07800528c1cfc006608034f1033df880a217f7e402d80829b690006d4801e0800d0f22bdb8802e0a2b4c00f6080001f080004307d1010060080130d13c2c0801215fa5c0380080016fb5cf54807e080061102aee0805e,
  0x91144001202bc2800162d91a4001e247e6000ce080586f00070c80040803dc105964c803c080735b00048c8042d24980016a0808d9b0003348016080003508001a3955f81000608024cd000624802450bd1c005427a854000e044218000a0997d7f00000c803808032e907d314808208025b1067920806605733c006603d908001a0800509023b94801e080900700096880a0036228003208002ab447d2480e20a68f00080040c300046080105100150c801a1f8b3000e808000e5131820c0c808021a100f730806c0800de5018fc88376080b11900024c80302132f4002686d9e0001207c36400520804165000bb8805a08007f754b604804ab1b810004208000df067f84805a08c1b800a20802f0b00790c80100214ec002402052c0044080019908001cd03196d00300391ac0012080009554d2e08070080540d013b0081bc08015c10010c881dc08018fd0146908046,
  0x83b28500004c802408000e9080025f05a76d0012080961f00ad08803608006a307eb848006081180d004c00803408001e7013128802a08011c305aaa4801209b46000542cc148004e2e5e1c0002089d6f90000388042080008b0a38f480120814f810005b080100802afb07737080e0080d12d004df080b808010c901b960812e080f8ff00018482b2080fad900266083c60aeefc000a0801567012480803227937c000408039a100462c809c0807735000ce480020672080010ce7a08003644ac9c01a40801db3025974802a080099b01a7f0805408145f30001f88006028c7400142073c4002e03040800620805c0b0015dc80700800fad12843c80b4055014003e1a5a30002a0a354400600a2814007c0a9437d00000c808008004ff0093ac80e21bd0e0002a08076b5018aec820c0802d07004fcc80f60800805002be88022097ed8f00000c808601ec38018c083960005e080003b51474c82fc,
  0x655d000100696f0004a081cc31000194807e08000c50498208040080a81d007b60802a078c54001a0800b4701e98880041cc530001a080094f00204480360802225001cf080040802c230088c880200801697007cd88004080023b0762608006080316d007cec8020082a74300007480c425aafc042818b7a40046090f601000030821e0cdc3c01c097d1e4000c080315d0839948036b4ba3000721bc96c0030080007f06cc3c806e080c1150093d0801e09c70bf000014804e080038b0080d8800c0910a000cc080df01001498804c3471f000140805ebb00d7c880460800829046d34802608000670fec30809a4fe6540014080294700407c800608012df001598804008024c5005808806c0381300348080002b77a7e08176386c6c004c08000c502450480620870b8007202df7c000a08026150029a080080800713215930817a1cfba40046433b3001aa21da4c008c,
  0x802cb3000538855e080029500ac3481aa08005db0044688042080663b000604802832cc4c000808d167b0000348046080552b01480880189932b80038037738020401a0f0004201a1bc0030c6ff8c0016094b60006849e7900054080048101eef880280800329017e98803c080135d001560800608c8135000084802c66fdcc0004080e9630001d4804e0697f8002a0801e07011c04804204ecc0001803a5f00038080c15b00092080520d0aac0036080d7d100039081e0088f4dd000090800e0476140018b5537c001c5f0dfc005406c66c01642d6b4400940800bb98ebfe484b27ab9d00076bc9574001a0d25b000180818fb900080080540835d89000548801c73bea0003c08051f70044e8800eaf001c002e080007f3633f080780800c2502ae40801208103db00057c8054080059303a1348002024a7000e24cf824012e,
  0x8001850095fc8046168cc0008a080834d00296480120805d6d001158814c0815605000bb081ba0800377027b1c831a08005ab002a8880be1e92c4001e08fdabd00003080020800209010d2480300900a9300005c80403baf0c00b00687c40216080049371a6a0801208012af0023b4801624c51000080801a7d092540801808009a9002510805e08008f50054b4800c0800053080009d08e4f5002c42e9b4008a0803853009950801008284d7000450806632e16400120803577005340801816ee10001e098bc65000024800802a454002a081911100047080ac24361801bc080035f00b760818c0804be50027a883b409af2001280705b0010008082cf004a7081143c47b8000e030b840004029dfc0006080103f037638805008001af009748807e1b05bc00340800dff011fac80089005ec0066080004f080008b07eb99001c7382a00044173a58000c080f805000140802a0822f9f00010c802a,
  0x8dc0310000208040080020b0085e0802c08010251a5828830c138a90016e080eeab0001dc807c08112eb00018c802a02a0d80060080041b008fe880e41cf50000061aa3cc00c20801591002d7080a2083317300017c830608019cf000c20802e0800a8b0015cc803c08010c9002e2c803e39ab100010af35f0005a0801c19007584804208aa689000018806c0640200008082fccf000370801c49e9d8003803a2e8006408005ab0034e0800608039dd01c50c800c0803a670005348002080061f012c38823e080098911a114807e0406800026080242904ea9480760800e1d1fcbd881a40cd500011610cacc00f00800101017864814e044628003008000a3080022d1d1e89005c08043af0022c08096047e4c002ebe31b8008608000c504a48c8136066b4000421b3e7c006808069c5000bd4802418d8a400661a871800ee09f68401bc0800cfb3061a4803e081afa7000698801e,
  0x80c38300a1b080100434100024080002b08003a115b929401a0800fd14b55b4805e29e5480014b73bf0003008004c10800649003231002a08018c701ae94804e1a41a000a2080355105921c806a08ba8800180330a8002408007e1008d90800c080221b12f46880260801d5d000a3c8078039d3c0130d3c0bc010e02f7c004e6080bbcf004e6c81c407123c000c08047b100466c80160804a810014b880080805705000728803408007131d2830802c081adeb000478801808113ef0001d8800c0b2df0000608252f700026c804e158708000a0f74ac0014019984007008006cd203d0c8030072a5c0014228eec0040080079f002fac8006080a793000228819e0803f6700c99c80020806187004fb88042080194914a1f482640800de70079648010081d9c30000fc801806114c00c808107a50039dc806cac76b400221c695000180819c1b001800800e1f06dc001602f1d8008c,
  0x11ef7c01b60800a610c8c988178080151f15d3c883c63570b40210084195d00005480141bf5fc0018080359b01b11c801243b7a00022080420700036c80380800a750430e4800c0800a670e2034803408035ef00d4dc804e01ca10002024703000601918100058081ffc100102080540808d3700037881f20e667c01ca083a7a100004080184bde500016081f2b50002f480062b270800141000017080009d2fb57100483ddae000607b76600054038ae8011804276803a208012b500be748062080020b016a80807602f1cc001e11236800020800685258b5480460818e7100034880020800295005b9c8016080097100493880082da948004201fffc000608037750004e880280800b9300fbe8807e0a0dac00861161a0007202416407540bc7cc001867614c00507cb2ec000aa7c670000c080025700796880a819f728002c,
  0x116e2000421adb04007a13c79803ae0a4194007808028ed0066ac808274faa8000608006fb004d64805a082c20f000228803e06b9a40040080385302ace4803c1b62c4001e0800f59005238804eb3ef14001208074b9018948804a0800dc9061034802408016e50027ec80540800089038c24800a0803ebf00345080b065a31000221e26dc005408010f329703c8024b9a48c00da0800fef185c0881726f21fc0260080461300669482da080166f05aff0811a0800a9f025194816433c1e40024080019900a0ac802207e588002432af60003c080ff8f002838801a06d5ec005208033ad0671d0802a08000c105fc04802c081a501000944802405db54006408070ed00162c801209668af0000308024089c709000018801e02c3340002a0043800180800397006da8801808002e30180288070083e95d000168801408318b5000280803c080c6850011f8803a0a52040098,
  0x80035900cc9c803264610800163357cc0020099ff4008201e0a8019408000c5121000805e08002d71db4f4800208056b10113c0801e084f59100031c804208001df569c80802844f7f000c80c9d60017e090714001a1a2df000182c4a40019234d7ac00f608006fdb860f080780802add00154080a00800a61010e008026149dac00a60800ac1001788818008013d905bf08812608001f32e51ec807e364920001805f67000600800d4f005c1080320811d53003ddc8088081f9e50002ac801a08004e103cc58803c02aa30000c080dd6f00300880d2086c01f00009480520800a3d00e310819a176e540096d20d9000180801163004ea0808e080016108003b301c5850084019b8401dc3c668c02d014220400ba04af30005e0429fc003c080343700c87c80060842eb7000510801a080051b015a7c80160800d2d2543d080321df494001208000fb08002c50103890034,
  0x4d9fd8016608002f91052ac80680801ba702774c8028080038b01013480a80a7d60d00000c800601fdd000140837f3d0001a880a6080065300f714800e08023c90010a080340b3538005416c6b000060800fe9001d4c80aa0554b0006c09dd08008204aeec01be0803bf501ade88028080ba41000888802c3edd10004615315c002c0b132c00a60802a4f01f98081229ff604005a6634b80034080008301cb60801408030850106a88016b7594c006e0265300124080535d00e9b8845c03d59000200800295080041b009af1000a0804aed0158948026024a90003601c6e400460801a870b2de88038081bcef000c08801c08000470871b080380800e57183140801c08031ff000c7882b8081c2e50003788020080011500d9a8803c08060110132e080225f9304001408ebec0018080070956e93c802a08cb545000050802a641cec00242fbc4c007e01cc88002e,
  0x336ad4003e08088cf002f3880a80246e80282623714020806e88c013e0801c3305c3e8800c0892e0004a98f4bc003408640e700021c800808004072063bc800a07c500008608008cb0186048078bd038c0016626058001408006d300b6908022080060700321c803c09ae5400e608325010001d8804c081c8610008d08012139d1c0008080410b004754801e08018d902422080281682d0002608030d70018348070080db170002948500d5b204003a06a65000208f359000300803f91003050802208002b302220c800208002f50059a880641e3d80001a0800cb50b8a748036080028d0b73a080240fbba8007844c668009637477c00ee3640e000c808002f9c407b080b80800bcb028ce080121bafbc001e44a0c0000e0808e7f001664801008003c71cf9448012078720001a061504008a080262905dc6880b4080d6c7001210821c,
  0x51639c000cac812c003c080010704491c80c80800fb30039bc848a08003b90540f080129be8e40014080059500b5f48046080074b002e6880a4080864d0001d080d608ddd5300006c80380409c400882ef7ac002a02fb50005cb5125800a00807dd50186a8806222a3140174041b1c007e3bde90002802c6a0002a68b31400ce082c8e7000070807c08032350088f88024128f700036080011b02c184817438c784002c086db890001dc81389504ac003041cc5402be080041b1f9f2880280caa580020080027701e098803403c540000608ea15700003c802a0843195000060816e0808207001b248006081b7610003d88012080183b00e01c800208002590a0d508058079f200042196584004808009a306de84806c080006504281c800208328c1000910810808044a5000b6082e8047690001008003b3014010800e9cb86c00220807033003ff0801e,
  0x808717000244800a0805c330251e8800cb0cbe0005a080afab0003cc8014080017b015fac801234d32000520806b410078fc803013a934007a081d7800465007cc012208110f5001258813c085541700006081bc121f08005008042dd0153f880127d11e40046080072700241880261dbbdc00480800287035df480360841c9500013084d8080043fbab520801a0800c770013c4805863e04c0042080275f01c8d8803c08007c30109808006082dc4d00029480320801499003110800c083a853000598801c0765c0000c08002e7125ec880240ae2a000e6080161b04bd7c801608fb38006608010b1037f748044080139f003b74800c080531d025334805808000c1112164800e08e71150000708010080115900177080260d79e4005a09d5b000420841d3700028480d808025e10e944482b20800ac1035908805a084ca5d0002448016081495d0000d88006046b84001a028c88003c08016e1006ce0805e,
  0xdac380017801ae500014056d88001e080052948ffbc838e080047f0eb4108008038000008e08002ab00d41c800c081b6cb0005948006d233c00042512f7c0072087806b000138803ecd70bc02da066dc80194080179f00340080181d92d000360803d3f00bf2480881e90cc0006485b080024080001d08000c74dee010018080283f000b108054083e479000138800247faa4001208000e903af008004096a38005a0801139003d14800c82f59c0042566148000892d9b8008408011c546a9b080400800761cd9b30806e0317e40108084ca4100004481a4080d45f00022c82dc03a7b400720800aa92ef34080640800565043848801e0806dcd01c9ec800e08245b9000920800a0809a1b000534800c08000fb01746c8014081d453001b44807003e9ac038a0817e310017b880a408300bf000350801c080aefd001248801408026150061d0807208007f700efcc805e080b8af0003308002,
  0x8ed4af00004c804e080235301f8e88024228c80000c4a94f800520a3faf700000c80660800bcf0fa128802c0921a000401c6aa0008451508802e208064ab004a04807e22c6c8007407a930003c0800f170af298801208095bd002bf48042080e76b0002508024078458000425c800002c08001e700d768804e080092b0061e480360c04a000060802e3906e62c80343ccd44005015e66c002ea63350002a080023308003a901af7d00ae0571800512080003d51fa3c82da08008bf005fe8802605995c003c094264000a0d7550001262412c002c025874002e027528010e080115f00b22c803e08012410029e080520a9e24001a0809c670002c880ac0800209a9d0d0800808320ad0009a080180801393010210802e7a2fd4001a14312000069bdafc001e5b0bf8000a080067f05c0948032080056539c2e0801e04c25c0072,
  0x8166370000ac811808020c5073734807827a4dc005408020470311f480c02c58fc000e0e2250003602d97c00dc08021f106aa94849a080011b080020901fb09001c08092710013e080780803d2d018f90807a08004a900e95c812c08e9aa3000014835e7fdec8000c3479d0001e080470f00582c8036948ca8005616fb040036107a100046205c8c000e11dfe8001e0801169001cb4802a0312c8004e4acbf4003a08000c71740a8804e0960b2900000c801e0800bc3911790800e052cf400520804723000330801e0244a400300805a4d005034803808005f3009ae4802408005d512a0c480460803d1900939082702f1510012e08042730076ac800a022380005a01d8bc033608b1b45000060825e8f400c000e080e609000868800c89bd30000a080095502eecc80740800871147e2c801808030950005bc805499edac00240555f4000a080150b045e40806e,
  0x1080a400780c3b7b5000004803a01e0780014b58290008208011ab003e1c800e0801a6b002150806402524800861fcbd4001608004d50a1c70802a1f8d5c00262206f0000c085c335000038803002c588000a0800d3d03fc3c8050041f14007c2f73b4001e0a1f700006049aac000ea8c2c8000615a2d4000401debc005008f92c0006a12b38004613671c00f8182b9c001608011e7081f60803c7ab45800800b6ce51000008805aae9ae400b85935a40182976fc005ce8d9324001818c4d4007e080b50f0002e880080800e572bfda8804c080021d08002b3028bf10002391ffc001811ab7400886eb0a4008655bc800058c9e7f0004434d0c80028510b58001e069b0400620801a7d10fe38801e081056b00010c800660f430007608000b308001c10d30450038,
  0x2c5ac00180ebcdc0070083c07900006c80c6080a1870007e0800c0496f8009e4a6c54002a09e4bd30000088064085ae35000030804409ee78004e0850ac00180800a991db72c80a80804f7b00140c801c080048100acbc803e01d078004c02e080001a0816da100014c806408aba9300008480a80802d3b001a64803e0b8ce801500800e350100b88048027f0807aa322114008208034e1009bd080180800287230700800c08001c11a3da880360b99040054083d6c012e08c68d50000288016151d94000c08429ad0004bc803c0b02ec0012352788000608d0817000024803208053230021f8800c01ecd00018024020001e0803d85020aec8022084243100006080b008008db03b80080180803127065470802a08006fd40dc9c804e0456e001060801b6b03a8cc8026036c5802c2346fa4003607504804382f7018002009c2480066,
  0x80009d01ce84809208005b3003c70803a03d8b400383e144c04600804bb501173c808cace944003c089104000c080753b000bcc806c08d90400224c4e68002a0d8bdc00087df5cc001208088fd000640809601e33400220800c9d009030801a08023a70cecd4803c04809400280800f6b1f307480260800581050c988006173d1c0024082785900008c8046080008b3027a8813a080023b1b25f4802208003d700f6f08060080becf000210808c0838dd70001e8804003f58800503d1018000608007bb01156480184323340052080033b6a72c880360800ad9cd269c80540804c7f026a9c80d808000f146efe48024080a9850012fc823c438614001c54c93c002c08108a7004d2c800408000bf0812c486922f249800dc463020000e08d9ec000a081fd7700105080142b119800180579280040040908000c0c900000182ced7000aa,
  0x4653f0019291bb9400c65552a0007208000ad0187bc807a080359b019238803008001bb6b8cd880300de418000a08005fb0033cc806808001cd2911f480be08006fb06bc28800e8551fc000c08000890800101043f1d005e080035912bf28803c0812e9f00084080321000049b01d4c801203648800520800d8104a61c806e08279470000b8800603affc000c1bb36c004808051cb021cc4801e08025730019d8806a080229f000b7c805402ba9400680f3e7401b016dbcc006c054364000408001c912081c809c0801b9d001854809008007550278ac810a081084300397080840805fd5000398801e181f64000a080011b029a188048080d88f004758809802e168005e087414d0000248014081afe70000ec800a103a40001408039230004e8800c0801d6303fe80800a093e04005c0804f6700098c83f4060ce4010e094b90003087dd10003842d22000340f70f80012,
  0x344dc0072243fa8003608002950088ec80122dcdc800120806d4f000bc4803854ebac0030081405900091c802806312c0038050e040018080a13500120480340801acf000b4c8044080047f8b085c80060801ec506b368802208093950099cc801a107440018a031a1c03c6972ba0002a113ab4001e7d28f0003607053c001a2d3a700084ca0d3801541955400050087363700002080780829f00006ca51b40006281ff8016e3d34840082080094f005c5880680800cc760662880100800493007f08800e51af3c012c1652540136083e0bd0000488008043478001c08017f300c4e0802a0800d037e8f6480605c297400320a35f8005a02c8b4005a08002c50df4c080529132b4018607f8f00110b104300016080227300bdfc801808000a7043d4c80740950fd300001c82862f4ae000a8,
  0x802519027844802a0610c0002a64051c007e096af000120800a570c82f480700801c450040ec805008005bf0d58a48022ae23e80018080079f012d3880483ddbc800180dc788011c10eb6000d6080061701956c80bc080062b0e9aac85761fba7000229a8444001e080a931000330802a0800151017e14800808039950010b4801c082fd8300021c8002080040701ea7080760804be500b3c48086208418001008087a9000ca8806e0800f0d0b311481d40804a03009d04800c0236cc0018080567500032c80280823ec300104480cc7278e4002a080035902f490800c081a0e7000588800c1dbfe00008bef8500034b55468000606b01c00e4081d0f900117c82ee0801525001d58846408035a10212b08034081d6e7000cd8803808680f9000028801608002a54f2e1c800c08005bf0257dc80746a5b6c00402113ec004ad686c800060800a2100babc8082080050b355fc8801e,
  0xe7dcc000a082976d00015080380801ff30102208030019fc00066080017b1e116c806c080a0f30001948714a116ac004e01a878026e70650c004a0410d8001c08009c702877080601d1090000205459c003a0c2c28001e08200e70001ec800c5687f400440800c61019afc800a0802605018d38800e0d414c005a08a6e850000588042078fd400100806ceb0005f4801a082e2df000460800a0800049080022d063d4500627b0e18006408004bd017dc0804a3e09ec00340a55bef00000c80ec08044c90012ac8076080737f00fa808138076e3000d208013ff03fcb481220800dd500318880480bc97803580800407004de8814c08003059781f0800a0805455005244804abf36980018080877f000c38802a08000df0500148012081c6a3000b00807012a7a00048081a785001a7080080800281400880803a0802405003eac805008033cb0004fc80f40a0714900000c8098080016f0fd2ec8060,
  0xdbdf08001408007db040e20805204686c00742b4bb400280802d4906762c800208017a502a44080280800985006630805c0817b5d001168801c08002c50a48808014080676f000d48800c08001f7157540802e08025930018fc81140831b89000054809e080081500d280801008011a5001920809808003e5450790805a0801eef006c348004882f9c002c0804c210011248054514b5c001c0822bf7000fb4805048097c004e080098990e0008018080026503c6d0806c2e9118002221b58c01167ba92800d009517802640a6620029a09bf40300000c801eaa34900168060de000500dc34000043257280078020dd800380da348002e0cf504005a082387b000a3880263c90d400580804c150003fc80860442400012080599900343480300ffd8400041d2d1c007408cc9cb000014801627f660000823bdb0003009711790000108006,
  0x8030fb00d48c80220868b0900004880420802fdd00338481860800665006e5880aa354aac010e081b7c1001b28804208001a501460c804608005c901c038800e0803577002dd4801808009430d0744801624d35000806cf71000dc4bf5e8002008004b10196e8801c08105f100018080140802a6d00afd8800c086843d00004080821933440092080d597000938801c021ae0004238ce8c0074b61fac046c6fc51c0114080fe69002eec811c080671300109c80fc391d4401ae083e4910001f8802c01cf90009003e9f0000a036e7c000c6ae15c0006080013d50755880684253f80006d3813c000c28e85c00820803121002ac08038045f700004080023b01b978804e080017b00f744800c0800a9705e644808c080cb59000164809608236ad0001d0826e080019917f90483de08013453d39388218c703a800340f44a0003e26563c000604ecc80028,
  0x3376f800601b4de803e4080035f0800599004cb100d20a389c0068080170f00296c8028080a8d700026480f201a068001808021c704e4d8801e58c8f400540807b7700fea4807e0802669001a4880060822c2d000eec803c080102100143c80580800b930063e480ea080014b080023300fab1003c08554cb0000d8803e080028d080036d01aa15001e087200d00002080060871f230001cc804e0dd278009c1714000012080163d03742c80106805d400540e62d4005c0800115080015b0a3f95016c02b0bc00fc0806887000b7c800c291ec402240800083080073703828500f00800d875303cc817a1c8208000a0a23ce100000c800e183778000c02dad000401552500036080121d12a4dc804408b267b00008c800c08115f100178c808e0800a9f014e08810204695c002036dc1c001003611400fe050d08002e0800049080015b6f69cd01b20800b3f0b8f488346080628d015624814a6fe83800240b4ae00032,
  0xaaa03800300907b8008a085ed7d00007480ca0479a0001208001c10af524819404c38401ec457294011808008a501c5cc819802679c004e79fe00003006fa20006e080052701b2548082064d4000540804b430008588002080022304d12c8012765710001c0800d01076278805a080d1170002948086073828004e080d981002aec804c04efb4003e0826189000848800c051050006c08012290011f880120800071080044f086fd5004c069b340030082e8f700017485880801b370086dc81080801b65010614829ad1cf88007441ba000042080183700544c800c080460100163c807601c90800d2ca0314002a080fe4d00048080560800281014cec801002ca54000e08001993f558880100801d2100208880080d07d800842047a0001e131f440060080002f05ee5c80120e4c40004218380c00182e0444003c0c692a3000004805e,
  0x80085143ae4080b4080013d311ca8805e0802e3700075c83b0090d26f00003482340813d9300019c815645bc7800100bce08000c0802d4d066db080a20800199080043f00a16500960804e4f000480803808011ef0046f0801e0422d4000a080008b03cb4080120800b03005d54802a080042d005a78801808005bfd496288062080029301feac800a6975c001d60812c8f0003ec800a080146f004980802a4917fc001808004a900363c802408003a1c104c4803281539000460801e890dc2cc80600800a8500855c806208018550181c0801655772402e2080016f16b7b081dc080c0bb0002d880540800ce31bb290801814d1400006080017f0a30e4801007db8c001808010bb00b42480fc08035d500227480300801e4901fa9480f6080008908000c50214e1009c03f8b8003208004a377ce3c801608187c300031880080804679010a188066089163900002c801622fd7000320861ba900004c812c0800fb3002b64811808000434a034c809208201a1000140800c,
  0x803aa5011a50808e0803dc102e47c80b408023450034ec803603bf40000e080625f0148b4800a080028d1599f080080800329cf8c80805a8412dc004e0817e15002690804005af9002f4080215b009cd88354080004f080016f0d65610012080722f000b4c80200277cc000c067244003002fa9400040801d23000ad4801a089e5ab0000288066041be4002a08086f5003628807e0cb6ec003408059b100087c800c901e3c009c08070a500ae9c809e7aeca800180806085021938804810923800f40d14f003f80822ffd000620808808060530004b081f20812b8700069c828a01e9f8001e0802c770655fc8016030570000e0800ed50821b480240800427880bbc803a0270a80002080137b01ca0c8078080360500080c802208000d315bca0802616658c001c0800e2135c9c48054080003b04cb84800e0802c41063d1880040854581000090805c1594780112082d4f9000174801a0cd4800060,
  0x80079f383560803408024bb00df08801e082b89d0005f480e40800f31010a04807206b6d00036080038f08004a3007e9d00780801777010a4c805408018f50c209480120800b11016c388036ccdb6c001aa8c6b800820ce9dc0084060dd4004425204c039a08004eb00f9c080c60806c970033548044070bc40028071c1c011c0419bc005208007ed11bf8080080920a4f0000108208080546b0165608030198c00000e1fea240024081aef100079480c6080098500ecb0810e01e10c01c80c2ca0d0000048006a5c968002808000bf2e5b588032048bfc0034084468f000204804408ed3ef000014805a08002930b860082880809b7700bd7081180e94c0001e03828c002a08000ef01b3f0800e0800b93091f3481002153040030080029302eee4803208738550000d08088d5b04000b0031420003ca5bba8002808743170000788084074a300050080002b0bb55081e0,
  0x8003f11bb244801e01ed0800540800071080059905e681006c433398002a06828c00b40800a6122835480fc080c57700450c8108080071f002b8c81220b516000220a6553100000c805c5ceabc005415512c003408013c30be4c4806e109708001808698d7000148801e08002a107640c806aacb9a8002603647c005228000035f205880b4080ef9f004920800208000c127b534806c08011ab07c934805808000250abd5c80f00826c7b0008f4800c08040b10004ec806c0801d9500663c81040327c4019e080062317af8084ce1a0c1402a60634e800640753f0000e08bb11d0000a4801808049e103a664800a08501ad00003080242feed80006019f8c00140bab440096080035b03072880040800a6fd305c0807e8b815c000c02bf2c0050ae02ec001c0d2d5c001e532938003c081fdb90001e080624fd69c007e080139d00aba0803608000c50df094802a,
  0x807d75001cfc801c0800c6156b35c803e08000e925fdc880a208001b106363480ac08399f500027c807208019a90714188138082bcd3000078800ea902140096617d10005e08017bf008bbc802008052810200e4800a0800185cb34008026080da9f00031c801e080006b0213c88046080972b00063c803e0801091007f3080a2154ff4012c08002650189c4813e0800d4f0011a88300c33a7800100810a7b000828801a0800a7501bdb48046080b501009a38804a0802db3000f2c80460898083000108802408024df004fb0820a08121a500054c800208012b33d9d788036080166900529c80040a6c8c007e1449a8002a0801bef00821480140801b2300e36c81ea080078d3cd45880e67f5b5c00fc08027d10283dc801c0800409005d0c800c61d43c0012080002b080028d0ea60100540800ae501c128803094a9b8001e080ceb7001014801404036400a2080232f0012d083c60801bd1011abc80e40b4c14009608000350aafb080480801cc900ba4080ee,
  0x8022f7008b18801e5873b4007e879440002a08011a500d87c807c0800d550415d48024a4a09c010242a008027c080009d06237080ba1d0cf4008c080142f00e2f4800c112e1c010e47dd70004608020270a965c81c403264400ae08061ff004000800c048a58005e48cd74009e0805107005d1082569733bc0008080094f0549148048083032f000104803405afcc003e0800c250020c08006080075701e3ac800a0800c110079e0800808001cf105610800a036cfc003c02f30400d408002092672e480401c950c01827900b800f4bf3a300038819e8000120800359106fc480480804b1f02c6b4808ecf33900026080d3eb0003d480460803d9701c18880440800cbb00185080720801a9301a22481de08016f70159f083180800e7103648080120800c771db44c80500b1ea400841af6ec00e22b6350003808142c9003580801c034ed80026,
  0x590ec00700800c890ad70c800c5f75640032080072705af808094080188509a098802008016d3001c18803c08005cb03a0a080060801b31005014803008068ed00802c804008012d100228c8060a3890c04643b8fdc006029ab2c009c08043bd002cbc801e0806ee30011c88036080908500067480c409161400a8038f34005a08001753bac0080506cd5a0002406030800b808047b10003188008080442300831880220295bc00c2081f6970004308088080152900c0c080300800a63018de0807e0800c9100195c805c0801777003994805a0800287008bd8802208041770082d4802496e75400367d3d00001e08011271748ac82060800f5b45ad6883d2314a5c003c03b3bc01d8080023300a824801e036930000c08a4980032080a289001bec802203dbf0004801ad60002a0800ce5002dfc80d40800c953cd16c80227874a000fc046cf8005a085658d00003c803e,
  0x80033708bf54801c085253d00003c800e08004cd1259d880be080012501770c80e405d9b401ca92851000721655fc00180fb18c02d0080003b073084811e01b1e002c0080022d282be0800a80787c0006080107b005d008062087f04001e01de00002a080a39f000164805e0218d000200807c6900ff50804608018c12063f4801803971400620800aed004910803a08003b3008bec8012978378007a0834ad700024480820800685043260804e4fcf5c003cc1edec01e639b040013408709800d2084bfc500016c81360f673801200800b2d001e7880200800653070ce8806c01fa9000120800d8101a17c80540f754c004c6693b400180a2f3c005609d63bd000010804008001910a1c108084051bb80014080ce7b000200803001e4a0002e06551401dc02c084009aad5398001498d4900022081048d0007148008,
  0x781bf4004208005d5ba272080124f421c002a954a180006080422300b2fc807608019790015f080241525c8000e36d32400cc7ffb140094080026500f4ec800e0801bd70091708060030c50001c08001af00eec880680808d850022b8801c08000df08001511ef4b100a40801675002d5881d208006232eda24805c080160900130c8198080124108bc548012080028d08505880360805a850018d4801c08026830191f4801403e6fc001c18d32c005a08003f5a850408068a179b0000c1013f8003a0801edd00bc94803208006491ffd0080524f335c017008004ff0751b4843608000ad01df1080d4024628001609ea2ef00000c8018080e453000804800608005a7002700802c092d28000c0205d0004608633e500003c820c05b64c00220d7f58002a081df810003fc80320803445008c50805a080f4090003348040a4622c002408024f50017348002083b8c7000070800c1b75b8004e,
  0x8b6dc0108059a140120d29d34028c08100fd002b44801a0709b800708d1518001a220ce4000a084a4dd00033080022d7724003c080a805007454826a081da7d0008808150080c86b002aa080ba080673f01b65c80640802e7f028c44802c0801f9d03b7ac805e0800d21006330803c0800a492cdd088006080215b00c03c803c02231400121ce930006c08437801a65e867c008a0acfa8018a0aba8b700000c801203510000020802c81000c348094a86bac00663dc8d800560809b45000c44803a080bab5006ac880183e0628006c1456e0000808713000040d23d8005002de1800a00802831026c888014061640006c13c298009a081dab3000444824c08001c90145d4801e0c2ee001f2a2e61c013e0802ba9030a80803209c38c003c,
]

theorem S0 : RSFrame.seg 52065204000000 52065204997454 0x410400000110500114000114100000414410014410104104000000110004010004514400504114500114510114500404414510014510104114410500114404010104104014514514410114510514504514110510414514114410514514104400514514110014114114514004500514514510514514014514114510100010414500504514410114114014514110510114504414514514151454014415150415414515514514555555055551515555414554555554555515555554555555454555555514554554555555514555514515555555454555515554555555515555555555555555555555554555414554554555554555555554555555555555510515555514514551515515555555515555551155554515555554514555555554555554555555554555555514555555555554555555514555554554555554555515555514554555554555554515555515555555554555555555515555515515555555555555555555555515555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065203991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065204000000 52065205000000 52065204997454 0x410400000110500114000114100000414410014410104104000000110004010004514400504114500114510114500404414510014510104114410500114404010104104014514514410114510514504514110510414514114410514514104400514514110014114114514004500514514510514514014514114510100010414500504514410114114014514110510114504414514514151454014415150415414515514514555555055551515555414554555554555515555554555555454555555514554554555555514555514515555555454555515554555555515555555555555555555555554555414554554555554555555554555555555555510515555514514551515515555555515555551155554515555554514555555554555554555555554555555514555555555554555555514555554554555554555515555514554555554555554515555515555555554555555555515555515515555555555555555555555515555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065204 * 1000000 ≤ n → n < 52065205 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065204000000 52065203991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065204 <= b) (hhi : b < 52065205) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065204 52065205 RSData.cov b hb hlo hhi
