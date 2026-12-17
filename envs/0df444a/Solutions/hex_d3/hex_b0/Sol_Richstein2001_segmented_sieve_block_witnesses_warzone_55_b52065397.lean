-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065397
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:14.083374+00:00
-- url     : https://prove2.me/submissions/669d802c-0e4a-41bb-83c9-e1c0f0d16ff6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065397. Every even n in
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
  0x818809001a5480e808003970066fc80060b080800240801237001320800e14ce4c005a0833ca30000b0804008064010006f0803008002ef00bc708014080238f0220d880720840d9300010c803c080ae0500146c8036d12c4000a00804ea1000600807808032b7002610801a23185c003a9dbd08001e080564d005d6c80240800f4f00a8cc80143ba30400640800dbd005694815ed8ce180186d0006c02040810e7700200c83fa08003711699b0801e09de240012032370000808001f723e840801003e220001a81bb0400900801f6701bf74802e081e1bb0000f080020803bb9000f2c8076080254b009600805a24a91400260b75000004576738000c3358e000380805e2b01e9108082083e3b3000474804a0800971021248800a159f0c001a080060d003bb0800c080074501559880820801bd101239c8060088685100002480420800191097ad0805401c038005a0d92cc162e,
  0x92e08001e0809841001524801808096a700419480387c8adc003c0800d13001aec801c0801609143814800c08009ef32adbc80741cd5040052080064100fd3880209f30b800220803f910036fc84a0081eadb00023c8066ae89480030d02e98000c0800abd2a02308010080835300ba9080083bff200004232488009608006ad05529c80420801b37001db8802414eda0008004b0200070080156b00108080c808093b50001d082a408d758d000078804e08009e300324c807e07bbd0002408008c30083b8800808051a1006b18803c215ec0007008001852b7460803253143400360c3c500028081437d000540805430fc48003801ad6800180800ce50039c88048b55ba80048bb95f800340af290001208d836700005480740807f3d00020c80340800dcd0c4914801e084ab5b0003c0823c2d0bd8037c080096b001dd080aa08143c002e375960024e,
  0x6953c001c4d3e14000e0808fef0014c08034053bc8000e03f16400481b146c0016030000012c03ba480002870f1c0058020d84003c080016707ab2c803e0800455007c00802808b1b45000090809208008f9062d7c80d203180801ced49354004e08003f10041508018080154110a380801c08001f3080025907df59000c0801c550017d080120814e75001aac80320800821002fc880100800cc70e5de8801eb7c59400c8080b52d0002d4811e081624f000180803801eeb00082080158f000ec4806608001e7007d408350c93ce00288080095500845080160815625002814801208076df016a4080ce01f634000408289f900063c801e080060d0f29a0802a08016130014dc803c0b9ab40066d7c44800bac5f694002008013bb0120d480cc0c457400060802bfd001310801808032d1004b4080ea49ac4401600801b8312d20c8032080080f001e2880160800fa7003eac802a,
  0x8984800727eae3400a2039850023408046c90084e881f237c9b4000a0222f000068d9174002a0800fad00159080480805f270002a080ba080258d028ecc80140ac66c002e02dfa8001a081d93f000ba4805a08000c108000fb230141003a2f739c007e0800493cacad080cc0b0688002a652c8c00bc083cd2700005c80ac26a6240540a9cdf40008676c1c001ec652e8001ccc60f000326238c4002801be7c0032020468005e0f00e40012331308001a080309100401c807008013f9000f3c80ea0743d0005637256c001c08010c900f63c8020080421901291c800a02b09800a4080771d000670805a0800137080048b011745000a080017b7f3518806e0d9e64002208006ad004b18828a15c7ac001858a26c001231e7a00048026c90029403b9f803f4504cc000242092980032,
  0x4a98940030058afc001e0801ec1002b70800a08004695d28d4800e84fec000b408005e7070498800687a49c004e0800815034790800a1f6ee400aa081189d000538800408001d334fa40806e5b32dc005216c14000120ceb5c04860eea7001388f21a001b00800c61058ec081a40805a1f0050b881da0800cb5312264800265f5400004081a6ef000108802429cbb00002080012501ef94800c0d81fc001208006d3065c90801209a80af000014801208000ad08007db016c59001e0800a6300a1e4802e0802d1d000b1080746ba008006602b99c000680a490000c180000784d7f880184d706800f0144ab80022080132d1e05c480360a51f800020800d2d006f8c805474a244004808008db2a344c800c08001a508002cf023b950030036e0c007808004bd07f724804606ac98002a07c65c01ca0800b990b31a080fc40fec8003c311170000c,
  0x3d5f8009608010bb001e0480760330900036d3b414000608000d30bdd0880623f062c00340800ed11515e4802a029a780026080402b00a604801c084059500006c800208e0d0002a0f20a4002e08003d7008940808c0dc6280024488360008a54690402a60801837011080809608004630c577480900301cc002e080d42f000708819e15d6440212080062f172c88801e0800577005dbc803608050e300bcf0804842d2400064081e0f700025880320284ec000a080017b22fb00800cb5888800060802db50018e4804a0801e2502c33880580b7c78010809052ef000018806008000ef611778813808005510467b883360811ca5001c8c800e080017503f5b080de08009ef87bdc4803c080062bd04bac803640a1d0001201c3fc0060080011509cddc828001b834002c3a649c00429c5ad0002a067dcc000a08002771bf378801208017c90039fc802c,
  0x4f90800560800949007774805216720800240803b11038dc0802c081972f0000b880340800b1b001b0080427c601400480800305006fe480621e0c58005406698001b4080036d101148826c080ef9b0062c080180a2150700001080408139f0001808004cd1511a0800c080bd710005b8802656a08c011a080be5b006208816e0800e9500c1fc8156082bc21000440812c086406f0000e880780801b250895d880160801127090c8480080806697001444806408012af01ed2c804208007c900327080380805ffb00d000802284807c00423fb2f8003c01aac000120802ab90b127c801a056528013c0803cbf003810808cbbc6d802ec0803127025b00800601d01c008c1e5f840070108f9c02a601d1300018066d800002049d24003608000bf62c950801637f80c003c080002b080006bcb42c50054a50204000608009eb06b7d880186465a8001a080ed7900314c8066,
  0x27e0e803ce08004630229cc8036041d50000a0800301029b2c801e08f3a0003604b114000c0804f1900432c800608268eb000e10805c080a15300023880ee15c96c009e0807835000380800c07be08003a09dee401ec08041110005dc822a46488800583c0a08000c080396b0081008006080038b008d54800e024d78004e096e8c0046142d70001a085d3a300002c809c0800233084cbc8004b28c3c0042080548f0029e880080ff5f800420808ba300317c801e84f5c80018019b08001c84af800054042fa8003c508aa0037a03379c033408005090259d480240801ac91a44ec800e0801f9d0062e080040809203000a0880de11b0d40050080c347009c04800c48cf2c004c08010a301b354804a080546d01c1c880becd52ac001a080028708002ef00d41900540886dcd000020808a0942ab300001480160801105150de0800c080001fa2ec588078,
  0x8004cd0eb0f880ba080bdef000b048180080e1770003cc805608ebe8000c08913f1000020803a08002510340bc800803cee4002a080009d01e4d8819e11bd24004608064ab000540806e080043f0043548294ab0d7c002246fb4800180b5ff8002608020c3001f5480be080003b080003d05b681011608057ef00542c81080b71fc00520800c731fdbe0800627a86c0032080156b01603080040800301033bb880322145ec00b80805dd700cdbc802a0800035080017506f901002008005d100e3c0804209a16c031001b4bc00500804a45035bfc801208000c50800167162da90028569118004e080145900d4dc800601caa000920800be19c1bd48168080016f1663cc8276080172301b580810208d06e500003480e80803e6500362480302a921c0006080106941ed408008c63dd0000a04350c000c0802287014e5c804a0733900022086ad1d0000e480325815a8004c0f567000061af4e400f6,
  0x80091d00436c800416afc40302421678015a08082cf000b04804408003c702a58c800c054e5c001e0628b8001c08001fd25d2e080a20800989065e8c80aeb86380000e15ce0c0072080380b008c808052027ef400fe082a3070007a08162199fcc001c03e544003e1e22b8006c0802a13001bd0801e01ad4c00ca0818c7f0002408008085a227000230803c081560500020880221046c40030052f2c01f20802c8102e95084ec081c6ed0017e88072029a3c001e3b1dc8005a0eedc4001a0800ae5124990805a080065300535c803408006a3020a8480140542ec000c3f0c7c002206d4d000020cb87c003608fcc0000a0616740128081abe500008c81c6be5390003208000430f59bc801008225eb0000b4802085a27c0060080532300c08c800a080038f03085880140800115014650805a0800f252f011480a02882c40042,
  0x916c7c002a3aaa2000120805c47007664802e080028d0d6c208042ad06c4005c08070ab00358c81d41743140064080015b05634c82b214cc10017421d3c802cc080012500d910804c080c8e7002778810a1373740052080205f00a200803803fa90000acd68cc002c38e78c002e3182b8007e16956c00867642c000be09561c004a3c58d0000606e1bc007e08009596935d8800a07e3fc002408073ab000dd4811c0800edb318e4481501b89ec00186f2fec002e08000bf1a10a880080800821003f6880242705f002c408029ab000598817219a0c400080942bdf00001480dc08000e30212dc802007757c00820b06e8021c0d85a001287f1ff0002408006bb002f7880420a34e4000a08013bb000ff0806208003fd05f684802ec9a6b0001e08100c1000624803805855c0022080121f0689a08056,
  0x15cff80042080352d002cb4804002ee6c001401decc001c08000a7616f5c803608001f70271388006080081593ff6c804868802c003c0a6f14002a08002dd015b1080720805fd5015684813a0800eef03566881d408000ad0d165081ae4316c4002c08cf10f00001c8180081261900019c800602ee70001e0806b5f00832480b80802b6f0120e48212081fc33000620804c08019c7003168806c08021590318f0814c0a28a5100000880220800d4f00a32c800608001cd04b76880380805cdd00746880220803ba703c954800808038a700af9480102e641c000608010af24dc0880240804f7b01851080081f114000400801d0905e2c080120800c5b01514480f0080011b08002ef0569dd0126080142f00f210801a04750400520f1f0803146e6db000300800617039f50800c0dd60800a2610894008e08049b500bbc88038d32bd80030082d9530004e880100801bf7075048808a07f5240020080215f00b09c8090,
  0x294bc003c080818900502483ee0802b690005d0805608003f531fc7c81bc0800bcb0024dc81fe08a8f00094080204d0247688042080771d002334807a080bc1d009830800a08009d91ed9448054080006708000f1022c5d001208053830005d080320800989004f84802869a5cc00060801d5300081080020fb89c000a01c728004e0856aa7000174805a0801021003348804808025b101a388812c0300c000200f6880001008013870044a08048084dfa70002d080d244774400143ae0440012080009d02ab608018038bf0010c0802bf900124880a803fb5800b608000a70eba8c8066087a845000110844e0802dc500887480688bba04001e0497f800344cc200011c385aa80148080393d0007688012082a073000294800202533000b20800167375384803c08002593da00481440801b310015848008080011b0800241011f8d0088af5abc00c8081aac500200c80b407154c001667d7480020,
  0x81e97700020480e4d2a08c0318da4b1c00620199d8036a496b840024080040f140c1c802c0800a391cb28480042a9b7c003e08b7edd00005080400bd390000e0800be10461d480540800d0104b4048006048860001808ff6bb00001080ee0800a7f2486dc8032019eb0003408bc56d000018808a040b3c000c02b6440056081aa110005b0825826a7c0003608173c900083c802e084b9230000a8800c6e4060004e0808bc02d21799e0037008000c154bdc080fe2bff54008a0201d000123ad3ec004008d2dc0018454be4002a0800305009768800c103b90005a0815faf0000cc8002081e1430014a8803a0e7ad400140801b050149e4804e08000a702bc008004080036d01711880cc080037704cce08060080094f02e320803c0562c800ae0808dad0002ac805408021af000cfc801a080067f003b90802a4d81a4002a198cf80042,
  0x800c8301bdc080061a22bc004e0807f4b000958810ea8411400063a14100042080524b001354806a081222700025880127a4eac002c0801b41002bf480460818df1000090803c01bd6800120800a31008fac803e037328000c0e0620001008002ef1a0040808a08000b3045b4c802c4245f4002a08071db001780800a080133700305480565aadc000280800e3b001d1080029ea53c005808000bf017a84802c02d4dc00be0800aed02326880ea0608ac057821f46402020d72e000129b59ec0008080078d90a3f4800c08031c3002c9c80480815a690009a4803a080016f080024104ab51005408004690bd10880d8080001d4c0428800c04a220002a40bcfc002c087a42900007c802a08006df01dba080ac048048000218cc8c00463a18c8001a679cc4001208004c7203420803c0811501000128801e0f7bbc0060080d4c5002474804e08072e30008b08136,
  0x80f38f00018c80181580f4001201ba080014080193100ac308040080214900e73080b00802a2f000d7081240547f8023613a15c022008001515f75c481ce04ba20003608021e500b1fc8020080127100d78c800a0819b6b0001e0800e080059500286c80220800107010800808408001f7019758802664c72c0186251360000a16fd940048099ad400440d3ebc0054075aac009620c6e0000ac2d384006c2c1bf4004e0801543004278802008002f50067e88076316e6c0032491dc801aad0a45c0004080434f00c63c8006080052f0faf20801a1eed1c003c100c84008e3432d800500800d8b03a988810c445b60004e0800641002c1c8024080a43b00225c81640216c40016a7bc9805580540d80048112938001a8b86a400164195380048080286102fd48803c08009a324cf60802008071ef0009208090,
  0x5c90c001e0804bbf00c6c88024080001f609ac08040a1a3c00042052374001e08003e5217080800c080003d059358802c0220f0001ccdd6b80096080259d05115c815670ef0004f40798c8010c0a4100006e5686b4001e080127301ca48801e2a128c00122bce08000c3efe90001e08146b700042481064ef888003816f95800040879a51000030805a1122fc001208463c9000078800208bf1c0084080055d0a8a6c80220800eef00b1488018486cd8004808027b30948488068080159b002d0882221ef28c0040080020b038214801e401da80042640f440090195c84031202c910005a0a8cbdf00000c830202c288006c080832d0022a0800607472c00041809e4004201ad1800321da9ec00ae0198b800ba27f47c000c1a638c000a080429700160880140804a39018880803a,
  0x81e5bf0018a880e008000c7080013322a199006a21221401f808003970073748542078bc000640802b55001308800208058f100baa4802aa26fa0001e0809f8f0013ac800c08011450734e4806408e9bc00061eb3880072bf70b4001e6bdfa8000608009eb0058d4804a0800985037598803008874070000e880b40838011000070805a0a55fc0148142fbc00681e4f34000a080184d016d88801edbec1c003c0800935002a3c8042080047f605a908026acd8cc005208026810302a080d2080194523c9f4804e080011501a820822a2e715c032209aed8019452aba0000c098dc8001c02f5b0000208031b10027ec80760801afb0026a0805c0800515002f0880360802a9d0033c48024080394d001054802a09922000061e63d4004c08044fb001c14801e0804f2500084080303de1200030081dabb000780817c05ef880034594060002009e1e0004e,
  0x801837000c9c8108080024b00aaf4809c0800509004c148240080036d005c1c8230081991900049c801808000e305830c8018080e0b9000f4c80340820cff0004748096080bd41000168800c08050c9006cf0809e1732ac0040080378d0396248008081207700046480d809c8bc00103aa9f4017c080e4eb000764806a025788001208005db275fac80020e254000180800a9700403080cc080631d000e088066080b4c70003ac80a8051dac000a1a40d8009608000c108002f501fa1d015018e45401fa081e33500101881f6303924000208002a500a648803608007cf1bfc1c80280826e010000fc80ce080062b3692c0804cc18f18007210290c00180e262c00561ceb6800cc0b33f000640802e8504e73880380a17c190000088024061fd00004083b4b900064880084ecb7800643876f0001a01973c009c0800f1708b474801202f920001e0801cb50ae1fc801201e280001c,
  0x561d680090080010d09b86880aa97da1c000ca592d400280e157c0012080033b00ef588006197e5c0048080025102466c8012080016710ef4880021a69cc004e4692c8001e51ec2c000c0800e75035f848076b4d1280020080057708007c30044490066080015b23eb4480d2080121d00519885820800ac105836c80d208000bf05b48082b80455300004080035b1a70a88002105b2c001c02b9d40048082e00f0005948006080658d0022b0800e08039a700232480040801cf300e7848042b61dc800180800a9919669880563fe0b4000a080004908000710f637900140801b25136030801c06a3c800960869f40026080045500ab4080220800c610013d480260800e17042f70807e0819d2700016c805e0a64b8001e0801cb70cfec480060b967000383ff640003a0d434c00428b7a7800c03b27e8002a1c1154001e080083f0105d880446bf5d000d6,
  0x336298002ea4919c00d408021dd0239b4801ca10f040026100013705c740802a43f1d4008203bbc800c20800a6fd4611c81bc01f3e405d408009770031748002083f5ff000040800a08030cb002c1c800c080015d087e7c80120802da10415b08006033594005c0b8e5c00fc06ee040114428a2c007e080623b00b4b0801c08001bb023b9880121b8f64000c08032cf0011dc800cb6a96c0014080ef63000f94802e08003d700bb80804e0806b59000aec805a08008dbd1a870802c084ed9900005880a8080022d0153888084080e98300088080d2065c3c00ca0929b800fe2e673c00820800c911ffdb8801e08008c300912c802c08817b7000094800c0803b2300a51c803a080017b080028300d06901ce08001e708002e30316ed030262dd58021008146a5000728801208265eb0003ac8054420a2400302bac2c001003a434004836423c0066061ec000200dbc800004,
  0x800fbb01d2d08018080096b5c7160802a08003971b68cc801208003b902135887fe08342df00089c80120800aed0022e880300800a636e07088028082a68b0001688090082ed9f0005e8803608000b508001f301a8d5000c036c540014080bd7100213480520966780030042b58007808001991f150880540e4f30009c08008155b90c88032080991f00053c8064080224f000b04800201cb280028080064908af18803e134c44001c0812475002d0c8038081634002408076f10005ec801c8fe02c00060800577002da88042b65d4c00ce0330b8003acb6904000c095d6c02340808f9f0008dc84a4986e2c01b0050214003209a318001c08009c791f710806e0591bc002a08022f711548080101f13a0005c0802b3100b818800c080127d068530801c0e614800080800745006f6880be080b9b7001194805406f6cc001e0805903000b28800e0803b4505ae5c803409234c000e,
  0x803cc70012bc800608017e90018b0803c30e918000a2edd6c000cacdc7c00060800641009b40805408003a104a988809c08beb0700006080240800301011a788012080187f0083ac80ba08da80007e020334000603c8e8002a501bf400240801e2b000e04805008151b50001fc80a60801da500a950804a093304000c0800e170010cc80460801e2f012d68800c08008590e62e08020034520001cbe1e38004808217f10014b8803c080040f00e22080389a51f0002a08032b305d74c802e080017f042f008192080107b03555cc2a205cf78004c080006b043800809608002230b4c6c80ae89caa8034408010c1099bb080720804fd900703c801e099790009003775001440b8d78001001f0c8001e0803f0d01d42480180412a4000801c0ac000a08221a1000078803208007cf037ba480340800151048f9c8024080021d040c8c8056080f8770020d88046080008b2b053c806e,
  0x8000c1014300806a0808d230007448002029a88000a03468c001ed11eb8004e06c26400da080077301dc388022030c5400ce52d4980036080410900055c81fc4efe1c00f00800119179b5c8044034dec008e080071f047f408032083132d00008c800c0681a400061edda8000a0802a2503927c86fe08023a70007288010082c1110004988038080024120d578801c100002512cba0804803ae3000180814a2900042080065c8cbc00180962dc006208000e30ab3a08012080908b0001cc801e02f44000042e8a68005609d1dcd000014802254f438000e080074b016eac80c4656004004e0800c6d00229880080bb9180090080144507095880cc8cb3c000d80800d0334feb08010071f70001e080269b01019480620513d0001808002590082c080a2080023307627c87020803bd70165e8802408035bd000a108028080022d92e9e0800833e8f0002a,
  0x800bc302c974800a080141b17c71880240800623009cf0806e1c4924000c04ff24000c0883b4001213484000b40c7ad800540805db90004d0801208b2b4d00007c82f4080013d41f2fc84e60802e0d0034d8808a08028670297d4805ea4ef68000608220690007bc808a0802653004d28802c18b150003a080ce990001a4802a2508d8000c08003a1c7bc908006d953b400080816da7001dbc802a0810cff000140801c083e82100004880200800151047338803633f4c4010e021f400010a14960006608008c302a69c8078080022301b89480a803ab240014080fe5700049c800408042cb02d2dc807208002b302130080a2081b0b9000924801e02d780008633995c00d0080155f004644809c080084100b88c809008002f502748c81fa3fe608008408018e5001b808040749700038c0a2368001c0801ab9018ab0807208078d3000b4c807208001fd019f6880388ebed8003c,
  0x1d128049c16cec0004e08000653dc89c804a8aa3300028080004906bc408012080360500263480f8205e14002a414e4800b80c89e80006080079d07a274804e080263b0150c080149186b800886b470801760800b3f0089a48016080015100a9b080800801337001fd0801007149000441eebb8001219f94c001c08004cf0167648072037908000c825b10002c0800593003388800609ec24000440c47c00364f5348006601c4c4001a0800611270bc8800c39578000300803e2901cde0808a44c9a400fa08001cf9fc228813808000131bbc28836018000078e0cc881da08000350736ec8066080c0bb000168807a0359240012080020b05cad08016a70f4c00140b8f62700000480425d4988005a8437640034309c2400840805ca700177c801a0801cb50050e080361edeec00281b74c4001a8051500072,
  0x8041210007e480362488a0001c08a83af000018803e8e5bcc0004522534005609d95af00000880121d8aec003c23452c0012588338005408072cb0011f0801c84b1780062080d17700071c8012080b3930032308054080526d0007d88076271e9c00680804c0d000fbc8058080de3d000b4c805c08639190000c48202080073747a5a081fa4f96640012080d98b0001788034062d60025e080002f08001eb0a4665021c08002ab08002b3011455007a080d565000128806c0805b970029e0805402d23800040800bb9324930803608011ab000e648060080020b08005fb007a35006e08000711092388036d63ed40006080c7bd0003b0801808010b1008500800a08124cf0003e4816408019a30eca4c801e0801d4100ddc880ae081c2dd000afc80069eeb80002a413fd400160804b5901920080420872e870001d4802a07e3d800c8959f98005a0815c1f0032b480780801421000ba48040190b0c010a103ba000b4,
  0x801cf9000a74800810260400280829daf0002ac8038082b1d70000a4809c0347d403600820ec9000074820436ee040028080173304224c8008b3e4a4004c0be05c0092080517100cf388064019bc0003040b0600006080006d0b7c0c800c02439c000833b3d4005408c06190000748136080e653000678804e02bb2401020550380032080151f01675480d65dc88801f2081571900021c80a2306fc0017a2fb764000e080076d0b15908036194f6c00220eca0000f0158be0028203ff24001a08000530b46688018080219500e9c880120800db7082c3c800a080001349cf8080320809b930068fc800c3eb92400900349940018052084000c1e2f740042082b1710000c8800a0811381000744808c34cf24000a080636700124881400239d8009a02e29c03c608004d56d0308805408011272835f0808c081ce470002d88006,
  0xe69b8000c08002570e9520804414da58005406019000b206318c001408060e9000ab481ec0801727001b4c80660807b1d005d40821608004c136b9d48016058db8002a01da84008409fe73700000c80060ef100008a921dbc00025f5618008a0800869009cec80180800a991345b4806008134350001fc81600808f590021fc813403141402e6080006b08001611c4a3100122cc1b4001a2a3058000408004455a7a70803e3b601400542c95040046912de0007e080033b080058f0067d50096259c98003c080017f01af4080088190b000a208b9849000014805206e7780150086a9ab000048806608019970025bc8050080b4e50006f48066082012b0003108046080035f31047c81460eff68016001bcd8000c080096b0c9a8080800800b23143480803603246400402c9eec000208001850c1bb080ac01bdf800780809017000288800c0802b310193b0801e,
  0x8001b700b0b482da164070019e080f67f0008dc800208008054e847080c604076c000a04dd9000303d9050003cb6e6f80032b1457c0076080139f001bd8805008015c5053d3880180b475850000088048048fb800760800b6f022284803c087fcc000c049044007801b72c001a9684f8000a0800355007134807209374290000308062083877d00050c802416a6e40042c7dfe0002404bcf800300800419004238860a409be4026a0801d5d02abd080122928cc003208a74c10000288078041ed8002a05e7bc000612b8180036080b4b5001a3c801018e1cc00a26e7cd800265a110c007012ef94000284d7d8006434d070007a5dce840004981684001a080015b03748082100806faf0006208048080040f003b30803a0800bb91a7c248128104b4c00c017c564012408005c900900c8006,
  0x8027e30009488054186c00005a0806d7300389481da10aad804c20398dc003208000e302639080be05cae400da08028bd0ad1808022080099b04a85c80027b201801841a59b000c008d22ef000030801e08001cd16f7ac800eb64788000c08005a715ff40803008017b90009e080100f204000060803341008f34804a08009f5da2ea080180801bef016250801e0dea04000c0817c630019dc808408026ad000a34817408e412b00004480a808a9ac0384bdd40c0064086c581000024804808020b90f546c80420801e0102e15880180800d2d682638804e320a0c005a0800137080017f02911901a63e952400c6070420001229d1dc005a0818ee90004d8807c020550008002d65000d008001190800409018e710030162d5000200823ac50005f0805e199944000808006c51c247c8106c432780036080038f03c48c8038080ca7f000164801c06a31400620825253000aa0831e,
  0x8018a700228c8020080a32b0003048040027b7c001808000d30c855c8026080002f080021d2779a1004e0808065005e6c8010051a74004a0482f00138047c2000820229d4010407c7cc00340807781002514804836956400120802063009d68801a030044006a08001012ae490803808257b3000140802a0800fd300130c805a08000650a58f8801c080002b080008325b48100080823a590001308028af90200096080102b0fba84800608023c5003e88804e28c05c003049a5d400b6323a80041204b51c006e0801ab1006e80828e08011d70341248060a07b4c00823bb02000267d15e40010080b37d0004bc80382d288400061add5800960a5424003a3e35f80018080285b001578804824064800380801517022628803a08005ab01b654803601d298002030e9f8000a2115e4000e02ba08005a08449c90004fc809a080138701c7d08084,
  0x5d163c01260805d130054588234a2dd50006616b2b400840ca44400101ec294002a076f98000208018ad003c4480280802e390013bc803c0820c090005c48060080087105b08c800c08003372a948c801e080368b00c828800c0ebbf0003c0802615000648801a080ca07008ddc8028100002bae3384802008254b100067c80126f01f00016080083f66644483900801ca500197484220805cd70019008040274380001e037fa400140826b93000274802e10464000e40801a930c53b8813a082467f000cac80064730c80022080544001e080383502f118801208120a9000b04804a080038b0ef140801c4e87a8003e08024bb000cf480a8baf74c00480805e0d01e9ac8006081006f0003208012021574003c080078d00269c80220807d3300204080a80801183075f3081b00800dd5295e30817a080160f004f7480800823f63000184846c081ea01000a8c802c027bfc00cc08006d3013994807c,
  0x8003d701476c8018080013701041c8074677ec400360547e80072622bbc0040080264b00285c80440800fa10ad6ec80280802dc5000bf48054080226300237c803c0821e4d0006e4800e0800f31217b108060695fb0032e3e19fc00146e740c00241d77b403d8080081543d5c481ce080051b106af8801c027660003242b7a4002808045f50009cc802a17e1e8001808027af00349880360800cf1002034802413c074003203715000120eab54001c08000250a0e9c804a080144d00206080040331c802a27b9b14001c6033e40020080115900b5fc8012b4d958004608015d705bc5c80020800419012e48800a0199a40030080259304545c8054080252700240c80cc64632c0054080008b02294480240987b5900000c800c677d0c00721f75f8006c0801bd10019b0826c08079670026688058a43f58003c87e3d0026c442258005a,
  0x36ef60002408176a700045880a008002a53ca818810a0974140142080078b02e14082d814b130000a137bbc000c934d340012080002b08b740805a0800f1700b694806c0806943000234825808def1f000054819208005959ddfa08002033dcc002a01f0d8001002dbb8000e03e44c007e0800d8b3935508022080096b0c8cdc804208010a30f34f8806e0802fb300724c80124ead38005e080fd9f0000fc80140808c9900065c8046080009d08000ef04a3b9003202dcec0082080143b00117080320381ac004e0800ffb0347b080524f2b640014159fa4027608047890066e8821008018d70023c884c88a7b98001003bad8001e4bc15c004e595230000208000b502310480481c1014002809946ab00000c802a01bf480012080014b08007f700cf9d001e0803d9d01f638802496f750000c08003010839288066080d82b00135c800cdaf2d400120801ca3183db08012,
  0x810f7300184c80e40800a49061bf481b4080013d1fc524804208016cf000e10804408044db0054c88078080155f23c0d880e83b66b801560d0884006e01972001600814e001d03bca80006a0d128c000e08de209000070809a0800e750012b4803e08182710001a0802408001bb0095d880180800517006b98809c08000bf08003c703ad910028082cea30001e0804a08001a306841480220858780014080058f002de0808208211af00045c805c0800b11004f9c805a080041b20cc9080b801980001a008039bf03a84082b008024cd001920800e08213af000314801c427b24001e06a77000482769c00078383250003c0810123004ae8803e0804b650003448112266fb8005608d72ff00003481e40806983012e34817c08dc24d00007480368dfe2000120800277021944800a01fc98006e05079400a00908ce900003c802c0725cc0006cee25800040800059b1b2208054080c39d005aa8808c,
  0x8cdd80002081216d00146c807e0813e7700278880168153c404bc0860b1d000054807402694400280a87140062080243d004988801671765400020800529025088800c08002c5006640806a1805c400e0163114023a2fffd8002208004cf005bec805a081fba70000c0803e9013ac001608163f70003a8801201eb7c00320862729000050803008001cd06d6d0803c0809739002b5880e8080549d0016f881b0182fe8003e0808837000a0c80420803afd005668801c080033b0f8a308002089a22b0000dc8070158ea4004e080001f0883b0800e080041b004a84819608003b305548880d40fe360025809728530000108034082fb0f000108803608011fb1086cc802a0d8978009812882800524a08d4010a03c6e000582e5e100032082a1c900028c80fa42091800cc3c6480005c109e580012080993100884c800a08003770064b080322821cc00e4,
  0x8180490001f8803e080115f0046dc800a08003291127b8814408000b50e28c083da7e0a54028e03fdd000040803491000588801805a3d80032080154100190c800608185e900047880042ae64000326b25a400161a3cd000325c1344005e08019fd0037b080181370a0004897d07000364e5e2c002a0800e2700da70808c081c4bd000b68800c7f6d60009604889c0052080001d1052d080f04a511000180800c5b00eb808032476e0c004c8be9b400ec080015b03a9e4803c0237bc002a09aafe300002084ae081381d00038480440c502a1000004811a5c3578002252fac4008a0800067080012509f93100d27c458c006ec1df50003c7e9428003a0875cd700003c803e08005990a9af8803008d72af000028801e080019901afa48030080036d0066dc800c08c8c15000014800408038cf003384824c57450c0002080042501f5b080640800a81258c488030,
  0x9ae16000040801b4f038a788018d16e0800062e42d400249809f4005c0800283125254813e084e0b900032080840803f5f0026a8804e085819500026c80f008000c7080010104a4ad0090080043f12d58c822e0802b3f0009a0801c0800f95261b28806c7c8570003e080007190e6ec80040800b15095e74803c0800815004a64803081cbc4001e140328000c080033d00d2608096c8d6cc01644d58dc005e080044307e690815e08001bb0521ec800a08159970011a080180635d00060636390005421373800140610a0000a0504fc00b008134b7000214801e080061f0d3250807e093766b000014801e08005e7280898801c0800449006300802c01eea8002e08001f708002c501a37d005c1c7adc003408000c5ced87c804826fc04001208547330000488024080001d0800119449551007e08001c10092ac808023245c00c40800b7b042e9480363fccc0007e0800d8d00207c80740828fe70006148202,
  0x241280088080c17b0002588078517ae8005027a3a800580805ad3006d98807e084f47d00039c801e0816c87000ab0802cb90a08000c080094959420080ee08496bd000114803808091bd00088c80720808dd900059080be276d4402a0080016108003ad01c76500de133cf800080b7ef800301ab2e80004756060000c080042d01954880060800f7f01460480860801ef7002650801208020c3000b5c801006993c00145eb13400040800ae701655480842049fc00140803d3700910c80544012c400fa0849e370001b0802c109f88009c0804549002920825c08001a300d2d8830e041c1403de0805f570132d0809677a1340018023d440034243204001e08015f70fa9b080546c6978001208010af0210e4800c08005cb05487c80360fd5000020100002b2ffbc0801c0801795002a78802408007730033c0803808009f72a251080280802b1307b480804e0a76940002,
  0x80dc9f0017c8805203c54c000605f2f800320831f1300010480b8080328d01e42c80ae080047f0e02988074090b0bf00002080100802ae304bf00801e0800ed10039e48026d28158001008f41ad000018802c080b63300880080b4052fd8000c0801a21030e80808a0800cb3122abc801e0825f7500029080240806b390007b881de0800425148b6c837aac51d80114080167515565080605e4bf0015010a77000b80819b35001ec080f605e4ac0002080003b05c8d0801689dc5400cc0800329004bcc8014a2698c00340804d810015cc8008080686b00d9dc80d60800503034d40801211f274006e0801f9914dac08016080e23d000174804e0808951000438800e0802f0900a2f4800a730bd8006e087b98b00018481780800115463c14814c0ded340060a3f18c007008011a73e277c81800a17b4300000c80da04af90004e080028107948c801e0800191131398801c080006d63b58080a4080493d000d8882a0,
  0x80b08d007d2c804c01bd14006e080006d087e6081b008039ef0032808024177518004008053db000f1880d8809f280032080023b0237c480342373b4002c08a476b00004c8010080094f016ddc80b401b24c005c2c20e400165de478007208012af238e5480480845bab00003c80d208000359688e0804e0801c810cd2b4803c291bc4001a080e6110001888198080106900b2588114080009d08003e50239c10048083cb210002308028080026900c120801e0800dc9002c4c802a080166d0314d0802a02ee6c000e08007610d89e0813808b21990000508124934a5800380261080034080169300195080020800071075064804608008cb00ccc0802a084aa4000630f2a0001802ce5000321580b400be362af0014408a07a1000018834e72033c0080080220f00223c806c087b6890000dc825c086f233000024800e02e780002a0800133080017b0f7725002808002336e57948018b51a9c0062,
  0x1b227c00040803509005e2c803621a140002c0253a800ca080b1f100a92c80420b60d0002c0866f4700014880540800c9d002a10807c080bdd1000198812e1add84004e08004e16fe5608028299f70004866e280001a0802c2f00062c802a03ef6800164787c400148710e4002808002b300c29480620a027000968fa71c00dc03642c00660801a350e8f208024080e287000ca880b6084e10d0000ac81320801aab0c858883180801ba70c0238800a080443b001374803c4a2a7c0030082becd0000848054080015d03489c804e08005d515f5b8805a083066b000744817a14844000248b0f680014080006d04c2b0803c08000fb01b98880427c77d400b408000e304c1e4800c157774002e0a6578006e0805e690035b4800a3e9f28010e080345500decc8056308bc000ee08020ed04b8948050081c11d00040480160800d1f7eb748813a0333a403a8,
  0x80ea4d00010c805808000ad08000ef02a8dd00121770900048080010108003ad045061003c0705a8002a46cc2c00500801ad50a5f1c802e02bc08005c080089b00596080940808cdd006f488056080156b0089ec803010e7b40030022dbc002808024bb04967480b60d7e3001c00babd0005408001b70d294880c6080e2d9002fc482ae1a8dc0008e0803095004d1c80540ac734009e0800097080032b02a34100e2661d1c01be0198800040219600003808000d3204730806408048a1020478805608f2915000014801e08079390019a0800c2a8e1800a80347d800460803e2f044d54808a0802203102af880420801537000f0c801208000892744708020a7075000240807bef000208804e01d56c00be0827d3700015081104e6fb001f6081071500324c804808010b14ffc14803861a594004608020770d93c8805c08006a30a81c080fa08060bf00309c837a08005b3294598800ad0350c0008,
  0x1d4ee8004a08006d3012e5c805a02e4c000060800f2515ea34803c080051137b524800c5237bc0064080142f00146480264405900054080138b006788801e31dac4001c08027b300416480020801c1909d3708088080188f017e20803808108c1001bb0809c0802a6d015298805eb1e76c00560f34d000280800185899b80803c080a5e300016880440800bb902308080e80801e8f001d1080cc08031ed0792188008080062b0090088028080098f99091880320c788d70000048132080009d039890807808012fd010c0081e0080015bcc97c0845c080020901109880463d17cc001204b588008419ef3000423d23cc00180800d69002304803001d18400b412d26c001e0801871002e3880420e85fc000e08025d90008f8800c0b9b60002e08006df0d55ac801208001a5168360803e081b27d000794800c0b144c00887947fc006042f5c4001e0405c00092080018500d73c800c,
  0x7304c4001403ec2400280800b6f40cd4c803c080266f05a474806c0803fad001f44800208004d500320080520801d0900e85c801a4f605800360829d350000f480060c27d000100807b71004e30801a410f8c000a28a4d800500800f7f001388803a2dccb4002408ad8c006e9cc2b000100801543001b3080140820d6b0001b880282da1b80012083152f0000fc805a0801c8b0c6ea0801408005c92a9a4880460864bfb00002481104dacc400ea08019330049b8837e2d0d9401081dc0d4030c2a34cc002a045b800004080064926f748802a080295d00461480082b6bec002208026c301a1f08006081a32d0002c48038484cf4001e03beb8005e080048152fb24802a0800a1f03fc78805408005d527d0e0804a080018d0358e48016080ea430001e080ae023004001808069b301452c80f00855fb500006c8020d4d6a4005e4e652804fe01a574029a,
  0x425100014ba22a800060801c3315579480648df06c0018522f0c0018080116334c8b480303b937c0008080051b0063bc802e08005f336514880065259540008058aec005e08003cb04be708008a10680019008020ab021de0800c037db8005c01fd300088331080002a08b2fc0026080a6d5000320828e464804005408002bd114de48388c2c8d40006080003d20a0008066080349702d5648012080083f21009080c03d2750002ca0e5480078103a080024080003b071c00800a08026b30f5f6480b608006fd200380806a0809da5002934800c0998f4001e0800283591708804e5b803c003c08075a1013464800e08002f50525e880160804ded018fcc803c2317bc011c87a9b4000a082536d0000a8806e082fb970000bc8028080074b0121d4819a13b42801d2080052f00d1dc81580a98740376081e63700079881ca081c50b0002cc801c,
  0x92aad50000188048082b06d000258802c1e496000360800565169b74800408000bf080016f01952500125f746800129af47c001408584c005211857800201c4d98003008000fb4e7708801828b5380022080032902c43c80322186600022083de1d0003cc802407305c002403128400ea08017630093188018080a0bd0009a8807e0849ba900009c8162080024b025cf883440802c410a15c082d0084b75b000160807c080018d08001cf08161901ac08110e100127080ae030284007202b79000244dd9f800220800d133f3ce4800c6dc6bc00140808af50002e4801c64ba140032111aa8004c0249300042082daf30000b4804e08037d5010b908006080b4bf00087c809e08bfbbd00009880282ff47800060800b2900687c801a025ad8001e0e85a400a60800067080036d04a1f1006e080024108007c3007ae501180804b65016cec8422080128f004640807208000a7080013711c6bd026a04dff801fc,
  0x8003590114d08024080013704b3e8801221a8940040080157d0133d4802008002334d698c801e08007db0275488004080628d00084080de0800a61c69bac8050080008903f67480a808045d9001a5c802a190dc0000c085bcd50001788046036e1c000814b52c005201b258028208003df00d26c805009610c0684038674005a5de5280042080755f002a64800a095b98f000030800c08002b30161e88014080004708002bd049611000a0800be903a50c800e080690b001280803a01c5cc000c0800c610091ec802401b9cc007808007ed001f2c801213d778005c02ba2000300815b1d0008808010080158f0025208036080035502b95c800c072e34000e08032cf0145408024081a94d001e288018021b48001c080009508000c501e811000c93eb38006c08000d3034aa081520800c5f001414824608549a100011081c808beb1f000020849e682784003a19deb0002a0802b8d00344480781921d40012,
  0x8001370c5da482f438fe8401da08066e3000298802e08077b30017dc802408007c300291c807208006a1002700805a15d674000e485410006a0800dd300441c802008137f500017c803408007db0099248044020134001c080075702a3cc80c001ece4004e0800dbd01cd58800c832d40003c08004d5014c58806e080224b02c54c80220803b9f002778804208115f10012fc8012035b80001a20c3b4000a0800841d8e4a8801e0800ae5002694801e0200400038080125f0013108070080050b337a10802a04ccec008008a59ef00002c80120aaed8003408013af002eb0805c082b17b000968801c081f0f10012608264a41798000e08012c1000c64801e08024d9000b808040080037101a10080840800fd919a65880120803eef0019bc8044080009508002950d30f5008476a6bc01cc08015c100d014831e080f9610008708014080059f2e33a8801e0802b7b07bc8c803a0800c11745938800ccf19800062023ac40006,
  0x8000493749e880361104b4006e663440000408152d7001698803608007e101d004802a080232908b2788026080092303536c808a080038b00b108806c5b54c0006a08007270038c4818e9db73001000800a13001bf0810e0800223d13b74803808023f9029a3480040800f4d0013448036067650010e080052700b73c85580802351001cd480081191f4002e20c0e800b47e3d5000080801f7502cb60800a0863fe50000248044080165500c79c801e08010870774e8800408021dd0302408032028684003c063c4c0010c98cf40054d24194000808023ad04eacc800a0954d80066080038f00c7d4808a1046e8003808298b700008880360800de5001334800653c27000600800655022cf080a008001af0a7130805008044bf0006b080b44dda1800280806511006bb8801a0bd6dc003c035494000c06bc2c001c9043a400681c9b1c00ae08750c70001108306,
  0x317128005a070264008469917c005a74fd9800766a59fc019a3412e8010008004ff057108808c0800b2903f580802a0802ba505ee5c8004080c541004b2480126c4500009207244c0054025ffc001c83b9a40020029804003c0803071000fac817a080068305ed308210089bc4700007080040800a3d0023e88060333d6802040801b4107c3208096080d5b500048c80c608000a3251f8880325a2644003c86a32c001e080035501fc908010163ef0002a059ed4002a08000fb0a3c68802008cd19300008880060d49a4001e029cc0003a0819fd50006e480183a449c0030080002b08003fb052a950116082afb500007080deaa817400e408002f508b90480e80853d4d00030c820a29d6a800980a12a801aa08ddabf00001481b0034e4c011a49fb70001003165000180803e0500bc40802c088e95b000068802a01a20c0046,
  0x29ba40092080d5fb000a0080b8080015126f5b0804a6930c4007e030500009401f5d80110080396b017e88831c29ce80000c0800683052f98810a081afc5000b44816801ae840034031ca4002008001cf010bd4801cd4079c0020be0f240052927e4000ae0203c4002a08092150004b0801e080d2f1000dd48084083300b0001bc808a04e138006607fe8400427606980014518a40002821da70006827d5e0003c0891b800420835e750001b4800c55acbc005e041df000120800751169e248078084405100009c802a2b97e800440800ef9000fe080e40800097029c4881728fed6400a2082823d000930801408009fd0061d880c4301440000608001af0c42e4800808458b9000074806a2d70b003f608005e7002b1480bc683fbc003a080018d009258801808002cf00fd38803e0801c2700442c8010080015108002a501c8550002,
  0x52e5800104a05380020da78d8001c080c40100a1408044815528007801fb88002a066ddc001250a0d000c001fbd003604486f0006c042f0800169bfd6c00540317ac01fa02f450004e0801ac90678dc80582475fc000209315d5000020800c08387fb0000f8806408339770000c08056d2ebb4000a08001cf078780805c083a1d7000058804608130190000cc804409b79400dc08018370017ac802a5778480066497d5400180f948c03f6080276b0008408204528228000c117ba0002c036ce8001208001fd3d22a4802a2b61900078730d6000720809f37000a0480902b859c013c14a7140098080011900d64c81740801181164cbc8046080b9dd001d40802ac0ff3c00300805b3d001fec8024080055d3cbebc800e03a4c8000c08052c9001cf0801c08001910149e880b008000e5013888806a,
  0x8001f3080033d03564d002a086a77100010880202229f8004008048130061c88018119c280096080016f04395c80c8080049daac1c483360846213000100801c977808000808000b308001fd0a1f19005a09376a70000148004cd2a8c001e05e5c000ae0804df9005e8c803e02b2c80034080006706cd8080140803191036a28801e0803835026234802e080028d149ac0804808000bf080017b01a131003208006d309482c80340dc8240024082922100018c80d4d8208400160816a7500295880025d719c004001c554008c06a45c008e080187d004dd080800846f250000708066080098f09e8548022080035900678082cc0800b23010a68808208000e30800239076c8d00f20800191126800800a080033b0063b480b04c5904006a03a158013e06588c02fa0803ae100040880140197e000121eb984004607f770001a080013708001f701c4ed00280341940036047e8000204ddac00054029bd80060,
  0x800c41001dec80480e808400d808000a3051f5c80520800a75827a3080960809e33004d1c80200802383005b3c81de080092f1a0b08817a080048b4a016c8090084bab1000144802008aef1300001c80060824019000938807608539b10002c48020057bfc001e04984000460825eb50009248002b141b000300809c4d001bd0802808004fd0c648080c8080040900a87083a0080164f014610808604477401d201e6000060080570501b3c0806219e01400123ff27800540800b47013990800a25cf5c009c52c3bc005c08006791b2be480240448e40072080091d2f8e8080161cb3b4004233f45000ae080529d006bac81c20800c25018690800e08020c30010b4801ea9b368000408697c30002108026086a4c003c0800ac146ab5480404894d400329d53e8002210e774002408008ad03d6d4818c08316c043a0802573016630800608022730009ac806605e2680046,
  0x82c7c0001c080007f0800097030229006208015491ed07c807c0800d691176fc8056a485e00004233bc80044080010701a1d0809a0800c89002664805a04e8e800260801f4b00265480240802203004afc80700800a2108666480a2114e7000324c6eac001213c2e8001602123401fe376d4005b4d8ab38000a75f7bc001208000fb0203a0804a080259f04825c801e01fff000300800b57148330800a0800779085fa4804208061390208988042085566900015c8074080276b032d5c804e39dfd000ae080050908d79480ac080490d0023c480600816e9b0012fc801e080bae3000d20808c1924b800122e0bdc009a080245f043890802408042230056e8800e08ffcdd00003480661f538000b808240cd000270802415bdd800d2080009d0882e4804a023ef0014a2827f401f00801d4100105c80f0b3646c00b40279540062080036d0ee510810c08007cf343c088032,
  0x80035500563485ac08009e300f6b480908f2b9c000674e74000921465cc000a0800ae7014b68803c033db00032080161901b38c80780987933000014800a08001616ee99880f208180670001fc80280804bf10035c48038cac6e400461c4b68000c0807b35000960800eb9d7fc00540822d510003dc802408017c9029ac4805408009553cf7ac802408024190a5004809a0210300014080d12f000218804205eb34004c0800295035ebc8332b76188006006cfc8015c0800d8543e1f08336311e7c001c0803b3900df8c80261f67600040080025900d4a0804a83dd54006a2d9708000608003f100fb7c80867133e000643973380042312aa400a2848df0004e08001e71a8f7480120805e9f00279080380800ec3010a2080184f6e70000c0205a800f40801f9d0701d0805608001fd1b5ddc80220800d2b3eb4408042080004f0eb2e4c0180800b8db4dc748026,
  0x806c91019b248428088a97900001c803c41a8b4002208537cb000318804208004077d685c802a022a10008c0805cc9001dd88012080138b0afaa480160803d7b0271c8802603d79c00221575a8003e0af6fc00100b80ec001e080013d06a86080540835b07000138806e1250cc001c08d9f25000054802607cbc8005a27e17400660813eef000178802a59bcdc005ad8db10023807632002a00801af3003d2081160800b7b00281c8048177d9c004e088101d000038804605574c001a4dc4f8005408003730047608012193c64000c0819db9000674803002b3f4001808098e300dabc80b4302984005e080812f003e7080841b80280072085428f0000cc80c208001cf018200806a466704009c10a2d400080847d4300022c807c0c74c400a80ff834002608080cb0041308036073e8c001e08012af082fd8801e9e38ac0154,
  0x312ac000a08046c901ad308006024d74008409152400f23782d8024c087dac5000020802a0838da7000434809014f57c00ae11af700028608340002408013f300ac688042080007f03c1148036080501d0006a88056080063d024394836a05572800240800017080014b2283c1002cdaf2d80028080b11f00a218802c7e6c40001c11d258000e6a2dac00580433bc0032c63968000a0802821006e4c807e0804be9005b08802a08049df036b64801e08010f3076188804e02f46c01b20815bef0001488334080003508000c7196f510002b55c8c0060080b2f9000a64800c080018d31e2248012021610002a1407a4003410224c0054080129700be5c80fc19d82c00ae0801e8f0051a8801ed9f62c000e085f40024608000ad023a6480ca59352000300800c3124c840803c08001a5028c0880a408d980009c08041f900ca58800c01edd0008e,
  0x843b0b00007880c601a99400380822f03000fa480040801d9f000f2480060544080074080042503fd90809a080059900cfb480423684180018cff6180012080164f003aec8020082cc41000284806008140f300058c80be652cc800302ea418003c08002bd0060f0804a59e3e4005a6be8b8024415e9400326081994b0000a483ac134e8c001420e24c00187f912400121dc8600012080b7950011148066079450001e05738c000c08060cd00abd480100bcd6c000c08f0ac006e08c0780036b7c03400060800397009bf0800a08008db01020c801e080001d3e58008020199ac00076080003d20a8dc805aa0f320001e13aed400988092f4000a08004931c28a08020080c59b0003a0800405d618003e42f52c02820828a1d0009c8819801ce5801ba08011d1082824802a0801f5101a8e0801a13cd240054,
  0xaeb7800121c42b4000a2b1670004a1098bc000c080c86b0007c4803c08004250051dc801c02946c000601d1d800380803865002c1880240257b0000c2e2f68001e15943c000a0ae468001a0800515080091d002bf5002e08009d9024fd88044080205f02ad90800c080dee3000c28829a09e53400d011c85c000e0800301544dc884e43b3e20014a8d94bc00082eab340006080cd09008f30801636e5d4004e080c8ed0002e8801a09333d300002c804c01c5fc002a08010fd2146f880060800bcb0e0064805c08006111189c4802ad28ad000060800757051d84805208002f96c1380800c0803d0d0035b8805a0809ca300705c80b60b4cc8001008006550025f880080e9c68005201cb24003c080d84d00047482fc080815f00059c84980801a0300107c8022217530003805122000280800d1f046f5080180800175041ee08026080c301007c548076,
  0x5fdd2c00de11a390002a080074504f0d480260803cb500061080580804b31000f00805a0802903000dd4810e86691000a2562f7404701129cc0306d39c00022237fc5400280f8cc40002080090501d8a88018524b88004e0e14fc004c06186c001e0802063080b08801408edae100002080100815691000480803002fca00008256bb0001c21214800361f93140006080035f0505e0800202919400400801a69000abc801a0801e95012db880160d7b44004264c48800d40815e45000eb0802808000b5080045d03b101003e27466c0058080e71f0008ac802a0800097a3428080306181e0004442b13800340826eed0002d0800e080661d000304801003366c00ae082c13b0002b880d206c4ec004208061001fe53f8a406ba07890000300569a0003208000df017e1c801c081a7ad00051c800e08004c70116688030,
  0x8012fd000cb4815c0800d81003ffc81b008d27cd00002484ca084a85b0001a880060800e8f0f7ccc8040080d43b00018c8018096b8ab00000c80080800593085fac80040800a8500342c80a80c0f540026998d88000408c1c000181a2bf000504f59d000060802cef001b8c803c085ef7f00025c8028625bfc00064d24700086080620900548c807208001c932a76080c0080040f004ba0804005c16000ae080065b4a31248164080f73100023c85d61a1d7000100800c61061a10801e08005114c13ac805025562c0180021194002418d924000403237c005a8a8cd0002a22a31c003c656454001e0800a39004d58808a080085d32c21480540801c550c32c4801e08005c903e550801a08001995b078c801042314400620d9d68004e08018a701339480180800cb972b4bc8082030288002608dd0c00820806a07000948803e020c44005e362a60002a,
  0x802ce900531c801a0810e77000de88046b8fe8400121a7198002408000b3409440800e082067100016c807003c30c0030088ae9f00006c801a1b8590006c821b18013208006fd00a6dc80281e4734007a0800337313d508028082808d0001e0801e08001b73f35f4804e57bec800066fa59c0044080306700180480700802e0d00adf4800e078f98002808001019ddfe88018128268005a8813ac002a08010c101fcb0806c0800dc97c7ad8829c62962000d608009430a6f4481bc0c14dc007a0ae8080004dad3c0001810ef90005c35dce8000c32134000167a98a4004a4e988000ac080a351000348803c0815d310004b0800e080c37f000b8481260a73aa900000880421710d40010b5e7bc005408024c5025d1c808a080062b03bc288044111520003c036ad8005808005cf002c588086080787900028480608129cc0004,
  0x201cc005008006bb005f0c80280f68f4003208023c900e8a080be133c2c0068083975500004480840889dbb000104832e080c7190035d0802608013930033948010144624000202a1c0000a086c05900012c804e080243d009270800e080e60900536c804c0732b4003c080e7910000fc8056080158f000c3880b808001613ebde881220236e40084144d1c047208017a5077d188018050fb80024080089f060f60801e080046312b364806613585800180a1d1800320289b4001c0805d41002424801e01ddf00014a42598001e31b1ac001c085b9cf0000b480260804c070130e88024081a857000760802e08156950001a48020020e3c002aaecc10006c02b7680060021d2801da381374046208005c9038f60802e16013401ee0afa380012074e7c00c4080070920b9a481800807beb00f7ec80120801da5000ca8802a080014b0188dc800c,
  0x80016100f2bc801e0801a0509b14081982f99b00168084fe8f0000408022025704008a08000350730c880aa0789c4000a351600005a04c6bc005c03beb40052b6bd1000120365dc0006080004f0800125249241005c08052ff0005788274080028300a0e080d803699000362346cc000e0895d1d0000e8800c273830006004add00022d0d63401b28a11180282080187709ac5480340819a6f00048c803822b22c004614310001be27f92c0042cdcd000034100014b06cfd8800808004430800449006609002a0597bc004c6fff6c00180801bd101cbfc803e048130031007c6b0003e97df2400580520d4001a028ab000100800e7d5450108002080157d002474803a0802333011aa8805a08002c51bcdbc8030080044f00750c806e08018070b451880886cba4800240c43b000487179000416081d07500022c8010,
  0x8001990800209019351000237c3c400184ebecc0010065754000829119c006c15958c00b208a7177000030800c080048103a098808a08000838c6eec80860806e3b002e4880060c275b5000004801608066d1008700803e080a7fb0080e4807823ce3c000c06cc040018080108508a844807c659f7c002008006d900cc1480820631b0029c068de8004203e6e4006a0803df302da80804a08606b30001c480180802e330068bc80fa06aa580188080d811005f088418036af8006208002f9061364800a080015b080045500d2f1003251188c00820800337415cf8800e08003f101e224800608039230028a080180fd4f00046080345503da648072080076d43b780807a084ae8500026c80587a4abc001e080079d011820802a03b22c001e0818df70024908032330d9c0016314580005a0f3f540024064614007a1353d000d28a253c004e087f9b70000b0802a,
  0xd8ac2c008668f4c800460800a6f18639c800208009ebaa3188800408003370082b080420870b40012080010d0800251017929000c100001708000a327f8d10036089dd95000054800e0800305626938801e08015f700bbc4800a2994a8002075bae8000a051144005a0800191080021d0429f1003008006530f4230803c080d4a50001f88060080013908002ab015e5900e60824b65000d9c8046d05720004208073030056f4800e0802f4d0055c081a2a5eae4001e5c82c0002a0801307001944829408194950006b48288210e34001a0821277000400800a023e8c007a080457f001a6880160807b4f0061ec80241d3dcc001a080295d00067080046bf74800200814ebb0000c8805e07a3f402d6080041b01b4e0801408003f1006d88804e081a05f0022dc800c0800463003d7c805a16c010005408011c3031168804e080f91d005854802a080dae9002438801c0802285050f40801208022f7130a4c80205a782c03d008041770119dc8216,
  0x830cfd0009fc81140827a3700009c8006080023b23d72080300801915005d00800641e0d4000e0a32b8001ca22e2000020a1654002401bdfc002e0f40f804aa1dd96c00540811ea300306c80420b4498000c08000250e4de08050080008b08000c7109dc100660804e8b007754801c11b1c40002a9f5b8001630209400560803145085a208036490544006a080027708009490063610026080eef1002c84804212031000121330cc0082080045503ac98805cd7af10003608042e3010dbc802a0898d4d00005081120806e33006aec80262500c0001008008ef0025e080aa08050450003c480060a51c00018219370000c08001af183d28802a09602c00460539b80038165358003608024d7006a3c80880802b6d008b1482540cb4ba9000004821cb58a6c006c04447c004209430ef000010839c08007f73e25988034174690001209149c5000024800c,
  0x80642100040c81540802d3b0027fc830c08004c74b0624810203877800b0aa8198002838ccb8000208002c500b1bc806c7acb540016080022336399080d2223b84009676ff2001940800241014198814a080057733508c800a0804e85038fd08056200134001608013ed0024d8803025f878001408260990005f0805a0800a572d24a4800c0807d8f00040c80120802d71001cc08070a4076000560ce13400900819a0b000d9c80a8046294001e080586d01b5a880227440240042635c4000e608000fb086984821c02d26c01062162d001ca0316b4002a1dbd08002a0801b23023344800a0c7c2000780800481008130804e08171410017c4806008645a90001748042080010f23b9b0801e081199900024c805a080abb9000ba080060805761003d2c802a0b7b4002b4084483300036880220800eef0030b4808c0801181123d3c80ba087a2f7000038803608112210026148004,
  0x80008901e91880cc0804133000540826a080008904518c816a080392900eab880348aae90003034a430000203daec0046080006708002831a55c1001408006111e59188042080125f019834802802a9cc000c5bf3a400207a2a2c00a64d742000a408ccc37000038802e0992dc00680814e40004835ddc0006c8af18002608009c703732480280800a210a1f348026081a6ef000550805808000970184808038084373500031083301a1df005320803d6f04a04c810403fd5400040801625008b8c8012048a98006009e46a3000018800e826b8c004c2383140018088a60700002480388e1794004c080335f01dd3c807808013d916f8cc8042181cf80012582a5c000e03f6e8002a27691c002408017950305d480121fafd8003408008db7640d0801205a7ec0036080db2500030080ba080022d2370b4800c0fbf7c000801c3b4009c,
  0x8013910057d881320800bf599fc0c804a08004250f314082501c6ce0001e080017f0227f480200b0314008a080010fa15630805a5779ac00125e25c8002203fc54006e0af65800422ce8d4006608297050007a880c613ad14007c08f9d1900005480445561bc00220806fcd00040880080d5128006a083073f0007ec8068080319f001eac812403813c00260d33d001ae08049970078e4806672f318003208004d5004814817a109c1000520800cbb00249c8128098f44003a5b5af800d20823bcd000144801e0801f9d0148f881d00a677801b0083019100009880306e50e8002e82da9c006e0838a890000b08028b21e8000d45a656800121b6ac4002e144f4800600803c8500499880a2080033d077184804808003a100b6c48080080dac9000254821008004bd0910b480a0080026506345c804811186400620829cff000cd0801c,
  0x80114510a100814a082c5d5000084806006f2f40056081180d00010081900cb0a0000e0574840004054f840038083232300031c801e5aed100010080325d000810807e08165130005dc80120802a25008850818ca2ee9800aa080ca9300025c8058827cdc00f808003fb82ab7c80040802b6f006b64803c442a94000e0800c2f007748803408000890300c0804a3979c40072204e68049817c2e8008a08014cb00a2d4813808008dd146884803a080abaf0040e08050080235300418080520800161023a548006083f2f30002d080720800a97b4483c801a07e92800340e63100006026ae400060c2e08000e0800d2d0052ac8016080014b026070801e080001d0f9a74807a01a74000fa08ece3f000054805009337400a2021068020e08433c005408019ed000dec802c08116b90046fc801808008c300335c802e0897c000ba10470c0024080707900030c82a6,
  0x8006ad00ba0c802a0800e6b0b54a080a4308db8000a082e4cb00080480180480cc0024080024b012b34800608007cf0258008080080010d0ac700802a8590e40018088be4f00001c80460817a35001e3080d8083ba490003c0803c08009a3008c28803e89a2a4022e03647000040bad98001e0ea8040068080006b08000970e67a5002a080bb690020a8819e08014bd000f1c800a17c7d8001808003291b8598804808002b30309a8803001fcf8002a0581c4000e2f8cd8006a080033b021bc4803c08012b9004ca48018080006b080036d06ab3d010811d1bc001e0808e8d0002a0802a193e6c00140adad400360802359003ba8800a080158f00174c801e080122300c0788060080033d0b9988802a080047f036144802a08000e52a78c081fa084f0af00026c812611b400013e0819ff700010c81d470939c003407a73c002608001d32434e88046c81dec00320a7f0800fc13db4000a0,
  0x80033d00c06080b40804e35000b88805c33cc80001e0801357088e7480220800a97505200805a030e3400366d58a001c806b9d0002cc7551800b201de5c000c0ad6f400380806d250006ac802208076b50032e8807e0802c5700504c8086576940007e090c9bb00001c8010080446f01f9ec8078080857b0010748006488a78001e0805cf9011184804e0236100048080061f91b540801421635800041640d000303d911000d20be02c0312124428008c1ac8700042354304007608047ed000ae0804e08000ef0249b480b68abc78004202027c01a44cfd8c020a0802ae300cc8880283a0278002a0c7e54000808077cf00c1ac80520814e870028e0800608003130b8a6480242011d40024520c74003e080416b032cd880c00804b31001df8805a080071f0020d482580cc1f403ba08026ef00c4f080b408050d5027068800a,
  0x6ea9a4018c0800a3d1efe9c80180802051037cc4848c01ef2c02e0081d9dd000c9c8012022488006c080028d005af08030080197903d8f0808c0804d33000638801008064c700757880060d10c4007803258c000c080026b034c8c801408726df000034801e08004ffb6e1608070080146b0090c0800e080f99d0005e480400802363001fd4801e0800b9b004518818c08002a10096908006c3eeec001208c5ca700006080020800ffb47f00c80363513b00016080013300fdd4801e0800bb904d058806e221dd4002acd3bf80012085432900008c80822069d0015c08084470010f881ee1a4c34016608019930013b0800e043114003a0800a5702cb80801a9795ec00180800dc7002644801e08009fd0134608028056fd000840454f801400800e9b02a3b8803c01d5f0015c0f46d8031e4336cc002a0805d05000d18802e0801763011ed480f6080838f001500801a5492b40016,
  0x1be3cc00ba081a0ff00042880046811500002171afc00a0140b140062080351d00140880ca045d5c00440781c4003c609a8400280a49de500000c805a0801ce10007b080305d99900026080103d02e924808406cf5c002823588400fc08037f10313a4801a08000950800107178f61006010000250cc2208006080470502f42c800a0800065032dc0802a0815e3b001c8c81e2084a507000058802808016ed00187882e2b67f6c001e0806bdb000468825a0804d0502e2ec80242c0e8400340809aff00057c81f4081361300010c801c02aa440044086888d00021480280c0bf4004a0800c61011c6880120860b3b000104800c41b6ac00340800c0b002a548170080188503162480a00800b93001d9480f008000d304afdc80b608008512dee18800408008830049b0800c05c7d80026098204004203aeb8000408438950000608042080e01d00123c802651c1700088080003b08001b1657601001a,
  0x62075c002803a47c002c02a344002418565c003008131cb001bc4806005ebec0070080315d04491c823c135d34000a080001d1540388002a4d5ec004e080f30500036880660800cf1001d2c800a08002c5476448803c0800251008a6080c608023ad0022bc802402b5b4006804f86400ac080032b00bb1480ce9c57e801f802a45803d80801813004c8880480802d610b2318806408077b3000870806608018b90350c4801204f92000663ab0b4001eb53ab800240800f5900b910802008001d30318d080220810d3f00050480ae29a150001a082d48b0001dc803a287748004808000c10800287029a4900ea037ecc00060e82a8003213261400a01fadb400f6080040904ada8800e223324004c09b06400c0425a6c000208c210005408c3b47000068800608034e10285448042d1f768005a08082330064dc806408010f114a7bc8638,
  0x801f51142a00813c0a6c080006080092b0ba684801a04562800b80800595004818800e08009e304d1c48028080215f023a9c808408006a10038f4809e08226bd000e7880100800b93059a788006080037103b8bc80260800d870021b080480d15600034d76d78002415d6b0001a03ccec00060802d070ab1d080340801d4b0022f8801408056ad003b20803a08010f3000ec48002547538003413f5c0067a173074009409df4400440801a7d00389c80460809bf90001b080f60941a1500000c8092084080007009f6600024035f2800180800565031818800650f634003818bf44005a080122902fb7880400990c9f000018805c0805d650008c080f008000ad0308e08028080009db91bd0803e08015f7013124805a08038ff0024a0801c08051710390a880f2266b34006c1a41f4055008002690236048066080001f08000530c000100264ce17c00220cb0100030080062b079470803e,
  0xa3844009ab0d1e0004485c528002a080015b01abac800c42a8140040022f5c007803fbdc005a01bdf80066080000b240c8480c2081eb0f000a18804c080003b24522080180800419007f50813e36084c01040ca5dc000c0807ba1002f748004080394d05b35c80180813cc90015e4804208181f9000588805c0800685c3d8e0809641da0c004e08c7b0d000058844823d85801dc10801000540801c2b031b98800405aae00042034f8c001208004ffa72248801e9c7ddc00120a59d800200800c8301dc38804c6234c001be102c74001e08014b702b558801208008bf04e884804e08019a90010b8801e080831b0097f48040305004008a0800a31003af8802a0802f4b0788c48038063574001e38fb58008289054400320ec450002803714000a20801e890579b481ca080011b01263881ae1e873c00e00964e402a6,
  0x8091ed00c5f8805236257400804f39f401c61aff28006802c5e80016085090f0000b4805c0806fe300032c80c0080474d0123ac8042071a70001c7ce168008408000e508000f12fe771006246b94400b80800e1d1e5f94803e081329700020080225ba0dc000e01f160046008017770035a08024080563f02fc588060029d480030b9ea58000608009ad04731c80380801945001264802411240c001808100e1002a5c80420b8600001e0800e5704955c80222f8f80005002afa00060a3e9e000de0820bcd0011cc806419766401e60801297027210800e08000fb039acc809cd35d0c028208007b5004fd88034080061f0909908038094291f000020800408000ad0800443053b69007e080810500063c80680800bcf0cfb6c803008004e139b8f48058080022d11ada4803c01e4bc002ad2c2100012080006d08000f1061735000608003df0054c08168080085d0031508362021fd4006c,
  0x6f3af4000c080134f0167148004123174006eab89e0008e024edc000808000c70354ec802208007570379508024080427d000828800c081acef0000f08002121d5c0048081373500016c800409c0840050080102b0185448060bc254400d20808c3b0008f08190037110026c0800137026a28819eb54efc000c02c2f4003c08000590977fc800c08e1f4d00002c8028078edc005c080972b000a24800a0e1468020608010790015d4808a1a9938003635f404003a08001fd0485b881680804ed100439880300800089575b98803c0801a21004a1080300800dbd00aa70805008004c71147308022a9de44003002e89c01741000043b2db2c81340463ac031006eb4400080801f490007cc80be0f3ff00032073e04001e0807e350114d080243235280048080018508003a900a8e9006401d1f0003008007450037b0801a08097f7006df4801008020fb027f9c8032,
  0x80061135820080140801609266c0880b4080079f01b9b080180817d0b0004c0800a8be2040212049d78002a0805f470093c4805a080366b000b00802804b9f00122080029501353480100819cff0000b48078a6be7c000e0800e6b00cd4080640800047034e48805a0808717006eac804208001bb0a8fc0806e064654010808075a1006d5482100802ed3000574807e080addb0037a880240805f650075b0800a08004c1019284807e0802c090014a0803c080159717716880de0805c7d00033c80a8129684001e08000ad07d820800e0800647032a5c801c1f1fdc004854b7b400180873b4009214d268001008011fb008fe880261f74ac000408178cd000894804474e0b400280800e7d28d99480f26ed968015c08000f11220008478080009707785080d804d3a000180d28100072d7394c002a083e9e3000078806c080001326b02082040801a9306dcf8801408004a30765b0806a08005e7018bdc8020,
  0x2424f0003c081785100229880240801a89008af08018071400000803877000180846e2f000040805a9f361c000a08003a1a270f8804e080097132c07c807a0800e59581f4880540800a670019c082b8080136d056f50801c081fe4700019880321357e4012464c7dc000e0863f3500013080103d91700006080160f00b16c805a08005cb012b1080080801247023ba08048080028d00ee708036cb3adc0004230e2c002a01dda8003c080002f080017578af5100540957dc5000018808c0802795004a5080220b94b40002080f971000e3880480203f80028020478009c08016930aa3d081be04a65400e25fd1b0020a080362300095484fe0800d211c296080120800e9b0019ec80021f0dd8001833f9b8001288006c001e03bf0800168b25dc0012080098500ad88803c080006108003b30413a10050080042d07f400807e0800551011c84802a0808ca7000550804e1902ac000a,
  0x823cf9000e1c8014080599f0009ac8016028470009e0801d95005ffc80a208017c91094f0803a4591a4002607aad00072081db210000948036173aa000040800cb5067e4881647451b0015a0803a79027b4c82e4080f5c90023fc82a40806f3d000384805060e5b4000a08014d50d76b88032056324006404f1dc0012064d28005c08035b70055f0801e0800fbb0035d4802a08664ed000100804203e2f401305c5a4c01c8080b4e50012548066080011508001a312ad41002c3e8ec800040816d35000f60803802861000043b1828000e0804ad5001894801225163800180831d830000f8803c0b9e000046029ebc01d022eea402161a3fc80106161d3c002c08006bb00279480466334c8008603b954006c081ff010006f4800a08018d1059c40802a4cd9dc01aa1ab63800060803ed700053483b08cbed400428be8a8001c,
  0x7eae40006008006cd01b500816e08005f3114ae4837e09c148030c1f831000220816211001dac800634d1c000600812239000c00803c082cc8001208008f51227cc8026080f3d7000118800a08016f9004a4c802a08012fd0069308006746e5c00600803b4500059480723a4100001a02753c001808bafc002e0801d890c48c080c61000059698544800237d53000469b73cc001e7278480024355f20006617ef8c00027942f00088080464302cc408050080001d0800371282621015c7f54e8009601bdc400ba08088d30005f880b87f64e806a40800d8b005e90805e084e7a300039c80129b30700050583e500012080501b0024d4803608003e5022300809408013c3077bc8801215decc000208008e100979080280bbda000120405b4002a020f58005a080023900e04c803c0801d99006aa48018a3f26c004e0864ff10000908096,
  0x803afd00705c803e0f4b28046e08001c909619c811208030c707fe4880061b6054004e039a200014080056500a2e8800a081b8030000fc80128176800080024280001808004450361308016049b540012080020b012600805a84084c004e0822c550013b0805aa542540020083dcb500004c80580801c270814d4802a080136d0148c8807e0802753000ad4803e080010f08002bd083541004e0802be700289480420801c09007420812a47abc400d846a04c0032080082191e83880180860fe3000068805808000350800049929e39018803c71801cc081fee30006f0837808012df008ac0806201e284001e08003a902d340800424cb58002a0801d090ef4b480060a480800180801feb01174880c20801b3b001b6480220801d390064e0809608009a90018e4801e08001d30accc8806c03e760000259e7440012100001f3475d8801e080ec0b00017c80fc6cb324005208035330093608050080018532e0008120,
  0x8007eb04a6c4803085f6740050080404503be34801680f568000202f554001c0804c5500035480060804a87002c708072022dac002a058f38000808001010224688010142e48002a081ad77000c6c8020080b39b000634804e399b080052080017b080024b09eeed013408006f1002f6c8186081016b000a00803a08015bb013f14800e63fd7000520854a0f000204802603158002a408004e1073e4880060a7db0b00000c801e0801ca30bcaf08078415e000072048a8c000c08f51a700003c805401fd1c002c080013300fe84802208034190741c081400801f39183740815c080033b0e012880a8040348005e08004630801b4801e08006df016a408012080007f08002230a55dd0008080341b06394c800403092400320800a3100166080a002aa2001be080b6c0168080409100280c804c08363730003248042632298002c33736000600272e0008e0505ec001202d960004e,
  0x1ccff8000826cb48006a098d98700000c805c021c8c003a5eb918002008000c704242880b404e25000ee080010105d42c80860800f071c21288058080b5bb000348803e47030c00060800a850d109080280800aa909db008002080009d08000ad04df45003c080d42f002bac804e08040db04cc1880a008000a70326e880660808f9f001af4800e2de6c00076448f440066059028003c080018525a8b0808c080119b00825880220320ac02fa08011ef2079c080180859ff9000150802c052bf8037608006d3190cec806e08013c300e210806a0c90cc003008052bb01a28c80840c4eb400e6096220b0000288016044e5c0008081503d000154800a08001332ba4a8801418b7d000a80806f1f00df6080066e630c0046080ce8f001a58801407eaa0003008008272b8700818c08068ed000268830c064c10005e67ba14002a0618c00008080026b080032b01e61100300ab3100016,
  0x112c7c001608157c300049880625bae3c0004091391700002480860800955012550818608033790021ec83181c53a4000a0b05e000660802e2500c02480de080020b08006c5009a990026b4f0f4006a08c6bed0000188036a159d400a2080146f01288880320d102c00180802e9302fc5c802a080006d7d8ca08052080041ba42a9480980801979077aa4814a06a7380058080017b01db38819208005ab0213848044081959d0002ec800a0815b570001f880202005880028cf0b88002c081568b00052080f6080069d019bec80780801bef0a9234808210000174d994081640802ac50123688036087e24100001c822e0800841086950801e1286d4003c02dfa400be046200008a080011b08001c9067675003c081159300120c8036019c6800060801c5507aae480c60897267000030807e04cc740068079da4016e3edef8029203ff6c000608001511ac088812208002a111d7f480e808032630006cc80ae,
  0x8030df04961c80eec6f87000b6080908b000374849008014b1040a7c80840800d0f05b8548018080a79500174c800e0802513041450803c08015c52cfdb8802408079f3009250801e275f3c0004165384003e2aed7001c81b940000222426f4003241b67800a60800107112ca48008080028319419481ba0800e5d1d0ad8801e20efa400180442d4002608007e100239080a6552a2c001e0800fb501267880900802f4b029028800c6ccf30000608005cb0041648036080048b008ce880da081b7ed00010c8312080079d0021408018080138b005d108046080233300e90480667e520800060199ec0030081040b004be4800c0802a970008ac804e08f85e7000018800208014e30100cc80700801f7b000c3c80200802e570019cc809a19ca40004811a5d0005c08cd65b000088829e0800ec300204c808a084ba5b000078802608078950006dc813c9bf19c003015864c000208258770007008006,
  0x8b868c02e0080358f02eac480780800f2500419480ba080673100bee08036080096b090d8c816439ce4401621155680022060d8c0012080f2b9002d00804e24fb6400ec0a67540090082cea30000ec814208056e7028398802c03bef000b4080023900c9f88082080022d018d8c80260cd138000a03b784001a09cca170000108070080705100c030803008001391abd1080029bc42c0064080069d033edc803c0800463034b0c805a080366b07f008800c038c4000801ed0c000340801763166ab880da0800107421abc812a08605e700003080141632980108841f580058080009d15b6e880d40800a1300c7c08138080a5e900323080be08004b100333c80a80800dbd00386480920801e0103212080ca531e34015c08599770000548018080acf70004a48050039dfc006603f9e80004080883d012c90801a3be784001e028e800006081147f00035c80340407640020,
  0x21d2480026080510d00d8ec8018080119b072f44807808002d700b94480580800d8708a3548086054b90002402ba98004808005cf045238800c08014590b7320801208144ad00061c800c01cec4002e314b3800140f06e0001e080cf0b000334808a0c0a9000060819b0b0001fc803a06975000080800ac11ad8808012080dc9f00464c803468388c000208012b9013b70807e1eb86400100a8f5400720801915007c50807a080cd510047a483100802ea5098cdc8026080335b00701080f62847d400545e6db4003a08000a70e8788803e0802ce90643948046082a63d000180834a080134901054c802242cc48000c08001a320e950803008028f70017d080a43b4698000a1ac5a4000227b9f0004c0805b25006798807a29c8ac00460806193002688806008009ad00d248808c080019100d1e0800c0811d65000938807034234800021b7a44001e0855280012,
  0x8265270005b080060805fe30038ec80120800137031ac0808808075bb000330809002d5700066b746ec004a0800c616eda90800c0802ed30089a8800408008ef002190801408001d308003f5017b49015408014cb003240807408005e700273880e43a085003de5183cc0052082f1df0002d08018100002510e600806c08001bb013d28802613d13400a01e22740054063dec0044240304013808016bd00163481260224300136320a9c002a080244302f4908036080008908003470a9be5003c0807217004584800625da00003e19366400120290e0005838bb300074080007f2d4bb8802e7331c40048080154901bec480060804faf000330803e086c143000064801608145f90008b8804e08032f300f4ec80c2d23bc800281268280060080089f0cd48880c6768e340246080002b080003b55686101560ce37c0044080023b4f98048018394034003a08000a3080037701c5d9036c0800e7d00453080fc,
  0x8042830008c08072083052700055480120814b33000ba8802e08084610016ec803c08002f501a10c80420800f170029a080c601f1ac00203b46d4003a0804d81005b20801e080098902f43c80d803b6f4043808001eb130c4483fc0343a4000208005bf00eb2880040808eaf001ec08030084880b00006080080802c2f001bd080728e555c002e080559700b8b0807a16e88c00280270fc008a083ee99000078800e0a717c001852e6ec00229e89080014080009d2e0a00801e06dd2c001e08026c90196a8801208006a3342f4c800a31dc10000e0279640030588ea4006c0800f250901b4826498c9cc029e080096b016f9881fa080a039000b3c81e457924c00300808d9b0003fc803c09caa400320800af3001900801e08001a508001fd02cd1d001e08002abd8f38880b214874c0024080040f08004fd0040d5008608015f70242308010019ad0005a271fd4003859e714004e,
  0x800dd543153c80ba087993900011886c02d3928007e08095750016b4804c08011630083048012080229109e4c08002043f6c001c0803497002154801e027d6800200800989006c9880184b9b98005ab1c094004026dffc00360d4e080006b6037c0006080014b00d6e0804e111204004208000c1055800804233e5a400080de82c001008020470c978c802a0f9d0801c4080038b112fd080248f5dd80040080268f001008804408102df0006e080160278ac0012080002b4571d08036080010f03b82c80f609d008003023e90806b4080121f0068d0805408f01e7000018805408004c11fa2e0806e04571c0024057f5c00cc0802e19016d54801202788000120826621000674802a0800e210783e8801802efe8001ec5f36c001c08002d708005cf00d6a500081a56e40022132ff0006e0278a4002407e46400941f83840002,
  0x8009e301afd0812201d3ec009408d936100003c80aa04cbd001fc01e468003246964c002a08313970000a0801808047c3002a7080820800745008334805408169f100015c803202e060004c874518004408001eb22e680801c08000c10299288054080bd59000ba080080807e290003b080dc11c7d8000c080c037002640801a08f9b2900001480547be72c01440a6e1c01ae02b500031a0803dc10069948064106d4c000c08003d11662cc80620870d450000f8806408987550000608020047a200042080008b01c28c803a08000e9080017f069f1901b00800bcf05d13880a22d045c002439540c000c04bdd4003664000800268d40fc000a0292080048080566b0010f880085a0c9800160db03c0060080020b12f08480260800287038a80801e01cd8c0018705afc007e08f4e6500005880d808009c70b606880cc5a367000d80800dd3126c20805a,
  0xa710c00b60801b7300f788801e235f1c001c0801a510754a4802a088443f0000c0801402529800700535c80086019f34017408024a100094c802a082089f000070806c08000c1062e588292080128f0047ac80c008006070d049480de08f5d650000188042a4307c003e0951b29000028817e080025f6eebfc805c08002b3017bfc8042080011ba59100808a080ea6d002dbc804c29760c006c082dbcb0000548110280fe40022080803f000768800208041bf0233d4801208140170002b0802808005950208e080501c6d00029417e6a801e019a64800160818ce3001464805cd60b1c00129fa010003008005bf51a690800406a81800a807f0f80084081304b0032d0808a2338a400180810fd90000e480180806b0f0070148020297a8400463914d000183646e00054373f08005c0e7680009a0800f07003b048014052b4402a40801d21038d248246,
  0x80370100047c8244081b5d700009c80600801139006b94805a0801093012cf080ae084dadd0001bc806c1522a4000236bff800422467c4001206f97000520800acf1129d4804a0ba3e8006a0800dcd28ac94817c02fabc00ca08023dd0bbb1880920a754c0082025d100006081574f000a4480260809185009ae8808a01a48c0012080006d030d008016030d2c0084050db40008794384012a038aa800380a669dd00000880c40812f4f003750819a05fc44002809a43400500894a7700008c800c085f97100002c801e0629d800480803979002038812a082414b0002dc82ea0799c000dc2fdb5800540802d71007ce0830258b334002808052c900d6bc801401d504001208000c71a7d40801c080326f002028800c6351f0002c08014bd04802880040800a630133b0803608006d300afa4800203be600006080399b0091b4801602c0b8017a,
  0x8120a9004440804a0761d400ca0800c9d088548804e0806d9300e9948062080060d0728a88148774f18016e0800c9136a14c80120808e25000b88808008438130000c88036080005302e3f4814a081bbb70001788280621d9800ec0800f174c44b0800c41513800a229054c00401023e40050080cad9000214809a4c4ca0003c066228004e048d1400120747d8003c08009710f15f08006131c4c001405ccbc004201a2e800960639ac01980803cd1009674808206c07800cc08137e70002408014081c41d0000b880b208005c91b04a480bc0800e4b13920480640808945002cdc8036029c88004e445494006e02fe9000300826eab0001d080b4080004708000590326f901684572f8002e89a11400e40a42c1500000c8014b79ee400d80c0bfbf000004802a080010d1c1c18805e0d71840072080121d0055f88066081a0e70000b4805c93337c01ec,
  0x44ba80010080c23f0003d88042080020b080025f03dbe500c608000c14aae8881280e47a800c6080008909403c8006082367d00008080240af018000608000c707f954807008038ff05b1f480120800b93012408802a080bcab002d9c803c0812eef00041480060800fbb03b910800645eb5c001e7fb618000618342c003017e37400c201a908019206f2a401f808050e301739c8322080083f004ec08048c455100012080152b1b006c803008019990038348002056338000c08012b5002770800c081177d000ba880a0863538004e14f0f4005c5ca584002208000fb0ea2a080a208f1a8700003c821c0800ab500b0f4806e0f9308005408001eb056c60803c14cbb80006080771b0063c4803432217c008002095401867d9308005808001d301ad18807a0801a23001a54800c08008bf0140cc801008013af30222c80864d35400034080153d123a38807e0807ba90076d4804e,
  0x1ed24003a08182b7000ca8802a49bce4001208018e502b0208080c089200016080046300d9bc800c28430400b0166664003605a01000fa0be4ac01c44ca1140040080a81d001d94802a08000b553a0c0801408007e101fe28801608003130d14cc804801fd9400722026f8004a080bbed0065e4808202e560002608efe4028c080040f8e37c48146100004f08000b5030311027c080bdbb0019588064030e10004a01d83c00046e1f0c00da080357b00046080180c0910002e080b3cb0001a4802a080004716650080120800a8b004704808c1092bc000a080d5b5007cb0800c080625300349880300806b9f003a98805a08020890232448404080016f080028d02764500ea12fff8001c06c9300032080026b1982b4800408009070702fc8006084922f000078800c0802d65090de0805ab4240c009808672ad00012481ae0801bbf0012608206a7f104001201d0b0006c,
  0x801aad005c3c800a08013d90a1bb08006081c83700087c80140725540018a978940042112508018006cb7800340800757058860805a08e11b7000024800e264dd0000a4fb864001e080193101f5c0801e080b7ef001884812208003f104ab40802240f01405e208005d5003bb881a4233a30002a0198840090080025100768c80140802b9700ec7480040802e3f004494801a02103800a0080062f035928801407b17000780801505004840803027ec6000100801b4100f0c080b0181d600022226eb4000c4d6b74001e08024fb00070880022aba7c003008012710127b480760802417102a388024b9841000380802f57039940806c0ab1287000008807279ae4c00c00804b7700561480180a4c24006a100002b15c1808008cf05f0005a03a0cc005a0800a8b001be88142020b4401d00808b0d000a24824a1886d0004a080202d036f7c8018,
  0x1b6eb8002008000610795b8804e08018b3014ca480240800ed501a6b4809a0803029060f30800e08001a300ff7c801e0803059005158807601b15c01a6080044300e620806070822000fa0801163331efc812e815ab0002a080ac37000a7c80cac7cb18004e080417b0014c4812c0802d0700050480c0080c3cb0078cc800e1b147800a008054f7001ff881080800577002c5880620914a5d00001480b810004430059dc80f6080079f0038b880080800d1301002880d20800d2d00874c801e0807cf700cad8807e0984ac002805de7c001809d28400020f79b8005209abbc700000c80020f7eb000220a4aec500000c812e03dc7000ee078d8c00fe2e86b802e2080135d0062d481ba102c60005a03969c0012228af8003ca7625000020807c8b002a64804205a598000408002ef08006d9008c41001402e2c8009c1c7620002a0800e350054c4812408015372ada948140,
  0x3a6f8000e0800b990145ac808e0802851008a60801a2eaf2c001c09c6fc0138080536300056480360800175012648806208000e5047fec80240a8e5c002a025f5800a808003370d817880d6126624009e0800061080078d026c0101920820a950000ac80420814e7b000928800c04bdc002a0b4e90001000d5f0000420800313057e64804e06ada000380821617000350804019a970002a0802479003924801208033eb08b818804809a8b3b000018802608015112e513c800608008cb80e0f0805a080aa1700041c800c0f71fc0172080a42700db6080a411966800fa3360840128110cec004608002410c8b688072080101f204a74823003183401f04c352400620804717006be080400802c5900e9a0815e26b3f400c4080034700a7ac80fc109e2400140800e7104202c803c0800259093d64808e08133bd000288802a17552400140825a470002ec80b80a07f6d00000c805a,
  0x800a9372eee0804808005c93d10d08062135dac0070084b8f500003c82661fe1a0001ebffc9c00b208007c334d94080260815a430000dc807201bc5000040995227000018804808015410631c880268d051400100810d2d0001bc804e34f3b000bc020a08004602c04c00a208225d90003d881500808fb9001bd880320393d40084476e7c0018049c9400be08006c579a5b0809242618400780800551007f6c80581b7674012e08061790162b080d2080788b0005b481208bc244009a083e7670001c880da080029357a5bc805408001c100b494801c2b491c00ce08048010388b880ba1fcc04008805fe74000821d4e40028672a5c002c080502901376c80ca0806b870178f880183b8e48039c081861f000330817a08009f706e244806c08000b301cf8c819e433128005c080326b02ca5080101338f0000808066950074608006051efc005e,
  0x34f1c0052081cf91001920803008000a308000e3231cc1004e08018852365ec805c08006cd00f064802208043f900a0f8802408077ad0014a0800e0b198c006a7a0c10003c0835f9500007880720800209014b4481266625c8031a027464000a080024b38e080804e187f2c0032080010f08001c9040881001c435ee8003651e6ac006e08001a508001c100a401001208026b3026854808a0802737000c388040039b28000c0fec10001e34e72c003239c4d000300800ffd000dd0802a080136d00868c80240c4d74010e0801237002788822808002dd28a10882ec0f2c10002c0802f050007288006080637f021c148012080396b008b58806605459c022e080139f00a5e0821c08008f50027f88034080074f5172008018917130003c091d88003608008830132fc801808003050073d4806001d87400060800b9302f5b08024080481d01d718801401c480000c080f859000158803c0807ebb0105b08088,
  0x98e5ac002445d49c0006815488009408f41290000308006080003b06eb74805408007ed0032f480bc1e305c006c080385f000fbc802a080580300fb18801608057a1006da4804e0800eef1e87f080c6150dbc014003d684002a08109e70036b080821647fc007808006d30e1384805c87b9fc06240802b33008f24804e08001af080087100a6a1000c080353b0429088082080156715459c800690f2b8000e047ce4001008000e5014d0c801208ba079000018802a0800a97019cbc8078080047f0a4b8c803c08003b91549ec800c025eb4001e0800dfd00acc8802462d000003803d1b000be080819b000e7c80060802eb7000618801e01ece40032080d9810001b8805804ab3800320808edb00586c802a0800043196400801c02a438003e080c83f00274c80663849800012963e6c0018081057f00016c804c080103f033e6480a809eb2c00c2c93dc00124082665d000108801a,
  0x80060d1635fc8014082bde90000bc8088081f03d000ad480e4080469d00903c805008005030080bc8010516b4c00fc0800b47023ba480202c1214006a08005b309b538808c2940d0003408149e1001c98c0300800a8b602d788218080cd930002c885e208005db0be8d4803c08005d501e67c80480c6e1400523b02f8000608049e70066e480481dbfbc000c08742ff000084802c08007090cc854803c1ad67c000a1debf0000c0800b9b02e068809e445a24002e238380003008c066d000060805008011d1005480804608002d7008bbc803e75746800468c90f40012080014b05a3a8800c1f107000f011ccd0005408009c7004908800e1fb82c000c08016330096d48118080023901ca64809c09aac4000c2b689c008a23ad2001a68db8e403be08026810bf928800c3b14800042aba434003e16058001060800eb1007a0480de194b380026,
  0x203aa0004003fc60002608013f900772c8082080286101e750802a080166d0049a480120809e95002ad8801408024bb00d9f0801602472c00060801e95001ba8800c08021490007e080f008005bf086640800231500402c208000ad080031302956900c8080035b0054388004d4b0e00006023514006c08005cb002e1480d80801c13009c2481b20804ccd00441880e821a908009808005291bff68801046f54800060ae03c00060802507066b7080623831ec00d8b8990c00c60801b7f0112d0804e055924005208069e5002d3080020531a40042082fce10000c880b408025e1019b40801c68f778003c0800de703d17080960ff57c001a0800067099e90867c08008f50d993880745f4fb000184bfce000400800b3f13ec608006080177b000f5480384c4b04005e0d5708002408079cd000960801408070570010b8801c08001bb026f40801801e150005a0805eb700ae6c8024,
  0x69378005418d4d001700800a4907b6b0804e0b968c000a0800199135c00801808d7981000030800608002dd01d4b480b008012c1348a6c800608004c749c7a8807c0800b5121bee08018080167508b1708006080594d000cfc801e020f880006080807700477c818e144ac0032a08006ad003c448090080a0bd000724802401a1d40082041d00007446e6e8005e0801c4f0bd6848090024834006e0c50e0012403901801140d0e300002080201b00151c8030080aa47000b54800c08032c900083c813e0776c800580800551076f08800608015c10031d4803c02a44400121a9520005a0806a870152c481a0080582d0245d48078080003b05566c842608017f500127080160c290400f28611a000060802eb10058fc802a04c100002a08035dd020c8c807c09a08c0048080dcdf005e74801802b92c00620800493072e50802e080a12900762c803c186aec003e,
  0x8017f50109d4801204512000020805c05000344800aa6f5d800920875781000064805e338b3800a8361cc8004208055e7000bdc801408031190008cc8048080011b067a8480f422fdac0356030118006608019cf0289248138087970f0000f481cc0802d49002d24817a1b8dc0003c085d265000078800c1b4650001a03218c003407920c002c07a11c00180dd38400180802ff901e0bc806a08150b5002e988192080010f4427948014019d5c00180800d0f04201c801cc956c4000208008150251b080121cf5bc006c0c75ec008e12a698008008f1df300002881300800805033b88864a08228830000c480424243c000160ebc8c00481ae644000e28073800060c3a24001c0842ef300036c80020801f9709496080460800137094e84800e043da8001e052b2c003c31c8a400060807be9007d08800408000b308000d30b70f1003c,
  0x1465b801ea09f2040176087c28f00008881801ef6080010ca4b68004e080164f08196c809e08995590000508210029dd0007c10054800240800be9054630805027f1700028335760006e080483d004304814a15d93000229a278c004e05a0f0003c59e5480080d3695800160804e19002454800e2946d0003c01c01800063eea54003a080004908000f11078c900f60aca19900000c80380801ebb0007948004080134f101a2480120d4070004e0800cf111385c800c9fb45400bc0806737004024808e0802275009888818808003ad0065088652a272e4000cc25a0400360271b000689a660000160800a75003c24803c08000c108cd3c800e085c8450001c080d2080701900346480340800cb50020948050080341b044944802a08050d5013340804e07acec0076080006108001b105fd190032080064d2664c4802e724788000608714d900003c8054,
  0x433c58001c4ca9d0009202413400587a9124047061b0dc00360800c9d006a108012aea27c0070221874001a463c5800040800c7311dbd080480800ad90059a080800801d53001660805208003ad0b8ddc817c01b5b400cc08928b100001c81fe3108100034080006b040c68c0020bfefd70000048034085bb5b0000fc8030080092b003924802005e274004608066410021908080045fd0010c0809f23000348812c080089f00438083000a4e80004285d9c4002c01cf040072080066507dfc0801012fd20006008005810132608026080b26d007ec4822e022fd800280805e0d0019c880500800277037ca8800a06a19400c61a1f7800d8080079da8c0a8802c01c3a00006b813b4003001e8ec004e080730300020880cc0800e355ac500804e05014c002408000a7255974801804239400160802e9d0009c0800808e7f1700001080e4,
  0x802b69074da880960801d3f008bd4800608005ab983cd0800808e9d0d000020800a0df20c00fc100f2c004e9751c8009cbf3b8000080341500012080836f0003d4803008001cd1eed74806a08008ef002178801a08002e700ad0c8016080808d0134b880b65a9b9c002408006f70059248036105b78004e0da63c03b48d629c01cc0809505000b7c813e67f08001b8080161904d090800a080082702d06c800c080442900963c8026675c58002208017e915bd24802a04e300001a0281cc000413fe6c004241ab40004a01adf4003c080804b00d45c80640a344c300000c806068f394000e080109100757080ae06f46c007208046df004990801602430c00360801639001578802a080016708003a90173f5000e08c106d0000588030080b5fd0082b883ea0801d5d004a5c801008052eb0212dc81044081fc006408068d700021c80183bf42400320dbbb00024,
  0x80244d00170080360b40a4000a080109d02e980805408017b9008a7880120806d7b000ce4802c0802737022474803c288d3c000408007d301dacc800cd4a33c004e0479b8009208000e504859c81c083f214009e076048006408002330c738080145d1df80012394d0c00842ade4c00280800337cf597c805a430698023a083dfdf0000b4825208003fb0076b0815857482001900800745040a40805402254800020be2040012024530000ab6424c001e0800cb9213060800201abb4001c081c39100018c80da08001390202108144081dec1000c388010080835d000ca8800e8c56dc001c1b12e40024698604005c09017cb000014800408015d7029c4c800e080087102d5b080180806f7d012220805a027e440064271d6400660aee28015e0877d1300019486460800061080025107d191003635658c0012080039700504080080a27100004,
  0x805e390029f48032049ac0001608008dd1781f480120c8190003c08003f127d878802601c024002808029e30caf74809602ac300002096797d0000148070585bdc001e0801b37008c708006103c8c007a08084e300311080a808007f70727c0801e251114001002b8e4001402de840226081023b000510806219b1ac00460885b2300006080c602eaf4019e0940aad00001884d408035a102a5d0800808002a50407608034080224b0ef6288020080026b0800359021ad9001e21a34c002408042050006ec801808015c5004dec808202b8c0002a3c7584006e28d410003086d2f0000a0804d9500122480260800a6f005410801e080bd4f001bbc800a079680002a08017f300414c81ca08801f5000028807265978c0012082fe5b0008b08052080f40d0000fc800608021c1003660849e01c89c01fe0347e800020b7ed4005a58f2b000300802159017bf08048,
  0x1ecec03e80c09b400f608000830aadc080660b45f4002608065f3000398804e081f66d00032c800c13cb94003a0804465001f80803e08016ed005d34800c0800e8f00848c808e062c100014080138b02b3d8801c0803821076e908032158b0c000a49a7d800800800ac10031d8805e035ab4005603be70007c08061e100199880b40800b2915327081dcabf248006602234c0066097be2b000020816c045738022204e39c02120802c0f0135e0809a08012df01d0ac8036081908500060080440267c800c60197fc00600802c81010664807c71d924001e2ffb08001e080067f5a06b48032080056502d688801008093b5006c78801a080041b01627480120846c330000e080109fce400060080002f0800035bff40100b60800b1b1c2a5481a207b1b00086080078d6d0f948006080146b0102e880782267080336021bbc01c20800617402d2881e60800b2901fa148034,
  0x585130002a080092b0cf6ac803c648ebc005e08005270f5688815e080092300971c809c080023b0197e482ee0806053000c5880040800bcb1f659080801127b0001c080098505f208802c080030108003cb011781006a080217d028e9c801208007e102ec6880ce2c9e24000408007ed5f23ec80de07b228004408001515e10e08054171ba802220811a95000284813208000b5080011505b0d100040822543000b88803608266570000fc8060080066504c584805608131e3001d5080100801b59003570802644e04c009a60921001fa080432500040c80220a5858028808762610000788014081a7d30000a080a2080f4a90015dc802e0801b650059408006080a5cb0028bc801209f4500014080d82b0002388046041ebc002a02c23801e8080429103d358801e9584740346080e6cb000690803e08023e30c7534801224b8f00004080204700d2a8801a08538f100017c803c02a38c0040080021d04d22c803c080082701efcc8014,
  0xeb80c000808e7ca1000034805408022630e1374807e69ae9800340805747003de0802003b2a000120341d400160800bdd008670804e080468d000474803e055748001c0806cc7014280803008259bb00012080c8272410000c08003f50ed7d880940816903000750802a03d89c000e764420004208003c700490c804008000df05ae64809c0800dd50747fc80080250ac00186b5b2c008a0800943017a70800a0811ba9000a8c80320401c8006c080157f008500803c082330b0000f880180316580012767834007806f9140172080019107116082940804357003b8880440809535007e50819c01c36801f2080856f0018b4800608318c5000318802c08037c9000d1080723ad42c001208001c908005ab007d79003a08070c30032c4800e546968000a0caa040032080010d041ea0801208004d54cba1c802209fbb800386c5f48001214552c003c083d679000524801e,
  0x8015410bb7948062954db800160802b33010c8c80060800a8101dee0803c494838003c027ed0002408002812638c880726cacbc001408000ef08008db013f550016046230001e0800dd33b7d748032080928d001270804e080141b03928c8060080065b5e9f1c807c0800241236724801e089a00000c080024b00ade8806e08009f700404c8082973a88001e0874ab900012c872608034d3009d8080140801a350029688022080252700177c806220857000ba0cbc54001608003df0a7850801824e880003201b3a400640801ac9090084804a080004f08000ad069041000408157d300028880662914bc002c080058fa0bae480903fd2dc005a0814b0f002cc0801c08006550048a8804a0800d87001e5c803c08124870002a4800a38f238004408001f301d26080120b8aec00f408002c526391c804a4e8d400036080fd970049548058809634000c068bbc000208044a500d5f886040800ce30c48008042,
  0x80ae9b0005f480381c5634000415f114000e60c6b8005804657800140304d0000408038e10023588086083b53700004480100800335080040901137d007408b826700001480cc94480c001e0800e27004220824a0801591000bf4848211b5c8000602083c0028225eac000208022bd001b38800ac5496c00240346a400382176c4003608001c1011b90800a0802287006f3c803e08ad14f0000a0801c1ed42802fc8a9d30000a08ddf4d00002480060803ffd0531f0801e01c38c002a081c0450003c080020801b5501bdfc806632819000240801459002eb880640809185001fe08036046ca4002c01c25c002e080075502e14080180800d87046b308024080015d1b95e880388640e8003c080438d0073a0805208000bf08001b71f87bd007408006f700604484980801ee30058c4837805da94001e08002b3018988808e0801115002574806e08003a13f4600809a1059e40018,
  0x8026d500d6b08050052b7000c60800e956a10a481d8080012501cb9c85b83d1d9c006e0800241089228806c0820ed3000d908010080031d0efeb0800c06ef28002a080017b9d212c801e0f13c800083b5a38006608174f7000284801c080069d005d8480022050f0002408008bf5032188016080114700300c807a08003ad0191d880ba080658d00434c80644373c40024080268f001c8c80261b77f80094098df0000208035b701d93c806a080002908002514c9d59008c08012bf001420801051ec4001262ba1cc005c44b5c4006608004fd014b3080de0b78b4003616b7d8002e08083b10002f4801e15bb500204048cd8021e28d914001c69d9bc0032080a94300a690806c080491900081880460800f4d009b34801a41b4d800c61d3d4c00ca08425803bc08004c70069a08012109b14000a126a08001e08016d90031d480360800dab5ebe408042,
  0x8000a708001cd09e3a1003c08000670450788074421f40004c0803ec9000618800808013f9003da880480488c80058086e5c100004880ea08008710c174c810a08112b10035b0805489ddb8004e080026b00e1dc802808b013d0000b48020060c4c004e08002419d828080540d8b48001c080018d26fb2080c8080591b004210800c080038b00404880460440040180044604002c8dca24017e0e9c580510080049d04c33881fe0800f43005ba4801408016130288d48028080068502f79c8036080035b02b2a880449016300078080017b009ee0803005884000121fb5ec0022080044f07ab3880080800151080030100c3c90036491e7c006408003f50054fc8038080c1330002bc80960800d3d00f7a8800406c5d0005002ba50001c0d3b48001208024df00120c8084603e1c001a01ce28002a5321cc004e2fcaf8000c08001610144108048080010708001193df5a10012082e61f0004248136,
  0x958fb300000c80200804cf10206fc800a0802f6f010b308026083685100004c802e08001af6b70788008021248004e984554003c080cf4d001504804e4f02e8004008245ff00037881dc01f210015a4e6324003038514c004e0821553000d208018080025f34f410812808010930055a0803c080035faff7a8800a0805da900281480f0080003d08000e30942b500203257cc01fe080097112fe18819008044ad000858815c1d6be0003c0800a6f059cb880440800fef0827208042021454002e0936c00036b0ac9c0168099378900000c806e066938002201c4dc001a3d14b000dc1835e8009e08007cd33e5e4800cb370d40036d4fcc8001e07d86c007c0804b0b000a4481220924d93000040806608a3e1100004c810c1f2ec4052808025cd0cb5a48008080e39f00076c80160800161104a90800c1f6488004a02c674004c19d8bc002c080035f08004e100ead5000a,
  0x8008ad015750803609ab54002c08000df034444810002ab94001a066b08002e33426c005a08000d385ad188048335c2800da080022311c4ac833408000b508002e30ba84d000c168dbc003e195308003a5964e4013208acdcf00009081be1119c4000a032b800054315c480056080326f0005cc80060b3ba0000c634ac8002808003b9404448818205b7bc000408002dd0598ec805a033be8001a515e54006a08075fb00099080800297b0001208014d508e01c803a08028ed001b188018080144d00532880261b2fec0036174230010292b034003a08021490a0cf88188080011533c2a8801c13af10017c12cde801020801e1300534483ca083f1df000120814c0819f21001a1880229e007c0006041b68001295e734000620e3c8003c080376100081080680800107046cc080a60808ce300024c800e08011ef005198800a,
  0x8001b100c0008026a170f4006c031c04001e058ca0001cb5fa28000ec48514007608e6200020080003d080006509d1e1002a13313c005e01daf0000253cb540028080016101ec6c80860212900088080004708002950a68610044080058f04c91886b403b270003c080bf0b00027880822cbc8c013a04144000c008001c10346c0800a08010bb1dabdc801226d3a8002ac0303c007875984c001e080015d034878802a2e85ac006e08047bf0075c8800a080139300a32c80122477a0003c08000530ca6988012aa05d4000608012730017b88086311614000c152944001c080c9bf002dfc80420730f8007e0f300c01100805d4f0030a4807e1b0880035408007cd14c198801c0807969008be080180617d00008080155f001220800a08002a503780c803c080028109eebc81ca8737c00036023e54004c100000d3d8c9c8006,
  0x1a3c28005a0bdcb4008c083e5ff000634804208094b5003b08802208039e502ef5c80322accb000523778a4013e08005e76a24b080c80800133299f208078081ae99000110801605d6fc0338080071f0060bc829a03aee001c008038990004e080120802add002d3c80080800517080067f0040cd00160801343002940800e08038650082c480181c135c0010074dcc004a08047b100cdc0800c0892fbf00002880a21141cc0052080556f0015c080900800fb5095ca0802a0800b3f32d084801e07d73000180b3820005434de68002a03deb40032083756d00050080d01171e000e0026120001c08002c5009df8802ccd1210004e0830bb300016c801e08031a9011f9880b2a7cde4018001c8e401c2080631d001a70835008000df08004450328f1000c080247d01a1c880049171900036021e640026038978000408000490abb10801a02932400d020eb0c007e,
  0x8012fd00f664800623723800547aabe00030080009d034cc08012100000d56c674805a080b839000938802a1ac9740138080006b080040f08ed55042c0800ab500cb1480fa08006fb0038288024080141b023010802a28206c002c340e94000647b738004608087cb003ad4804a062a08000a80d7bc001208081af0024008024036168003e080541103032c8022242bc80024199a1000500838b43000050805882b420001e038f4c00ae0800fb30eb51880b00804dd70005d882c8246be8008c0800e090049c0804808006476ecef080ac08017ff009fa881c21055ac0128064244005e080334705398880440800be1061040803008001df5fbae0c00a08012b5031fec806608000c701a28080080801933038bd0810e0800d4f71ff84802a09c700001c03b358000ed1154401141fc5ac00340803d6f007734802a02a25800c801be08004608b11c90000548012,
  0x800f2506fa5480540805297002344802e81e7f000022c64dc001e08032ad00b830808202594401ce08011a14adc90829c080079f760c1883a215ab7c006c081b140046042450001236fa2c000e034eb0001c080011b068088804a11aaf40010080701900288c80124827c000200803085014000800c08001250185788034080346304788080262660a4002e080029303a488802a08008ef011544803c080083f482c04800e080098500ccd08088be5d20006e08038dd00139c807808037610098e48004599c1c00500805e73000964803c0c7ffdd00000480120cddf0002a08011f505ac6480f017860c01a234abf801b00279a8004e996f6c00d2292008027601e81c002008b2c970000748010085854700003c803208007c331ad58802a7080ec0058080011502f88c805c20492c001c080bd8b00056480a853b8b4000208005d50033408036,
  0x800233013b54803608004cd08251880384f6628000c08029110362e080461c9ddc000216f270000c081b20500074880220806ca9019ca4808c3b299c000c32341c00ae2dca8800be0800175080020b02336500a813b594000c0801e6d007adc80120801d750119a0803c08005c903c64880240800dd3010e60800c445368004e198324028465cb84040c89874c000c080079f00b52c80366237a800120c50c400988041dc00280801eef00addc80540800955059a8480501627c4002a086a11d0001b88030ab8758003602c1a4000c089264002208003fd003ba080140a8702d00000880fa0802d71002ff48014819b84021408004ff0124bc8044080572300406c802a0827ac300011880580801aad015f7880380800ce301f8b8807608005bfaca1b480200fcc940010d485b40090080006d07d0f4803260d2c8018a42d11c0018542d840008,
  0x810f75000108805c028e7000b404ec58001c04cfb000609f18300006080062b003b7c8012c586800030080008b08001bb023be10090080023904500083242256a8003627fc24040e5819700002191d64006c30ed6400cc0829ec1000d648030081f43500025c802a080013d4d34e8803c2564f000040800581007938802a05fba4000c080cad9000894802457b52c0086272098002a085b14007e28f0780072142354002215f750001a080095901fb34803c08001cf01c7548036081a8b7000278802a14f3840082080195b0b8560810e5a35ac000e11565800180800f070077f8803401c110000e03371c000608000ef06d35880c0080010f08eb88805ab4c73401000a14cc0002080046917f5708022389d540038080008302623c800a90ed18072e08001910ce164807e2944700046080009d09be8c8018,
  0x4509000420800bb7005fc4804e0806305000450804e08001a308002ab01abbd408c01c03400fc4d77340010b9c25c003c0808ab500608480a42aa64c017e0604f8027c0692d0019408005fb00e42880180915e800540801237004c10800a0a8474003208005bf1502688048080024b00b668804e0800e5d002e848016085a58d00006080bc18ffb80046080078ba6cdc4805a080006508001e713ed9900aa08016af0143cc801c0800de70d14fc80321078b8003a0e724c003633cc18000808b85a30000288040378c48008008053fb013078820a8616bc00420e0dd0019222708c001608d54f900006080124a43b4006221dfb8002a08009a300188c81aa08167630000b08028080007f7c56c0801802c4f0004e08e760700003c80300806db7003ef4802c29239400480801e3d01abc4801208029ed00189880100803637017dd880240431a0000608001cf08002a100c5950066,
  0x91b9540084054114001404310c00907c0154003001dfb4002802dda4007a07000000180802b1300313080060c95bc0024080c6cb002fbc801808045530004cc801c08394f700009c800626d858002a01f55400bc01bd040024150844004e03a2680024080070902c530806640a81c000c0838779000094802a042a28006c08004550152008052039b7c0026c6e0f000169678e4001a0800833349090803c080037702bb38806608987c0058082f507000a1482d24ff4680166080a67300be14829612ee6000344cd11800e60831f4f000164807e08000a717ac50800a08024c510b1d48050091e70b0000148018cbd7f4002e080006117e53080120812157001e84804a392618000a08009590134c4802608000e3080022d1311b9007608020b10110c4802aa25058000808366f7000278807e1bbc5400240d24c4003a,
  0x80032b0193bc802c097cc400be168d8000d8080062f01e330800c0800b0312a188803e08030b9016b14801208bfdef0000288030084b88f000068803608019510014bc8012315e4800a00232f8023c601ed003160810e530004d48008026a34001c0d1004007a08020a1001928802a08010fd20f3fc800608014e7020ca882260800335006ce480681da98c00420801ec7008348802eaebf4c00500800a3913e53c80220d31e80060c80ad8007201ca1c0086080fe93002218811e099e36100000c816e0800049048900803608057d30009b4801ec68028000c0800a9901644080080802803056cf080060805a2f0036ac801e08006df00e7e8803cc42e9000180ae14000240825b010003b880229d4fac00600801fd30095ac8006080047f00778880a20f7af4002608005cb183418801cafb8a0007a15be04005808001334cc07480fc0b3c0400f00bd2040558,
  0x83313300007c80a808007cd2505bc80040801ff30a9f8c801e0807415001020809c05cf58029c43cd9000d20c3ee40040189c9c001e08004eb5078d0801408006f10052d8801604eaa4006e08005650f1660801008007c33ee680802c075208008812f048003008009ef4802288054081d5870000908048080024103a38080062de8440102080368f03d290819e0827d250000848026019b68004e080094307c8ec802a0801d350f7cd8800408001b108003df02e65101260801d7d042aec80c025de74005405e26c015c0df65c043a08f1d000be36a3ec0008052fcc001e08173d7000fe8801c080033704d2b080621e69ec00187cdffc001e0abf20009c1b1e68005208053ef00c3b4800e0807f4b0004b880f6087bcc0076034050017c08001c900cef8801604c98c0014081167700044c80048b812c00060800ffb00eb50802a0f37740024,
  0x8001bb03077480120651a8006c0800bb908b5908006081a4a70005f4802608048190251a880280acd88006c9c3c90006e0665bc002a249020008e080281f011c048026080026901f3a88078080033b310058802e7b417c000e165a1000fa080181312d404802a080211301465880c804f328000a03b0f400ba4efcf000443a0e88000a3172ec002008039950003d480c0022e14001c0801e2b031f74804e080006d0fd38082d2080025116a04483481949d401f608009f70019e08032082682b0000d4801c0800371045dbc804808033fd0040bc805c08004eb01ed64805e080029300a740804a03760c002a0547a80010080dc75000168800c0e48a00048353fd0000e656074002886268c0002023960005409abe8004e4568b4001e09e620004c1010e8000e080017b1845c4801c0805449032d8481160800a9900866880ea,
  0x801645002688810208005ad03d98c819e0800b5100262883b4080db730003f0806021b1900038080055704544080540b85980024080933d0015b08012082d2870000ac80300803229003c8c803a0801acf010a5880325caff4004889ac7400461a9898008a01aeec00d408002f5a7c4d48048029c1400781255dc004e0802c23020a808016164b7400aa26bf0000ca022404003643d100000e08015050084dc80a80800139ad8bbc807c08005db009bf4806e0838f050001c08010080000b080020b18b82100a40800dc72622c8805407b0b001260d0de401ce080746b00030881980800eb1199d7880a847cea8012c2a5e900054357e48008214e20c00a82c1fe4000676b8b800022d1874001c050b8c000c02b58400120809cbf00d8f08006080201d00075c809ca87dac000e10a23002f40808cad00d9a883b401a440009a,
  0x8029ed0188d0800e030bd400880801517019e2480120800c77013e608018080700f011eb080200807b37006f5080cc3dad5800640801e710184b080b408001f301429880d4081f09d00014082260800a812e4c1c8152049b5000160850a9500003c800e08001f700f238802e080056505085c802a092448001402c4d00010080028d0077d0803808018eb22886084f2080032b080038b004e5d01ec42e984002e04a898001e0563f4000627f3c0001203e874003c087f3b100009c8038081548b000a2480060803f3b004f28800a0800407017d24801a21cbe0002a08008f91f7f8c81246e2cd4006c08003a1016a7c802a0800c2f0013f88014080268f0050b08114080085f02fa5880281f6968005c080b131006940807e0801a6b00619c80f60803c4301f2888046080796700ff9c801e0c153000120804c1b02f6648024061a3400aadbacd0000a0800c25016bcc807204a9b8008c1353400154,
  0x21f7f800200803373000988803484318000300800595003a20803e08003f508234c803a0800a670375f0806e2b11dc003a08022db05eaa0800e0800a8b001ef4802e080105109a3c881dc2f40d003c00236b000280eb3e000a8080be210090908006080067900320480200808bff00bd4c80a2054e0002fa1534c4004e1099700070080006b2b8330801a08181510010cc80225b1658005a08028db02eb8480300816da700060c8012831c6000080801223001030808e08063170022ec80084a597c000408009eb01d58c8066095d30900003080cc040368012e16f18400120824b87000ba8804c08066b900036080362a8e1400720802ec10a2270804802d0c0000608012bf028cbc802a0829ff5000120803c08002f503c01880c608006853f654c80b608078fb014db081cc46c2780230088a70d00003880460800fd1009e7c806208003f503333880d0080b48b006bb8800240ca2c000a,
  0xef0e800260800ffd128e3c800c08005cf03dd8480a6080033d7bade8802a0800269006504803c04563c00500842deb00010480a814450c0004020b8c00b0b958a4012604007800c46327f002ca5948ac03e408006d900474c8032080049d09f110805a14ce0c0010080006d037b84804a080094910d618800c0fcad0001c080006505d2e88098080009501ddf8806c2ea530005409d5faf00000880161126d4000e080058f020ce0805408003ad0667e8801608070e500690c802c0821fbf0000c4801039354c004a726740005202e89c006e8fd2c000346d1e08006eabdbd400660ce330009c0805e27002738803a055464000c08002e712ee2c82160caec002de1bee8403d60342d80012043584001e0ca7b8000e08024dd0705ac801c0801273016f44802c08002a500d0b4805a08034e1003a78802e97728c008a,
  0xf74e400f60269c800100801f85139278801e3c7ecc00120801b4f012768800c08000c50ea60080a8080541900f990803e0802f290114a480b20648300068080151f11de008634080017b08005a70104290030021f7800429bcc1c004a3b7ce0002a05c7ec00760953a001141871e8001a247dcc004e9dbbc8004202ceb4001c08049d301aed4802008430b100007c8006958b2000040803c0100ea48805a08003770065ac8006080a1a5000d9880080800259024908802e08000e3025b9c81462f5b20015408000953502c88156081ee1b000204803802717c00104fbc0c000e080406100056080600809a1b00b420809c528fc8001e1938f40028643df402ac9b0634002608009ad026698821401a250008c11a3b80022024564001a080016f0520c0804e08dbec0088080006712c75c801ea6b3d8001a0992c8f00001c8076,
  0x80f5c9004300801008001750128a080180800529030c30808c01c418014a23053400160800511002d788068080009d08002230260190094099960007808017e9001dd080c00460b00072165fcc019408006fb092e548012064b4000407d52c002d608011a1001dc4803008014e7027c0c80aa8a38e001560802735000dfc805a080037300910080ae0800d0100fd4c806a08047ed000e1081022b07ac002a080c6850043f88008082f5150001a880e2080c349003564800e0800e87001f28800c08d66c700005080220802fab079aac8032689938001e0846ccf0002a4801c27da7c0092c8347000b8080392500054080660800a3929373c85d20e617001d2080061102b2b4806808001610151fc8004b36bbc001809b0c40006081c1ef001548804808002330fd45880120812ec90003e480500801105001a5c80fc080013708002bd00e2f50012075d5800480803f370051688016080015db240ac80420226080032,
  0x83cfcc00100810fa3002d3c802a08579370001208008080022308004cd0082f100340471780048081ca0b00019880aa08000a3080011b15eced007602b7e800200800ef91fcbf8801c0800a8b1b67e0800c25a7a80006301e84006e490160001676712400440854f950000dc8004092fac0054262a94003608117ef000810806e0bc54f500000481181c0b8401e0b3e404036e1e7d78033455884000680802303007c9080180275c000842d4fd8005801e198005c08025f70005f0800492107800380800191c56ae8800408521f5000030801e285cb40006743f88002a080009720ef44803808033f10053bc80100d02cc003c354cb4002608078830077e080c4080c0d90001f8800c080003b080015109c5410002080269f03863c800c0d9d44004c084a70b00003c81ca0815eb3001538818008009eb09d9d88192045b2400d60802195000a08800608009f7009384800e,
  0x25c31c000a080013308003f502a55900308ad39800b608000c711ce84800a086c0f1000078800808c421f0000688018080092f08b058800c080180700ea80804c0886f8009004ba08002408000e9518880801e08020ef001e3c801208002ab080051b010aa100fe01b99400760800071080008907ab9900c2080ab110004f480180801e170017e480ac0a2abc0368034edc030a08032a70031388036b1519c00120b1a9800aa08412070002cc804c140de4000e41f210000a08185f900057c804e08000e5055500c04408018f5001028807208005d500e7c480a00807b35002d54800c08008336aef0c800e080103f0104208084630da800120802a4f073eac8006080181d000c3880760397d400bc99a46c013e0bfa38054c07e610031e081723300023c801624f19800083a3e38001e028b340094703f14001e14d048001e56c124003608b6a890000308060020df0000e,
  0x1fdc64026020b7b40036072a0000460842e150000548060080849500021c8078080625f010a04801408000fb01b10c801ea4a92000181ca5f0009c080735b0004d880940800481042c90806608dd7400660800dc70473e8800c0683a0005a08007cf0034148006080a2a90010e0800e05ff6c028609a8a8002077807800940800199480b708188a136c0020a0800ce31f144480e2bba9b801acc3f11000160800949011454800e3a2598004e080232f0036f480100801a1103b3f4800246da980004179880001409ca880004080850001e0a7a0c00320463d0002408028c1001288804208010033e4f7c80160801d41000828806c08001075ea2e0803208061130024a48186080107b022b5083880808821001020810a0801c13000f64825208001370f3788801e08000f1332e2480040779dc008c08248e300013c800a080031d01c578802c0800f6b001060808a,
  0x80012580b71880040224a0000e080229f01f42c804208003fb0a7fc0807227c4cc009a098cfeb000018801209b334002c08507c700005c813e0800029064df0800c1878680024080019130f25080280806377002580804808016c30033f08032530a7400580800481010fa4808a09c1c8009c08000d308000f10196510062083976900016481740d54fc02920805903005040809e050c6c00046cc7ec00360800133017fd0803e08be3401060208f8008c080040900409081480800be92747a08068080014b021a3080280b0640023408007c3006fd880368518a400380802047159f74807e0800b1b0d83808018080146b0132b080280800355108c0080aa3c68a4001e3d5470001608011fb009d4480a208515d70003008026080aca9004c04800c080224b0064cc8076080006b22713080c00827deb000150802004b61000c4080035f00e1788188089793100008880c0ae480800c6021bcc0190,
  0x7f3ec00242ddd4c002609d873b0000088066080120d000f34801e026f50001ececa1c0042084647100023080040822c430005b8808c0803e05000c10804e0695740010215e14000265b030005808067df000420806608008717fe504812c0403bc00c2047df800c608025f9001574816e01a1b002860504b4012208009eb11b000818401e04800064ab194005ac48468001e080102501ed44807e01f500000e080048111d05c802e045f780026162134000c39445c005e08090070004f8801a083cb3f000094801e0800f5900149880120804bcb0024448006163bc80064080018571280080540801fe7049b78803e080134300102480c6026ef000ee080023b225894811a080125f213e40808a16e144006e0d27d0011808000df22a6a08002080042d0c139c800631ed30009a080fe690001d481ec0802ab900978c846a08014bd0203b08024,
  0x802fc3026380801e01c57c000649ac38003c60bb4000288da4700018080e28700084080562f41cc00400f44dc00780800bcf0bd054815608006df065fb88174021b7000740c7d380006428a1c0030609494005208007bb2cc80880680859b9f000128847a0800a7b145174812008011d701bfec80820591300024092ec59000018805011f6080066080018d79636480464195b0003e0851edb00004480100802e57025734809c3ade4401503103bc00444483cc0190031df40002cc1cd0001804b1000012019aec004c08058b50109a48006080017f0123d88030080006108000df1bc019000c0899d930000c0800e0d7f5c0016151e18005a08ae36100003c85940803bcb0004148042036618001e080033b06aa94801422f1240004878154003808aa54002e0801a0509e52082c62d5f8c01200af4140064,
  0x38f9dc002a778980002a07d844003c080457d000eac8024100003d22d97c804a08857470000388004080024189df90808c0800281008258800608052c902f2f4805e08011d70e8a1080fc0812d0d0004388576051fb4002c0800329033254802e0800a97005178801408503000ac0796f800d2080047f08a8f481b008031b10534b480060d219800201af6a800720800841010654801e0801d1b0007b880640800101080013702cbe10008089f68f000070801e080092b04afe4808a0800125080055100dac1003c0800377005ca8801ebad45c00460800a7f00a50080362cf9dc001424e9cc0012080064900edc8803c023cf0001610d91c058a77177001ea092ae4000c33378c000e08045ef04dc78807208004c1007144801210000170e1c80807c080978700058880420800d4f01d04c800c0ddafc001a08000a72332d88046079f1401741ac6c4001408027c10cf6d4803a36e7480014,
  0x802acd002bfc802a2c4ab800ac08021e50009f0803801b440001e40f3e4019c0da094000c1294ec019e09ff18065a05370c0012080035f0069608098082c61b0000708018080a74d0031c0802a08016d9002b8480647c78ec0062081ecc7000da0800627634400640250d4000605370000020800f5308491c803a177078002c15bf90003002cb3000ca10d61c00ba080bac1002508800845a148000a081620700237c805c0800fd3001dec804608000952ca420801e0808c9f00029480140805a77007ef4808e08008a503c36080aa99b9a404021610680006083c19d000344810208011d10066888396081a63900015480400bbe6c003c01b93c005455a1e40038080215b0ddffc803a080013704ddd8803008011810efad880440804043000860801836ad90000c5f0f18005e080008b039a14801a08012711f0e888064080aaab006f608006,
  0x800b5d001d80800a08444d70000548062030bd800220da274005a0800089080016f263671000e2a0a340084047a04000c08194990000ac801c082e067000744807808011ef2befe4803c081e03b00083480180809b590003548018080092500fb94800e0800a8b011d58806023b258001e081564f00245c800c0803d0d03c15480640800133ab0b1c80846acb6c012c04841400844b4b2400a405b42401f6090f6000140800455004a38862e08a476700008480746128a4003411f79c0008080038b08005b3006905006008016750028fc8012af1408005a0be4fc001e0800dd50d95e880100825a47000678800c080065b25dcd0802a08015c10010bc804850796c002c0372140006029438004c31a010007a080416b0005e4804e08000c5080015106ba810018082a7e10000b080244ca2e8001c0a4910000255486c0030080026b009794800a01bd98003c28c5600002,
  0x2745c0066080005308000a7134d310024a9c4e8000c0806737011c1080080800e2f108e60801083b5c0003008038530429608024080359b0279188066080341b00279c803212d798002223963400626ac960001e0b86f4d00000480161a1a6800260801ba700202c800a0800bb91f1778803003fb8800369f6114003c0813a3f00200480060803455001158805a080091d0466a4800e0b8a9806120801c2b001d1480883543e400420801f4906fcc080b60ed3440024080963100068c8160080050b3d296c80b64c8e600028080130d016bf080240800f7f0043c8801a0d51ac0022048f9000200acc10000a0800dd5001a7c804448af3400062e166800580220f80032081a8cf000164801e0801357006c288034cf86700012081dee5000144800808006fb68144c803a0bc7a801680800d4f00394881860800ae700cfcc82180388dc021024049c02ee,
  0x1e8610008008000bf08000df02fbd1004607844400020dc1e00084929e5800be12123c011008082cf0004f480d208685750001a884f20800d2d42e26c81c2999cb0007044901000200553900010080064dd0a7f08018080e9630018008026080098f011654801e30a4c8008208022750012e480300804d9500639c8002111d30003a,
]

theorem S0 : RSFrame.seg 52065397000000 52065397997404 0x410400000110500114000114100000414514014411105105154515151005515145544145545045054554515554545545151150005541140514555540155545151151555555114554554545545555144551515555555555104545145114545545515514155155545155555155500155155155515555505555055555515115555541555555555545555555555555554515154555555545555555155155555541555555555545554555555154545145545555545555545554155545555555555555555545155554514155555155155555554555545545155555514555545545545114505155555555545545555155545155555555545515155555555155155515505554555544555555545515545555545555544555554555155554514545145115555555155545555545554515515155505545555515155555551555545555555155555554555545515554155555145155545555515155545545555455555555155545555555555155515555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065396991808 0x0 D0 7566 = true := by decide +kernel

theorem F : RSFrame.finOK 52065397000000 52065398000000 52065397997404 0x410400000110500114000114100000414514014411105105154515151005515145544145545045054554515554545545151150005541140514555540155545151151555555114554554545545555144551515555555555104545145114545545515514155155545155555155500155155155515555505555055555515115555541555555555545555555555555554515154555555545555555155155555541555555555545554555555154545145545555545555545554155545555555555555555545155554514155555155155555554555545545155555514555545545545114505155555555545545555155545155555555545515155555555155155515505554555544555555545515545555545555544555554555155554514545145115555555155545555545554515515155505545555515155555551555545555555155555554555545515554155555145155545555515155545545555455555555155545555555555155515555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065397 * 1000000 ≤ n → n < 52065398 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065397000000 52065396991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065397 <= b) (hhi : b < 52065398) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065397 52065398 RSData.cov b hb hlo hhi
