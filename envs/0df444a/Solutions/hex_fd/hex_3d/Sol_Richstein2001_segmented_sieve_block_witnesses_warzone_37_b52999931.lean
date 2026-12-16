-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999931
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:28.602872+00:00
-- url     : https://prove2.me/submissions/d50525c1-a020-4061-9205-83c8905bbcb5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999931. Every even n in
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
  0x1145b8005a08c1cc01f2062c70005a39ba5400320670a8006608000ad0800241189675001c0809e3b00762c8066076bd800440801a170016a080060805a2f003434801c08040db006b34801a0acfe6700000880249f802000c630e26c001208009770250308040030150002408002b3034e1883980800209040df882a61c6cfc0034080010125c2cc808a08009eb05b4d0805a0800463004ee4821e08011c5011e408090080fc290002e080820f0024001e2e15e0006001a9a00002cb2f1c007e0801f01025e208004080e6f300064880506981980016638994000e35e2700024080090700527880180800cb500285880220807bb3001f4480260800607ae80a8802a05920c00103fbab4000628bd0800120800e2f008c7c806608053db006318805005ec7800c4080016f2e0b3080301661d0000c39343800260761bc00460803dab0123c09624,
  0x3c2b80006e08009a38108ec801eac4cf801a4080014b11402080a80801da5012bb0803c0898bfd0000c8833c099e14500002083ae03730c000a05feb0002601f814002423fe94001001f734003c055a64003c08053f301197c803c080227511bd04801808016eb00a77c80300800d13023004809c08000ef08001331747150036080599901bde0800608051350003e4803208007eb62e3d0807c0801c55002d1880480801f1b0501488078031de8001206f81c003c025cbc000c08006550135848080080348102618c8034080556f00fb94807209241e10000188006266214001a3cbf680054098c30002e1ceabc000c080857b0009b4800808002e700ac94803a14560800200802e37012098800a080006b0cbf34804a1cc2700042060a040364080058f0082ec80722c79c00066080d68700455482de07af1800040801565000cf08078168840002008016070b5580804c,
  0x2855801e6080136d377e1c80ba08368330002f880042762a000381551d0000a080016100d7dc80483b241c004e031fb0001808118a900084080181ac85000060a4bec0042080000d080010713b001006c5e15f8004a8ddef400a01eb79c0008080360700cf44800c0804327006bb4801c080810500b3c480080800923597df4800a0802395005670803808123730006a08028024ab0002c1bd13801302e2df8002a06a1f4003c01cc44004208001d302140885ee1c7bd401aa08033250025c88006080358d00902480260800053057c80802e08000a30218ac80320800c6d0434c0800a2000003b8713480121b421800420801093055bb4803208000e50284e080480830f7d000190801208001fd042b3c800cdd3984002224b250009e0801a2d03f604801c2a858c00440805707012ca480247af87c003c109c4c004208039dd00c0d080de083f0c10000f4800a,
  0xf199c000460e5ec00e608ee079000010802e1cd6dc0018080085f011de480780e2e0c0020030a1c004e6bcd8800a6078aec01220800067080768858e08019b51ff4b480520800b9990d908800c0802bf9004a70805679267400a25146c00024b08058024077250800780802d3b012448801c08002390abc9080300809185000870801217852400060834fc30000c0800e081237100127480040802d49003b94803c0802b6d014ea480303168fc000e08003359d1d9880040800151080024102a06100540803c5b01147880122d42cc005c080406d00f82c80a8092cd400040d34940030080929900c41480240b09f4002a0800347465d98801e0801ab102c8bc807817d23400f8080170911b2ec8408603754000a080006d08000d3028a290018080d973002dd88014081ca4700089080760a10bf300000c80960cf79800060901740024236754004e0ab52801a0,
  0x8347401d208006df5b1f5880301349e80014080260b0029f080ae0515ec002e108d6800b6085e21700008c82f86af374003eab57a000ac0800a1f0f1f3881c20806a91010e9c8012021960000808006490480d0804808112cf000980804e565b940054082322500019480b8081a0a70007ec8068035d74001e08013911b004080160d0bfc001208215590006308014080402104bef8803008002d7623888800c08004191fe350807e8a5e4c00fc0801c3d0e75cc804608003a903aa70801209c967300000c801e080050b003e70805408007c905bf98803c0c9d50004e63269400140803d6f0009c481440800db70702d485a00805dad003e5c81200800a1312853481420800e71045a8080f8080016f017d10803a0801381097a048036cc291000260715f40058080b5ed0001a4800c123d2c004e08011a7012c0080440800469072608801e1152f4002e022e600006080413f0071ac8008,
  0x2c1e1c01320800a756aeb1080480801529004ce0803c911fb800080549380006080af400360800aedaf2e6080841707c800180bb47800103928f8002c0809fc70012508006080187d0018ec8076d4257800020800e6b14daac800c08002f5391814816e080130d00bfc080460b13e402482e75dc01a21a676002b4080279b045b9880701b69780014080028101af5080460800a39002394801a080bf330018b080123b1214001e099523b000010802e15051c004a0801e710018a0809a080098f00204c803e08030590170f08028080022d0542a0806c0802e030148388246080ef93000abc81040252a4006408097a500270c805003115c001c080057708a6cc801409f674001008024050077dc80420802ab9008fb8809c85da900206053e3401b0021764007008001991168ec800608009f705ac188032065a4c0010088482900009c804a08012b90185e08042,
  0x80bd41001168806c01e6100010bab310002008000893978d0800c08002e37861e8804c024300033e08001fd02f764800608001eb4d2508805a0838a1f00007c801e080063d80a428808a080017b01437480460808369000588808c54c3700048081209b0001c08046039c5401460803b81016b98807c0fea30002c0800137080015d01572900400806839000558804e0801c3300111c800c081daa30013d48212605780012a08018850d14fc8050135fc4001c08116ad0032c4802a08002ef0cf300801808004e1024b1080300d18500050080026b6b083081c2020e2401c80800dff00173c81380807c81004c0480180815af300061c802e0800aab2ccf4080300805deb0020a0805408022a3009f48800c01bd20013a1f1f2c00d6080009708002bd020281000601a1840006080002f0636a8802c0800fd3047ab080280826a790006c0800e060bd4009c080100327265c803c42841c0336080092506281880b80801aad011d1882e2,
  0x40872000c09ff4e000503b594000280805cd7025890826008007f701f1508268080015d00b460800606bc3400120fa590000c023328001a46db9c001c0829eed0000e4803c09447c005a2b1e8000840800265325fc88008081799f000638802408008f900c4a08082080007f0afd7c8008081a0990000bc8042cf4c88009a8a65f4000202c050006408008f500721880f0080008921cf18801a080008b032384807c08c1b8f000024801aa3b308004639e07c00ae085ea5f000120804a0801c2b00b1d48072080059f08006490066b900ca080033d08ea04822208037d5013dd080480810f0d000d80801408b34800246202d000220207e401b0038cdc03f00800ab50014f480260801a3f000dc08018081cdad0004f080181c7ea0009a081f4ad000234804e080194907ac10808ad51dc4000e556a60004e0800481003c14803602b7080042080095901016c8036,
  0x504b000660809467001c3c812a22e930024208008c361db24833a083bf530000a880683a6958007c080175d0122708014c4b178001c0cee50000ea8134c0030080040726b1d4807009eb38100000c80726d5c30009608000df07ffd4801e080071f0104b880544c72e00002bbe68c004e1a7a400024080a81d00a5e880060800239cb946480040800e4b001c748066080010f14dd6883480804043001ab8800c0805da30005d0803e08000e9c9e824818c500f3c01800807b17000314825808414c003605c1400028080017b08a0f08014081325b0031b88022080038f0ba204800608046d5017fb8809808018c10016a8803a05358c000c0e8bfc006c08000e90d422c801e6e7bb800140800bb7002c008006080139f10e02c810008007b5369ad480182cfa6c0054080165500a77c80f208000a7080040f04472900960416a401da08023a700758881b40977700014080385f0017488034,
  0x813163000588807a0816d400180807d4d000b3c804009539d100002480a8080015d08002d700e6dd01ca0802ccf01afb080660813eef003b2480040802ce9001d3480600800c250015cc800e2ae260001c08d698b000018806e080020b008f44803aa6eca80020083fe9b0002488028080136901438880b63c743c00884c5edc017608424d30004a0821c416fa802f83e3958006c0812a730002a0800c081d20f000798802c9b6b90000a0800d2100977483cc0806ffd00021c801208004b1003ba080140804531002368802a0800d85139ebc80160959ef9000018804e1aaaa4003e268f600024021dd8001e168ea4002e08002810144c0804e08022bd01c3d4808406536401b6020c70005029a530002a7b5434003602dbb000220802db30857948026082490b000140801808025730107f0802e01a70c00a446593400721029980006081d2ff00079c800408001010b7b048002,
  0x3b62d8000c05b9f0001c04795800aa08000ef0c62fc803437cecc000c134b44003c0803edb0568bc80b4c72a4400f018a02c01a408030a9005f9480ce2903200004071328006e22f1fc000c10045c003642a8f800280800107063fa8803e01c0340090080193101f45481e60800049b884408028080186721c2d0830281183400ae0804ad500b330803608009051346848052080009701ef00800e080eef100010c801c0a6d1c003c06a674004e36a3f800500cb458000407299000b408000bf07f15880b07712f8000c490490004802f180009a08077ef000bdc80fc0800a610b75348126458928004e31b3b400f2080aef5000e48807808021f500f18882a6080be2500013c80dc3939cc000c0a52c4009e6d594000120800dd5002e5480780800a99692a1c80d013724400d4806d940106,
  0x83ee8000340802875009408804202a2c4002c080860f00e3d4803c45d67c000609378800be08e83c005a08047e100232880fc0826293000090812222ed1c00280b049c004402acc4000c02260c000addedb8004e14b6bc005408002f9035754816e664ab805481469480010080b71300013880240801ec70007b0800e08014cb21452c802e08162c50029588074acc33000221fdf94003c867dd4000edc7708000c080009d08000b30555a1001cbfd9a8005c021110004e08062e900ce9c807c080c7ff0077ac81ce9b52c0004a080d483002b9c8090082ddd50006bc806601c640001c08012df016b1880c02ae808008a50cacc003838344c0006081127f0002c8800605e574007808013d902e8ec823a080058f3f75c88238080056526b0c8807e0d080c0006080008b066990809e025a5c0066080127300b2488030,
  0x918ca4001e0a6b40007e0800065080010103910d0064080015d3a94f480960800925002c1080e0080e3570019708196a0404c006608000b308000fb01a359005a0805f7b000264804e02dbb800140b752001540801c4f07627884e60802fc30019bc800809d7fc004608001610eee90804408024bb0c22188090094a7800583b66e80078028b78004e0212dc0008080357106733c805a201268000c08082330005f080520802ec100162c8002080064701a188803a08002d7122ff4803808150fd0017ec800a11475000d20812fa30000e48168081c9d90002dc80860800b990d07b0803008003130091f08148085daab0000c080b61bce0c01240807a9b000bac829c024fa40102022ff0000a7d010c00ba080269b06ee9880444d2dc0003a08002f5550884802608046130003808034080cd09001338803e0801357016bdc8096080470002e042f9c0002080b639000370800a08004fd4424c4803e,
  0x81961f000584805e0800053080055106337900060800049031fbc801802feec011c47aeec006a0800095188c40808408005cf750be8815e12e7ec024c921e440036b83bf80094215f70000c62de58003e0e5874001c065094006605f26800183d77d80042080834d000dec80620811989001b408006032a4c00c0080004318266c808e080032b03904882c6081805300090481ea0800607819eb88048173f88000e08008db1efdf4802e01d0d0004e05190c016e080015b080049300da8902d608975400c608000170eee00801a2f2514000c02849c001e801718003a080cfc5000a2c80420800dbd3346808032080bcd100020c8036080089b005090804634f644007aaa7fd0001e0801faf06f64480360212f80006080580302a65c8018422d34005a0807e730176a8806a0728940014080059500394480466b98b00032db5f240018,
  0xbc2810014a0cb65c01ae080043f0c9de080120215f400b0176194016c5569a4004e08095ad005a78803c080018d262050807a082b5670007cc812008004ff00413c80e492aeec00480801181003afc80360801f010039b88006085486f000104801c022884005c05a0dc001c083b1d10002c4802c3c389c002e378e70003608000b5d8ab3c80b42427e4025e02064000ce0811a3d000554812003646c0028080018d017a6c81a0080015d08004c102ed55008808001cf00c99c81e60801d3f0062e880c2080197901a36c811e023b68003e080161b0149e48010084e3c1000234807e6379e00062035b04001e04be2000428161dc001008003e5012204800e0832e81000220800c0808d5b00093880160dd94c009e2a896000a802dbf000de0801e8901aedc834c048e64000e03cce00016080250705e614807a03c580007e084c39100037c8060,
  0x140150002802b260001ec7df040042080071300eb208024081e2630013f8804a1787b4002a0820c210005f0805806024001926887c4000208be680136080411102244c80209c2a2c005e0803b810003f080de1c6efc01040804be3000b2c80ea040b88003c08003c70058a0806a08002595b890c803012fdbc002a0803d19001ab8800c080293f00cd8081043e04f8022e02db54028e0801279022a008018546070003401d8f8004e046e6c00140803df300061c81240809f2f000744804e01cbc0001e0806e170044dc80144a3b1c00160800eed042bd080260ba604001613d8c8004808001a33755b880660a8292f00000c804a26f24800a00815c8b000108801e14dce4007e0811b63000150804208045ef000384801404f8bc0004174fcc001a0800ce317a2c8801637515c0024061efc00fc080023300f6cc8176,
  0x801c1900d74c80540999c7b00000c8042100008b119730813808007b500d7a0804ea8d8540014080040900e23480100808065001224803208003fb0079d880120830ea500014c80a208011c5007a908010080026901905081a645c04403b2081875700042083121124f40008081875d0000ac8012084ff800120800ed110d42c800608007cf00a5588082080075501bd74803c08002dd00a7ac800e0827f4d0001c0800a08016f91bc2c4807a080011b08001d3011d2900a80805b1f0025b8803c57dc900004080114700ece8801e0828a3900009c8026cec02000760800089610a6480e001e9d40064081c70300018c80120800665009ee88008085e223000298800a23907c001808007270084b4815e0801a35007b588228045a4803ca1fb90c00f80804ded003f7c80e801bec400124665f0001202ea04000e0802ec10033d080061f6f6c008e080214f003eb880200865e8006021c3e8018a11a3e40062,
  0x8001bb056194803c080496301859c80fa0802203080ac0800201a8f4000a0803e5700049880420800bc300f9cc802ca3f89400120872080112a3883400da37a3f0000c080b9830013a8841808001990ea28880661048140050080045d1a3b4c80360801ead007d3080e80800065080015d5bf4a100de20dfe402362845480054105dd000460800859044f948032080026b8257a0800c027c080040076d5800920800b65032b84800a42ae3000083160c0002e080464501bd5c800610a2c80018080223100076880560800a970063a4800a083154f0000d8804a080046300365c808208008292d7d10807857b5e000140465b800a60242940608080d021004e7c80fc0800115656c9c8078080031dc9b594805405734c002209e9503000018800c0802051006810805c1cc648002a121e140082082e6b1000ae0801a08309a90002bc803a480ac8000c08000590800119033ae10012,
  0x39fe8005208004d50c018c80300800943004c44801a08029e3006140828267a1ec01920802867001528804e080009702d44c8078089d8c000a0800089092ec881340a7f5000700802eb708b830806808008bd071620800a12e3f400900bd384002425e2c4002408000c508001750341350030087bf1900009c807e191640009008010e70031e08002afe6640096321ef001a4969808004608017b9006b1c805c080041910443480608c86ac00227cf3e000060800ec3017c1c801a105e60004c0802a6b0413e88008086e303000038812c08003371685e0857c9536f800a208159670001b480403ea84c005a01ad90004292f7cc003c080082300c89480540458c4001408131990013e480460cc73800780202c8005a02c55c00482449740048129ffc0012405ab000c20374b4002838373c0006080045d00cd508032,
  0x800cbb001308801208094e700066c8024026094003605f5b000120800515007e5480ae42ff300044080119b4b68a88028080018d010e488122080606b000814801609c2b800080800e8f004e8880d80932a800160801d3902fae4804808064c700057c800c8c86a4004a0a98a000249e370802f24e87cc00020820063000190803c2e9e88002a573b8c0142086e7b3000060801e080040f01623c80301678a4003e359a28001e042d3400220576d8011c08003352aa870c1f6080047f190d4c82307920f4003a2055f000060801ab9025fec80200aac440076264a98000ecff44c000a08001b78116f881520800047080025712468500ca0800af11d90d083081130e000042166d8001a0800dc90010848004082ef330000cc8044080a85f001694800c0800b8d007ec480ee34a760008a0303e40032086758b00015880040250e00014,
  0x1c6a4000680fe0800180806a7b008928800608001f708003ad01e30d00080800a8515143c80a018861c00060800f31001c50800694d70c0036080020905cef880320d006c0012156970002a080024b3e152c802808004a91c23e4801452a7f40024080276d011bfc809a08059b101c1b88072081a08d00024c81b00800c958dcf848012080122b0a23c08038080092f02f2f0813c0cc85803321a0adc0028167a5400200904f590000148034080019108006c501563d0002c568e8003c0251800118d0fef001867e38f4010a44ca5000780803517000640801e08038e100373c800a08015050098d0800898e4e000420a9e1400a80808fb9010274805212385800120a8d18f00000c800c083868d00063c804a9746a8004c08009e30ae00080800828ac9000b00827618233c026a08da400052080075700243c8048049d94002c0800c9d0017a48024045eb40082,
  0x49334000ae12635c007808000e901fc04804e0800da300d138802293a2e40038080024b00cd3c8004764154008a13d6b8008008005cb3131488018080116f003208824c17ca400028083bb49000510809c02881800fc03da40023c0464a8003a0803701012444808a0858cf10000c0804a08005a70639ec80e40800acf02416c81aed4fc880066222c9c00c629883000080815a570000e0804c0803fbf000468808c0800823005db080061f82a4001c46e0b40002080521f002648800408002cf02b9208072080006b08001cd332785003608075d900ff30801e080263f0ff33c8062080205f03ff7080120807e4700079c80226a0b78000c0800e575ee5108006c2dd14000e0801697002ac8803c080006108001df0f10310058080002508003fb13da010596080fe2f004f3c8334357b4c00140814237000254803c0e3aac0016080156504ba2080060800e090133bc80680800d87016afc809c0807b1d018704807c,
  0x3e628002627a9e4001e0805e690003b08012080035f009efc801c089adc30000cc802c0802a1d0c4cdc806a03c4c8005c080067905497080e434cca80100080336701327882943116a0002608260c006a054780001808013f9021f308002709114001832b2c40060080015100e74c805408002870233bc802a080366b043120804808804e50000708192ae5bac0040080010f08006ad018d2d000c0803d7900102c811a08002e30800337026ee10408ceac30004a101c5c0018177a7c0012380338001608030010508ec8024043a04000e04245800127be65c00dc082f179000474813e0801c2d194a00805608001e7007a5c8010c2d9cc006e0800d8d004588826a080021d0c9e84806a0800419431df0801a0801393005654802a020fc8003a03e09400e408008f517e3a48024080012504a274804402b30c003a0801d41005e38800e08726770000d480121389c80114,
  0x6494e4004c04bf6c0042082141f000348801860e68800d20858fc003c0801d990051b4800e2ef760004caedc0800860402ec0096446270002e8250240062080028102155080060806f610170bc805e080009708000e31ad37900740a84c0000601e1e403e208316990005d080aa095d11700001c816008057d1001824800e020cc0001e0854d7900029c81ae0807ebb002fe88092080308500a56480a0080ce5100074481440809095007dac800e1959e0000a124bcc005a080015d0a7a48806e06b744002e19c920006e43a9440028080026b0206c480380807589015c5c800a0800e2f09b1908020024e3000b2082ea930008ac80bc0803f410003f480661d7dd801fc0908af30000308182080fd6d0061b4804c0801f1b15749480d43afa2400be0800089a2d95081b06a22d0014402095800660d95e4000e5e840000541970780100,
  0x49f5c00080832e4002e080074f00b490803c080028d012fd88012021ce40026d1fa8800580800611003858800c08145210010e08002080341901b604806008005d1003fdc805e6cf9600012080080500a62c82820800269007ab88092d39cdc017202ce50012e08004554b88548004a743e4000808f7da700004c804c0cc57c00687d24740088b889fc0002080005929c48080120800f670011b4821667d6b001a2195654006203fcb8001809c958000c0801db3001a60803a0801aad00bf4c808408009558c24ac80120293400030b4b5e0005008004c10049c0810e080033d2cafc483fc13f7a4021408025f90217d4801a036770001008014991a5e3080ea0800a970eaf6c802a08001b1697698800208002bd0a8ba4801086afb40050042664003c080097125267c800c08115630041b4805208013ed0066f0804e176de40002082883b0000b08006,
  0x27ef84004076ded400362a8c8800020804d2700cddc8076d7d0d8005a080556303608480020840bc500005080123d94bc00d2081b1ff001d9883168c92bc003848805c001008004092b122c80140800097056234801e080028d00f2f880460c939c002a0809ef900019880060b208c00020800d790015b880280806c55000f7883f27f0ae4004e05aa8800c408005c9080060d004c2100060b106c00300319a4003e026cc8001608001190800151218e5d0062193a48006405d840005008000fb27182080846962680066080467b014af4801c08005fb16f8cc807a0802c2f0099e0804e08052b10009d4813e9f594802200800ad9014e68808c089770005e080293f07e2f48006080010d017cb880069f4494004401fdb400b8080092301b3e4806e08000bf035cd8802ead18f4005008237c5000a348040080425b0055bc820008008a500601481f8127d8c0070,
  0x6e6b4001e2b36a0004807a7b0010c08022b7003558805608056830003dc828021ff6c00ba08001bb08001df0a264901a4a83f900008d7fec0001e037eac006608013801180801cf30233e88032698084000c0802a730690d4801008081bb0027b4802c8185f4002a97c940003c0817b5d0000e88022080074f0377dc80020800f7f0011808004085353f000228802c01d1e00096038d1c03fc08b5b3b00001c80420ac27b9000008805e08109930002648006035190005602bb7400760c8ad800ce37798c023e0800551100800800cbfa1f80014080006d08003970e4d41000a08000e9080016702ff9500020616880106082451b0000fc80060800bc30098d0801208053f50042e4807209610c9000018803e6c26e40130912144002a0203280068081de210003f8800608001bb038e64804e0800e3500592082aa080014b208dac80f80800c77006df480f608028030238108006,
  0x812ef5000354807e09d3f65000018802c08048f70024a0802e05043c003886abe404ae3bc4d8006c08079670113a0809601a61c006671cf8800023e521c00ba08002954703b080780800c110023008096080295d000e248294081886b0026fc80160801a870058808006080035b013d34802001fff4000a080014b5deee080086a2b90000608019b101161480103bfa9c00ae22b4080008080e3390076588046083177d000594805a0801e4f000a08800651c5dc00600800e0900213c803209c0dbf00000883960803cc7012e9c80d208018f50361b88046080354100e58c804808214cf00024c801208322af0001988084081b9b9000510800607623c001e2c17f8008c06a63000ca0559d4001e2aaa400030082e247000960803008027b900090080385659d0028008006df0048f080600800dab01ae5080480db3c0003208aaca50000c4800a08c328000256c66c0054,
  0x800e17002338800408142a9000c00802698aa6c013e080d481004988809c08074a70068008414389c78018608037df07b98c80fc08065f30198ac800a080143302c4c080b4080096b00a1b8801e080003506741c800c5c75340066a7638800540800283020310801e5c343c00c00804b1f00ac44802008000fb07ea24801e053248005821397800e4aec1e00048080862f002a3080260849ae100004480042b4f64002408018eb0263c4802c1131740028081e1ed00057c80300858b4100003c8020ab8b840016080659300a2c0806e4fedac01328abb00026a08049e100113c802444b7ec000a08001c900c930801251a944007e080550d015c9080660800f4348d8848030290724001e01dc58000c08165ef0000f0800c08065a1003918807e064d64001a285e480010269e68000208026150045f48078081f640082080491f012210805a0803b11024c2480b4,
  0x80059901c0a88004039cc0001a08013bb004b4c806008446bd00008c800a0823d95000078804a23efdc001208190c1000d00801008097b700042080e00805aa10022a080d008000e9026e8080500800bfb12566080121045e400c02f23e4002a118498004c080065b13e9f0800c0ed738003208009ad0a279c80a80d933400ba0763f000242e6fa804ba16bcb401761f4ae800640806f3d018c6080180800c6d0015f080a208035710099fc800c09b16c00aa07fb4000300826f8d0000a0801c0266b800e00caf1800341d2200001810e6300054050ef800422efc2c000c0800d4f11010c80a2072d68000608000c708c19c8068804e44000a34dcb800120800287006c0c800c0849baf00005480124dfaa8000e0ddddc003a03a668000c51f150001a080008b08000fb0cc4850016088dd3700003080500720500024,
  0x128500002e08697870000e4801808d22510000248006085998001ac2db5c003a1000025b685c08056043dfc009a081173b0002a08038080046903db70805e0368f401100801039006d9c818a058380013e086ee550000548198d98c6c004e029c28005008007b50414b88040080059300280880d808015050064988392441ecc00060c350800240805b25003b5080125adb94000c92bf3c003c3f6f640094086989f00017480300c0e7c0002081fb6d0002f0808a0838bd900044c802a080063d00c778800c082732900007082b008012af01a85080de080072707e594801a08003cb2720e0802803615000b608001f7030fdc80d2082b0db00008080100800bf528ed20802a0803c1704068c806808037c9001264801e35d1000024844bf8003c0800ce50062c0806417bb780030253f68008c4a9e00000c113668004e080363b00077c80180800e710b2bd4802a,
  0x4be0400b69d1ce000120804273000b44802a080100f259e08803c0808a79000290803a080262702898c80b60801541055090800602509400280d569c003e0800e7d0013288070080089f01e1988036080035f0a506c802a085211d000348800e367bd4007c0802be702481c80740809bf90065b481120800859007308832c219b200160080236b000ae080800800419035de08028189ed0001427896800720393ec002e0800aab03fb8880020803feb001cf4802a3f59f0001e08007e100889c801c0800259099d44805a08002b3005868800601f4c4000e3773c00024080036d17271880341b1e3000200805bfd000ad0803008219000280801b8300582080020800a7b03632c801e0807e050025a080ba087cc19000074814a083339500015884e40800fa30f0690801e0802ce901da9c80200d39cc00ca65e6800242a635ac003c08008f90079dc801c0823e27000384801403a55c0012,
  0x2c5d8001e080074b0083a4802a0800bdd011ab880520802a9d002eec801a08072710014508108bd0b20002e08058a30077c4805a770010006608010f307d9648008456fdc002a20b9a00052080079f01e3248012080045d005448800808050530014c880700800dbd01741880ce08001c102f804810e65f3f004ec080028108003a902b3790052080233301a69480368a01c800fe66c24400ac86b9ec00aa068060001e021bec005408005fb0414ac802208043f9001578801a025eac001e0800cfb090898803ad9587c000c082ad570000cc801e08000532d480080d80800115013dd08014c54608001c0b3850005a1cdd3c001810ccbc00060805777003900810e6fcccc0048080043f1093d481b003e78401e208a6500210083750003a08a87c000c080103d408924809208009ef001ba0806a101ff4001a03135802a0080e6c50013b88046,
  0x8db2bf000038812408006111c3e0081340a4b1a30000088016b1cd44004e080004308000b3b228110006269ff400b4081afa5000edc8054080c6cd00080481f408005cf061fac808e0577b002240800c2f00542881302e6188016e0800b99001e0c802408034190462b4802426f4e4000206ec98000c080045d13e680803a325d1c006e022a30001c08003371a2188802608007cf07985c81001c134c00081cf49c0024080240501563480061933a8002203a8b4008406ec1c00020800d0f18b6c8801e0a3e7c000a0801b590025c880022e95bc00540802d6509c97c801003470400064605f0000e2c3b5400420800af10255d0807c080004904e61880bc080166f190cc0810008008cb007a408236131444001e0800cc71ea37880300801a230060f8805a0817fb300031c80341d46cc004408360370000ac81b41af7cc031826b614001806a77c001a,
  0x36a2001f4427b2801ae9c43a4003c08002690414b480841152240020275e7c00dc42eb74016a0801c810193d081000388b0018e04189c00160801ab116c7b8802c05ab50006a08008ef432b6480180801fe70019d480084d2f64002a18c02800100484680062080550700098c80bed5ff18002c080074f016e70803a080022dccd38c81220800b9b2ca26880460800b5d00a26c804a0800be900a7d8801c0802c09001380834aa69c3c00400800a3d09474c80060800cb5030c60801208000a301641c8056134fb0009a08011810011ac810a0811f2d00056880c4863ac0029008001af00cb2081920908d40034297fcc00440e15fc001c0802773000834806803ed740006089ffb3000028801c08031610006c0803e0e4a340040b3d8c4003605a67800240800be100d65080060800151080032b0239c50002080564b000e80802e0358d4006e,
  0x8080e7001a10801208001a508002dd046a65001208009d9002c58802a0800ac1177744802a0812cd90020a080080801f1b000cd08004081273f000378802408008e10029408032a37974003408001e7037d7c80205880140022648030003e03b4ac0028023c94001e080220f055cf88036080149f0eb0a4800608005fb002c10809602d6540020081e44f000aac801c08002510b528487f80d6e0c004a0800d8d13917880240803f3b001180801c080003d2ce0f8800c08000a70dfc508012662244003c089fe99000084804a030b00004c389e0800020801db7002c2480520bd0c000740801e25001048819c1ae320001e080017b0b598c800e065f38000608003b900968c800c0906ac00a20800265112760800609f4c33000014803a0839e6b000060801802d1b000240853527000048801e08287470001ec801a0800a5700191880580804b650040f8819a03425c00960897d71000038800629a55c00be,
  0x5ca30005c08010b10bb7c8804e02cbdc008a3d280800780800ffb001138835e0801a5105742c8054056c4c0030080307100f44480320801a2f000cb0803a08001334d2e848002040ac800481505c8001c0800409181e3080080804bf7001ea0801c08006b9009648804a08011050038d4803a83a36003a408016f7002488810c0e9e8001d008052eb00d9a080403963600060020be000120800fd102accc8038080040901c16c800a08063050102788090080031d078b5880020842e1500020c803c0802f0500595480401cb264000208016250078c880163f3c3c00020847b8d0000b8804e0802fed06757480300803e0500fbcc8012082f32f000908800a088a7510000248002080d40f000af080ae44a4c40594075254027c08d1c400400800dc70067a480063aa35800360bc004001e0800101013d40800208095b90100b480129190e800780800b89002188818c1428d00040,
  0x554124002076613c00160801d1b016a88823c150a7004c204d38402920804e9b01123880261120940016206f70000842a4c00022080003b0b97848024080c8b700492c801408065b9000304800a08a0db9000018804a066d9c003001ef1400284f19c4000e0816e730027f8801c4c8de000489615f0009c075eb800d2080010f03672c803008015cd0a860c801808079ab0002ac80244264ec007221aa2800123c33540090080245f0007d4800e29a358001808057d3000c6880280f7c68000628aa540038080cd3d00329c8190b891ac02ae08001cd00cda081fe5dddec0118080031d0b8d1c80f20800f47000fd0803a080df69001b6c8030087c9c0014080e4d3001654800a0800a9701a34080860800851004a4480280b565c000808001e70cbd2c80340821fb300009c80486b71ec00440bb868d000004806a080017f1513808048,
  0x8002bd0081c4808406181c002e080401b00f138800e0758cc002a0347a80010a7398800681be488000602669c00480c6f0e70000048030a54204005a06ff68001c01e9c000740813d1d001cb880ba0800d8d001d2480e40801877005aac8018080e77f00057480120800679384a2883be10f3a4005c05e2a400f0080013d087104800a080028701b8a080200278e00034115f98005493bf1000020800b2d00de94835a4f04a8004c0800065067c80801e08009c7031b6c8030081fb3d0008c4803203f880005808051df0397b0802a080440901398c801202ccb80008200b5800280b5758008408000e3080013305faf1000c085acf5000048807808001071849388020080305500081881d401b400002e0801efd0703ec80140204dc002a3a68580048080048b172508802a0a84c40076080139d00169880060805471005184801808001f714f2748024,
  0x800c31177d3880423f98dc00800800557c18ddc80480800edb0da3cc80121d4fb0001e0727fc0040080362303705c804809b71db00000c80240801ec5069ce4806c287c9400322305400028080432700c87080062e1a9c005a9c3b100024080085903946880d236ee440002508240003c6900b806541da820011408007ed00aaa8801050c7780062303d0400700c5484001808002591505948072080d8e90043e080740b142801180801af30009a8800601b03c00b04c587400160800b0300fab0800c08004a30068288078080b105000e588006211614000e9cb840006a0803f8b05060480860859f570000e0802e0800b9900cb34800e039fc8007e0807c8b0029a48040530574004a08047170009f8814a09931c000a853e3001ce0800a131cd34c82dc08300a10001148048080782b0005ac80241e4f74004a0802ab9007b108042,
  0x800067080022304f195002002c9a4001808000610c398c800a0969f6700001881d608e600b00002c80400e31e4000c080ae8f0008648024080a1c500198c800e17bcf000100f9510000c080051b0066188008080059909d508807611fa84002c080089f01d92480a208495cd0000e08658080356f004050802a210cb4002a022008005a01af340012033090002667a704005207a580000208010fd111934804660f6900020080bfa10003b0803a08004271db1c480320559a8007e08018b300453480c0085607d0001048136089ce710000f08014042338002208011f5000e04806c0e66dc0006080013708001f300c2a100140801b5511180880041000013352e908066080a223005904807e08005b36c70c880620801139003acc800c47956400120f4148003c142e500042080c27b00278c80f603dcc003d6028cd4009803415402b005ada4009e0de0080040,
  0x16919400b608023630401208030075440004e0801afb0019f48078b91f14001e080018d0800199011d99000408046d500f990801e0805c0f00048c807e3fecb8004808016e100868880840337e00012080132d12c924804e081b9eb000360801a08039cd00054480600802ccf021cdc824408005f320da1481da0800bcf004cb0813e31f9ec017cbce98400100800595003594800e06a58000300c3aa001de0802141004b8481040801e7101691c805401ca6c004226fd50003405de580014080076104736080540b588f7000008800a089bafb0000fc8012080015d234e40802602d26c000408003c721e7fc8140082536d000ecc80be0801357002bb08038083ca1f0005008054aa7a8801124d9a24006e041f1800345633d000a80800a99012c60801e0450cc006008018b900849c82a208029d500586081f8074f3001501d4970001e0800a3907cdb4805e17d0a8001e,
  0x293f801a40805e2b0005b0801008010c9003ab08038080006d080008b0853410028282b70008001b310000c083a6b700011880700800119a297f8809e08003fd148e1c80360800eb1004a30802e080023bd9137c805008066b900175c806491d8a4031a3dc0d80178020f58003e08001070130dc800a080010d080033b0183d90042080122b0e8e0c809c08005930079d48126080fe9500315080240adbc8005008002e306a048822237a80c008e09d2cff00001880b002fdb8000601c0cc00400816d7100069c800c080039700846c8062080062b002b408004080f85900073880141ab870000c0805a11000308800a096624004a026050001008010910688b080081d6260003a080018501287c806c08008518a0dec8006989868004208004e10032dc810808091270118d48338080023b080050b00d9cd03d84547ec00de08000e9041548801008001a3364ea8802001fdf8001c08000836a9140803656f8bc0024,
  0x80050307f558803a034d94003803637400180bc681d000004800404a0dc001e4cd160000230e504000603b15000bec1005c003e052c2800300800617003908800a0804fb70119f480d4080349d03124c859e08000c7016080804808040b10004508006080a26b00089480ec080ada5000cac803c09ddec001c11085c00440800b5d01fe6480721a6630005e049bcc000208003290a61308040040ef00012034c2c000c08053ef0019ec806c080689f00042c80320800eb715c3f880300277b8003408003cb00f1508014137eb800100803b2d0534d8805408004d5047880803808018c10021b08028080004f0366c080f6ac45ec006008001673889d481ce0760c801b0061848024c050880012e083d9400121c3f0000128f3d4c00340800f430280d4808c08df4b300001c81780803661000cb4800208005939efdb88070080055d009b888038,
  0x81421f000110810206514400f07257a4000a080016708001df071689000e090d91d00001c801c088012f0000fc802a050a3000a8080015b030e40801419c258002808001f704d8988014080118d060ca0806a452a84002c08008e11f90cc806c02b534000c15349c01ae0801e25041f8883c208070390003ec815a082dee90000f0805007ce7000a80817e8b00010080643dd6b8006008159ad0002e880081acc980106068dfc00e408016bd010b9c809214a4f0004c08016690258d880260800751315aac800a08033ad019818802a07259400260648f8008a0801d9f0a26d480e862dbdc0008080006d080015d184125005806cd8c0006080055103d698808608001a3037e7c80240b824400460804be900c768839c19eb700228080009708214080a4080161310f71880a611be6c013a024a280030080123109680880e8334a5800685bf628001608000ef0ad12480aa,
  0x8004c10dff3c807092f72400f809b59401c88a731c022057cf5400486ad0ac008004413400283471fc003e08006079d1618804c08000ad088ef0800c081b6a3001ed8801a080040900478c80701ac30400b4052b0c0096db28b000c80804e1700064080c008005ad0d33c080a20800b47002744815a18b5c8004a08079930109ac80a00698040078080007103fa2c8050080926b00b8e4806c080786d001d148088204ccc00de080001308000e51c32c1406e0806c2b00a0b4804813670c006611016800420800049a8c0648046417be8000c04926000801109e0002208000430eddd48162978c4801ce080004f091f1483aa080075535a02880220f1d04013208005771c5cc0800ca8d0680032080754d00157c802a030b50004c080025f98f8f8805608008cb699eec803008008dd0eb084803029ba6c00d25066f8000408002330234c08008,
  0x800841002a548018081880b00075c802a0801db7000c3080fc0805ddd028878814c08011450043a0803008071870022c080100806faf004c20801a3727f4002208003291290d88006083f71b0000e48062146dc80010080018508002c500be9900480800565020328805004a678002a04255c0070a66704003c0802f0b003234838001e51400120fd0580018080004708001b7049679005a080303b00149c805aa09ea001900801b65199f808050080085f0c64a08028ae10b00002080179f003364802e08016970199b0809e521af4019023d33c01681dabc4002a12b010000c0617b8005c07816000c408027b909085880268282d400460800ce526da80802c080fa25001e58806008011a50041f8801e0805abb014df48040a49a3c02780803dc900e1348054080a6cd00021480549b0c84006cddedd40030022cfc004001d724009e08003df0418e880220800119080042702472d0008,
  0x12f1ac0058038244006608004d500c810800e024344003647900800100800bdd0844f8801468dd60009a080023900d17c80560802291009f40800a088ebd700006c803c080033ba8ca74802a7719600002059e7c0070082554d00006c803201a3180082080022304e32481f40802ea505ec24869602d280005407aa38003608018d109646480045528c40002082b457000160805e0801e0707d8ec801808011fb0096e48012080568d0246308012080047f0130bc802a080022d1bdc0880200802f0500797880060800199211d8480a60270c0003c0800151333048800868fa58004c0869fbf00006080ea1bc0e4000c10a0ac0014081d107000194800a2713380042020c4c00122541f0000c94f18800540841fcf0001b0800e299894007c01ff4400740d2c5c02dc1ad254016c0812f35000804805a0828535000990801808000a7080038b03fae100f6,
  0x54ea8400263f8a98002a08fa187000014800a0c42c0001229508c00360800bc3717ed0806003cf9001b00800a67024db08246080684b000b348282dbbd00001a08052450003d48036080075505db20803008001fd02f0008006cce80c006404a3f4013a02ca5800ee08000351275b481c20260e8001208001b7080051101bc3d001e080ac39000768800e080275501be9c80120800821097a68800c09c3e0000c21692800a60806929001194800e8f34e0001809a9100066434b6c00460807d9f00412880861d4bd4002408057b5005dac8052080094900e820803264b9340124086111500015c83380756f4000a0800373031410803e080026b0309bc80b4083137500071c80180c7ff4004008007570031d480140803e0900185c8114087aab30000f48060080017b813b5c80ee065070006e081387d000274809a080033d3a00e0802008000497c3e20803c0801aad0151e8801e,
  0x877af801542110b000201629b00016401b74001e0801aab1077a8801a08002e30072c480220e78d00030088b90006619edd4001810000254d12f4801ad88660003a027e1c00382345a40178ac9074009e04423001ae0219cc015e094754d0000388118081e64d0000a881fa08009350018ac806008001b7009194807e080f0e3005cf880dc02ca60002a1a73e4005a08dd77d000018800227ab74000a18000130c5dc0806c080481d02f6888048080ae6b00514880600800fe90221288014080011508001eb0126b100780803b21045b00805a09b3d99000014803a0800761002b38805c0371e000720801bd100430c812a0808321012c48800cc898500054a7f83800b0030068010e08d8d400d6080010f465c008092155ac4013c458ea400620d6ae000cc080006d114088821c7d7890004602b62c0062083cc470002808046,
  0x2e059c00384e3a7c001e095813d000028802a0800241080046301e3bd000608003e52092588006082fa050000a480300800c5f538ba480d003951c01e8082f2130005ec8100081091b000aec828e08cb98d00009080060800af30b184c801411d394001001e564003e080c941003500800a1517f4004408b31c00a8023534001e042ad800660a14345000014800c08014e70014d481a4080f8050012bc80a20254080150080158f0544e8801c08001850684f080540810bbf0001c88008080555b0003988034080006508001370ccff1403e03eb6c00360770f80010d65618005408000614eb94080780801edd04ed50828208d611100003c80140722a403c4080006102d1d4802c080236308135c80480800b6509a7cc806c080e39f0005748034d8039c003203ab10005408000f1089c988024528fa000d008001c109f90080602d35400006080061f656c4c801208041650076b0801a1c2f7c0132,
  0x80122900611c800409272400120aebb8001a080da3f0061f4804008061c900032484b007677c02fa08018a70a9170800e08c25400520801d1b001590807a0800ae50347bc800c08392ff0001848024ca970c0012103bf8012408034c90568b080c603548400320830305000740802208098e3001224804408013ff19193c801e08005ab20e3888004075ff0002606595c002408017ff05a194802408331250003a4807e01bf08000c0802d07093d40802808001e70ccd50802610000bf0243c4807221cc400054083b89f0000f8802e0a88ac0032a0d4380010085eb7f00016880080800ed51be5e8800c27a97000b4080092f0e58088028acbd6801ce22a82c010a080619300065882c80800e35642378831801bdf800140836f410007c0802408035d5001ac880060802c1701f76c801c5248bc012c0521dc0048080296f0525848014b4a46c000608000f108004930347d90022,
  0x801ec700499c80180800b3f64ced4806a0c79c8012e0805273017444811808bb11d00003c80722bc818000e05de0c001003e6c4008a08026c300a9f880aa262b44002888a5bc00742b913c0024a4e144002402e39c00220cd7b8001208067ab0049a480560270580006572b34004608055a901a5808014a000e8007e04207c004838ab7401b4080261508db7c83fe02ea18001881be78001c08351170006008080080010104ab0080a20b031400f6080038f080049d00b8f1032a08017bf00110c80220805a9d000c18800604604400020846633000488803408046df00054080140642380076080003b080044504644d00080805d950008248016115ad000360805d7900051c809e080215f000c38800a0925e9700002480bc636e74001c08004ff03179480180800047080022d12066d000c09cfb400140803497000614801067e51c00b40804bdd0003848014,
  0x935e9000120820e4b00149c8016080064915cde0805a0929dc01340bea2c0084094f317000014803c082d2c300024481120809b5100d9e0804a080033d05270c813208007cf002d6882263e7a4400120836c050000488366054c3c000808009850116d480160807f430003f0803c01ada8001417ae5000660801d3500c614805ecd816800021303e4000427183c001e0800bdd0616808018081dd5f000150823c0800f07012db8807808003c7055ac881f60803067000fe480e61e2e100016046404003204bca0001c0800fa3060138808a0800283080028702d0b500262fde0800f60885ec0046080033b2ffe50804a0854815000094802216c24800024e2d4c007208002dd016ff0805e080050bb4581480241e66b4002401ba14017a621750000c080ca7500175883ba0801f1b000b64801a91aed0002e08000e50104dc805055a74400d2080a22300aa508012,
  0x43624c00ca08002510c783080500809f530009b0800c08163c700018880340588f0007808003d108f2e080140806f7d003fc8802206e1fc004a0804a1d03ad20800c082362d000308801c0e62b0003e25d6ec006a08004c100bb80802a08028c10051e48002080017503e588807c0803e3300495080920894bc01d20800035080fe8803c081127f0002d0800808018b9221fe0803609b72c00161af5f800a83746880078087a0800920450bc002a080166f00145080fa4048a400d402a9640114080029308003cb00eb0d0006041740011208028db001b3c800e081590100188080100d0920001808d35b900003081500803a6701d550826605131400640801ad705b6a4805a07330800140800a3147e4e082fa0801517022cdc8012031ac8000a080292109567c800c33fd14002c081013300278c800c0802a1300cae4809a08044d700130880901bfb5800788d9cd8005c,
  0x921810003608004bd366324807a0800b7b016d50801e080015b07736c800c05a72400520236e8001e1a1f840074080005308005e703d2d5000a0800b8900834080260801a030770a4805e2a63480078081e58001e080595d0002ac804412fafc00dc0800151077d6c806c08017e9002b74808c139e8c001808004c7063d0480c00b574404f2067a9801f20494cc0144080031338b57480c6080153701351080960948baf00001480400a7c5a100000c802616b3380034081846f001a10801277322c0012bb8ca8000c162930005aa37fac0038085858f00002c801604ac4000020802b55021c1c8016155d30003c08057b5002598803682a52c0018082132b0000cc800c08004814746e480382b631c003a080799300138080020811e5d000fdc80a047c73c007a0805c29001708805801e9d8006c0800ab51761c0800c1b56e8010808005ab003e8885ea,
  0x178e240212080006b289ac880c408024c500c6308092109b8c003607fe20000c0800a757273d8800a08008db00ec048020080433700148480520801051090f3080300f6f30001ad25d1c005a080095f0019b8801e3eec94004608001d3080075700d2c10002080009508000bf0fa065003c117b8c0040cb8f1400780802d8900762c80380800977a91fb4811808008e9008d54814c08125c900093481384b451c023808001f701062c815269d9580282080113936ecec801c08001d301b2c480186e8ac4009c080051501c5fc80540976d4002408015c50227f4801228000036d8ba08002080161b02c09c803a0800b932d1ff8800c6375900002080078d04af148028080d4dd00090c80021b9188001e0805383003f44800a7d9ec800246325e0001408000a3896278802a54fdc4004c08001f31a175c807a08010a31c4be880c608010211249e482e808335e70007b482740841e3f00003c811a0c41a00048,
  0x8bde0f00003080080800c610053c08022080018503387c80860804eb5000c10836a03defc00f608000d3075b10801a08003fd0633c48028080003d08000a3076e2500720903edf0000188018080251300b4488020117898005844bf980014080e747001300803039b3e0002208001df010e9c803c0800b5701fa4c80141099f400120284980030080010d0e6a288058080020953e5d88086085b1cf00028480280d053c000268c6780072080371b000e1485f207eea0004e1893840014121034000610c670006426da080038080245f014488806c0838143000080803408003fb06cd6880205c2a48003c6e30600088080040f00aef08072022944000808005570030d4807051cedc00140800a9f305bdc805208095090006f080560831ec100044c802808000df238d04806e08001cf23de0880de041d44008233712800ba71fc4c004208054490007208204080026902bae882be,
  0x801d890096f88004080f0790010808020080026b0c8e40805e0800ad90691ec800e08001e700dfa880060d498c0060080018d0418f48058080eabb00039c801a44c49801ba08003052cbcbc8368b0d304030c05eb1c00d803925c00d80816bfb00091c80282199b400540800a3d012d7480b03de87400100800f59001fa48012087badf0001208048080041b617b50802c0924380028080130700bc88806ca85550001463c998002a21509c0024647d8c002808003f500b004805c0808fe10057ec8058080c11500012c804a022e4000280801a1703ccf0801e400f5c00720cedf00024083c73d0001088012afead4001e0aea9800780816d8d000ee8807e24af5c002a08008dd021f48803c080160f004830806603a134008a080092b008430800c58e618006208013d9003dcc814810000531ad2c480980804a4100062c808abb8da00070080006b08000c50474010318,
  0x5238000ba058a3402580d866c04c271c05800241cd5b0000808012af191780804e080061f04e19c8034146b14002608002e704d8f080360802149000854805e080223906a3088092080752500236c80180800d8711c0bc800c0802f4d01b724802a20b2e8009c1d8450002e08005e7008094800650cf58000223c41c000a080021d03117080b0080042772c1f08006a1634400220800edb167d608072679adc0002080b9dd00236880120800125080013301d0a50012130330006608001b108001d302e7cd005a34ef7000241147b800240800a81002f2081180803b3900801083241e22f803380b010df00000880422aeb240066080116900e128805e0801381055e6c80e6080dee300332080a00800293225ea0c07e020bd400260807a1500bcd88028058578001408206950003a0802a08006d30cd424803c080043f00f8d480820802069016170800808000430880008022082a5db0000cc801a,
  0x2877800a8080157f129518809608011a7014804807608507d30000f080320800ef92f09a4803c08051cb0028b4801e080016100b608800c07522000dc08000c1085ff88050080033d08a2d88030083045100048880048755e00024044b38006805f9c8006a0800f3100fb04802c09e62c00240925141000014802a08003d7004540805a3d312c00281fc9d40012080006108000b30614b90770167ab8000a08b36a7000054801a020350006608038dd00050c802e080058f004698808c08011d100e9b0801608005b3012264803602d558006e0823e99001214801208082490010d8805808000ad080017f0cfdc901b2031564002208011fb08b5c0807a3bcfa4001c026ab4000e13f598001cbb65c00026080e63f00360480d20800ddb215c30802a08061ff002134803608000df025ed08006080289f028dd480520801ec10008a0800605523c0038328a54000a0d94100044080111511e2688124,
  0x8003b3051180800e081d7eb00025c80120307c006f00c88a000ae0beccf5000004801208001cf00f820801608152a100027c80600800c25001614802a5182e0000c080011500d2a880120802d1f08a084801808028bd0037748012080aed1008b508032020a5c000c5e2ab4006a084e1af0003c0800c3ce5980050022eb800a008019810049c880b0455188000408017e91de6e080120800649008fac803c08002b30ba324802a080384700baf08006075f84000208a35a10000a080c0973360001c0ff5280044074c60002408168130000b880300800b7b002428801c080107902f1c0803008384d30006608006083fa2b00060c805a039ba00042080035b00fb7c804e6be50000fc0b6e68007810000079b5c088044080002920185080520800ac1001cd483240800e090dc4f4848c111fcc0002a7307800580800a39017508804a0802ddf07b0a480061d5a78002e4d82cc0032,
  0x1d0fc009a0803991001dd080ba2f298c00484fc3ec004a080546d000328806c080015d018ca08016080050b05b17c800808041ab00040c80a04133340120082df650004ec80aa0800eed04d99080281f9500002c08000e50806988040338d7800740801d870021408004081047b000138812e14b784043804200402280805eb700121c8070080f38b00339c804e0802419015d20807a0f4214001214fc48000a26bd34004808001df08002e700e88d00240801f4b04c7ac805a080009708000fb0443b9001e0800f171937dc80fe0eb45000040fcfd8002a146bbc0026080e35100021880340259e0000e0800c831c123c805808c7b4003c856f1400780803c9701058480500800f95001364808e080371b00df50801e08016390036cc800e6c8188001e080380b003e8480160802b4b012ed0802a0800e952548bc80420806b23002c5880cc1c038000980800dab00a6708252080db910024c48016,
  0xa3ec0003c0800061025998802a07d85c003208003e5066df0801608404e90003548080080166908d20c8028080023b05ce2c804a0ab700001008000430c7ce0802c080065500bc08815c02fb9001840a6ba8034a02b0cc019808006bb00ccec809a0806779002c708042a459d4003008001af09f8ac802a08001b710c9f88014086596b00005080e85c38e0002a082874d0002ac80320801da70463b8801ec6f0ec005e080d73f00255080eca25bb8011803e1d80030080009704e468801a01e77c002820cacc00c208001a35b168080dc08444c70003d88032082f7cb0000c4802a0544d002562807c4007408026ef00067483c608a7bfd000070801e080be5b002b7c8042b897500076080003b08005090606cd000c081539b0021fc80780849a5100003c80020ab788001017bc3800023ff0d4000409ac40100000c804e08025b1074670803c6538c80198080031d0047b88062,
  0x2fd2ac00f20803491000448807ecd6dec0016080089b009e4080121c814400320800305051c9880400803ba70016c880b00aacf800820808ac7001464821e08007bb004238810c080014b02760083f208013910bed5c802a0804a39000bd8802a040cac0018080a1ad006eec802a09d490002208003b347e164802c08002ef080042700fca5000a2bfa40003673f914002608004cf06a74880660803be301e3c48030080137b06cd5480be0283200030cf3a80000695d2ac001a08047b10010408012dd249c001e0800d13014a2081000428a0025e08000ad69459c81f2080023908002590327c1001402a4d8003c12352000d2080062bcfbbfc800a159b28009c080080f00f1b08090741e10030258d434000c0d3784001e0802b27012188800a450d4400020824d070000e080700786c00014128ca8001801eda8008808042d300040880742551700058,
  0x2ec800050080044504106081ea08006cd02bddc851808003b3020cbc82a4448f44000608008710e7b5880440801d2304ae00802a0803b9b012a3480180853a7700007480460802267016fb0800eaa255c00221ca910002a9e5194004a0a8a68900000880480800ed5652868802acfe05c000a0822ecd001110803e3e2bc4004c08001e7040d9480120801d1b002d1880200861c8000c08003a902596080100800151017d00800e06c254000a01d130009c299ec800980802e6f0007588018131c780144346b70000475892805762ad01400360800115051210800e03568c000c3e4a7c002208442ab00010880509e355800420800e21288d7c80186e00fc00600800989004204805ed326a800060800a2101b774804403c2240040096f17d00000c80d208000e52f0bb0802a080340100441c803c0507cc001e3bb6f8002408001a501d100811a,
  0x16c10c004c080391d0007d4804e0587d000e40801e3d00142880080413f8004666e84400060801c330c2dc080a4080aec5001f8880060606d400787816040024081d02300094c802a08002bd0097608052558b34004ab04ce80010080179b006a388132231414004a080058f01325080be080058100b22c84dc02a1f40006080160900661080a6080302306417c80020803167060c808048080010d080016f02b0d1004209cf040064080bed9001b6c802c046d5400d20ad29e3000008800608181d5000b2c805808019a908982c800e080ea2f001cd080242adfb8001869b43800a0ce18580084087208900003080d804cc200054080146f0fe2f880121c05cc0006080052900310880861f3a540046d66cb0003806cb80000a06ce6400020801b550f3c2880480800bf5001a78801008029a7000768801a080041b0058b4801c6b895c004205ea580024,
  0x18fcb4001e2677b0003606b4e4000c0d15740054036444004e0801e71001de8802a04dafc001e0800277022c38802443b3900020081739b000110801e080146f2e20f4800c0a915c0028080009d044a24801208042e30068e8800c57825000500815c0d0003108004080078d012d0881bc08006d918495080480807aa10101a082580800a7f096b10845c40918801800800757083d4880620fc3ac0060a05e3c00060ab91590000088060100001d08000471ebf1900160807939002ab48002045008005888c3c800140809275000520801e0801591085bac80160800137136998800e806d7c00043a160400380800ae552636c80ae04f14800c4507480012226b94c006046079c03b42d737c020e080207d001c38801a08ed0d100005c80ae023d2800280800955018e2880480816f61000258802a080227500455481161edb88000a0803acd0028148008,
  0x8251e9000098802e2579c400087e245c006c08001392d939480a802401400ea026860002a01c52c001e02c6b00004080ee670003d8809c01f1100018080b8d50002a0804808001af07797080ea080184303534c802c080129708686480460800b7b01606886e408001c102b8f08048080794b003a80800808344830000b0801c068268002c08060d90058a0806a080018d00a9ec802a080055d0446288012b402940086567c88002204f9a4003c129a14001a5bc768004c080058f010e0080140804be901e7588046080055108005d5002ae500140819ab700251c8036080259d0006c8804c080011501e1e0800c08013f3259e48806c080016718fe70802630d33400720801ab9102a00806a2fb4340074083295700077c805408003291331bc86ea08572db000178825e081140100023c801c01f1ac0030066684000856e004000c02f8dc003402d6240006080a24700d5788006,
  0x80343700b35880781f4d7800420815dfd00258c80323e7b30005a3fa564001e08007d31d11a080125c32dc007848ed44001008002c530dd04802a0801a8909490880cc08041ef0022808030439da0003e405eec00dc08088030012b4807208035bd01ed688054068220001e0893ea50000e480bc036efc0066a068a000e25ef98c01dc080a64b00137c81ae0848f07000408817020e8f8014a1e7b4c0016096e28000e080044f0dcb9480161384e00032779f0c007601c710001406d388009a0800a6100dc44800608007f717f5c8810e0ce0ac010a08007ed0441288006579eb400301828cc00242b5db400ba0818ccd0014f0803420e4e80008080dc85001928806408065f301a8b081440800595004188846850b5d802a6080006d054024801e01ca70001435f6d8001c080f115000210806808011810146c0809c,
  0x8030370a5e9c801ed8d8580052080a2d10051e4803808045f5000ae48024080d15d0049dc803c0829dd1000134803c082398f00038c80d20ce348001e066514002e056a90002a0800557031c748008080307d067804801608000ad019860802008a10e9000020808a78c7540006080028d021dc0808803e370009c08004eb5cd168800e0801aff05defc805a08004cd010228802e0801cb70c4c5c82960827e0049830ab5000b8de1b0000f60807a9b00a1c480a403dce400308b60b4000cd231fc004c08012531f026c802a0800761071598804419f660000a0800d870213e480360815d850008a08006080440901e114801e0800397080074f0061390006080116f0185648006080243d087f00804e6c66e400cc021b04009208174a1000158800c0a2e9000042f6568009c0d6290000e52756c001c2177dc00c0080224f01074c818e09347ef00002084b60802ccb003f948046,
  0x32aef800ac051810004a080028778964c80280c102c003008006412c81c4816e716d90003808000e30800107018f2100060371cc002a0806f170010c0800c54c028007e178c0c001e080bd6100037080b80808d230004808006080041909ae0c805c0809e6f00471480d004590c0044aaf6e4002a0801e6d00eec081bac5a0b400921c1008041e0524dc00ba0806c650014e880140a2ecdd000010803479e9d8003008001eb04186880e6080013308001850266a500340805a5b001cd480787dbeb4001408000d3080010d34ac7500180800cf1001294804008029ab06494480320813e91003418802210dff400500808e1500193480660806cf500bae8804e2f7dac000c31bf7c004e022cd8003ccb3330000c257908001c0800af16333608014081a02d000458808e0800b7b004e3c80060802ba3011df0826a127be4038452e3e40372b240d000500801993002990801e,
  0x8003f1081efc801c080296909aa1c803c0804297000f0c802c1af3cc00fc080630d003eec841808082fd0037bc81520e29280048316ee8040c0800751105990800608008ef0048cc803c08010930095dc80141e338c0010080017f02a06c803e08007eb004e68800a0801025001a1c80140906bc0046080623b010f80802a6b57ac0014080094d7f60c48046086e95d0000488038080074f0a7788802808003710084a88020a24f88002e080ad650006fc802408000ad028a3480180800bf50032348002833ce0001c05d0d800e002e31800600802ecd00590880723dd03c003c0803aeb00239c801608802000620801ff3003314817808139870000cc801408040db001b8c80160800a7f07960880540800251046890801a0800ec3001d74805a85518800e803403801740805eaf000390824008002cf0c3870804a0801efd000ae482e0080a5a7000f3c8032080017f00ae3880040800b110019b08050080037102b4508054,
  0x2f7118001e0b798890000048072055bf8006c08001073c2e40800c080170902dd78802e080018506042c800608037610060c08078083f6c50002708018080017539eca0801e080241706cb94800201cde000340802dd30061c8801211a51c0026080023398de98808e0805fcf0155f4800c0801f7b0eebb4803008000df08001c90115bd006c0800833c04e6c801a181ce800420802f27002cec801c0805cd701f05c81b803afdc008208006c5279438833608009ef0092f4803203a3b804bc0804ac30044308052462924003c170ba40044046edc000a0813c79000c78809c0800b3f02b080801a0800e5d00289480061bea4000460800125014ab4803c080033d00918c804e08008153c82e0802c0b6728001208c17c001c08014b1000fcc80140810d350006ec802408060e9002f9c801c01ce3c007a1bdcf0004604638c005a3537f00080080336b001d50802e080009d1ae7348048038c34008c,
  0x8006477ff030807808006cd00a28080120800ef92e150c80400cc24c00140806b11000cac801e08538a30001e8802a5d28dc0046144dc80018080074b1b2e388056d55a64007208006530059c880a0066588009208002a508005fb008c850064080279d0cb6348008063afc001c01d22c00205ec78c000acb85f00012af7ae40048133a640008080067f03c154802208006b90096d8845c08000b50ebd708302045484003a0831b1d00022882540800577004a908030b42d10006a080217304f9bc800210ac48002808288c10000788048055878003c335be0001a080329f0464b48018080074b041d148012080062b92f1588030081f2fb0009f8802ea0287c00240802eb7000a8c804e207f780002080332f004574805a0b11c0000408003e50230e8804a080024b01715c8006c21098034e0800b3f00727480a202a95805da08005d1037a648012080005908001bb087de10014,
  0x8021f10318d0801c080019113270880680eb8c8006a08087bb00aaac807e01d478000802b328002e08020e300363c8056080078d01f600802408117d10003e880900a3eed300000880123c65ec000c08009a900410c80220e4528003c0800c250710a0800c08001751062d880084895380036080159b0012dc80a608003b3019d40802008000e9080038f019781003401a71802cc808d80021c9d4e8802da0800c7700545480380807e610009f480640e8f7400500801a69001f94802e0801e4d004560803c080594d00061880125f745c00185580b40078080011b08001c904388500b40f1164008466b43c002604cb680048080003d265f58801e147a9c001c03378c00481d4b04001a080004308000950614e1004802d4d000520803c6b0019d4801a0802e5700aa78806604efdc00340801d8900fc3c804a0805d0b002510802e08084af0109ec81d4103f8c04ca048ce80174,
  0x8052c9000a20804e0862e2d0001ec800c08000e5080025f06faed00900800de701b9fc802a0800a2107519880361f1844005408013af281154820c1ee414002411390c00460a43b800200825baf0004d8800c081212b0000e08006830dac000c0807cf70003ac8064080122b06dbb480140834c55000334808a5532380022080058103459c80081f8484009a08059450005708008080341300dee081180a2a5001ce080cc40182350cf00166503dfc021808002a103dd2c8010080011bc4f6bc803c0843e0d00012c802c080047f4a2ab480360801bef025c78803c0800095218f0080180d6c3000161af1cc001e0983b8000e12a3e400042bfca40024080151100b5148002c89df8002806367800862650c4009c0803c290018ec801c08102bf002a848092080016f356a6880a6045eac046a580fe800acb1237002dc467f880044082ed00030,
  0x3a7634008c07a474002e0809b35001d588014080118d00aa80800ada3f1c001e10000c7503df0807208003f1064524807802befc004209cb239000018803e9f068c01900f1554010808092bf00408c8006080041b00c8a0803c08001f302e8d8825a424ffc02b808010250012c4800405eee4000611ecb000b40801d41091428801808198830000a8802011b4780046080135d009cb48006080010138d60080ea092a28300000c8122aedcb80028b997d8002602c21c00123bcf6800301989b80078080047f00788882320800355102084800c0ae60c001412daec007620b638005c01da700046080928300683480bc7b72bc001c08010c002c08000590f9a0c808e0801af3087420801a08058d5000c9480480ca72ef000004806c08000470872bc815408000c50d1b8c81c40d980401ae01ab68004408009f5001c708198088e4750001008010,
  0x4cf4e8000e0801f9102abcc805808000bf08002230a3ee501c4088dded0000a482c20800251032ac0800c0807303002418803cb5a130008405a5e800d40800ce5035000807c080010747c9e88072086e87b0001d480026fcaa0003008008bf011840800c082ccbf0005d88046795ccc002c1f454c0084263dc4005a080003504daf8808e31afac020a08009f5183ee880740800551003f70802aa2361400067b6eb0000430769800500b95e800460801369008bd4800608014e70184b0802c0635a8003c0801cf9033880807608001a302d5dc80800806863000aac811e0825ebf000648817608000fb243764809a256758003001d268000e05770c00287fe17400386fd5c402ac0742dc005478a6e4025e08003a10655c080180803d9d002f90802808000c108005290174c1000608093b3007734802602beb800e4080015d01f5e080280631500044d6988800d6,
  0xe4a740038054c7400068119d0001c0801c2702638880a809b6b800080f8cf8004252ed7c0018080a7c900118c8150149cec002e0800185009b28801233db84000e16e898005808000250979c8803212dc84010c080b71d001d9480de06216000086a43f0001e0800d13004a0c800408000530a514480d408bc4d300002c809a084e0cb0002108344080474b00191881c20801b9d0051ac82028b5720000e080463901a764803a07a670004e0269c4000603589800800aea7800422236dc0018080d7db004afc80460800b7b001de8803cbce1d0007a0849bc00be734700001e13335c000e0b7369f00000880420b7bd4000a1d8ef0004408292030000688058080069d0bc0e8802025ce380046030ce40032080406d003bc8805a2e18340076080010d766308813ad806dc01d2cdd7f0006c,
  0xb4962400ba9f4c50001808442001ac080045d01c41880b4082ece500026081e6080035b0201f4858208031c700067080046a9e1800020835aa10000ac802808131e300024c8060264e7c005a0800013afc800800c133c98007801e048000660d644000208000c519c378801e044fd40054080577700c24480187a077c002408001bb08008db00901d001c080010708002bd058ac5005c02da2400101c77e4003608007bb559b9080240801fff024d38804e0a39c5f00000c804a29e948001c08001a508003a102d5a10048081a93f000090804e084d26300003c801208007e115d3b0803c0800ab502f0b88054033c30001250c10c004ed21290001e0803865015e1c801e08006a12798888002080153700742c800a08002a1718fe0801816a5b000140800bc30480c8806408413b3000180818608044fb000a74801a85ad4006e8080035908003d1006391003608018430033e4802008016af029624800408b07d30000248018,
  0x80bcab00049c80a801ff9c001e718ef8001608001b7009f24801e081cba70014a0800e847ad4000a619830003c4f1d18000e08006b901b61480241efd7c00103f5fac003e9d1788004c0800c2f003f608038059f900010080048b00ad7080660808fab001d648138526fec00901d24c4051007a6f40176080013701041880100d05a800440d5b800006036464004608000e3080010d00fd6900ae081bcad00090c80320802239001fd8806a08008831d77ec80380801181004dfc801e644518001e20c5f40006080015104fba0801e59612c000453aeac001801a3f4000e0801b91002110802408011f520108880840813af5000280807c08000b3866dd8804a0d3ef400363b2c58002e03981c00201589fc00160800fad002f4080508dc260000601d46400240230a40004090a44005402a984000c,
  0x80025108003d102c1850008037654002a7fe250001c080024b00aed8809e081cc3100016c802a0800239d64278801208003b900e88480367b0118000c0800101065f00800608f8749000014803016fcf40066080708700084880640800f43015900802c0c0e780060100fb80018080160f00be8880823b3d84005001e5bc01a20800503004a708282080233301f044844c237cac00b2080006b6560108084080038b00e868804a0800053080035f02decd0034080ad3f006d74800c0aa40c0026366d4800580803c4f0209288018080c0f1009258800c08345d30001b080c20801525000fec80220801afb107e988008080033d0bd178803c0800083080011b1bc561004809ad559000010804208011270c04b4802e080207d007ef080320800409006fec801203cda8004c080153703f9f0818208b623100001c855801e5d40076080402b011490809e0b858c000a080020900fae0803203409c00f6163a3000401d3f70003e,
  0x2d00a000301aa14000240800925b4d1f8803c082825b00038080220a682dd00000c803c0801de1003504807a084bd3f000190819e081e1bb00086c806008474c005a45dc6000d208003a9005884824c080025100f134816c0cf2dc011608008150177a081c201ef64004042fabc001e080061f0614a0802c049438004611f31c001e0800269120780801a01c22c000a080e8a9000138801e01b41400120801bd701ae08812008029210190c880a86071b8000c082ed2f0002d0805a08012b3020d3c80080800bc3001924804808004cd1a449c808408099ad00443c8070080006b47ccac800e08000e90b58088072248e64015a0800db744f940806e080f5170002148514335b8c005a0800fa328cf38808403f480000808008710028d080160804729036bdc8020204184001202e220000c0800d850014f8805208427c000e08000ef013c7880240d1840007208007d300e1748004,
  0x4ff5000060ddd6c001a08002a15dde50800c081caf9001768803008020690f1ce880040884a4f000030800e55cb940072080351d001c3080527e90e4005a1e9b88003203c9bc005a08046c702c9008040081458d000180800201e7e400360801c27000e30800616f4cc021408232c700129c80020cbd98005408058f10194f080400812fa3000990803208004b10043fc8016080020b2e0ce0801a2cdd64004033360c0012080098f03679880842dd8c0004a02be5c0088080044f16178480e4080464503944481925ecf5004a6080116f03629c804e6e6eb8000a4d3ff40042084cb7300003080561d394402021ea38000c0098d000008332470000c081197500200880120a063c0022080059923f8508008366fa000580807ebb010a108078080300d004d40807e0a7ff2300000c8024134d54003e080023959870080160813d570001bc801a,
  0x806e7b001d9480606d2cb400300800745053c1c805a08abd0003008006fd00c210822a1883bc0204081b35300024483de080187f0024b882c4082a4d9000070807e0800d8700c80c803a21b82000260e9ee400162f99580020036f58003c08000bf372a108010124cb00008034780000408000ad08001a308836900120825493000bf4802a0800ec311d900802408018fd06b92880a208025310ab3248012054810006819d68000100806a8d00ed60800c080e7610070f8802a088602d00002480120743100020080b2b7000c10801008c731900003080241523e8001808b2685000048800c08000df08004cd030661011c080903700024880a62300dc00500802d1d05e31c8016081f11d000330803008018b3010590800c050bf800ba082c9b90000fc838008017e107b34483820800ffb007920800c054dc800f8068018002a080028d09c3dc804c08406c002608029bf00202080661c2fdc00b2,
  0x806557003a74800c080032b9f68ac804e091e00000657a11c00140800593572b0c804608037a9002c408018049ef00068035cc00016080dbf700018c801a085de0003a02ca0c0002106288007008044530040f8803c112050001e01edbc005a0801d53002e2080140825c430006e8801008168fd0000d8803608013c3023d54808404812c000e0369c8005a08156950002ec80367f2c58011808000490f454880c8aa4098000c4af9f0010c0d5258005008023f308fd0881fc081fea90005a0825a03029c01de080009708000e911be31000c0803eff003f78800208072e3007edc803c080c211004e648022023358016a0ba3ec006408057d300549c8008027874000411f0c4001a08107ef000130802808015290a8420804a0804577001b04805a0446f8000c1867c000422dc5e40018081ba3900187c802209ccd9500001880b00800b470a35588022,
  0x802f570007808032080501b0003d4801812dffc000695eca00070700b0002d8020e90008208079070052bc800c172ee4002a2ca1200026080f07700047c8028263e74003e08eef8009603bb9c01c01deac4006e14d64001cc080d44b000138803e25d284005402c96c00366123b8001c100010121af208050029cc0003408010fd1fd6b8807808002f90477d88012029cac00b40800b1b02ff1c804e08001613f66c082b81d1c90000636d134007806fedc007808002b310d5ec8062081c33900196080100803ae500048080080800f6703323080468a507c0032081d95d000080806008003fb0af040800c080003d080052709a8f90052cee38c009e080119b09260881920804283000e3c800c021eb4002e080002922af10800e1012cc001e08006fd003e38855008000e50156d8824e9afb340006080013725d69080780433a00076,
  0x800035080023b4119310092130e2c002208001071d14f88054628080005008004eb00fca0806a833ae400980809c2300035c80165015d000440896d3f00002881900a4e9800cc080260f000ab080540820825000a08801a081313900072480541d0fbc00460800d690e12a080c862a17000c40811543002e98816e08008e196585c800e0800859003df081d2080023328385482a0038db400120807c8b000ca8804a0802f290006ac8042080438d0009b0805410e7b800120801db307739c80061381b8000c080692f003340801e3d066c0054080099b003164801c0801d21000b4c807e0b9cb800361a43e4001a03ecf801d238da14008c0806be1014464820280f56800ea04e75c001a4a6a40001e06d9dc0022b4024000620801f39001144801609279000062342940038080b17300598c81e6a749c800a0080041b0055c880e60800989009d1c80be,
  0x1234940030a0cd8c00940802501074c04807e0800b8d1cbde0807e080265303465c803c080a1750005dc8014082a8c0054080addb009d0c801208fc21100003881a20800af13ef36480c8081116d0000dc8016d94cb80002082ef970000ac803c08147910000bc809002664400406300b40062193ef8001e0467e4032e2670c0000e080a27900030480340800ceb002c4c8224080141b06391c803c08186cb0001848024111914002e08003a1938898800cd404c000420800e9b2f1e04809808220db00026c801208017772794488052081d327000e4c801205a4e000500835f83000080803c0234b800280800269021828800e0801bd9056c14801c080157d00189c80500d9e7c027a95e05000d8080b1790001e0840423889800a20800af300355c800c08029e3000e2c80a608017330dfb90800e8b6a6c000a08052eb00894080200800607002900809a0809b2f006ce480020980a8001c,
  0x802479001e3c80c808000c5034c4c80040800043080004704f19500180ca074000208007730072b08012080042d1246b4800c06fcd400220800dd31b9c3080442e1fc80010082a6cd000828806e9893fc00464a4000003e08010910017d4805a0889a410000508108080139d196c408400080015100c840802408003c708003d70199c90054080114715e6108018080378d00eb208026080009708000bf0a891d003c03b43401c0080da7b00132c80ba0809ba7000f4880aa08014e716edb480ae249aa801a40800761019d3080160800869063bdc8002080030154d0408028080100f0059d08032081864300014c800a3844c8001a0809c1100c7648088083043300018c800822f154009413f3bc00020949e0f000038805887949800d202e4dc004808003a9010fbc81920801dd706933080ba081565b00021c82fc20314c01a2184ec0007e071a54002c033cbc00120224480018182c3801480423180032,
  0x504f8000a080071382b4bc801408000b30609ac800608021fb00448080460802b690021b481020402300006a49b8c00246754d4002c0803d6f00295c80223cc60000960801e89187ecc802a080003d51948080140332380046021c2400060d41c0000c080068500bf88804203b58c003e1f1558001e0809e2d009ac4800408002dd0128948044099dac002408006ad433664800a08005b333fd80808408010850068888080080004f08008bf02ee8900ac21be20008a080a355006d8c80240485c4001e0800641dd800880060801ee300459c8014080083f9d1a5c808e080201d032c8884560802e6f0368348192287bc803e408002330148208026041da4002a08000fbd25500801809333f700001080302148b000a8086e3e10000a0807220f4dc000402007c00560812983000328800408008bd021a80802008020c50008c0802808078790004b08012339894006e080a2a9000cb080ca,
  0x80003d03ae48806608002931028dc80b00802d71000b2c801219bf280088080048103be088030081ba0f00076880980801fb5000ab8805408c16f300007080065cd19400b408039fb003f9481c6080f41300129086f6080001d08000956b394d00c008022e500213c805c080d2bf000314806c08005cb33fb8c801c08002f900d6ec802c029f1400180810a03000574800c080195b00229c8030080b2a90005a4803608d9a630000708012082f273000334805201c1b800b00804451000fb880101114380044025460000a81b55c001a08043b5012578800c08003a105f500804808433ab00047080300212500058080011b08001250214e1000e020dc40006025dd8002820ecc8002c0c39d00088055380001e09710400029982c00018021cd00060080002f08002c50a77b10022080863f00390c803208295c1000268803098d998002e05360400d408c712900001482704924fc006008c75d100001485ee,
  0x10677c009e080076138d9e880360806ff100912480b20801fe1012b5881ac9d1a200454080178d217698806808006f7031ca8808a60bc9c00700809bb100123c80c6080095525c3088012026d9c000215a54000549d1a2800060806ee301345c803c0805a850082b480280800089023424800c080772d00cb7c80500803fad00e66c802a02cde800b4266b90004e1431440006093d4800480806b2700089880e431b170005401c178000a0312fc000c1fecfc0054081068d0005ac80600800a8b032afc80cc080b993004d6480060819457001d7080c80806c770148a0802808031430093f080a4080be9f008618853808019a30117788012173574010a0802af1000d608006043e640010263e14001808000671ba5fc800608006bb00a1b8805c080327500a10080fa0800161020b8c8014094d3c0046129d38000c85ecc000080a10d0700001080460804be5001104801e,
  0x3971401320800fe902d4f8801a08024c508a05c803a080138b2c3e8082a0080083f04a4c0800208004072410ac800602e87000244fa888006c0806557023450803a080a93900038482c00800e6b001204813c695334001408000c508000fb01d2550012080d48d006cf8801608000610f70448084036e1c00b0081ff1900013480f00829c7b000bfc802e0800b65074358803608427db00033c806808374b7000074810c7129ec000e1283f8001e081072900055c8006335f90001608056170015fc801ac0b1d00004020ce80020080d9a9002618807608054eb000c0c8066080020b00d230856a1cc71c027e0887673000020801008005cf007c80805a080005908001eb2122d50018080050b0088d48014082775b00007c8042096799f000010803a0890c4006e0800aab0027a08028080f937001e308014260de8004c01e390003e0800be903bbb480305907dc000607962800120803f5900061c800c03c7b40094,
  0x104ee400ba08017b9092ce080907f9d800046d8300c002a08042d30014a080e648baac00043777b40024080023b6b0ea4800c2b95fc012c0805c1d02b4dc83a8080017f00dd34801a08053470005b0802e081060100021c8002082f04b000110800c08041f30031e88042a9f2a4003005d65c00280824e650000e4803e08008db2368d88004085620000608000e502a15c809608027a700ddb8817c084f49b00005081ae7e2afc00d40801633001d3c80a20c620801201240280010080262704cb48803c259290002a0807877016314801e01c980002c7b5158000a081da950001148032024df000d867cf0001eadb944403ae0800a490423308030080016708001e70b44b1000808252f70000e080040801247231738800201f7a4003009fd7c002a0803ffd0015a0802201c82400240834fe100009c808c08023f3000994807204a16800060405a40040,
  0x800a6700207880280885175000048807887b4a8008021c7a8008a08001611e0a1c801009ef43900000c800825ac5c000a08004eb19a31080029d18e4004c0805d5b004e84802c08007f705c8fc800a097cd29000018814608013eb00489480540824dcf000454801c086343300002480420804f910014e880f008029e903d78880ae0800b6f00aaac80020d15a8005a08025f710cc54805408017e101f60c800608007570064108058080006b05160080120db45c0050080008b080031302b82d01c0dc617c0056080586f00b8f083e2080094f072d8c805c0800b1b26096c804031af94004408016ed0019948094080003d0e3634804e6d6f0800060805b1f0007148030080fc59001074802614591000540578d8004c1a7cf0000208191890005d4802406b894002a0450b0000a0801b731353e48018083744b00009c802402018402e80816e4300204c800808016d9001c9c80160cfd9800b40800377022410800e,
  0x80006d08000e355016500300a0931100000c80440801e13000ab4804608017f30015188008484d080018080006d0800137117bd900ac08000b5014df08060d3b0300044172c48000c08b3aef000050801208008db09a8ec80427f4198002208015c1085d64802403fce4018015ae9c039c082e4d50007ec801a08002c504e0d0802a0fddcc005e0800a97005760801408c15a30000688006080365900599c8034080021d04a16c815005325c005c0aec2c00c609aced3000020814a08db1d900003480c0080095500cb0c810645d680000c01c968005a42d7c400063c1f6800020835537000214801e08212e90001d8806c08006df0613f080640ffbb800a45d3e800222022bdc01740e7314003a0801e49004ce0805a51e424000e897070008208079c001e08010a50010b080420804f630004ec81bc5c228401e00800c0b0058448014441eec00127e567800f0,
  0x8005990174fc800808ee74001608009a30bb5d8806ebe77640030082e45900025c804c0c660c00240800c9501dd24802625e6b0002e080ba6500048c802a26ac0000020c5d44003cd18a54001608000fb179448803831aa38004ed6c90400ae0decd0038a0800e3b00178c80044d96340042d38bd0006808008e90024808030082de710000a080c0027fa000dc0801d9f01561880e40800a671bd6e0801208008272568b4802c278674002808000c509318c8078080ca8d0003b48038080221b002ccc800c080c99d0001f48012cdd4b8007e19d83400dc080007f094d94804a30c4f000fc0809ac700129880727c0dfc00044557840018080e61100062480124a38c80018082457b00058880a8359178048634c434008608002bd0f81208004020388007a05c31400ae03ba08017a0800611007d5c826808017b9000c9c8024,
  0x2627e800540800e71004e3080b40800905014178802cb62850000c080c119006c688010022e48003008a5580006081330f000f548074d46b4c003608002ab00f59880f604054c001e28aa500004021c4800c6087479100002480060800133015b708098080008b02c42080be7dce2c01b8080043f00367481c617e728002408005170b23e080800803acd0020e08040080149f00d320820a096285f00000c80800801b6b000c4c806608001bb618400809002a2e0004cc33b28005408000832335e0805a06e9ac017c0816123000344806a08000ef018720807410b6e8001608067e500045c80148a1874002401d954000c63e5ac00704b8d24007a05a61001c03c4f50009e080b81900088485202911140024078bac004a08012b503d14880240803f41030b90802221d44c00260f7300000aa78cbc001e2b449000ae,
  0x876b8005224120c004802a78c009c0800035265d7c80f84ea0f400ae080455501f30080e208ee8400ce08007370657e0801e08012230042ac80540853fc005208008dd003a98808a04001400540800abd023de480660800be91d64f0806274fefc040628e6c000de17c4e400180800397015a5c8024122d2400686b0a04005e0800095609300801a0800251080042501498d001e11eed0002aa54d6c001c080884300060c800c70047c00301efb340018080004708002d7048d750062080247f00372880520801a21016e848056082d7bd0001d8800a08009f503a6bc804a2dd360002427f5c80130080004f034278818e081e05b0001048004080fc29002f04804a084aba3000340806015ae800018087cd7700007080060805f3302656c801c08000df0217ec80d2020d480242080138700678481f821a7ec0006080013302b3b880580801d6302b7888038d311280028,
  0x80026b04df1c80d40b22ec00dc0a9a94002a08001a31acb2080061f1b5c006208069b500b3908046093e32300000c8006435f1800081126a80006082802b000e448016080008908001010f1b31009848ef80002a0dc27403f6080696b004cc0817208001b708003ad00e5bd003c08000e574664c80c20baee0004c0af0680042080016101283480684ce9ac004008ed3ad0000248246080029508004cd007579000e0813f2700032c80480801849000f1480642f736c006e080083f14dea8802a083abdf0000bc801c0a37dc0012084a6e3000408805c08000ef0c4310800c01ea88008408003373a70b0803a85a2d400bccccacc00ca0804dd700153082c6080215b00ddb480e20801b4104b9c0800208347210000dc801c32e464000c0800cc70012fc817a0801f0d0418c8802c08000130d0ea0803008044c90058c0803c080008b02f828803cbc575000a2080039700908c809c0804e0500a544814208001af00a410808c,
  0x801aab16891c80300802a5f04e3dc8016029e38014007db480018081bc730019b8832e02408400f8097974900001480182cfce400281740240042168bb8000e662c0c0042080172300dd68804ecd964c000608aee0000a08032cf0074dc801a0801c4f00282880160f3d8c0006861de00092081abeb0008248010080064d041424800e08004fd0052c0814a0c2b0400225094d801040811f7500016080de0803217001144826e0801d090909a88006739f440036080103f00459080305a3cf000a4080021d1aca88820e0800c2f00387c824208002a500669881d808115390012488020059438003a0866bc30000b480320841387000140803418dc08005c065560001808023270017b08034080e4e9002058802002e348000a08039fb000d44803e08080ad0019d8807c2df6c0000e0815a6900014c801c2d49d4003039f54c003209996800ca,
  0x80124700d80080541e706800ccb94cc000020800ef901ecc4801804783c00287e819c00840800bb947483481b80818ded000244802a1d1d9000be080028d029e2c80083b5f4c001e08007d3002b4880c00808f83004e2880768d1d64002a04e5880044369520000c0800c0b010aa8801e0d2c7c004835788c000a732f48001e08017f3006d2c806c08246550000e4802003ed9400d00896cd1000054831e129288033c080012502394082340804c7f00df388032638ffc002808133c00560a1738002ea9a73c00322eb088003c0800e170016408036095cbc00062eeb98001c08000bf080015b0a2c31405cd72438003c080475102e76080180800971002ed080a00800a81bbcad08006083fa3f0000e4804a323ab0001e06c08c004608066070004088002080008b01994c800c0801c8d08b15c8046080062f471ba0805c26ac08005a,
  0x845430004e0800c95004644804408128390001048016084c3070000c0803e080444b000b148046080555b003258808c0f3820006c097028002408003d700770080360800b570089a480c408006112537f480a20b4bb8015e08003b30a0c1c80700812f5b000abc80240800eb146e24c80020800b8d049520800435bff800080800ab5011138800a08131570004bc805c080035900d654801c045144007a0808d01002a708004082feb500010880fc23ca300476080009508002a10555ed001624d728004e080052900492c801208b02a9000078814408004a9277bf08114080028305755880260a5ae4004c25b6e4021c39702c000e305b700048080585d007a80800c0802e19008d08800c0ba11000300675b0000c08002cf133b68801c080044501722080200322a0006c08090950046a88030132248004e0807eb9000c5c80280807255001074801e080043f039c00806801c8b000de6d54e404ba,
  0x8cfca900004c801208016d3000d90803012de50001c080062b01d2f8806e086d89b00007c800c081171300085c80280864ef50001a4804a080968f0037c080280802c4100a0b082f6080114700111484bc0815d310029148058080035f0111cc80320ac348001e08000f108002ab0133dd001c0804b1300891c80020801ead172900802874f1900008080006508002d712cfa101120800a81059e2c81fa08024a102db688034822de000240800e351646e8800c2fb5c00026070214006420cf940020081f03d0001f4802a1249a8004c3c8b80000c04e318000808007c911b588804602e7f400180804f090010bc806c0800eb700486c805a08006790035708036080047f08005cb0051b50012080073706bb80802a08020c301f56c817c0803d0302429c811208009e3025d10805408004b1009e2883843abc600030080006d05190080080680f0002802d4200020845260000c440128002a0cdf8401800800853231c7c83b2,
  0xb47ba8000c08001cd5d88808062a08184009c090b43700002c804011bf44001442d91c003a0807c1b001d88809e08deab10000748130080152b082a7c8014080a17d005e34800a08034e100ca50804e080052902709c80200800aab005614826e08001a502f7a8823a08029e9012eac80180800047080026b0fc6550006842f58000e1270e400060800da303dc0081200800233285ac0804801cf90000409d248001e051984005a442728003e0b6e0401740800e1701aee480b2081a05f00069080b4080b8f700025880147e0c20000c6b0a38002e36446400240831e8b000054802c08042c500817c80ac20fcc4024c080127d02dfcc800e01d140000608002d700914c804804c874005408001cd08005c900fddd025c54dd1c000e0813799001088828c2e17f0001e09c58b700000c801e11fce8007208001eb82284c80182e0614002408052db0087e4803808067190002fc803c,
  0x6410407d073d41c005801f0d400480605f4000c158c340026080246b04eae8802803fe580044343ab001143ac94800400803ff1012018800608006f163a92c80060800cf701ce30805a0d08cc000c08010fd0f82d4801a0800f5b00317080363408f400525ae460003208063b300043480280d980c005491a43c0042080055100450080c602d2340044045434007625c80000d40803eef00093884e4080078d346290801208001c1322a94802a0aa9b8006034a178000c23f640014a0f8fac00320803f7900de0880280d83d80062085e3ff00014c80fc0302140082035778000c425a6000060800cc730ac74802008073e5003fac80120802d490027d08034080038f04ed68808005bfe800ae08153910002ec807e62fe9001140886cf3000038807203f6a4031c3eb974007206bbc80018,
  0x81ee090003c88024080121f005660801021e640004a0275cc005a0c722800040808db500651080d81286400006998394002408385a300012c80780802e010032dc804408048e5000bfc800408883c002608018ad0c2420801601a73c003808017bf018e24800a8d8e50002c080013d318428802808014e701ebe880320802849004ffc80ba5771900018953d40004e217fdc00a808004bd00b86c80600d3ce4007e080026b4cb6e8806c065ec0039a0a72ec0284080159100fd3c80be080008307f3f881e8daf6f8000a0800c0b06aa6480140804d3300072480340800c9d16ac34800e0803b9b0008f88070020328002a08114890016a4806607d9e8006e080e951000344807841ff84000408048a1000594803608048470010f8800c08026c3000720802c0a1a13f000008801653747400320800283010bf880c634f03400280ac734002c3b1664001c,
  0x8000a30209b8802a081cf6900039c80260873a3b0000c880180801e8f07859880ba0801d7d13971480c60b2385b000008802408108df00209080040775c80024080635f005b80803008002f5080058100e8e1003008008e9035340801208005c90399e4805c086222500008c815c286a0c06c608000d30bcf6080060801aff0015d48028080027708002a5016945004803ef940072080006d03c0908042080008308002330bb56d003c089724004408021e9000ddc802435f7bc00403cb82c0042080001f09c3008006779cdc003008006650558e4800c02970c003e0801499012400802a01d5e40024213af400300d1e54002e17d378001a45388c009a0d8b4000069fdb0c00cc08197c9001b54808c446da400a00807bfd000b3480805a1ae401b408aef2f00005483980802947003f0481923257f800e80800c8303da5880020592640028660f9c0080813884001018bea4000e,
  0x8062fb007f0c80123fa250003a9182ac009608051c10093f0801a0339bc000438556c008c583dfc00b47fb91403ac01c914008402e89c001212d2f00020a0e470000a08006a1002634812c5d645c0036083b8cd0001f88018080146b001188804a1ac404001204f33000a00879ceb0000f080321249f401c2bf141800de0800161018c1c81c80fd4fc001604b690005a04455c000803d19c000608020b9000d00801008003f59038a0800c2350f800840e46c000180800ed55b7850800e08ab4e700001c800a08173d70004e0802a0815ef900036c808c0896c7300003482560804ec1009ac8829001a8e8015008c95a5000088804e01d794003a080009717c02880360a20d4b00000c80120800305014148800c08004c700a9508072356afc017408016450c2e5c8062080052f0b7ec080642dfa08002408021e50723908024,
  0x80004903c88483ac0a31c4014c0758bc00e40800aab0ec23480280801e4d032c1c8036080303b03e70080140805273012fc88040586548002c08000ad01dc00800a16314c005a8902c80050129f68001c080010f144f6080448ef168026e0800ffb0012fc805041fdd4004808013af00e5cc80424d43b8002a0854bbf00026c80161274e8001e0802777007734808407be0402f470acc403540811b55001ecc80020800287018af0804c0859080002071f6c006c0643ac001e15d9c000180fca100018080007f03e0e0800a0968d1900000c80780828c61000ccc801408d7e91000044800c08004a900ee84807c347c1c004e08005c900283880560809b27000b748022080075101b6d8801a0836d750006c4801e4a89e8008408000890800125023aa10072080010f010a9c803a08000c10cf018806e039aac027c07f49c01180800137080028101242d00360800b3f069a688032,
  0x8015290358a080ae406ff4000c0806113000f64808e0800287037710800c08038cf0110b8803004516800200809fc100018880a60d3a7c003c0800b6f4626fc80367134a8000608007db01a0f4800c07302c00080801ab9000b2c807096351c00f6d1806803c608007e12d08648050da33fc018c08006470800815003675038e08a7e07000078800e0807e9b009314803608008bf02a1008010035e2000080800fef01e8b080103d81b00024080d0bd00712880740800de503c280801803ec9000426e76d400280806fbf0008ac8078080d69d000384806e08136bd000550802208001eb0198cc807e080e94b0002d0801801ac4000560804bdd0047a48066454dc8014216497c003251a1200072039e84004208016190146788064043e30001a08008512f9aa481a8080030102d18c804208064c900ff78801208002e717ad74800c753c6c00200800b1b00232c809c08001c100af6c80c0,
  0x6f45c000208062a50012208052a8a434001e08000c522e6c0812008006491f1d0080da0850f1b0001348048083302500058c8034080313900069c800609ab65d00001880320800f3100de04800c021a34007008002d7021eac804e289fb0000c83d138008c0800f1700a120803a080059f06c80480cc03543c002c0800139080091d00d8ad0018080328d0010fc804e12e210008e37a274033e080dae7000cb882dc2d1d2000b82d83d00060080026908002e301bf91001a8f4e5400040802beb0020ac80320803167019a30801e345104001c29919c004e0800355004740800c0800abd173c88802470a5e0002008009fd0f9560806408008ad01303880180800e5d01ea38801801d47800200811507001b5880760802cb700438c80147933fc001e0f0098048c083104300061084243623b8000ca64250000804b9a00028020c7000442e57e8003c082d9190005508018,
  0x8010930028c48312080833f0042988046080796700077480420802363009cd880260805c0f026a04802e1962300048082eebb0001e080a80808ab30032d0801806d320001e02d4d400020802f6f00256080100802e250012c0800e0804799001e94809a0804eaf000cf0800607944c003c080fe5f000c248036080062fb0700081dc080771b0120088072080030541489c800a0f5250002a08b1dc00320742e8005e2e4c34006e05650001501d52e0017a080e4c700068c80a008000c7027474800625272000307212c0004e0809e87002a6c8032080026b08003a900ba41002808078dd00609080f808046e500cb8082dc0eabc80034471660000c0808e63002928803c08001d301fe9080d8080089b19f6e0808408d230b000048800608029f30009cc807815a16400063cf9300026089fd9300001c80b4084e4ff000094803c7b50540142080021d00b16080da080e183001e1c808402ad540040,
  0x800407009ca4808a0c2a20002e0809a1b00096c802c08000c5021c2c800493f75c00246c420c0018080089f03e13c805a0800a216a5168804e049ee400a808014d500bf4c82b40804e5f0002e4800c080348b000f4c8046047e80002607579c000a04a6a0000209f3d4001e01c7e000123d19cc000c0b7fdc0094bf4d5c00f8080033d01e4548004080098506522c80121000011169c20805a07aea400de04d130011409d0c8010e0b531402f0081b3ad00143c8048080036d006f1c800a0c18480014d3100000340e287800060949bc0044081a903000854804808003df040664800a0781e0002001b0a0003c080bcb70034e880ac024d50008a33e544003008013450d742480da08005d1003f28808407ada001ec01f468013835448800e4082762b0000708064c75eb80060085ad0d0000a880fe,
  0xc149400c009eb8c00080800eb700251c800a154398003e53d4040066081aef300010080d612ea2400360806ae70006788038080dcb70004a88024023210002408000ef018ad88034581e80009208275c002e08028df009c00804a536b9c009a0800199020bc880d263adac00380800761358b7c804614ab28000e08018f51c004c811457742406dc08046cf03f99c80149b03cc006c080081500587c802e043d4000140a0e2a9000008804208458450001c4802e0c1bd80014082850d0007d0803c92d6c80058080163d00916880480da0e8000c4cf5c0000611973c018808a214004025719c004a08000ad141c10804c0273d8005a2dd2540044514664003008019ed22edcc806c13ab0400de08002a101a88880160817a0b00249c802608246b5000230800a4ddec40084348c3c01ac0800c910098448474,
  0x80163d30a8348006080013908003710198d1004c0801a51021fa880446b33900028cb8ce0000608047dd009edc803e0c0e180046083235d0006cc80fe03329000a6056b4401020800971b18d00801a0309dc003a08068c50009488024080045d058350801a04c8a4004618ca50002c04eff80016080025f01a96483b6080042d01e46082a608000df080037701384d00100800ac10083ac810808078ad011bec8048022524003206e5f0016808103c3001d60801625a7b4008c17a33400060802d1d006a10808e0801df501b774801e08237d10000788044707a70000c080143b1d14d880340800cb900321080140868d11000058808809f2e8002a08005030bdccc8054849ccc00440754b4007057c6840068c1bbcc00960800a3100fd8880de080166900125c81ec0904c6300001c8070080be27000d74837e080276b0047e8802a12f0fc023408e9df100006c80240800ce502349c803c,
  0x291c100054024a7800360803d910009dc800c0803653007b3480ee043bd8002a0800a99009aec803006ba9c001808000c1069f2480480d2e1c0012087e48d00003080080800d8d00bae082700800425025fc08094080440900391880380800c9137cbb8812644173403be5380e00050149ec0000408004431382588018663af80048030b88000204ed9c0024021f44003406dac4010245324000420336fc00686b0ad400e88e14e4015c08259c9000114803c08001cf10cac48020080bd5900ae4c807c08027d108636480600c3564006807f2ac00780801387086e4c800608001cda55528801208029230005bc80482fe14400041679640042081e27d000078813a080012519eecc80a60800097026fe8808c080047f08007ed004d31003408007db020388802a0800455057984802c3246440018080993d0049248082100003bc3f85883d40b2c6003a2,
  0x2b92100046080a3e50001a4802a080037119c5f0801a9a4434002accdeb80076080116f00671480727d6898005c080204d01f8e080180801a230460d0804003c8d0000c08005292757d8804408010f30097d08060080038b0cf8b0800619664c001e0820975000088804002326800020b0c5c0040028a7c000e08ff780088080264b094158800608007cd1dc964809008044230051fc800e94595000e20800257080042d006115036208148d30000c882ca04609c016608000471c3e18803c08000a708000c7220ef100500cf79000760804dd70058d48036080016708005d500e509000602ddd400140683bc00280800c0b0a968c80200801c191c652c80520801d410364b0801477a15800f4080020b0222c080320812ae7000584801e52c36001120800a5701acdc80120816ee3000258812231897c0298063c6c0140103ef401e44d201401580803d8500089c80244922ec002a,
  0x104eb000c008a450003c0800bb7001f98802602c27c01420821cc10003d88006080871f01014c805c223bd4021c07a86401080800061080009506f0750064080043f00354c80d2020b50005a083cd3700027c802c0806317007604801008000c50800493019ddd005404c6a4000cc3c42c0026960098008e02844c008608021b30014b0818c08358070000c8819008001af30eaa88080080064919de18806a0801d63000ccc801408b2d7d00002c803608007c302be10805e0672240038080127d1a7e3c802e07b348007e08003d7080041900567d00140800bcb0037dc800a0d6dd000260b45ec0010022df400ae0831ec10001c880181b1ba800963f795c001e2568f00030023910006817f740009a08447f1000084800e0833115000430805823154000540f4638001426ad700006080314301393480dc0814c230001a4804a08379cd00005884d208004d50dc2b482d2,
  0x80243d046638800e8c4974008a12b7b8002a08004bd018af4802e080049304a418801a0595fc0064202c14000e0b0fb0008808000176d2c608006080041b01f20c80540814167001974801831bb4c006e01fe20002e0834291000144800e01b8f8007c09ddd0027208045bb0005bc82980800577632de4825a08046c9001088806408001b108001f308bc210036080328d000d8c802c06aabc001c080014b080033501386d00320c9400001e058354001208000b5080031d0b506100520800841005c94802c08001df28f2a4806a03b790003c0800e8f19fcf8805a080015110692c8048080103f0048fc804e0bd1c8003008000c50222788060080017f011e388018b6ee48004a082a3470007cc802439145c001e0809e5f0019908052080c2050007bc80840804c930216b4810456b1cc024010e5ec00244dfc8c002e08001cd08002a500e7190030080697100028880420807439002604801a08002cf0051e08028,
  0x80049366699c806cc8652c00360800e6b00b868804a0801127505f94800c423e5c000a2cd558004e081848d000f9c802003b6b40058080217d0015fc809209fbaab00000880dc08039790006c0802608019ab0122fc80120801d5d000910800402cec8004a0801ca30048348018082e10f0001648096034f1801fc080413500bd60822801e330005c08008bd0035d882b20801c4f0b218480c408005990539948008021dfc002208c107900001880da0347ec001e080416500efd880b201bd74002408008c301437c80181509fc000c01c0d400320801619114770808408005a7035b58801e43297c000c080f3730005bc8036080166904334880345d85e000900800d1300d680802c0866fc700005881600800a7f1dfda883e00809f0500029880940802795001680833810b7f0003a08060d900107480120826d110001688002c93fdc00162d6678000e0800d5500353c80660800d792900e0801c,
  0x85d1bb00010880300801e170007f880cc080044905c3d0807408168490000c880d60800bdd0090b4802c3fa4a4001608548a5000078800e04e07400420fcd7800220c263400082c77cc00420803d750005808040080016f803d00827c087f55500004885b4c5f6e00036083b9770002b4800a080010f018c60801a08401e300004c800c080047f0a33cc8012152290000408885410000d88078030cd800140801163001370803a0220ec005a0290b8001e03951c00b408001152ae0f48048067a0400060800b5d25ef48803e5a0f8c006610a3e0000c081231f000268801e1a5eec007c2fb2840002080ce2f000eb08048b6840000420800fa7017e7c800603fd70001c08069c5000288805a08331c0024020514000e08025f7058ea08028062790000208ac1f500005c80940800de700510c80ba080438b050130834208005bf09c1ec81b80803e8700220c8208,
  0x8002590093fc80060808c39000e10802608089f5000a248010ad7354003008003f100518480a208000df080017f03762104e808008410e6a5080b80b80e0013e084d5c001208001af02940080780800bfb0e6cd0809ed70e040034080085d00b70c8002bdd1f8000c080137b038870804208268490009c4802208017950043c8802c0801271001ff08028097da000320bc24c00280de2f4008608be86d0000208024033218005e25f194002a08011a50148f880da1ef7fc002e08211270007388002080d21f00152c803c080183700193c806626d190006a023544006808002ef00cc5c80a25ec138060c032e90002a08075d90002cc8006089afc10000508034852798003eb37c04005a08002f5175738800401e15000207569d00034080011b08001bb01aaa900960800b6505cc7c80ba0aee580038080125300fb48803a2cf91c0006af8e8800020800ffb57fecc8016,
  0xcc850003a0802e390186e4802a0845b170004c8800602ca2401ee08097b70001c080a0080083f8aa080809208011a500cecc80283a2a140078080002b2ca18c80e6089db310000508174a5312803e40f1ee00046155c040050c63a2400720806c310217d0806c08018c1003368804641cf94002a20fe98000221c6c40010608de40014081b0370000dc808e64e990002408000fb08002590160390018dd1ac8000c0800503ba67e0805011da40001091e42000ae5712fc0006080009d08000f11141f9053608000df08000e54fc7b5005e212670003e08001f70256fc8052080020b00a17080e417bd580080471b08017e0b994c005c0801999005f54802442524c004003156c00ba08013f30013f8800e0803d33001bf4804e0800abd0028008034080095f0040f8806e0800dcd154a54801e0800b1b00f880802a0805345011eac8004537fe400ce0800f955cb8c88046,
  0x8034af000728811e494ba4010e3fe25000960806c1900888c8036080010f070d58808c21bd2000820847b8d000264837208271b700016881d401e8d00048080003d21b4c08014260f48001609561c005a04f2d800024bf8a40012080135700cb50804803e500009008041f301b3e0802a0f1d9c01d80800139012894800c0df47c00685e691c00180c9c157000004802a091b16300001080240875d25000028801208004cd06f604816e0aebec90000088010080bd41000348801e0801a17000a8c80d4080063d21a85c8060119684006a0800c8301fad080260800d3f077cfc83b40800185cef98c800408000c711f0f4805425b1bc003c0ca2cc005c080c4cf008584809410afac0092211df0024a081756d0000b4802a081e17b0009a881b601a70c0026085628b000130800a082f2ed00015c800e0fb060005209308bb00000c802630c67000783a99000048,
  0x82140f000090811c0cc9b801aa080a1e3000f1c8022080aca900b16080148522980016af1694006e111bb000160254ac00480800acf00555c8006080028300c738805c080130701c0d08070083ed11000330800609a3440014100acc0048130bc401d24fc3980248083747b0000b88102084e8290001048052156450001208080e70007448068129bbc001027d134000c080452b00b7e48012084c600086a92a1c003c0801c4506064c801c41eb24002a080009701a2b0801808df85b00006080180763b00024080047f55e108805438af0000e4080e2ab00430880ea080009d080066503aeb500060809bcf001c9880182d2f880086080026b03a4d4809a2940a8002a0800dbd0280ec80180288e40042659ca00044080133702c8788028080010d080016f065a4900322ab4a4003c0815d450003f4801c7a9f0400a80800745027ef48144080138b2bdf34801a,
  0x810753000b2480700802ea501a16c802a272070009c08006f120d1f880060802b27018174805026fa9400400800287011fdc803e01e230000c080012508001fd02ff99008e08059bd001614803c08005c9010a4c802405463c009e08000df015500800a0800b291a0e74801a103c88011e0807ca300021c80260ac750029e178434001a0800bdd001e4084680803bad0007f080c0080094300cef0800a0fba0c000e8641c000405af9c00084038e9800240800ae5499ad080aa0800e4b12b52480ac0803551000aa4802a7b681000140293a8002e080135700279c80300205a4000e0805617001f30802806de60001e0806d7300d134802408006fb0042248068082f74900009480e208003fd23623883360802f0900074480081d1cc4002a080074b009358801c04020000060801b7f01167c80260802923000db8804202640400542f4c4c000c080406101e9ac81c208714f70001a08118,
  0x800115080013d08f8e102be08199c000c08031b10862ec803823701c000c1fc3c4001606499800502c07e80004080004f1201508006080042d14e464801408012b539b924800a08278800b416d94000240801d0902f148805c0806c9b002140806624f47c004e09d808003a0801319087a8c80020801ec50199a08034d76e080006c5fc4c000203f1e800300818197000f2880d663563400cc08015bb00875482b82aca8c000e05001800ae028aa4001e085b9490000e080480811a13000170804e08026c300202480100800bf54ea47c80140800af1017dac8024dd7884002401d68c00ee33c3c0000604d70c001a5499800064080ecf500124880b4790950012208c488500001480e4d8c4b401e40800943b7ec64851e082119d0002c0801e0830dc300016c802a08011a100e3f08012098c8c00100819fb1000954800c08002cf2517b48008,
  0x430cc001c429f0c0012a83e280066087c2cb0000248044055b2c00b80807033018cfc83920807af50100f0801608000fb1e560480021d84c0001604c44c002c0803401003c34802426417c009c3c826401ea0804d51008ef88068445328008804e228000c094ef00002100006711e8ac805472aec40096480ec8004808119ad00048881f207018c0016080175d003e58800253040400460801c19181e78809c0813a8f000390800608118db00015c8090083110b00039c81dc56848c011408070bb0092a483048cb05c00020802d65009958801c08f3a000741091f800600804c8d0011988040a6d3b800060803edb044724803c0244a40006082ba810008e8803c06a1d000320fd304000a08004c73360a8803e08029d5051bb480c450dce400240800c1106783c806c080aa3b00105c82d80719e4001290ae400430,
  0x7810980002cd346c000a0800ce50b24d0800c08012b92732b88132088a59500002480681882cc00340804783001b3c8056080199700203080185c3380002408cd980036472f6c000a0801b470026b88006081c6bb000ce4805c228d0c0204532a0c001012d1dc040a08000ef533bd8801608007611cf50c800c080107b27daf4807806141c00840803b590037ec80060802947082f50800e081bbd50003948096080753d003e68815a080040f0bfc34802a019fe000ba55ad6c018808129d30000dc80964a2bd0001e0801e8f00085c8040029ae4006e03de9800041083900038080128f004520810c04af580024095d00000e4a8a2c00102de274008c080004f03e5f480220800119028f0880e66141c402ec0801619038004800241a5c000a659ba9400240800f9500870c80300803991026a6c805c01cb140030080008902306c80c0,
  0x800167a04844803208006f70589a8803608000c7226bc4805e045660007e08001f30565148038081ca030002bc8072080014b1051108186082665900016c80a002d06c0044022f54002408013f308871480ac0800acf75ec348002379d1800d059f358015208266f900061481d896369c00ea07f83002e808001f34263c080060800be1056c94810805d6cc001e0800059047d788032155aec00223adac0003e080c0b50001e4800406a74c00741eed740036b7819800ba08c597b00007c807823cf0c008803fa5c0008591d64001e1b539800160211ec005a0802d89000bb88018080116f0748f880742ac0b0000a04d1fc002004fdec01780525b4024e6903500018080d279000ca0804e085546b0001f4803c080049d01a144800a8c2e1800080a1a3800480fb518000a08012df0a547480f80802add00322c8316,
  0x39fedc000e0801c450926d881680c8f48010c080020902e3b08018080c85300150080e6086b540054080247d00577c800608000c70f6c808010c5f3a00012062d0c00ce08000970733a08006080223104f90c83a258697000fa0800cb50e7edc803031b86400420b2cf8009004afe801041c661000782a5fe0006a080283d000edc80300800d7905e9bc8042651f18018808008230197f880120800c0707a58480060800e2f03fd48801e08022670016ac801201ec88003a09bdfc0030080949700d1dc80482bc7940246055698006209ffa9b000014802a089200003c0c9458000a94f3d40380080164f0010ac800a01f92000e0d0e220013c0800a3100283880f0074c88002c080021d080077300b831007008019a9002b5080500802fdd006cd08022080032946863c802c080024b2437c4804256aa10002a1b614c000c080fb17000404801c,
  0x80018504788880f40801aa7008910843e0420cc0008080051505b67c805208004194628a08030080002511fac0801a080061108007ed002d2d0076038b200062080ce6500337c80402a77c4006e0803457002f0080e208486290001a4815208000df011b7880365c30d400125eb6b80034080015b08002c500a561006e0a85bc020808000b308001c90180e50026081b8bf0017488034055800003e100a7400a63a108800bc1f04c00106059a24005c02bbd4004625dbb000f6080aac5003f54815e01b778026e08002f900d1c4803608013f300408080301a7120007e080028100906c8002029860001e407eb40058081aba9000174803e0800043641c48806c09608a7000020805a06e8c4019055e1a401a00800ceb00bcb4822e08000b5066e508012080026b0a66e48016080018d08003590097210008061d50003c0a97180016083d6930001bc800608007b5003060800608001393ea63c8090,
  0x8000b508002ef03a341002a0800b9903c1fc8016080002f080024b609541006c2c5548002a02fd0c001808004250260dc802a0800409006db0802a9b025c004e282c60002618425c0016080159704a718802c04f9f0001c02a61800aa08005c903054480060824623000a1880f008628370001a8832408017e10035f0820807de800020080022d08002810089c1000408004a30800577005dd9002a156fe4002608002510b3458803c0e7460004c25ba380024064140003c0808a85001248805a0e192400080627ac0046080475d005058808604fab400ac08064c90020648218080387d000ab480c002a55400280801e130082ec808a08059d1004b00800246c844000608324df0003b080280832f930000608050080003508000fb0d820100340811f6300061880260801feb09424c82ee080052901825080040854fad0002b88024033de00048140550002a0802605003c0c80c8080034703b9bc81660bcca00014,
  0x8003b9011c5880d20805aa300036c8006080003d080038f05cf89001a8fc21c001c08021fb083124808c080269b0008ec807808045ad00a27c801606b8c801080665e8020608005e72a63748166543b7001b221ceb4007805f46401f8144644005e507cf00066064e6c009608003772d4608801253c574002608019fd00980880a0080080f0a2828801201a604000e104d68002a080316d0004fc800a719c40008a360714001a49362800ac08009899649208008254570000c08021b3020ff880be9911dc0030025d7c00540805e8b009fb4801e135b58008c362da003940801d2101b97880209e07c800b20804d1b0004bc8068038714000c084e14900004c807e02c33000460800095080038f01cb9d00540aa04b700000c82b8082b2f70000b4804a1c311801b6ad192c002a08006175077e88018081006f0000e8807e0801bef094b348006,
  0x72b0000be0553d402b28f052000504391800004bdf7f800680a2e8ff0000088018027568003008025430023c8804e2218f4000c05e6b400220b03a0017c08002f5013ef8806c01ac50031c08006c50097f8802462d0f000240800665061698802cd01a50001008001390370508036091734001a080015b08001af0171b1007218ff140136080e9630068a0802c0430e8002a08010bb011fe4800a08009c70018608048080121d1c90b08050080007f0559d08064080060d248958823a080017b08001a302b95d00bc08020b103fc64805e08001258364c0803003e6a0005c08018550092c88030081090d000788802408025e1000700803608be640136822bb8007adc509403125b3b50003a081ed030002f4803e0800581009ce0807648e94c0092028b50006a08001c91d0b8c806e080007f020da0800408225070000a88074ca4ef0004808130d9000220804c,
  0x8aa12f000034829a897668013c0800137022c80801e285024010e09bed13000018808c141010000a1c2ef40018688d94001a0802a97002c488072081dc410000ec8078112c3c00040801a890a6a4c80300801aff008f348002081725b000ba880767e71c400fe080d82f0041b081c80808b0d000320800a4b2ea4000cd803e40042a596300018080038f004200804208006d33a95fc81be09e600000a99c2ac009c080891b0003fc802a08057ef031e6080020800167515a348088080eac7005f64800e150df001620800a2107ab6484980800fef006ecc806c08036e30011a4801e746c48001c01f3b00066304a3400380c1283b000004800424905400b442c41400140800449004154807e0801f0f0098e08022150f84004808043f10008648078081e0290002ac80060801d8900dc50800c080314b00727880b008052db00102880460377ac005a068b08014c,
  0xab9f9c001a01b0200010039c0000180f36f0006612b1b4009e0807a570002c8806408014b7176700803208002f503bcec8036093478b000010803a080059f00468c80ae08003f500972080260814227000a548046a4c9e80008020c38002a29450c0058080013d080015102f10d006c0803d6f03a31481921720c8005c080ab9d006ac0856a08007370b720c80d608000b5025a4080f60800c40002083cd01000230801e0820c1b00017c800c091621b00001c800c080240b023d1c80c631a7580006080011b0395a48016117ba000720b4fe400267a4f10007e0274dc000c100002b73b964800408007b54090a4800e11f188000483c13000626259e400180800c916b7424809a4b3ee800d23bb65c002a08000650ae510802a06761400060801093148f50800601b3240108080013708001c10eb7c500b60800407029428801e08016ed01c28c808e0802a6d0749108212,
  0x8002ef00ecbc801608000f140b780801e08000e90368948008039614002208c2af500003080a2080015b08002a1024b4d000608003df055e60803c080187701c098807810000e5020aa880da5c0764006405b62c002a22b168007a0803367000734801208011f511927081420804b13000354803205bb9800580800f47001248806c03b8e0004a0800d3d0ea374800c082a9c00100801b9d00623480540467dc000808077e10002748016023790000e08003010533e4800c080005906e7bc8016a7019000a8080001708007c90a1b81007808011c5001b30803eaf996c001e3a44c800a604ca1c0048100003b08f0ac802a08024d9000738801e08006d909ba9c8024080026b3376bc802c025b74008a0c078806f492eb90002a28554c000c0801ec100084c8012143dc000260a9894005a0800dc90017c08046068a2401520800925da05d0800a08000ad01a1b4803e0296800016,
  0xd2c0c00060800f7f00fbe880bc0d2ad000b21db794003c0800eb902e464840e08001cf31ac58803e119cd4001e080763f009920802849d6d0004454d2b8002420354000180909100006156214000607a0f800b808006f7002568802c5c0b300004080039714d37880080801349004948800a08014e303a764801808008bf064bb4800e040d6800ba080170f13b544800a02811000740e1f2800a8080ae4d00581883ca085ee5b00005480c20815fd3000260810e71845c00ee1a6148003608000fb03c1148074071b4c0036146b18021c0815db10000b0800443f9c8001a0803c5b001dd480e20c89100044d133a8004605f9ac0006080011b080032901a0d100780804333001920801e0800d8107a0ac801238ca000030080018503a020800e08005ad0028fc801c32004c003c5d7a7c00380804b4300ad24805a08028bb00e0308582,
  0x623f4004e59a798004a08001af01ea24803c69277c00ba01b0b8001817dd78000a080febd0030b480e60807525009cf881d809289170000188036150a74000e08005c9003fa080a20c8af8b000004800ad161d8006e1577ec012a08000ef08004e10213a901cabd71bc015604e128009c08001af0b51e0802234d0c4001a0802bf300404880ac561b7000301aa8d000140803c53000bc8808e08003d13dcfd4800e08005810793708096080266f00679c802408017ff20e0048148080007f080023301e685006608002572f5f80802030c5c0000a080305b07ff2c80140da8dc00162e7bc800121f4cdc000201e5b00036083c51d00005c800c08036af00170c80e40d89ec0016080151700106880980802597068438802408d2887000040803408033ad028ed88066081c05100009c80c0080348100114c80360800fa10046e0809609e3a1300000c83f8080026b14b86480b20800f95073fe08006,
  0x3f5080000408000670a8708805408000e30a94108026162f4c0004068bec003803afac000a080052700ade8806c0800e570197a0805014728000460958d400de080004787d188808408000b308004070327f10048051ba000743fdf1800ea080501d001744839608002e300e3d881aa0b2f9c00ae0326a800c00802d1f021e4880180a749800460800c91009264802a081e29f0002588012080008906780c803c0ad96400f008d00c005008009a30036bc800a048438000202db2c002808007d301181480aa5286e000f0080038f129940808e08051470025d4801e019f0800064c718400023ccf58006408f610007210000351124c4801e250bf0001202f57400c6080107b00ce4080840802285001bd8832c3b61a000600801ca3002da0800a080028700891c810808007730cd47c805a117f48000e838e14001e0824faf0010708016,
  0x8002d7218508801a021bd40072055b80002208024dd00153c80800804c7f033a7c800c05aeb4009c0804787000fac80fc93718c049201c93001bc01d2e800063e53b400460477c0000c080021d8cb63880a808001190800419021049005a4d2f7400440be88c00ca16c128005a38753400360800aa9041808800e2b3bc4011e081fdf90005108012091b71b00002480020801b6b0b3ca880d006895800300800ffd015a6880860230d400ae0800d8d003680804002d90000022bea2400060801d7d003d90804e084884006610f298001c08018fd014fd0809062bf50001208071f500ff3c806c080202d008c7c80201d5c0403ca08002390f6ea08306080015b0db12c831a417c20006008004ff026420802e0800ae71bf864800208005e7045a0080600806b2701e1c080040807ebb00466880140fd4f0002a8452e40004d149fc001a,
  0x800a57bace58804e95370c005601d11000120802467000a548030080136908c8ac811a5673c8007e3b61940036083fd5b000130801c0800d551cddd8809e0813e770000c480520803a2b02983881b008002510a7718825e080022d080042500c1ed001408fe0c00521c5ed000300810453000450805aabe5bc00b6080b9ad00019080409818d000ae082ae210001bc800e6b9968002a178624002803f2f40036764dd80068428cd80046080244108f1e480449a08bc004e0a9809f00000882b273d56c01d80f0474020023fc0c01247109640012087e0c50000d8800643bf3c003217f1b800700f7e180158029d980012ce88ec004e3d119800480801583003c98805208011a531a82c8012439350000c08001cf38cf2880d208ef40100005480aa50e6c0005e03876c00c208073c1003e00800a03d10401aa,
  0x4c684c003ca636c4002803c81c005c02cb04005e037c98004a08006fb17725480e808106930007a480380217b4001c2174dc0018dcb4d4000c039cb4008606e6a8003408002e70b6940800c08bf4a70000a8806608001f31c260c80180803413011d24802017a41c004608003590410a0800c09c3579000018803c10000591adb7080e40822a75000258804e080119b01f86c8032067148001008002830c9d68805a4f0ddc00180800287022e6c80180980dc003e42e138004608ec5c01dc080284902deec81420801dd70129908008077b0000e4d412a802ee2000fc020e0806719001d408096072a8c00060d1da800123b14d4007207d70000064c68fc002a20d1e000021d131c00603b8f04001808017b90930c480640801223015a14800c080007f04cecc805a130e18000808000e90a2ae88058,
  0x1bbf4009208002a100af18801c08094c300018081ceb3925c008a081e3ef001a7080440800f6b01f97880540d69a00018a44310000c0817add000758802a0800595007c8480e408001f305a9c481bc01c10c02f84f092c00380816411000dac805805022c008408005ab02e2848078c777fc00020a1ea83000008806620409400760804751000c0080740800b93b14a38805e0801d9500216c8038b9874402b6080055100a68080c608058d5000bf4804e7a26980098050398010608019a30021cc80d408190bb00014c805e0268f80036d2d80c00c808440a100021480280803ec30041948132080ba2b0017b880cc0820b3d0015f080260800a3900ae74802a088a137000070801c080008308000d3091cf9000e420b14005e0802975001440801e031d64000e412018001203c08c000a08005f30fa2308044d610d80156080040901c174832a080042d1eefd881c60914bef00002481ac,
  0x8357530005f882ce080018d03537c803c3fac14000e08006cd00699880721a8094003608051a3002a9880345ea8b00096082bd7d0000e4802624eab800be08001b1225cb4845808bd8d10000a48024080e0170003d48004023bd4001e08005cf005220800808001f705b930800a08000fb09594c8006080e177000270807a080009d08002b31456f5003a08fad8003670eaec001a08c1e29000068801e02fcbc00a0082191300027c8462083ca99000078808c08024410068b0800404fe780114beb360003009a080005c329128000a44802c000e080a0f30018088024080005902cbf081561114fc00640805e2d01104c805c08014b10186c480ba080026b08003730065910012453de40018080120d001d44802409419ef00003480780813c5d001dd4804808c8245000014802a2089c00006021bbc009a7bea000062020e04008e01faa000500537800184729b88004e,
  0x800e3b06504c805a0e6fd00056086f0bb0000d4802209e460002007e620004220000052cc554805408029d508decc800608580090002a8803a0800dff0527dc8042080031d08003a9010a71004a06fb2c00100247a4001a080575f0004888052447aa40032177bc00012a8855400483130b4004831a75c00968cf03000122cf0e402a010cd740558081cb4300104c8058085df4f00003c801e0800f590211b080180825c6d000060804408446b90002d8803408050b700381080300801867002eb08032074ad400300900e790000148070080251903f11480320afe68003c0c89f00028080470f000480801208001510b124c80020ff2c8004608000df10e4a4804208008e10033d880184ffd88004808abe8000e0209ec0006080328d0004a0803a0c2ba4003012285c001e397fb0001403ec38002808001d301b2888014080023bc9829080fc,
  0x931b4003042236c00820800a13423450803c080010f0d5108805a08021dd03777c801411af8c00a818851c00342bd934004e0802e8501e618804e03d56c000e885bb0000a0877c870000cc802401a6c4002a036060005a75e25c004e24f03000480800025246300808c0777b8001208011a50116a4802208011630019808174080d0c10010c884d61c9144002e080048b004350803808026000600802b6d000820819208041bf00c6f4800608040b7003a1080be182d6c002a080014b045ba0808a0848dd3000084804ada7dd8000c0801147008260801804a350003408082c700a6688068081e44f000358802208003b30075b4802408018d7027624804e08006470029d08038033b20000a080006d777e4c804247b6380498081d96500016880fc10c1a0034808008ad002f1080320801997001fb480ac087414003c080429101d0f4802c22030c0040,
  0x80569b0019a4807a9ba808001c01c92000500800ddb10ae408016045e4c00124b9e10006e08003fb58fa44808a08001c10e9980800a080323506930c80180c0d7400080801a7d003824802e34cd70012c0801c2b0018a88018045a08004408000350800061066441406c080f6df000ef88006081ccdb00072481e4c8d84c02ae080277702c458817208021850077dc815c086acc006c080118d058d048002081c20b0002c08060081bb59000f8080420ed784006a0800ab5087f7880360395dc00540819f4f000174801e400338006e0801bd7005d04804808023a702a01c809a24b4d800ec0806f9d00032080160800aed09b13c800c5b149c002c086c28300014c8066177028002a02cb9c006c08e09400cc08023950056bc80aeb3f668059a2c827c004c082792b0000cc80425392680042035afc001e0800edb0605b8804403bbc0002208013912f175c80d4,
  0x80005903e9348008b8b6340010080018500f2dc809c06687c0030022f5c0066080006b08001a53a3189002608009590a100c80ca080052f06a638801a08001070e3774803a0800f290db690800c0c72180012c40b5400c006f75c00620800bc30251b0807c027198015247539c03c41a8b6c01f20809fe5000a0882220800b8d0ef3ac800e4289a8005801bfa8008049722800520821eb9000474803e676198001c2929800002084ff5700003480486c483400180d796c00460800fd100b730802a0805cd100d23c800208039e500de9880100800eb9012708803e08007730229ac801c24e16c002c4193a4002a0800529096ec8808802e60801ac04ad50000c0aa39800160800e8f039aa4806208001cd02bb38805e082b555000084806c081e67f00009c800809e714001e07ef6800640805363001a4081702294e003540b02480016,
  0x803ec50016e08210080082700f0008008268570001805e0c0004e09a90c00c6ad3db80048b1fa5800ac08009fd389fd0802a0d3b9c00060800aed7a2dd080800815bed001f3080360fdb1400100801b7f038c0482b20802bfd0213608140177c200064080006b0800283025069003208022750015ac828c08004cf04db5c800201a218000a01e9b4009e360308007c0b4510006e080241700c074805e08027c100cd3880360820d010003e4804e0800b65baa1d08026080ac7f0004b4809a053970017c0440a800f0080051b02a3e88148080b3a50047b8804e029d6c0006100004798dc6080380817585002b70803a24210c0002203a28000aa479b400320f08c00112048f3c011cd842d403e204626000200346a0000647fbe4000c02f96c0010097ca400140805d6d00299c80a20802867003bb080ee3b64e40024,
  0xc9e8000100800af1043260802a9a131c001a03d048001808023dd006218804c0967b000200831e53000050800408003d1080089f00400900900800761113aa8803e080011b0af12c805aaf90d800ac,
]

theorem S0 : RSFrame.seg 52999931000000 52999931997380 0x410441040110511155011514551410554551555511555155554555551455411515555555514155555515555555455555155555455511515555455555555555555555510455555555555555555551555555555515555555555555551555515555555555455555555455555555551555555555515555555555555555555555515555554554555555515551555555555555555555555555555555555555415555555555555554555555555515555555554555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555455555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999930991808 0x0 D0 7558 = true := by decide +kernel

theorem F : RSFrame.finOK 52999931000000 52999932000000 52999931997380 0x410441040110511155011514551410554551555511555155554555551455411515555555514155555515555555455555155555455511515555455555555555555555510455555555555555555551555555555515555555555555551555515555555555455555555455555555551555555555515555555555555555555555515555554554555555515551555555555555555555555555555555555555415555555555555554555555555515555555554555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555455555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555554555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999931 * 1000000 ≤ n → n < 52999932 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999931000000 52999930991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999931 <= b) (hhi : b < 52999932) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999931 52999932 RSData.cov b hb hlo hhi
