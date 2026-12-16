-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999876
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:02.856482+00:00
-- url     : https://prove2.me/submissions/1af83ea7-eb37-4a64-828d-5923e63184d7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999876. Every even n in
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
  0x2e1ac000608005571289e880140808c1d00158080640d61b80038080041906af1880a004f218005a02aa44001e080013300eda8801408001df05f2d0803a080033d85269c800c080011999bc04805c054b740016080dfa3000a808038253690002202bc44009e23d9b000169bfd5400ce08007db035638823e02be84022e08008ad0045f0801408022730c9aa880960810a710002848114080092b29a1fc803408010210dc17c81f208029f300199880147d8400022c080244d015d08808a080075714d114804401a9140036080d8910007608042194524003408003590185f4801208001af01a8b0806802efc0006a0801609002cc4803c13770c000221bb10002e02a624003c08f1d210000248014cdba1c0040080dc3f004df480200805fe700d15c80120800b03014510801208004930aa884808a46f3b800180266a8001c080109d00195080aa025e7c15d2,
  0x47afb4003002c10c00120804133000ac88080082105900008880040818c23000360854c1179a800140800eef2a26e0800c08000bf06722880640801d4b0030c080080802da101d3b0800c080cdd900138880160801b9d0014f48006080026901b2a0807e08002390bab7c802c01c16c00420800959001a4880240801a4d022c40801c0aeb58006e080785900bec48168080164f017d4c82700806faf00194c80be02a00000ec0876e0b0001a8801608006832f763c80bc08046a903da4480280800a7b8082b4801808001a508004c7011755001208087a10001e080143f92d80048b352f800ca080285b02dda4804aa8f500003609599c001e812458000a0813e310000cc802408004ff60cedc8048080013d08001c90e022d002609899b3000020822c577788013421abe000fa15ba84007a192ab80046031dc4001410676c02d006ab14003a564db0002a08041210165b4804e0800dab70c5c08006,
  0x98ee180078080bb9100013880a208006d903fcfc81702243440006063e78003c080214101f4308088080039708003d10176a1024208002bd006ba480ca0896deb000018801a08008f900ec5480120b3f3000285c676000740c27080004080d8bf00027080240be45800180808ee7003eb8802ca590e000be0800dc914835c81c408013692e1ffc818a081d0770008b882ac4ffa70008008006d90113f080043ae1c8000e050c74004208b9d800220aa784003e080029502b4a8800a0800107080030109a59d003c35802c00629268b800ba412f3c02b20801951007520806c0883aaf000038805822e8b8000236e51c00165e7f58002c0664100052be8ffc00180802f8300951c807e08000ad0800119312541025a08416c0076080041b080064700636100fe0aecac0036020ea80010088ed8004ed437cc001a08011a50064e8802a3919e40004,
  0x7dbcb000aa0800f7f0f48048072061018010e08004bdbe225c8016c15cf0000e08009ad01c9f4829e0801795182a488036080025f0243b4804a143308005808005930095888002087c417000164800c080023b14a9a4825c08025ab001aac801408025930917b480ca250ff8005408008dd70347081e8085f6001540800d850a30388032085e96d00016c80ac08067bd0220a4806c24126c00600801a69012fb4800e2cd1b8001006be98009808024d700a8e8801e0803f5f0190dc8034080094d001a4c801e127f9800201afde8001e080236b0084f4827609f4597000010807808001370308c080220784a4001801e93c00380d89c400ac08019ab000f3c815e08003b9004ee88148033378002c08007570971e0819808010fd03b330826a080d369001e3480a6080227500e0708012056364001408003df01ed1c80345a79ec004e08148550005408002080175d022f1c802e08016250010e0800c,
  0x378d8006691200c0050022e2c001e08afa1100008080ea08135cd0008a4802a08000b327b668801e0800265080044500ee8500280607d4038c08005270074bc8142d86030003219c79c000a029b08002c1da9a0005e7763dc006808044bf0005a48012080f5210013108016047ba4001e0805413002a48805a0bee6c0002214e70001cd629180062022d44001802181400c608266d10007e880de565544018c0805c0f00071c80220267c00026028cfc001205a7d0000a2a4e3c000c03426c017c4efa9c00ee08022a307adf082a8080028377470080fc081e833000748800a08000a7080044502415d00083f15c400280801dc5006cfc80842696f400f0080042735bfa4801a026a28004c08016f910692081621471ec026c08003b301063480228a990000062c67cc002c02273c00061580f00010,
  0xca31e400a608078e50045f0801a2707f4001208062db0016788018b61ed8002e080103f027dd4807805d83400c2ca670800d20800821007124817e080006105f9b880120802405002cdc801a053ea0007008001e7080020900e881002c1113e8002804c30801d6080303b0019cc8094031f14001a082b71d00029082dc0e28880102086e16500007480362237a800668da6f4003a08003b9003e288048080079d00aea8807808043bd040668800608012b9001194800c080014b36e10c801e080025f3b00b88024080040702c640800c080092b034788803c08000d302f2b08020080127d0011b0800615ae2c003408001c140860c809844f38c01240d22c400ba06b490026008021a10116f080643b63580036085f5250001ec804e09c18000127b9564000e0c574000783d52300102080012501dac480229663a800082fa578004e0800d2b009f4c839a,
  0x800acf11007c801208008592d747080564e31f4000601ee78006c0353c0000c0804429000608802808009ef2d70c8800e04f964002a223c880048080823f0001e8804208859a900001c801ed94848000a080008330a2848054080504500042c8032080edd9001ac88094080015d080019900a4110300081fca300021080ba081458d00252c808a062e38000208027c10312c4804008060ad0156fc807e3a45c8000e08052b102f1f48018084855f0000d4808866f7a400500805f650180d4803c08058b50114ec8018082803d00014c801e0800e09004b08801c05271000980803e2f00040080ee4d76b4008472318c0030168b7c013408006bb01e4cc80423191f003a650e65c001a44389000d8162e2001ea0800151908cc480b410000292ddc1480360887f53000048803208021f500695c803a080002f050a60804448e5b8001608019a3151af48014183d1c0006080011908007bb010d19001e,
  0x809a55000d78800a01b21c0014090ff0700004c80300809cbb0005bc804808007bb08af7c804608032a7023d90808003f95000b2080094d02961c818808582130002cc80121f74f80034265f50002a08006fdb36b7484e00d99bc018804254400060800577a0dd408012080570100a09480066ab2300024048c38003c028e1000229873240018080108700dcec80ea080015d0df39880600815b290001c8807a0814ce70007e4800a0801ec70030c0800c0803079002bf8802008005fb00f4e880a8080518f023fd8803a05652c0008080011904b79c801e086628f0000b8800c08000fb08002cf0b3ec1003c08018d9000de8801e0800e870010cc801c08005e785854c81b068586c01b008141f5000264800801fc3400180800c31002174801808775cd0000748054080100306b1f4803a03c618049ea258ec0026085c0000940800ac1006078803e081ae9d0001cc805408382af0001fc801202e010008e,
  0x2c0268005c080beb1000a10800a080ba0700327c801e080013700f360804408bfd800a8080263f002a688040081057f000be880480801091102a38804a08059bd00415480d6080051b09c8e88012080562f000e4c8014080af8b0055b4805a08062dd000398801eb5ce9400460845a750002d080440805bd5000a88805ec72534000808064c10029a4803c080136d001a2c802a08003b900c19080660800c830f64e4803608004c7dd1e48817407e59000cc0260c800b2230ea4056c08008bd00391c80460917d0000c160458003808019b1000e088006080496d048cd4802e0820d710001e0800e08008cb002f8c806a08000a30a61d080540242280038087b77f0001188072094ffbf0000348004080042500438c8042080246704759880560bc96c00a046fb54003065d0cc00600801a9300c92481020a0e480008078848000a40ade4004a0236200006304ef4000a6f0180002c,
  0x2124ec0058325f2c001808124b5000d8c80081c599400841682b4001c080b041000e4c800808040f7006094804608004090dd5c8800202209c007c0580a4000e08014211e18d0821406c13800840db360006c03bf88008609f97400cc080008902fd4482940244fc023a0883a8002408020e709c100806a0800283620a848072080166f0255188012097e3fd000024805a08001c90800295051ab1004228680c004a085b86700008880280801591007428806c080129706a590802c137f98009c080160707c6a08124080329900e988800223032c0010617f4c00181789d4007208038cf0007e080683dec10006c0800fd3002b48805e080005308003e509b0c500ba080486d001158802c1094f0011e1dcf7c004808004552f8614814034ff04022c08323bf000204821c126f6c007a080359b00c76080780807f1300b090800c0800b47502358802a080083318b614802e,
  0x8029d506c20c803008016eb04a444810c066684026009e134002a0819b35000dc081a808000e332c790802c081a19b001e088298080179f00ed78800608046450352a4800e08066e3001fc0800c3ea308001c115d70005005de500016080285d001d94803008096ef003a44801408055fd001604804e0800419163000806408000ef62f4a8808457fc90002611d4c4049031b2ac00ae1478b80008097568005408016d902edf0800614a80c002a082f8cf000350801c0357780002080099b03abdc801e99ce6800120803b2300cc4c81662530380096ce955c0092080281b002018802e08011271b07ec800e080149f000b2080120e0b8400646f0ccc004e08006fb55237880c2080366b080164800a026100002673802c009408092d7003e1c80d264543801e208001c90800313010c6d004e057148002a0410fc04120826ca100021080860800a1f001e748048,
  0x80024b0c41a88054080d6c3001af08096489f5c01180800a390ca014800e020c1800b8045d98022e08008530021fc802c045e2400420807669000eb080700d1c7000268c4f7400220848a33000120801208015290b0d3c808cd6679c000a02ff1000c8d62740008a0c2a74000a082122f000078804e080181d001bfc803e080035922e980817e080033d02d4d4806e084abc9000308801e09ce0c002e01ff50025a08183bb0001048048082841d00095c800a01e0a8049a080023b3a361c808a08001cf018610800c081fc4f0001188052084d95700008480200803a1f0004948088024b94000864741c004c0811ddd0021b4801e06468000425bca3400120809f8f002e98801e0800779181554801e080062b0652e08050022e400018080c3e300949080c608000f15d302c80404b5d240150080228700443480260801ebb01aa988028038118006e09138870000348150,
  0x800527004c5c80020eff60014208000e51bb7848042563e08001a0ef55400220800061026be0805c08367eb000118802808023630129a8803002fb08003608005b3008f4c818c08692bf00006c81760807d8d00261880600f51880004081d3b90000c0802a0802c2f01e57c80440832a7700014c802e041298023008000c1028fe881740801e950071c080d2080503f00143c805e0800aed00336080060802a1d000bf48026046ef8005408000710e81e0805808033d3008610803c080002b064cf880305fedb800681006280034d3f020005a08004eb01bfcc808c020aa400d808ee040094080a2c50006b480681bd70c002a080201109b51881120807b55004f448192084f5890002d0803608060530243cc8036713a78000e03399400de08003730148a080101b33c00066080032b35748c814012c2fc00960802e6f02b438810c0800d3f7cd490802008015b501de90823232541c001a,
  0x83ec89000210804808004c70e412080301bccc0004809195000325d1d84000a081fd77000408802603a90c0094060b1c000c080849500f8f48024080086911a7148084080094fc846b4800e0811737000740801c0456a8000814b4c80082190f14006c33f5ac005a080170f028bd88104080d4050004a0812608488150001fc800a08000a358b3008012171b64004e0800089080021d02afc1001a0840ac003a08001df00b328800c03588000aa0800649080077900349d001808012b30e690c806a030fa8005078668800ee0800af10839948030080438b001d4c8284085e3af0000a481fe0802bbd00a718804c5c1390000c0eee48001e0daa6c00080863bc010206572800ca187b6c001416662400fc08084610134ec823a070a60006627925c0018080c38500863c8006c2de78002208006ad018fe4800274f9500022c681fc0054,
  0x8000b3adbcc880265cb7b40070093ac5700000c8012084be8005c080008302a230800c0878c79000088802401f270000a082a34300021c80a408001a300bddc804c08009254a6d848018a9c6740026083f5cb000040802e08586c10000548176080120d004a18814808489af000078805408000b5080024b152c4100b40800133154f68801408007130f1c30800608a25db00006481800428a40022103fe00014080091d18437880525b6ecc00360996bcd000018805408001c904b180808c0803509000d788072a4f32c002e08039b30058c88018080028d7ea36880140b15b00060080871f000250801e0809af7001ed4803408011830e4a5c8012080010708003050489d9004202ecec010a03557001920805a1700b404827c080624100f0ac8546d5e368000408009770a0200800248bec40036082e7690000708070a13790001e080d1590059c4801e080012503ed788044080018508002e300a151001608001a508001bb00c2c5000e0832e4b000068801c,
  0xbe748000402100000aa11f4d40006080004f08d320801e08008dd001b4c80b8080011b0576cc83860808ff90063c88310829ed8001862f8f80048080118d009318800808037c9001b3880240800c110089b08016080094300747c801808e283b00006c803808018b300274c800a08010f30028508008080010122bf408048081831f0009b0800c080014b4b81688076103074002608005571c29a080040254580062080094d0d4a9480340802c0900adf48060080009701f8548066054ba000982b9570002e52cb6c01b20276100660080043f0fa8d0801c20f178000cb858a00078056af00044080010101b0b8800c024c500058081b26b000120802a1bfa5c001808001f30c7fd48002080031d1818988036530c84003c08971c00400800241006804800c0c1f5c0030086758b00006c802c08abb400060267e80028580ba80002116b4c0016,
  0x657c0001808005150114f0802c01b2f8007c080001fc39540803c69e2c80002261cc4004007c56c00020800b6512b9c08036021d4c00043408cc001e8388f00054080621d0178c880440e1aa0000a080076d1b96e4806e0729700040080a459000390801808016d30776408108121530002a66066c0068292e64000a0993f03000018805c08000b508001d3026841034007bcc000981408d00042080009d0256ac802202c3b800240800481061800802a087aebb000144809e081e17b000230800c080098900380880827f80cc02060878e0900002882380d9fc8005609772c002e080051b0717f0802c6beb38003a08001850ab924801494d0fc0070084db7300009c80300a1e2c0026080aa8300023080ae0802531007c1c80040801a51006a74804a0800cb30eceb88034081a107000750808c0801337005858802404d99002bc8e94280008,
  0x8001c102b308807413ca90003a16923c000e88cae0002e01cadc002408000b3020b8c800e05aee000a0080244d0555608020080f5d1000460803c03d798008a02cd5c00420489d00082080169f1b66b480e40802d3b00b9c480920879e4300002081aaa915e4008808196d3000b7c80b40ef93400d2081ee930002d0804e080002b3e5554842008000c540d61c802c08001150800527022805002219e19800320800f0b08bc9c8082080050369f6f080440800bdd00eb7880460b8b3c004e08432cb0000608074572458001e081056b00257c8012a5ccc8000a080121d006f848074080a7e3001a74800a080401b00187880200800443004a3880180800b5d017f18813e08091850028ac83c6052d9000ae0a7e6c000a08001e7031620803c0bf208004e2ba73c00b60318a00282082662f00011c80dc706f14007e08036070048a880500398c80016080052f00651c804e,
  0x28180002a0bf3ec00542d23e4001e080138b1d2b88800609964c007804a9fc00461d40c00206384b14001e3d15d80028041ec80018bce5180038089a9b700003880700800011080003b0d3069002cbd68500028080044901110080120801feb00d1948008080006b0d802c80e4400bbc001008093f70002c48060924d5c009808000e908003a102daf5021408000c7059a3c8216080022d0238e0800c5446380036025674000608451ed0000f0801408000e3020008805a080748900328c806c081423d0000f48060081a7ad00077c801c1aec140032082bffd00010081b009e7e00100973920005c080b52d002098803a081c8df00092480080ad4ac008e746f580084145a400078080009d080082301d2b1008a99b4fc00f20332c803640800119080052f010d1100183cbee00026080015b080015d0257bd0066080d20d000148820e08000a72806a480bc2d33ac002e,
  0x83b4df000044802a080058100391080600804d8d00811081600354900264047268000eb67e14000c080020901705c801c0800239016104802c080037302bd8c8012080c031005b40800c02fac8009cb5e6b0005412320801ae8ed0f403620433d8001608001df3e1da48008081f35d000724803c0820ab5000e148010080035900b6ac80060802069002c88805a0800b57003b4c80c20804d0f0007708046ca4eec000608ba427000078800e1485940028a070ac0026066ec0001c1857180014080134f016120807603c5c40236be62380060080490d001748805208321910000fc80508c815401021c1380000c08000430f9638801c08023c500d890802602ddf400223ce9a001b002a54000600800377b6d780800e0805c0500a1148010dd14a400300800b2d00186c80b6231dd802020805e8b009c2484e00f513c000c0a13c7d00000c800e,
  0x816cc70000b88030080118d004d088064080285100069080f265ecf4004c080580d0081fc823030a6ac02b208027d1010ed0800c01baa8005808001754c3ea8801a092ddd700001c8004100001d08000e50b4da5007e33741000aa4f313c00f631abf0001e0802195003d54800a0801b3b003fc080440ca9280016080059f172d34802c080017500ade4809a8f130000e00803761007dc081920fc07c000a096313f000018801224e724004408001370b0554803ac94c38005c266150001608007e100a38c805a080035b0053d0810a24d904044e08001c1067b60803008afd050000c08060030a8000a8080c18b000390803e080113904c7e48012040eb0003c08001fd012038806608016cf008ddc810c093758500000c804879d3c4032408021c100321c803c0800c6d0197dc80020808c27000820801e080050303afac809a01cdd0003808002f501130080529f1c8c0008185b640084,
  0x8000fb024e7080320ba55c00604ab21c00520815145000ee880420802309021384841c31e32c00ae45fcd0001c08008290076388020082499700041880109e7bb800025ef604001e01df6800640800df3006c3080b0080025f0182b080220804087041034808a08244390000788018052ab80060080062f0026e8802615903400ea08008ef1315b88010080958f0084d8801408000c104f280806a0800223412fa4813ad0017801a874c4d804ac0813f1900011080ac0848d15000258801401ff90002ab071f40052088d7cd0000a8811408000d32483d0801e080074b0d686c80120800089c9a4d080b0080109d26a710802408015c5007be8802a080044f007dfc803a08158c5001fe08086080007f6b6f5480060359a800a80806fe9001c1880040800dbd004530804808002b30188a080f050fc40012208187390003dc800a5341680012c402cc002008347cb0000c4804c5491ec025a,
  0x24cf80006080018d0256fc80fc14437c0292080253d08df90803602adec000808000c10800449027b2d00300800373044d04803c080028102adb4804008002a55fb0d4801401ff6401900762fc002c11b2ac001631b870000e08010c903e854801e08f4327000068814808044a100139880240804eaf01c080802c08000b506cc98823208003df08e7f4801245c120006c01c36800620ee5040154088ca1f00009c832c1234dc00180a813c004008002ef019cec802c0802e3300fe3c801e04c3c0002e08f5bc003667c3c800260877a2f00017c80220846abd000048815c0de690005c08000c5080019904d439002e0800241054984802a08025d9047538807a06b4d4009608112390027f880182a9ae8016c0814a1d001320800c08163990000a88012027fcc002608002ef00cc88803603a2f400600802c3500058c816059ce74015e080cac3008450806408000bf080010f0ac399000c,
  0x800c9d03c8408074046b88000a080033d09cb4c8032d08520006641bbbc007008ed04002608007550600b8808a080410900748c8022080006708003c70659d1004803c9000006080066511ac9c808411b4dc001a02af6800700800c95007a5880d2081873700128482ca02ade000d20827b4500057c801a080003b11b7c8801208001c91ff36c8018093a9c002a080f7910010a080c411f50800de080027714e0a481fe1372e000060801e4d01f1f4802c080263b01790c804e428f60002a08064f900a13c805a0b17bb1000008801203cba4003c08086e900625c80dc080006d11088c81c208000a3080019104b00102160801cb7001b9c8012281430005c080b633000e08807edd48fc004899ba14003008008f500521c809008050350184c4804608001a300eb20803203077c0010080006b08001f70c8eed00368b97d0002c080366b00c608803c091f0090000208054081bf1300047880b2080025f0061bc800e,
  0x387540006080ac8b00042080200bde20002205b9ec0054080023902c52c8002a71c5000b8203b80002408003e51236a8802c08000a7017da080b218adf4001e080011b0525c081460803f3d0074e480284418c4022203a4a002ae0800e350024f48028080055126ad2c800e086191b00003880540c19100010080010108001f30567f100240809557000258800ebf760400ae460a9000ac0800059047388808675d894001e081eaf70001708028080ca9d0085e080260801433001c0480102e47cc005a0802d71009b408056084cb6b00022c8088080146f000c6c8282080043fa1af00804408019db003728808e0800db701038c803c0805dad00057c804e08000e500f9d88030086cd2d000048803208108730002d480060802f29011cc880ea405b4402e80808b0d002374834608000e90744788026c3494c000a08008bf023cb8800e6fda8c000a084bda9000048800808000df05cff880306ba2a80004,
  0x786d2400703dee7c0024024e7c0096092f70003608000590db4a4803e080224b000b4880240802ae3055960803a08092c50058bc805c0800167176a74803468d4bc012c080010f08b76480d409914c500001c8394080008b01bb3480fc080094d07863c820a0d8fd80008021c680006080065336a16c800408015bb000d74804406ece4002a0800053080013d05e469005a080028d08005bf005a95000a0801a3f000bd080060801733008ae480140e467c008e08001f70a5b40801ebfcd54004a0800a7b08fcb0802e080195b0027248020080568300e71c8012504010000a08000ad022254807a0806593008bb8804c080103f510990823c08011a7000e388514a063b000020800b5d01276c806608290cf0001a080b80898b79000090801409317800480806265000c0880a008001eb080032b01204900f208065390017cc801e4b9e080064082746d00093080121fb684002a8b1b080042081e4c1000c2480380803f3b025dd4801c,
  0x80151100155882f403fa90001003eeb000120e4d44008c08018e502cdec803a0800dab0169e0800e08065e30177ac803611f6a800b8037d580038080027708002a500701900cc08001b7080062b00c16101482eec30000c08092b900019880840b11500026d2af6c00b208003292eab808044081689d002108804c0e56e0027c04e5e8004e01a6640014acf4d4005a08036e3003a90801808003370277c0807e08001f72bfe74807c0adff4006608005270f7e0080b410000710455b882400324d8002c01f4c0001e0800a21003f14800622832800520804b6d00b2ec80242c5e9c003e1f793000120b5c6400842f38fc010607eaf80044376130003a0800a7b0a704c82ae8e678002ac1033b800d808002870fc3f880581f1838002a075504003c08084f1000e1c801a08051350054888030080004908001a3118fe90088080004727a398801a,
  0x8b9b4003602337800520800101070bb480501c976c0042080061103d9a08046080017f07b69c824c08027c500e1e481e619a310004208002bd02e02c800831d7dc00068c57b001200800647b7f7d0804c227058004a12ac6c00480ab7cc00100800d3f02cb14815c24db0c03120850c80014080440b0003b0803009fd743000010804808002697bc680803c08001b70432c881000e1618001e080040712a9bc8026080048101718080a00800049038ac0802c167a58000a59841c0002080022303931080ae080152b00d2ac808208000d3d131f0823094e8b0006608054490005b4816c1d2cbc00084b4424002e080279d0024008162080142135c184805a08016d3000df8805c08005a70d3cf080780302e000ea3d361c00c409cd50f00000c805030476c016c15ae5400500801a2302c57c80460803e0f005ca0802a083205700074480483268440032,
  0x817df1001b588018697fe8000a097236700000c8036089cccd000018802c080015b1bc4a080061dcd640048039a94000c08032750007cc80060803167003820808e1c0a34002608013670877e8805210737c00f209a6597000010850a0803c0d000a5480c00800737003ba4807c201bdc005a080d0c100033080060800e5700750c801a0805ba3002030801c2f464800240800c6177d69080060808ce30023dc808c0803e23005a1482da0807e73000258804e19fe6c002008046f9000bcc805e0420c0002408000e5080011b03dba900180808d37000af8802c04dfb0002e0805b87012144801a08005110064a080120800b230073ac80100800119080046901074d00080242440060053d8c008e08005cb359a308018ba138001260800c250088ec82a80800b890018ac80be0880ee100004881042fe420000408003554766588030194448001e080a3a5000bf480a208003fd4bb89880081488b800843654a00006,
  0x80003b40dda481d208010fd04e0c0814a080156700a08c804408002a5724b8c8244080a12900237c816e08014e30e064080420800eed08012480a4082cd1d0000bc807857daa400400390540002080184d0c5f80800a08000f1cad064801809eca1300000c80440654f4001e02bd4800601bd238000c080064d003160800a0757ec0014d6270c002208028db0008a08012080052975bde48044081f42100053c804e0989d8005e02a294024208004273f0098819008009eb4c0ba880f20801337000f04800c080006d03431c800a086ba9b0000d88038088818900002880300834b37000098819c0800b11149e2083420802983017f7c8006ddd6f0002608037a9001b2c8006c9cb180004122fd00138080112d012c0080320801693003ee4805e080038b4446608014080c8810016b8802e0357b4001408654fb0001548036080f4750013b88022ad2ddc002c085b4b100007481d80aba1400920a1e780078,
  0x15cad40014089ab43000064801602521800da5487ec005208000bf01629080480801d3f009cc08008080d535000530801208b2c4f000014800aa7794800800800955015f888006020b1c000401f5e4003e72d64800a8024a58010e0807663009fbc80de7eacc0001c6e75e800180806ef900fdf8800c39834000240d4328002a0800ffb0014f4806603f588005a44cd54059c0800c5b00781480ae08000e308001bb070091000464f6c800381351e8008208012cd1ae0bc80300360cc001e08001992171888008080044f08008dd004449002808005ab0056b88032080095f006dc48040316404008c0ebf94002406811400be080f2270016f8800c2e974000381e67d0000608000670358dc800a08017a51dcaf0804408000e901ca18811e02a30c005c080e05300187480544b334c002408009e349a5fc800c080187d000aac801e69a3f00246,
  0x7dd00005602072c000a080018d0ddc40802a0800b230031748066222f60001abba5fc00241f1f84000602b138007238b244002e083ce77000078808408022ed129cf0801e3b8b3c008c0800aa906a03c80a207ffd8004c08003d10e556080500800071033680c1c20800305a08bec84263278b000b2080016f08007e100ea25006c08068590069e4800e0800e870ae96882740a0f50000e080156500bef480101cfb9c00149185fc00521ce25800260800fad0014b48034084bdb7000144800c1c9434001e08010f315a9e0801e080087100b3948042080066501e5a080480807a11013350808a0800161034cec8020d28b6400e8036774002c0854b400660805e73002288801c09b070025808001e74bab6080c208032cf0004b480280800e7d00daf4818e080183704b7308298cb094000e6be646c00ba0800a61177c80800c089bd3700009880421d276c0034,
  0x4a260001e8eb86c036c020e0403967b05e000640d02a800540800c2f013950806208003550189d4800a08005db0136c880480cf948004408003130062c080540673e800040f7950002a04266c000809febc000a081434b000c18800e0802bfd0578cc802e08019c703c7208084096258003c08012af0983a0800c0800a610524588042087b5230000548006080067f0051a8803c08006bb402d8080d828f7d000622b3b040072619af8000a08000b5437b7480020802fab00e5d080242f6548001c080467f0047708018099f60003e08001bb0dc39c802e08005110be3988066b1e664001408035e7022d9c8006080259f01ee18800a08001330acd1c806808004099e9f3c8030080d8fb004d6c80840813d1d002d4c81f096d86c01a603b83004d80802e5704182080da08092bf0024dc801008004930057248050080218500130c801002673c003e6b98f00028,
  0x801e17019738804808008f501ca98805e0800f0b001b3c803808002330e584480460800445043440800c08bab800300800503018df880d2080004903d824809808010210013e48016091bc7f000018805408002a10260a0802408000fb025cf880720800745006864802a080b1e500942080680800a9700b410802e080013d0281f4800808002830567bc800a02f250005c08000bf0295b8800a0826a400e0080b81900318480040836ee1000054805402e344008a080006b0bce8080320312a4070c08169ff00011480a408052930011d4801e87b78000520800e4b41e344800c4c7a54001408b19f50000448016020730005408092ab0017b8805a08002ab042e1c800208000ad017cf0801608010790080f4803c0727d4007a080079f0064d88006b0ffa4003c2567b40004081e9670002f4808c01d66c00100800827002454802a1222e0010408314db0003f880820802dc7001fd480140802275000fc480340804e5f01776c8032,
  0x1ab1700062765a64001e2d2e1000600a6850001c2c3dd80002080025700ca5480360804b1f01f6b880e86af428002a28fc8c001a34ea7000405aa0b0005c1cda380010605fb8006622731c004e0801b2f001770819808057230070e085c436a27800d8d841b800c80815f3d002198803a080072700375c8056401f48002e23193c003e02f0e00010080973300d680801a0801297025ff4804e01c9700030080069d397010806408004c71f8858800c035c100008080010f084ee080220e607c00260803bff01c13080a6075c540048080250102f634801208002510d00b0801a0807f33000d04801e08009a905ada080180800cfb28f270803c874288001e0d517c002a080f96d0038188018dc0318006c088a221000020803419939800140816165000a708276195b9c01d40803847000f4482d0053b3401aa,
  0x80358d05694c809e080890900071880dc63b400037acba154000c08ed24003c080051b0189bc804605331000080828219000260801c02c268005a082520d00012c80020908d9d0000108028149be000020c4ab400101e1cd400080801039002dd48514212004004a080ef4d0015b080480800f4f005ba0804e099d64001c0800cf10a41b4800c0803d91041bbc802408073df0002ac80380802eb1000964804c080061f010a04808038185c005208000a3028140800808006551b31d0805a07f76c004c875b5c003675d1e8001e0820293000dbc803c23b3d400208c821401c62c236800720800f470163a4802c4ba81c04ce1805e002fa08025f7096cd48004044a3c004208000670370e0800608545e900030c80488c84c4000802f83c00300895db500002c80340800805006dec8098080438b00034c8010080009710000b301d8d5002a427bd8003c,
  0x663db0007410000830525f884246fb3a000020815af100093480100beddc0092124c2800180805cdd0023d88016086db170000b4807a01b118000631666400fa08000c7044538801e01dc64001431eb840024080038f00eb1c80c4080276b007b848014080015d1a462c81ea08000e32423b8801836ae78000e0801c330007fc80280800b470025ec805a08009f7029d48c0d8081cc97000468808c08004e10052008088080011b08002dd04ecf1000808065ad001b2080220f3a8c002a47719801b2080175d00539c8042385760001c08fa139000018830c47ca9000920803bcb0004ac806a2cea58002c0800d8b0091408018080708d00d550806604d32c00f010c504001c0801d8905eb6c8002d308580006080a58b0001cc804035c454008c08483ad00004c80420b6a80003604ba7c008208002390122d08036080016108004c1021e65000c0800337018024802c080032903274c80a0,
  0x236dc002c7f69fc00220800bdd013140804808069c10008d08078080036dd0224080fe0800aed0057ac8036080a11b000428803c3be96000600800949910de0822c11c95800081d2738011e069eac0014a534840034cde45c0030122e2c001a0800199842f78805e0851dc03a20800ae50d7088817608b62f700007c800c702ba4001c08230cf0000fc801a0831693000088804c170a3000cc1b3be8000612507c00600db4d400aa3639b8005eaf35b40006080001714cdf0808c3d9348001814e0e800600811aef000e388052080335b01b1bc80620802ec10092e0804608058f9001e3c8068096fec001012d464000c080051515e094806e11da30003404ab6800742cc0e000120ee02401ba0800035986958806e080009708465c8030080db3100131c80162dcc60002a08007d34a8374800c0712bc00d2,
  0x80049d00984c801874d804005a255630006e0aaad400ae08013bb0054b880580800185080020b0979c9002a3ecc340050080016f0db4c4803c1026bc00346188640072052e3002c608047b101feac83a8080028104a6a4803a0800fbb008dc08012080151f0f1914801e08002690180608032d05b74000c0800ae7001c64805810f5cc00200b92f2d00000480300bb2c400a2090e3fb0000108058080188f102de0801e080092bb5b06c8036053058006c3644a0006e1912b4002a0800ed5266bd0802201ffd4005a080dc6f0001c8802a0809bdd000c6c808c0202c400360800b6506be6080d822c27000e802886002b80802e0d03f2d0807e08011d70a1844816408001252ceb7480de08001e702fe10800602ae14000606767800460800a3d4f8dec8180a344fc001a0acfa4d0000088028031ab8003c01d3700024ce97a8000822a7f8002e,
  0x25bf900030055ad0002a023f7c0044080074b0795bc801e080504700cb688010a8b688001e0800bcf0027e480427a521800180804511006948800208011a5008a5c80480827e090007b4804208396bf000170864007ce90022a08018b9016c84810c0aac1c0008036a7c002408079cd01754c802808006f101308c80540807b9b0099248036080152b0272e88006080099b0c798c801a094b10500003880223ca89c000694948800140bcd50002408a50a90000288072080035b017e0c800438f31c0084054c540066080ca9f0013088060080011908001d30109390020098143f00002880040801ad5072660803008023a710ad0080560802b970006ac80fc0858a400b4080048b65e49c82ee1eb978001c0803f79019560800c6c784802300801381006dd8829208008f500e79c800e08079a30010a8800a32f34c001208022730cbf70800208091510044b4802a1a195800280ff0a8005a,
  0x80013d00c36880640801a0500c0c0800e16b694003009e174009017129c00120804ee9000b008318081d8af0004d0803c0800cc7004378801e0924ac001c1ad4bc002634b90800b8039f78007219031400d8080a6cf00033c82060800eb10321f8809c0800295b0ca108160080107300681080500800fa1004330807808017e901540080160803f65000c2480d80ce8a4002a08011ab00177080540800f4d007518803208083cb0016dc80420801ad71e58c0804801ab10002e08002d70d7bd4801e080032915cf18801a37088c0060020d8c00180f33ec01c0d5d7c4061a08d651d00004080a608013870446c4806c0d038c000e080130d225400801e09b3ae700001c8006161fd8002808002ef217e7880380803af3002f68804c0800905026160807208004270127ec802c90b534002208005a73e4f608024080033b0820f880200800c91003ef88018080c6800b43a43c00028,
  0x8004810082e080680aa630004e0d7bcc0180d8a49c018a08412af0001208066217adc047c0815f7900176c8010080bcff00048c805a01c0680042032eec000e01a7380024a35ca0000491f9f80014021fb0005e08151b50032f480742087cc00d60842e8d0002a080a433c008001606306c000e0801c4f0600b080347592e800d40811905001100808e08071c900036c8018081f2e500039c80062c1768026c08432d90001d0806a080242900909c802c4375e400180805a7f0067c480344592dc000c69f204005c0c76f40046080f5990059d0806e0808e6900029c809c08016ed001edc84c2080c7bd000d8880340803fdd003b10806613014c006c080015d3f602480a8080009d019a7c800e08016190c2320803a080033d0076d480185c034c001eb95ec0004a09781c000c071e1c000c08008530024dc806c09e1ec004e,
  0xe0a9c004a160a68005a080307100aea4803008060530006bc807808038e30095d4803a1873b000120808b5700c02483a4193cdc00c084bedc011e0a2d68017c02315001600c2b50007208868c008a057888005008001e70088e8800c088dc6700002080120800089080020b11530d000c07ce440010196fa4000c5f8f74009e406af000160a9244100000c80d4080b5fd00174480c40f954c004804170c00060553f8005c04da8000540800449073058801c025e6000620800dfd02515c80481830f4003c080b569002ce485e6c2dc48001402a5e0005a04f5ac000c08001c14f5d64801e080396b00ace8803c42236000060800e873c0ba480760f5f58002413392000740f00c8000c0822dcf0000e0801c08000bf013128802a080003b043734805a0800737044820800808006794459d0805241da2c0006,
  0x1ab9400cc1407ec002e16de380332055d8c0160080079d1c70dc807a2831900010080006102a2d0802008000f108c0f080b415b1e8000a1cc80c00303248dc003c080c68500273c803c08011150ae4148002080005315a5408046080a7930013ec802a09822001fa116104007215d748001602e1f4004456a5bc003cb5873400640800ab5001dac804e080008902fd78808410b8d00014070d4800840803bc30011c081c820fe9003de08003a95bd5248022063690009c0ca698000e082eb6b0001dc80045270dc00180652a4002608015b502cc18803437da90007a0800a1315dab4802e081f60003c0800c31777e2880140809ba700730080585c80b000ec093338006a08002d7299064801e08002b3017958801e080048102969480c61ddba0001808002bd8192d0800608f5daf0000248108086990700009c806c,
  0x1aecf0002408018e50092a8805e0a98b40024080026900759c803c068d0c003c61c05c00b09b4c8c00464164a800bc06a5b00076026bec002008044bd019f8480062ff9f8004033ce28008408000e30c9930800ec0142400424da970000a04e8dc00624b66680016048e94000808459c001e095780002402f22802f40e7cd0027a080a03f000594800c0283d40066084df8003c1d700000980843e670003d0809a14f2140068166e34001c0800dcd0043bc82160841ae500010880921036640084a1206400a894c58c001645c3c0001a5a4cdc000c08019ab00f6a480301cd2cc004008d72f100005480060807d770008b88042080007f08000b503e1b5004a07db10003c08054350044a8805e048d44004401cc6400349634a4000608364001e2,
  0x1d9ea400060800e57022878803c06ca50004208031c7002d3c805c0802b69098df480fc08000e902180c803c09c6a4022c1800007496a4c806808025ab0111048058080014b08003f101f68d0092082aae50009b880243af5e000720a309400544d31440118103a7c00120801c8102e68080020801b9d002ec480340406a4001208001cd06eb50805608019990306bc802408f50d100001c80282f75dc04c402bc54001015d344004e40c7580006080319900243c8026080092f3d369080127826d4002808001190800283019f1500680804be9002a34804e3fb2f0003449b468003c19b390004a090e5402045f476c00a60800011287d7880021c9d8400460800a63041ef8809801b628002e0800df309b2bc805c1e9a1c008e052cf800304b49f8006c08001a30111c08008080a7ed00d4f085ce0801edd14bd1c801e0801fd3005dd88026081a0a5001a44801e,
  0x801c450b77bc815e080005308000590565310072026ac402ce080199702d69080900818fdf00039080061a5cd4011a02415003081e188000c0117b0000160801e3d0d5774800c1697c400320cdbc8000408021f10011708048080009d01a040807812ac500086080a4d10009f48004080c827005f048014080650b0017a4800a02cb800060665640003808009493550708018083c6eb0000e080e208011d70633e4800213db58001c080079f421da0807a080004706ada4806c08017c90122b4833408001af01244480de080033d2a5bb08212080017508001f701e905002814ec14008a08002a5006f1880a40802333015ce0806a08142430004ec816a080425b00c308801c0807f6d000780803edab084011845a1ac002a0800e3503a380802c08007e1007b8880060839c730000bc8078080a32b000a54803c0822237000a6c80060804ce70002f8801c1312b0003c0800e2f413aa8805c038540006c0802d9d0403d883ca,
  0x802f8106b1d080400826d250005d08042087b31100005480300801867000a4480060802cef0046808098033b30000420d0a8000e0824ec500112c801e0855399000130807c0801b2f16d68880d808032f3001b78800c1abad0000e08006f7069994806c4c81e4003c0817fd1000b6c8006110cf80042a04be400540283c4004008059e3000c2480b608111e90000e080600ba22005e07b8ee0006e1f413400120d83e0003c3fd118003c0f1f7001060808f3f00276c8018080f0e900033c800e08000c5029458806a08c1d8f00005480180e751c002a0801cf3007680805602d794009482830c000e33d3900042083a0df0000a480280802e0104e51c801e2dbe800038080142f01fcf0801e606d840040080cb53003c9c80022f43100072036ee4001e08000670584f0801c08687650001088006080008303b16c80ae08029110c1a1080a8080002f173f40808a,
  0x47c5400700e8404002a080019117f01080065420ac00143309ec0016080049d0138308012080107b1e501c804808002cf043b84802c082f0630001dc80220800d850019808006a1ec1400120811989000210802a080325d054864801e08004cf0051c0802c0800757242f38804608000ad7d5efc802403b1fc00141663840024080005346747c80d2080ca39001180800a03bf4c005c30a7d400d008137e7000924813408018370ea70c8034a4685c000808184c30002ec800408084f7007344819a08a5f4300003880ac47c22002300838c41000740822c0801d9f13cd888188025b8800120963ac00340801c0900fda4805a7edc9800140800a2100c7d08006080673f003d8480840387d4001c0809b8d0001d4801402fb9c0018043754002a08004e1056b48802e080a9430016bc80b6080058f014c90810605b6a400aa0829c990000708178080080f002b2082d2080096b0d2fd48066,
  0x8b817500004880242bc620009808069a3005410801c0e641800060800de704f944800e050b300042080254300dd44802808038cf00057c804aa5396801680800b9901715880520806e9300047480e00816f610000f481fc30813c064807434c002a08765a900004880a2096812d00002480080813c9700016c80125a7ee0000a0800c89002274800e080015d043130800411377800240813481000120803808053ef000910805208001eb5d72cc800808000f101d3e48054080197900f18480100808023001c5c8050080038b00add480280c0abc00120200a0005c51b468000c09c73000120e9d2c002a080ba17000508804808013f90bbf78803c08002dd3d2730800a08058c100032480560b0770000c0801b3703737880420800bcf005cd4802e8c15e8001e14e314006e329c80073861db300264080d96d003328801c08004a3007d7080440800ef9004768800a1887240008,
  0x89d24100003080560816c430023b480840800a3127a2bc857003007c021601fe700004080119b268ae88020080095f7723a8801e085e7b10001c480240f70e400f008bada900001480220898b8700006080060800f3165769c8014053a5c0034082feb500090c8012084df6b0001e08018b1be5000720a99440038081267d002a8c801c100bcc00304bb61c005a0804205032af0806629718c006608003770b1e8880e4087b9e300003080300802813060450801273536c000c0800593016044805008000c703235c8054080043f01738c80a80800c83020504802e305ee000140a9ca1f00000882a0080dcd500755885e008000d3062a188012084930100006c8062082e10f000190801c58ee58001a0820d710000ac80640800d0300620480080382f40052038a78000608001b7b84cdc800225bf58004c089b80002a08028d500b07c80300831f27000354801e138e70004a3be58c000a,
  0x933be8000e081dda700007c803a080002b14a528800808151610002d880520800b031b7434803c080042d004524801858b054001204f42800aa080afbb00097c80602ae0840082026c7000d209665bf00000c803c080006b26256c802008006070229fc8208080822500209480b4024cfc0018080040f7f917c80860805db9000c20800c08005cb44ad18801c08001cf0994b0802c08000972d6c6880160802467058b3c80140800c6d05d7fc82c43e617c02584a267c001208bcb8001e080009d023b5482b20da31800940231c00006080b91b0005f480261939880052080e8af000444803608001b710f9f880060805d6500306c808a4dc418003c1275c001a0b2be00004634b894001e0676c8000c08171850005a080260803029000a6c802a0808d37001b80804008047bf01200080900804d410262e0804208088910008648068540464003c080f4ed00109480340264e400ae,
  0x217f80014565ee0013c125808009c0803a0307233080aa08005290341fc80480806a0700f0948064081e7e100054c803808003714e8fb4808838763c00500801d39002614801008002b30070bc803015006c00980800db704b604804602e338021c080127d197670813e36d0a40324047454000801cbc400120801af3004fb880160800287010fa4800e0315d000600846cf100019080543de718001c14e3b00026080096b02761481440800851008cfc81ea08007cf06d78880380800233011918803005388800161a868c000e093af0000408008050056888014084f8610002e08006080108501717c8054033fd4002e36a4d00024080257301baf8802012e9f800240e6240000414efc800ec08053230033a081aa08088eb0005ec84920800b2d085e3880d60815b41000714800eb3ff20001cab5658000e0800b6506ce9c8030523ed4006a,
  0x19b9dc002208019fd0010b0808c080085f00bd08800608009e3002bac800c081122100428c8024080d1950002cc813c08002c532ae3480320ded70005a0814dc00549c649400be4ac98803ea0802f6f000ce482b20801c1900492080180d4250000e08000fb0b9d4c80060246b800240801369000dc0803c6ad1c8003c08000b508000e50adc514012100003d2adf24807c080150501164c8020339ff4005a1eecc0004c08000fb0fd3688026162bcc0028089d840006080001d080071f0fd80100440803217006a58807806009800941559a0003e080978700fd9c8024081447f003224804041550c00b60801df50031308030253b7002580e5de0042608018d100365c81500812413000fdc80044e4e9c0030022e6c00201e0344002208353ff00010880420800337019bfc804a068bd0002408000ad1e71d88018082b4410000988004080008922ce908030080013d00e01080e4,
  0x385b8003a92901c007ad57b400058080160f00c0f080680ec9c0002a042164002401b4f400042302d4003208005d50afdd8801008093550009d880661793ac0558080567501467c838608009350bd3708030080074f0589d0802aacefbc0016080004308002693bead1006e0802ba501568c8072506ed0000a14cbec000c0243240018081814f00060c801e0b55d80006080019923a30c802a49d418000c080003b11f820802c030c68004808013d907d758804e0808eb10005cc8042047f080090080260f000f88808802adf8008c7dec7000b20706ec02dc09e7c0900000c8008082a403000814806a08b33ed000030818c0f65e802ac080078d278ca081640274d800188151b8000408035e701b5a0807a0a3e74001c08009250057b4803208016d9002770801e0a3054006408119ed000a2c806208004257a0af8802808034a50785288032,
  0x28480002462ea18001608401c500003c803e114fd0000c05dfc800600800e59004718802217c40c00ce01c408029e08001c100954c80c6080445301695080380800a1f0093208040080539500396080ba080010f2fa8ac801208036e9004488804401a9000058080065500e610805c0800e3b5072388022062e740012058230003e080017b043c7c809601d2e8010e02c35c00c40d3644001842ab3c00060435a8005c09b35000660c4452f000004801208009494ac00080060c49e2d00000484aa08018710043a08354460ce8003c08000890800259029f81000612f2b4000a08164110001e0805008000e908001990d96c10016083fab700018c8012139c5000140801505006ab8804608001df0119f480a21b7668000c849120004e08003f10912b480423a52400050088ba0002e056304001208398030000608006080bb3d00033c80860800a390042088030,
  0x679f9000043ab198000c080d7db0081f0806c0ac7e8002015db6800e220f2ec00c60836f55000648806818000132e9cb8865a0f14bc00040800ad9009a5c804260b778002a0832f2f0003fc8020080a6c90036a4808808006f70067a4800208010f10025308004080259d0529c8808c0801297003ef080240800f310073788076c056f4002c0808fef003e1480520843bb50001808104972398001c4e2340007403ed38009c08138730039208076098d24004e12e23800480814485000b58806c080001311fdf0801e080205f03f71480aa1824a0028e0801b7f01eae4801008001d3022ac48030080139f070e84809c1b2064009004ac640056ada40002ee6c1504018a08003f116ec30800c08044c9003a98800c63dfe00050080274d016cc080580812ddf0000f08014080138b000ed8807c3fcb7000120b05d4004208000ad136728805a08003df1ac5ec804a,
  0x80052900a4d080da34d3b4058c08002b301a13c8092084c57f0000408138080004f1a8510801c0ede28002a4b1374002a0800f0d000f908050080c509006010802408014210ce2b881c6080075100adc480e45afc6c00260801e4f02c9788018080e4b50058d880120610e4001608008f901f638803c08000fb025290802667d234002220b9e0004a1fca2c001607a3a0001408000c5019a78807608ea9ad00006c803c5ef85400a20802f0500c03080300800f6b007110824e0bf47c03722b74100202080028701b8ac8026288320003c08019b10008f8804c7621b0005ad8e09400320800223b5c5f8800c0678e0001c5acf4800a403d1600034034308009c143ac0003008003b9004aa0802a484b6c00020a5aea500000880be02706c004208000d302fc28801808002570a54f880300adc28000e43ecbc001e0821c01000ee08108,
  0x100010f00fe4c80901c7f04055e0800b2900a7e880241045e0002c0800935003bf88052080003b08001250470f501ec080121f2c406c81ac0801d69002c24801808007db03373c80066503d800220805c0901923c801a08331690002808004080108526aee8803238a3bc005e2dfbe8003e27496c005834fa34006e080058f006f50801611c484000e08006f1002d988040080fcfb00118880320cd54c001008409ab00018c800e08045610101c8811a08096ef00625c84f608000e54205b8809e08007f701012c806008037f102a5a4803c0c8b2e7000004801c0800eed014ff48020080004308001b1545865005e08000f10125a0805008317dd000080805e08003a9005b148066100003b0bc6588194080247f058e50808e0326040012083f45b0005d0801a08004bd00383c803008008bd00270480be080220902778080320940051000034801008002f53bc034801e04ddc000240e6e9800aa0ae284002408268250000dc8034dc9e3c00a2,
  0x85684900003c83204cb29c00b40802b97003fac8018037abc00060800649b6abc0802ac81e6c00464724a0000c08079f7000228801a06c1c40124d15554003c0810a4100015c81740869be30000e4803204113800f0081cb8b0008d880040889fd700006080420800eef13d8d4809ea007e0002a50de5c00460801a511c6f8081500800281014be0800e7ff7fc00100804261000ce4800258c12000063341e4006002560400640800305080042700c27d006e7d5310038808007c3003360802c0320d8008408000b5495740815a08002a11fd0c481769f6a600132080380504202c80c0080ea6d001a0c804c041f1c00360cd818003c0800779646d4080204b0580005e204f0c003e48b9a800a217ad3c001e01ba480060082450b000268802a08004ff0154b4803c075ddc001601ec9000120803aa90266c48090080591b0009cc8024,
  0x80071300cbf4803c080035b6e92448032920f9800c465ac30008a08003e510d1e4800c080fc6d00582c819a071ab001c0080095f01bf908062080022d00aa14800a080017500aed8801208038e300488480380800f2905df948088222504002608183b300036880c0080317f00386883a0084147d000408800608029690417cc80060800b47001d1080a208001c108002090305f5009c08379c005a0423c0002002a800001e0801d990285648028c902ac000808173400100800a391bb61c81040805bc90008a481020801807012b1880a8a17cc800ac081627d00033082780850dd100026080100796800036080085d029574800608001af1c48c88098380d280294081b979001d9080161d47a40108610c5c00020a73f0003a08b9b51000054800c5bdd6c003c582b7c001808001a300cf84802c36be1c001e08011e709ea58800a29268c00020e3170005a08003df01462c80dc,
  0x800089080038f0a79fd003012efcc000c3d2b44001c085496500011480ce08001f3ae6cc88006080d315000184804c0861fbd00003c805c071ccc0042080080f0188988036082f8630009f480101a26a4001e08004a30833408042080332b0238a4801208011f534819880142d5170000a28962c002008626d700022c801054162c006e08006f1038ae0808e082214d0002ac80c62ba4a8002c0805d3100736082380800c910027f080bc08001fd092d388048319ad801fe2ae7bc007e12547001ea08131cb00192c8122080067f0033588022078e940002080106901825080600464b0008e080085101dc1c802608027a7003778800a0801345003a5c804e08110e3000b28800c080010d814f2080b408005093e8488807824ec58003208021a10d0e9480460d18f801442b70d0034402ab4800fc07e9100016080232f03842480440812ee700013c80240689e4007e0800c77168f088022,
  0x803e2302ece080f804beb0002a0c1a24006c514e4c0036528ef8017202883c00120808563008010808c0802ce901f3e88048aad7d8001c08000e50800815014df101c40803ebf007fb880240800871005e60801ca32c78002008000890955d8803c080099b009bf0800c0800a31003248801683316c003c08058b50004448014080051518349c820e04ffb0024e146cd40052082a1e5000150836208012bf00232c800408009f700a68c80020f3aa000640bc5c8004442cf1000480807fc9003f4080040801b550012a88024027bd00038080728f000280801c0801f7b000798807a02cac4000a0800eb9564b408012086930d00005480560805125000fb0802e080d4e1006234810e0691680020080040718a1088030080469d01bf08800c04f540005a3a0e8c02e60804a7d011dc0801801b8100524080b11d00099880540366e0004208006230065bc804008000e301aa0c8074,
  0x8311fb000358801696b154000608017331bf6c0800e15fb0c006a03f930000e0801d530044cc8006083a6e50001b880460402540020741784001c08011470330cc805a08010c9022290822e08013d536062482a010002650284c480f80804fff02c51c805e081984f00067881b00808c8f0012d8800ecd2be4007e080c2110064708030099dea9000010803408144c100010880260802807000e3c807e087ae750000208036080044919c7cc8030080040f009ca4816c0b05440062c271e800520e019c0030080993b00992480320800f5b0cdc90800c182008001808024430c5078801e0802fa50109ac80180802e0d00050c804c26bb5400662c2428003c080001f1d22c0806616988402240800b8d03666480480801c8d0010ac80280bef4403660801127033000804e08001bb008a84812605c4a800784b5a1800140800de524d40080287031100032025d240030081acef0004dc8046,
  0x8011390d3018801602370c007e0e28f00038080008b033880802408000b50efdf8800a068664000e08271e700023881e40800191066cc0843802cc10006808002f535e00081c2080c1730004b4803a0800b03002e6880080839df3000088801e6e2bbc007e08011f50f1b408028128d90005003ed70004608004930f8c04801a080006b16f7b0802208003e50a226480560800449026b608022080655f000e048062080144d001718801c08001070800139027f61001e08009850edd8c80cc166d34001a068308001c026460005c2f9a6800d6422184007408000fb636d3485dc0806b570064dc815c13910c002e08000532473f880180800f7f00964880b4081f9ed00081080480ff1e0000208004cf7419d4800a0818ed5000468803208033cb016f0c80340801b370043a48012028a88003236bbb4005a081bd25000ac0800a080024b7fa46c8066084292b000120803208d172f00001c80100800269008c6480f2,
  0x8021410011f0802e2d5c94005408001f7013fbc80360800acf001920801a089a9c70000c4802e08001df012b1080140801f01171b78801608071210004bc80060800fd9134b5080d20a6b2400f208005f30070a8821479290000600984c0001e0a1d3c0006080073701243880380802a6d0213b8800c0801613010b708042080092b1873dc80102cf19c007802112c0030080052f00e97c83bc588ebc002e0217080038026a98000408004cd077850809008052810269708014080055d0a9838802a080c7c100097480040801a6b00231c806208006c55a6da880280801567008d7880b601aa64009a11c298003814f51800820807b5f009654808662912801ba0800097080041b01c14d0176081f13900018880647f7310003817854001428d68040056a7d290010606ccb4017c080b2fd00141480d014c154010808008e1015ce48024080061141685c801ade00a00024,
  0x800f0d0177d080061e0514005a7313b000842db998000c083d7f90003b080180829873000880800c08032ed007fa8801208c185b00001c825c0cd47c003208150a70014488058080001308002692dd27900981b05c80240072fe801360daff400322f5f1800100800f29015a08800608004cd00f56480720800815004008808a275454008a080098f005dc080440558b800360823eeb0010e4808a08006df002788801c08007db002e80803e080055122f4d4802a0d68b000580800265014a00803c396d680086080224b026a7c806a08001a504e7c880b45d084000500800e9500e920800a19cddc00de0800101014c10808408015d7001ff88062080049d00741483ae080445300045881a434c3a0005e25b3840024080092f0094a4801408310bb0000ec820412198400160811395001200809c08000c708002c501f4b9000c5ccb5000660ba174006e0802f8300096880760c48240086,
  0x8001a300c5d0806809a760001cc61fc800b00803565000908812408003d100870081c40800ddb592f28804cb948a0052a080116300466480820842d85000168809e04743400400803481003b6480300800251b1b37c80120800ce508a018805cbd9c5000520802e3901cf74803c03c44400202e7e0c0058091ca4001a0800b470029f080060805b3d017dac8060080079d2efff480900800641018a3c80060800a49004c18803a058fbc000ea75bb8000a0ab14a100000c80020800a3100a2b08022080045d080090500426d003208693802bc080644f00045083e40802e5b00814883c62736fc004a024b9800067a40a4001640f9b0001a0800f0700f314802ec8772000120800d8b005634803e08000ad0377c08024029108003408529f700003080380805aa3000ca0802a08040bd00100480284b1f2c009803233c001ebc02d0002a32a0f400107175dc0086,
  0xd99b0007408001cd0860d880d0080007f1825f8802c0801091312a70803413fb18009c17c19000440811b130020d8801e08001010102ec803c2c878c0096080c2e30071d88004080093502af60801a08046c90009f48046542760001a0800af100745c8076730d40000c335a78006c08002bd74385080320c0a7e300000480a6d307a00068080263b004e10801e3467740118081857d0028a480920c0f4001060800bdd29f1e480301a6fac047a08455bd00012080261b7f7c0010067434002a080015b02a4e0803c080cdfd0035e880c8080089b00e67880cc080010f014600813e08018a7004504816011991c00241860b4000e080018d048b608024087a209000028806c08002d708002f901474100040fda5800d2080341300069c801448080c00941443e4006208001bb107c80803408001af12c708800e080577700032c804c08006fb00f21c803c084ef4000e072cd00010,
  0x800cfb0350c48006080019108001bb06e479001807f998002c080321d004a20800c0811171003de8800408162c70000c080543efe980078c99858000208040610120a480102e386c001e04d5f8009801e5180078024b4800ee38214c0062080009508003a9043df9003421dc2002c408012bf024a0881ec08003a1024cc0826607839400a0080086900e78481620faad000f60820cd7000144800e0920c8003607ab7c0012080085f714f08802220dd44001a08008290046a0803408927cb00004880260800047080027725e20d00f00936d400300801e1711d37c805e04a9d0006c0803b9f003b88805c034fa000100af200006e08007731b2a1480060d5508009a08010210069848020090434005e112fc8000e08002694fea24808e0800f4f033db085e425548800060808d01000d4c8012080618b000538801c080014b00ac808134085d1ff000088809c08b76cb0000208028,
  0x816cc1000c788018023748002407ed80000831c93000060476ec009c0801e0100fc5c801810850c001606027000660800ce5001fd480b60800f310b340880060269e400467e90000050080004f03b4208016a1d78c007a0949c000cc080044902cf088070080079d001d88802a24608400740808d850016cc818008022bd05611480120e81480474080164f001b808210b397e0002808011f51049d08084045768009608005772c14ec803c05d624002a575cd000120802fdd000b0480021d8da8001c0800071946a10800c021f78002a0255cc000808006490c9d3c801008d80d7000084801814ddd4002a0800305008e50803c0735a8008a080019908005db01434d001e0801e2b04d868800c020550004e2fd6b4003c3f3fb4000c080028312bc34801a08d4f000940804d29000a388006b27d3c002c02a86c0028,
  0x800959a7d78c800e08426370000888028081c98d00028880200e9548008216b78c000e1cc28800a008055670007c8802c0442c00010080f04700642080320801f5101af44801e0800067155a80803a080025908008bd00608500140803899038e3480940805273000a8c819e080009505ad808024080061f005b6880180806dc3000228801209d08ab00000c801a0803b21016090800c080085908108880941899f000721f02b4067a08007f7008bd880640bbcb0002a43b30c003e080629b00b00080040803a1500a428801a08a322900001c80120802b6f0016a080780800aed002ab08048c2ee2000180ff310000608064f900025c806a083953b0000f08048247c80000208089b90128848022036348003262c48c002aa0b680020a02c6bc0010080686300522c8050dd09d4006a02ad08000608000e308001190176c5008c080006708001cd02ed9d014e080855d00631880e6080510d0004848130080d34b0003cc847a,
  0x8009a30018cc802c081082300041c80425e95a001c2083b3650004348190080153d09c12c800208014e302f3c8805e08128390017c4801412110c0040a138a400062f0538004208008f520d654814403f83404b80801d6908d59c805a0805c330297b8801008004070ad98880020802acd008a5c803a0800bc30072c080d4333da80018087132f000038802805c2c8000608020a10cd4c4802c0f18040004030b6400203fc4c400a008001a58003f4803c1b9b940008034c6400b403d4bc014a08001c94a0818808403d22000581b6450000608002f900a824801e474af8007e2e2cb40018080c655005ff480301fa88c004e080001108000e318e7010020080017f00bec08064089fbd5000048805008089450009988642377e1c000a080033b08005a7008dc10042081c24f00099c801886c24400181f3b0c000c6bf45400301162bc005a6407700006,
  0x1554f0000e054f44008a08000c7080035f0158e100a0080006d08001a5098ca1003208ba84005a4637d8010608099cd000c9c807464819c008a0809b930047c082f478d0d8001c0800511027de0802608005b301e35c801e0393c800a80b025800400823d3d000108801408ba94900002080160942c9f000024801a08001cd080039701d9c1005a1033e40016045ea000440802afb006658800a0800a130031ec803208211df0006e0805804893000180800277ca0200802606cc8c010c08002693adc1c80502d8a64005e083177d0000c0801e5edff4003c08008dd00edb480f808020c500583480040804879001764801208ebd99000030800c2ccc5800c611dd2c00120800751001f68802008009f5001bc8815606e804008a361048000a08087350093548012a6f770003e03c1fc001623afd80036199e54002a0800d2b04a80880360845c0b00024c808a118b480006,
  0x35908001812b4c80088080689f003c78828433c3d0010208004e19fa83480060800ddb62ae0082a008000e5070940800408523a30001f8801863370800380ffb78001c0801cb5005d60803c0800fe927d18880560806073002254808208001390123488024385470003c080024b02f1d88042080011b08001f706462d000e080358f011528801e0800f5b002d3480ee6396c000480b2d70022470f49800c00406b80258080003b041b88802e08000e518728480140800293c8ff148016032568006e080860900023c80fc04ad2c00fa080069d06c9c08018087338d000030801810632000607864e0001813fd7000260800241007c4c80120801297013400803c09be7801602cf538000c0800f2901cfb080c6a788fc006e3451e8000a080006d02987481b817ed14005e0806ee3000d6883421c149c00aa08035c3003850801e05d77c004c38c31c0006,
  0x2325c003c095492700000c8012350070003c02956800da0c5d7c005208000bf080024b03c0010072080075500372c80062a927000840801039002da8801a88e3a4005e0aff980014080013d06a79080520800b5d10d00480063c3fc0002603b9b4002808000d301317c80540800d4f7b36548066051ff000d803b880000808015bb035e10800a0801aa7000c24801a08244330011d8807c08000c7022110800212012400720804325000ab88010080c499000ac8819403bf00001c3aefd80044042f4000ee02a89403684281640214094d9dd00000c802009f78400060801e2b000aa0803001c4c00016b04924003c08002ab08003b3018aed002a022398002a080c38500017480c8080c68500023c8060044264002803e18400660800337037ff880324bf68c003c5a1a3c010c40671c0012083eaf5000570805a02f6dc00f2,
  0x80048139177880182fc1b8005e046c8c010e0986a00068080aee5008dd08096080026508004070169c500460800f4f009e8880025669d40018082e3030000c4802ea350d800420800469073f8c802c037f2402b60818a870006c084025305a400ea08015c50019088042080245f04f2b4800e0a8cb8004003118800aa080ab0b0003f4800acecd60000808030ef0651d0806c1d7f980070bdaa88005c08026150048e080480803a2b055250807203e59c0090860ecc001c198f0c012008014b12ddadc8060080005308005fb081f6d0032080014baf79f08024080026501218880be0856a9100003c81409a2694008a0802b3f00113881b002f198000c5e2a60050a0800b472ebcdc8046712440000604aafc000c080043f0db11480180800ddb16023c806865447c00f43800ac00080e036c009a080059507c77080bc1b9ae8002a080ac57005eac801c,
  0x8006cd0036e4800c093ad4004428a69c0028070fd400bc08000b508000e9016e2d00520804c8d008148808002b2c800160804e85007e3c80aa1869b8001c08001bb080034700c991009e08096d30004f480cc03e434037808018fd02cfec800c221cd4000645aec80034080398b050820800c0cabd800124ca96400541de83c00060800b5177e2f08018080f6cb0057c08024111c7800120804d27005c648036082407f0000d8802a3e17ec024e1bb768003a10ddfc0006080069d0d0b788038025768002e080166d001c5c811a10e0d8034408176e300149081d80800cbb0030c0804a0682c40010081950100012c8080a07f24005a088b3800d20800bcb97d03c8006080467b021a2880180aa874700000880640800977054bd08036089fc4003218efe000240802c0f05fb78800c08004ff16b7008094bdc2b80078080223100646880180325980008,
  0x800529112884803208046d501de58803c22a9000096080485500073c80280802d1f0b3d9c80200800a6302603c803a70da90006c0d38d801d00802f0b000658839c6bd8e0020207ccd40048080279b0044dc8074081844002a01e3b000120a1609d000014803c16bafc001c0800a750076ec8056080187100df1080600803ba7008ed08034031938000807979800040805323001170800808099c7003c80803a080026b01a8ec804a080017b08003c700a55900241011700064080b05300ade880f812bae8002238c1cc002495d93c0006023b20006c951f18006e0816bdf00095c81f0093ffc04dc080424300705480340800a8185dfdc800808020ed0024bc806008001f7956a44803c01b34402e608006070083b8802a08000ad031fd4802a08009ef4d62b0801226c25c003c080038f04647c8044103f4c0022080026b94b1388050080037710e718801e2ebafc001c,
  0x800b990013b480120800151011ba880aca61040003208000fb8a39bc80b2067ba80050059708006639bb840006045b00000c0a86189000008803a080017b01a784804e046ea8045c082872300006080a438499802fe045edc00f80800af30180a480160800cfb004bc080b0080008308000a7713861000a3d0a7c000e11833000d62f348400686fd71400120800377004b508018080042533c6a080580429300024113058000e372344001e0803a63028f30801201af54001e0800ed1282df08046080178d00c24c80a8080067900c57c80a2180002f18141083562ea4c4011208000c708000e5162b41014008001c14c76c0811a08005770b719c80e408022ed09e924802208027b9006f0080020b9504001008100c10001a4801e0806a7b0005a0814408008ad00c408801a080e951003ebc807867825c00220800061031e30805408d2fbf000018800c0804bdf000690819408000b36cc8a88076,
  0x81c445000ca4802e2151d8009623382c004e8c3fa001460808d0b006c2c802808002770118ec8062022dc000780801e13007e5082106e13b004780800ae74cd94081266d650c006e0801d4b008788804807f558000c08000ef080076d0117d1000a0a05a2700000c8020080bd7100082480820fd8480012080691700444c803807c8ac0016020aa8005a82a334008c0801795014014805e080035508283080180805c09000c60801e08006230172ec800e08004e101d488802808014330019f8805633116c008203a4b8003c0641700132086701900002480260829ce10009a0806601cbbc003a080554f0029a0805c081b72d0018b880761f388400f80380cc009a0800e27025ab8816e080018507f04484c20803347004968807e08074fb010b54802c214c0c000c0238fc00220827c1f0000d8802672f92c000a0802be7036c48801a08005fb02bcfc80520806d5d000a50804a,
  0x15f95c00460801237097ce080180a7af0003208000c105f504801208d0b80052023dcc000808029ed0059748048487fdc007ebb72d804e4080055d06d9208048021f9000200800b2900713080a8aadd00002a080021d0811cc8112063078016e080018500c9fc804a082b64b000158802408012b52209308018080095f57e9e0802a97a734004808002390a03cc80161ae8300018b952600042080066501457480600cdcbc00540801cf3002514808008005f302d484804e0802ff500426880400777480164473fb0020a0444c4015608008cb002150818471dac801700800a63022b2880160802db500858c80c00805d9500255c80140bfc10f0000048012080559701d2f0800a519f0c0048080f70f00069c806c0802ea5007524801401b8840058080008b0800295031ca50078080122b003c3c805408006473c0ad480920819f7f001ae0809003f1c00010140820000e,
  0x1744a400860564380112cb465400f00d086c01dc0800815451d148012080b1a900077880120800c410245cc80120801d41000cb0800413d0b8001e09e9dc000c08004cd0ea87c800608006c5080688809608119e9003b4c800e080df3d00220083f00801a2d004be080ca054ef401200803b3900108c805c17a3d40018115e94004c0479ac0024080186700524480720800a6f01ef6080d808000b548db9081d602c254001c083e5c000c033f54002a0253200056080188502a98c800c081dfa50009c4808408a690700005c803a08089b9004920807a0801c4b18d09c80427258d80048080050b2069a880641b4d100090080092325c3b080140805abb00053880120801e2b00d48480640532ec015c07e6e400c00800dab7fccec80320800ec301ed40800c08007c98be62880780801b2f055678803c0800a8172124080360af094000c037b2c00760401d00032,
  0xf2c68020e08279b50002048180097770700002480c6a25b200014080003b080018d0f4d090072080095f43031c80c40802b4b0070bc81c4083053b0000bc808a0801c8d025df08022080148d0022bc8054ae58ec007a08ff8b70000508028080003d080011b66d8c1001806e5b0004e082e2d30000cc801a08000d347cec080240818f9b002278804003ad88017c235c00013808008bfaef470810c09d8ddb00001880c208010850121fc8058046a64006208427ab000380800608e87350000348036061298000a9da7b4005a0864dc90000c080321fcdfc020a01e3e80064b72a0000844f8f78002a080340f011cac800e0801807001b38802e27390c005403c0fc02a208000df0aed4081a20809fa300030c802c1a56f400ae521708000a08082930009b480060806449000fd8804e08011c3036e1c80660800737039fc0806808691eb0001f080420827e1700029c80a0080908b000354801e080047f09a8f08006,
  0xa2cf9d0000148004080170f000b64801283194800020800871851b7c808a080163304f61080c6574d9c00360e77a8001041ce68007a26134c002e080004f080006703eb390066084e86f00003c800c0840bc5000204804405927c006c0801b9d04efc48046083f46f00004880020629bc008a08000e50800833011001008e08046f902e0a480661c97b800aa08134b7000b8481025fe24004a408070ed00131881a4080356f006370802a461284000a080340100ac0880660802737010fd4802408004ff004aac80fc08044ab000d5c808a0a894800905220a80014030fe0001c082792b00007880545a5e80002408005ab071a488054302490006cc49c98003c422c40001408013af264578802e0800925219e94800208030910268b8802ab01dac008a077dd0001808005bf0026e0808a08004eb0ab85c80c00384f40078080011901196c81e6216f1000220800acf0505bc8062,
  0x8653f50001408292080c9d9006b34805c0802f750004c4807218a700006a080774b00ed6c815c01ddb4001a03224000f035332000a05ee4e00074489a18003401a67000380805a770228a080541ac0f8000ac219e400e408056ad000384815e08019db043c608094329898000c3f55200066080a57700084c8096d16ce800607ad9780380080043f1085f88036aee0ec000c0274fc00660800c3101ec6880600c2888007e0803f3700965c801c080151100132c800c01f53c0006080006510464080cc0b2e480012083a2bb0002f4810e08001a500a7e88008b033a8000c2ae3c00012b9e484001c08096a100063c805008b24c0016080130703b9e880440803899004eb08060037970014e02a75c02d6080040f003c4880e00808365000358840608001a3012ccc805c08205ed0001cc8022080188f020c4080060800425ae29648050,
  0x8621bc004608029230530e880f2081002d000c048160080079d0333b480d202e3e000260870f8d000194801c07c16400cc0800f95061824810a0800527664c70802a0c17ec000a0986c8900001880300818197000168800e01a3b400908d28b40246cba3e0002a6e4d9c000a09f1080030080138b091de88008080170f0019e8813808061f10008988252555afc020408003ad00dc64801c0800bc3004b2480180802b5500fe1c802408006412366dc800e080017f02d920801c080b947000618806c092970000c08006830055c8800c01caa0002a0801c270887c48072080040911eb18801a021f94002e2fbea8008a080300d080ae4801404f15400ca08f778001e08230f900021c80e45dc114001e54f018000e080020903f17c81ba080299b007a8882d60812aaf001e3c8012abac68000e06298400060887af1000040802208015910213fc80020806f7d0091e8809c,
  0x8006a302041083a8080035900950081f0a5c42000067ea914000808030ef0043fc802430d0840060127e7401de085aaf70000c0800c080015d0153d88080076378002a08057ef01034c805e0f04f800960800b65007c14806c080139d30d0bc803e0800277072d88802208024f700c5c480560a7e4800540ff2000040080086900498080600f63c000e008029e30337008172b6175c00b0080047f09d76c829a1cf918004c08531df0002d080620dda1c00220ac6f8002ab54f7c0060080040900756c80080a06e400ac9d0ecc0020127de4000c100008908000a301cded004e2475c80094080052901491080260394e4000a0800e6b0019b0801e062c1c008417eecc008c0256ac003a50e0e0002a054dbc001205ab8800e603f25c00780e07bc011e080099b00b610810808087c50007e0805608001e7007d5c8060,
  0xd0a2004fe2b4ccc04b608003fb011098800a1265f4000808ae3d1000044804c9d3e3c000c080115900cd1480020833e0002a0803ad5007e7480280800071098844801e0800089080043f042001001808000b3080028703e311002408000e50218e88024821f40000c081daeb000be88020268148002e652b9c000c08001750157ec8042088410000e1224d400067774d800280803f5f005fb88084080ac37002490817608000bf01bc0480fa0800c73005a3081a008002330d70f0823e30033c011c0802ea502adf480be0800101080018505f6a10066088523100003c80b4161a84006224d9280006082e273000094803c0d1e6c000a0802cb30007b0815808007450f60a0806608001cd2402d48016077028001a0801fe700145c80240aee54004c0843b401b682006800140800ceb00e8408034a77fd8008a080a09d0090b480060823f80062c79934001208013910019f080c0,
  0x800287025634829e08038cf067458805c0800a610053e0809616a80c00880e9acc002a3905d001e008037ab012750806608007bb00912c804430299c00160801a87002a90801e21e1240032394f30002a097838500002c805e080035520bfe0800e0800a6700dfb481c208925f1000080802408db325000058802e0801a7b0041ac802c13140400344d20ec000e080739f000e008148081bc61000210801a080c0d90002fc80de8a2c800046080095f102e1c85729b0770002459de180052080538f001bb4804e05fa780018080091d0018a8803208311f300091480285000040036080098503721880a2080015d08003a90202ed00626b8a30004c080011b1092d880240802e5b00f0f080540807a11001cf880920807e41006734806407515c000c081610300015c80125101800020081a69f000a40807608000fb7dd0fc807804518c000208000a702f5a0805a08094690006148010037f7400b6,
  0xf516c00620801ad70025a082b00ddb80017c08742bd00002880943ef460001a080462702359c801c080017b00c69c80120296d000140800095022538802a0f64540060152fa40016080819d001608801e08000290800089900c55005a09454800680801e17005b8880545b510001b00393a000720800fe9476254811e08000b308000df3b5381000208036cd000544804c06b67c001a0805107002e108076bd1cec006608000bf01324880600407b800c033652801460816b1d00028c800608088d30001a0815418000133a8eb8801206cd740026038f18005a64aa8c003608001990800269020619041875097802242994b0001e17ab240018020d4c007c7085c40002080008317e0a88066081d70b00078480062d527000360bee04001c0800d8501a70c802a080062b048e58803008097d9000ac8804809ef28000c0419d00018080046901380080b6,
  0x1b96c01647d5a5400ca08019b501bc6080a27e8d54044c082db3900005c8012d24e20008202b23c0012081883300247880aa0cc78b70000048028080010d080015d080c050110083911300006480120800e7d01375080a00810ec1000750802c3f344800060a4b04003c0809e9500d894804008053f3000b4c8008080463d02501c80be83e668000c06bc70002610340c001c08016bd0bbd4c808408008337a4b1c802025b31c003008013450088f48246041738044a080015d022394803a08041cb00039080380a16e0000a080048b08004a3008acd003608016f909be20806e04a0cc012c05946400042379fc0008079a54003408024050007a4804e1d6cd0000c08177dd0028f8802aa0cfa4004294fb6000724f9e24025201f00800960242f4000e08310e10002f0805808104ed003660806e080432503d52c80a00eccac001e05cf580072,
  0x8306b30006008042080ddbf000384803008031c70306848038080628d0003c4801e0801cf30009508018080e58b00074080342d65b80044082661b000ef080480801a511a19408058101eb0002a0931d4002c0d8b3c0042100002fb6e9a0800a839c94002a44eed8003e08000b30592ac8082c2956800141f62d000104f64100020080082911f09080520802653000b94821008732e5000024835408029a709bfc480d80804285000474800e05b5c8008811ff58004a04046c0036080074f0032f88018080163d000f0880580800251033108802608014b1257ad48048d0f44400540b422c0072081bcf50000e08048070fd0000c0800503080052f007f89002a0803ba706653c801e36150800401abe48001417d200001608007b51d4ffc801e08356b900007880ae7c0944001406b9840042654d70003027c830002a080affd0001cc800c053d340064,
  0x80024b00c678802090e5a8005a08ce340028080c347000f8480264da368004c083555b000120800c027df80018109a880018080009d038238802c08003130080908006046c9c000ace019000367fe0fc004808003713f993c81220542b0001208004c10700fc807e4a375000661cd6bc01720800c8907b66080500806607002440815c452d08048a100001751cc3c805c08053b900f574802e080786d004da0802412bef8007408008dd0043d08004080972b009348808608357ef0001ac802208017950018788042080083f001fd4800c1a75ac0008bc6c5c000a21a968001e080b04100c03c801e08007eb0bcfa080cc14a228002a0297cc001410294c002208072a3000468802c50e190002e080a0db002f34805608043af003bc880060800259462314807208029f3000d58807ca0908001580bee700132080ba17008024871826f754001e,
  0x801d1b001a1080380800a7b44f7a080d0080a8550009c080180800ad911e0b080960807c07007fd480120800da3004ec0800e23caac000a043b30006808000c5020740842a1fc0ec04c208003474fec1880022005f4001c0bef740038079984000c080397d034454801e080327b000a78806c0801a7d00289080480bef00003a08009c7004dac801820124c009e080010d080010f01ac21003002c8c0001008002cf04f3e080060803d6f0003fc805008001a58eebe480180bad94003004096400780804c150007b48048100001384136c803c38369c000a06a5a80036080010d08001fd022bcd00360800f0b00138080386aa2d000221aa7a4002a2c7258001e08095ad0095dc833c0800be1002e5c803e0800ceb027de88522080ae050008bc80240800c310075ac812c080042500a9e4800a085d5210000908026080976f0068a4802842369c002a0802065008b20805408012fd00dd288002048ddc0016,
  0x800757007c2080381e2c30003607872401ae9e2698001a0800a3900b6ec80229c48900060080156701fbf080c81fc76000160803ec3005fdc803c080063d00288c803609fe10008009671000fc9fc898023a60875c01800f442c00060af13800042edaf000028274a4009408003970386dc8018040fa40066080637d0006a8804a081557d0017bc817808015830024e48006080134f002328808001c478017408000bf077a10805a0813f610004c4800a080017b1c1da8800c0800d692c9eb0800c08040610281e880540802c77043c5080200d6510004617378402be080083f004f0881220ea46400fa0e64f0003808037a90457a0808e08003f5007b0c81220800971d32ac080c008002a1093040802e08332bd00009c807408000490a426c8054086196700028481aa08018fd20e000801202f4140034083a991000144803c0cfffc005008217030000748046,
  0x102814004208002a5010df8806c699fa000160813e01000144804a08010a3005860800c0805a4d00345880123ece640016080005908002e70503e900120801d2101380c80de551ce802520810763001efc801a4ca90004fe089434002a0801feb012890805a08003df030fd4802808000950f0e4c804808006113231cc8002d30aa8001e0800f29002e1c806408207f500035480680589cc00847c883c001608008e10b2470803c0816f0f0000a880480adf5800240800a611e29408078080004f080006d07bed1000821e140005208000b502a3b4800e080085d002b008030080abdd002aa080880880500372080152524c8f480d408003cb01fe7480120800097080026b0ca8a10036080b7c10019ac809a38c1c000381048d0001c08000c70acab880120c60fc000ca065fc0044087c1c00280763a40050080059906782c81681aa824034008024af02550c80061d1018005008162a90002688004,
  0x8022ed0006f0801a0801efd000eec801608001398e96508006082f54f00081c8090c56ea4023c029a1c007c0803e57024894805008000a70224ec811208001e7007d10819a08008bf002a7480161f1f70006c84ef28009e20a47c001601de50003001a130000e01d4440244345e4c0230083b32300037c801e08044db001d30802837e8a00006084215700003c803c6d241400080826b85000364802804ffa400544d96c400440800bfb0086ec802a08006c50228b8803429ae70000e0800aa900155c800c08004070053d48022080cdc1000d6880140e465000c43d45c8005001c7c800ca9b2a0402c463ecdc002c7d159c001e0298a8002401fc7002c40807151004e0881f8080175d1789b881cc2eaac0004e026b74000e86ef18002e0800a1372a1dc8018080049314f5bc8014755c2c003a0800fad1089608092,
  0x642b3c0112058b48001a0812db700013c802e08004a305c14880180817fa50002e8800e054b24003408024c50016bc8054188a2400500800f9500253c801e08210f100061080600804be9002cb080480801d7b00ac0080c40801d8903bdd880240f41100194085c08900024880c004616804f6080072703915c802c0868f4004608003f111bd88801a080006d0623cc801608002a5006618806c080001d08001750f07810020108a4001fc0800b7b9b27888036073d4c00360831f87000510800208015c509ecb4802203e7480026081dbbd000214802a0a3808004c080729b007530812c0800047034e188036081ae510000cc802612b0e000b208001b7542964818815baac004608028f7000c6080ce0802197002f8c82700800a6318ccf480de026ff80024080e2750042e080400802185113b2080866f986c00280808a2300027c8020080010d47ac5c80be0800a31001ab88018094646100001880122af1bc00a2,
  0x16caec003002fda400fa08005ab00d968807487e68000300803c970259a0802a13fd3c0010059ed40002080285b009068807002bde8002c083cf950002b0811e03dd9405be0804705002ad8803008008f9004db880260805387000f8c807201f988001e08002d7017fe4800412e9ac003e08008e91c04f88028c04ab8005a08003a10a008c804802214c004208000958a51f081100342100124080685d023e68803205278c000c2922d4003a04fff8008cda2f6000ca04f5fc0062690ec80006081e7510002d48040082494f000324804e080018d0104a08002434294002e07c8000038061f7000220ab6ab300000c802a01bcd80294080008308002930a58710624080023b084ca880440e1500001808002f9008fb0800a08005f30a2a2c80260800da3009490803a51cad40018080022d054d74808c08000bf080010d122a4d0018cc943c0024,
  0xbcb47c0024087c52b000024804a080002f1281b080040803605000858801e2ea9f4007408032290029bc807e053df8024c35ca7001d20202d4021e05eb5000180800115080015b014a21000a950d9c00240800527853eb480020805897009f80803a026a84002608001bb00b6c08018083d471000250800c059f480024a537f000a2080acbd0012bc800644546000400a7a60000608001eb61157480780800a3d0a568480cc08000c707a49c802a0802a6b0a01588054276930001808000ad01fb60824608008bd00537c806e08020a104b598803616f934001008005c900689481f2060cd804ee3781f40010549354005a080003b06f888803208002f52b3e64801c080012541523c800e08000bf071420800608078070037fc8040116844005002b33c00063107c8000409492000421a427c0056201cb0008805136001b8555550005a,
  0x81d36b00074c802a08062dd0035f88054080013d080017504e401000a087ffab000054807e57ec1000184f35c00162096e040206080355100c2b084440863299000038803402bb0000061a12c4001208388af000090802a022e8400184e71340032080123724d978806c14147000be345e3400920802e930736f080222185ec00780421d4006e9b2160004608009ad004bfc814a0802f05030cc0802008000bf08003a1079701000a3aee4c002c03592c003c0801fff065dac800c0808bd90001cc80dc13cfa400680801dd7031dec802808020330b6a54802c079754014e8786280078080c0470068b8802a02d0fc017c080551b01195c8028069f24008002601401ea1040b80104080010f080028700d6f100060254ec0036080bd9d001118803c08031450593208148054330004e0800fa3005454816a080067f02c7e0811808012530073508008080ae8f000e20800a,
  0x8006d90169a8802832ba88000608004630b32a4800c0d56b400500db97400580f2e2c0062080003508000d30da4b1001808000c7d20ee0801c081a7d700034880c2080170f0017b481b608002ab1b7d9883f0aa3278000c081dae9000380803408016db0094c8806c080094d0084c0801a56560c005e04e2d0000651d5e40024c35f1c00aece916000780800851b9b410c0180800b57096180806c11947800180808021014b9880ea01c344000208003cb0173e0803a080bf390072cc802a0dab38000c0786c0000cc8afa8001492d580005e01ad8400064d3b38000822020800280a9878007808013df0016c880841498200072d7e854000c088f19100003c801225dc40007a9877f40046080122b1dc040803e0c035c004804015c0004080e0170005f48006176460001e08089390086ac810408035090010dc8030,
  0x8010c10063c08006080124700dee48018080025906042c80127f79a000060805e690012e480ae2eeaf8001e087445300006c803c08086a7008ff4803c08a924001a08048cd006988803c08101870039a081140f012801c20801f99062ec48046081e9a90000a8802c15281001ec08017f5098fa8800c4e04a0002e086ec4b00011480900801a690026dc806608009235ba058803808030d702fa588180186ae80028083e77d00028880360800a7f04134c806e621110000a080d48300522c800e080050b0070a08024080ba2b001e88805a08054610168ac80403b8b9c00604af69400b405b08c013a044d9800ca236e2c01e003240c03d208079f30003f080420807fcf000c54801e025770000208024f500071c801208003c700d80880840801ba704ef20816208000ad04322c8076080009508001190522910024080ae6b002178800214d55c00460e5218006e08016f7001e14801c2c172c0056,
  0x80142100308080a00a68c00036b481b400480800cb30034a48062029480003a19a0dc00301994f4002a0800fa3034788804e080384700c72c8036050010021827f0a000a6080029300863481dc080026b07dbf4802a0800347006f58803a01d2a4006c080298f0dd64c832a082761d0002e88150080ff85000318801e0808cf301391480c80884e40024147b840012080148d00b050800a08044c90009e4806608031c700d89080a4145018006c08001af01cc708016106f8c0026080875b000568802e0800161373a9480020800e57007198806608000c504297c80e4080472300076c805408392d50005bc811e637e0000d43a0418000a8aa4f4000208b8a6b000040806c08033fd0004b8802a03241400060802051091118806c082857100007080460807beb0014ac800c08004bd0088a4803e110e3001d408009ef0344688264080050304afe0830a5e71e4002608008e92e49c08100,
  0x8005cb026048802a0800f1700333481c80e9c74000408002d7028d6480440800a9f008da4802265df90009296fba406f40801e711a106c800c0817a59001c44800c080028306bf7c80120e5710004404206800460801fa50175d48032b368e800660801ebb172fcc800a08003a900772880626276f4003408045af00c384800c35b224001e08068590003a8804e080007f08001cf0a409500327c1ba8001e23e544002e080243d01bd2080063572dc000e0e1b3800040e6a30000608005110117b4803c08002655e3e6c80240927b401460801a351ac8b881446abf10001c80080800de080044317967c801a0814503001a1880e818dae80254215ff0025e01ccfc0222082ea51000050802808003ad03246080081625f00064080187100376880380f078800220803e090193bc801a10000251440a080402a21600006042a44001e0800805028f08802c,
  0x54c04001e0800c6d02af58812c03a520011204664401620802f4500feb881ee080a463006fec81f211a1e8014e0801e0b003ec4805408003712c1edc800c080064d00738c8020081da0700151c800c080169f1156048054080abb900039480160805e85000870806e0800bb9012c6480780855bb50002e48016080013902467880200800a81009698806497e5d000380862ebb000280803a12bd8400480904dd100003c8062080090500ed68807c08016071d784080660800e7d4a2d1c8008dab4ec054408082850076d4824878176c009c05ca9400900804f4900098c80cc080032911938c80100d3e8400180831bfd000084802001c8a4001208028bd0012b880220805a0d0004d480c820af14001c0f35340054080a1290093fc803006e43c0026080074f002968800a01a69400660800c736aa44880020a952c0040032e2c000601e3d8001e717c9c001208000ef037cc88008,
  0x235f20004e08009a9001e24806e0801d4b0084888048080404300071880400803fbf0005e881ce080030500da3480e6080d50b000190837008003e502c0108084077fe800d81a4fd800ec08325db0001c0802e0445d4005a080001d0a87508012081c0e10015fc804a080004710760880520b1a740026080011b08002650262e9008a0b426c001808010e70c67ac80a80803fd301e28c804c08393dd0006848074114efc01180830ac024c0801f01027b1c80b40806c31000444805a0e09100032233e0400c6080043f04cae0800c0802d0705ae78801e0229cc00c008063e90008bc805a042b6800180804a57007f88800608438f10000948226080aabf0012f0802c0803a1303750880042b2030003c30ed48000c080f563000120807e08002e702a51c801e077ad8005c08001a528bcb080060821c2b00022c803c0f239c004004784400266df060001c12b0b8005a08007ed0134dc8020,
  0x8001511af964803008004d50035c480860800191016df88012080808f017674804008234370010d4801e08ace7f0000a8801e03b994014008032b7002ac4826a080010f039dd880123a901c00460b68c800cc0802dc7015d20809c0c68b8021608031f70007a48030070a3402a00a9adc001808e0ca7000024803e08002dd11cbf0805a702ca4001617db70008a08001371f33bc806608000bf38a5d080020814699000ebc803608000f108002870691c10066080585d0063c480180800fd10033bc805a0da63000f6085e5190002bc80722a0ac0002801f6b002a614f814002a61e5700068cd408000064b90040018080a44d00182c8048bad574001801f19c022208001eb05974080b40eec2800900809d27005908801c080014b08005ab011b81009808927000101cc9b000c8485260000a20ef2c000c0800e716b418c8002084cb3d00007080100800841004a108018,
  0x850954001c7033d4002c0a432c0004080229100c1a4801808a995100008480080801421225a4c802208016090037988026022c3c003a080059500a488800808004431b9098800401ebd00174081d9650003d8803c08099e5000930800626b52400680801591002b54801e0800b0303df288090080060d00d3a88034080259d005550801808035ef0081c0809c08011d70354a880360802f410054b480b035357c00f4080bbcf00aa34802614df5800581daee8002a40d4b400240802c5901a2a4801a0802da9009e088040080139101db08802a0802417007a1c81b80343dc0558d2b764013808030a9005e24802804815c004408036610042dc80100802a6d01380c80300a5222100000c8006024fc000061e7cbc00d80800d1373080c803e0801e0b03e4c8806486c6400024867228002401e030004a08000830ac4ec80181e758c003c91d564003a08001c902ee00801e,
  0x34a58000ae02dbdc013a080a69100067080223a509c004209e298003c08004690054f0801808000892d0540801408028030a78188006b602dc00100808fe100c5c480121b1c080008089b4cd00002883f6085aef90000948022080bc830044288018080031308006230084d9001a08005db0033648034082d9d9000924800c0807c31005184804208003b302442080067f1b44004427fe9c00280801e89029214803268a568003c08002410193608006084dc405d60800cb91d3f7880fc080025902c3b0802e08005111293b4800e080427d000ae8804c0800b93010fe080480813a81001110800c0805aef00058880300801073014058801401ed90001c115c38004e08001d30de32480502c16bc009a1496580066080089f0253bc80ce08041f3011c60803004e100004205d26c004e283960019034c2c00030038220076458d948000601da1400160974a0003e,
  0x80003b0738fc802a0800f1700666080020802773001ba4801803c3040010080531d002cf4800e08003c707619080103e73f0000e04a2e4000a078360014a06c7d4006608017c900fb4081ca0801f0d00073c80040800abd0093cc80060808dd90082088032762944004008107950000e480500803d370004b4802a080ac15000c40807256ef94006008008a5006b8480760800f5b01d670800c080b14d0097c8802608013ff1703b4812408027d1002574843e080b00500016880c02fd5b800260804d8d0332d480ae08004191026a0802405589800368b81f400400801e13006abc805608000d302380080ee0808e8d00258c80f80b6224001608003b902efc88026081a0f30002448066080043f046ed0803a080229d0007bc8110019f0400520800bc3af7d488024080037301077080500284b00094020718016408025bd0102a0824c080434f007b6882a408007450f8d008074080176319d1f8803c03d8200010,
  0x8021c100573880460a93d4100000c80140803f670021648028080079f00492c8014080006b2647cc8016080000d080001d7233f100120800d4f41fff4809608005db0116408066207d44008c6dbcbc028e08008ad006ac0804263d4cc0414086f25d0000a48036340c5800100800ffd07855880181dd4c800660e61cc006c080566b0021cc80480815faf0005dc8080080994100e554803622e4b800580847f2f00007880120864b79000084805402115c00120be84800120804ffd00f354803608001bb0095288056142cb4005e0d5c600030103740008c03dd380046081d07700012c81da08003b300484881d00812f9b003718800a0224640032080013308001cd115791005435c4c800b2299154001815be14003208001bb009b30800408000470d5fa88060080181300118880e6081736b0001ac824a080003d6c7b1880023b8ff4004e092bbb500002880706a30080110b66f38015a,
  0xdeb1000240803ed7020b08802605b21c002e0801d9900ccc08036261b4c02044ed9d4027862db6c00460800dfd027510822e080709100149481aa080040f0329a0801a1ef80c00180deb24000608b79000c038ac5000245d36e8002e0800455245304802c08838cd00004480060800ad900299880105a92b8003605ed0400322b64180010080008b080013905a709003c0b81a00062d1b87c000608002c59de29080300a4cb00088024de00066a78cbc000c08b107900005480200bb9a35000004806a0802fed08950884760803d9700d1fc800a08029c3066c18800808005170dfa98806c1de880019c1cf54800c80800985034af88064081614700177080aa08008db006824800c2e360400846c503c014408049df005b64801608001a5009c18802a0c036c0024417654001e1d2e9000480800c950f2ee08026997e640096,
  0x80003d0800049562201000e45986c000608318a9000398804e080057700adcc80460824c1f000150804a0f4e64017803b5d40020b27974001208027d1000878802e026fc40038080290500071c8036082e2f100011083ac032d1800c6080b4dd00768c800c0d446c002c080052700c6dc80160ec8b000080818da500220080480801d39007490804e0808c390037ac804608245390001f8803808057d301d8b8800a087301500015c8006081f3130004388008065fc8000a9e817c00a20801cf9083a90808008098cf001850836011443001240a8a6800240809917003c008002023084004e0800061080010f046d210154080610900142880da3810ac000c08026290036c480940800aa908c52c8032373be0000c75b72800e4080019101e680803408013ed261fd8807209f99c00ba08000c7080018d02724100de0802d9d042eac803803377c005a082b0730001608054844be800b2085c8cf00003c8012,
  0x82236f0000788012084868300024c80365aacc8002a080017b080095900b28d00140820efd00088c803a080003d08fbc8806e972a9c05560b43f0001a08b1ac300005c80040801d230158dc800208001cd822490801808003df080051700998100040fece8003606d3ec00a806f75c00140800e7d00ae4c803c52fe7c00d220e47801e0080106900abb880b808019490235f880900834063000198801a0826cef00005c801c0800445004f448030082cc210003fc805c08320f30000f48030b187bc0018080070902594c800408055c90004d4802a08059db0152e880481a70d8008c0849a3b0000d0807e08016d3002dbc8036080ddcb0004b8806a08323c30007ec85ca08030c701b6c0807a04bafc0058080187d00db9c806e080618b0008c0806c0800ffb001c28804260c6f4000a088a7df00009080622465d400e8080049d13008c8198036a8c003e0802d61000ad080460801c2d009cb4801a08121cd000d70801c0923cef000018800c,
  0xf55580012081279f0001f48036157b98009608060230003dc818c0812cdf00132481ea48daa000d2174bac004a0802b3f0248988030080654d002978808808001e700b898800e086d68b00004c800a29dc78000c080014b08004cf0163b1003808003ad08005ad00578100042ee1c80018080016f0800527016ae900a40dd000003008046c7008f2080700801e4d010d40809603a8e4024e05021802be7698740090080130d0456ac800402304c00140acd74002e111030003c080089f2591b880f0080179b005bf8804808006d30044e8802c0803cc7015bb0800a3b241c00060800e870af5f081980b85c0003c0801639003b28801ecc4a0400680fc2e4000a080010108001a501f7590062c6776c001c08000d308001b101a10d0050081f8ef0012f482b201c0a8000c080cdd3000eb0803c08057b50005c8800403de30007e145b54007808003d702187c801808006070072cc804e0801f4b0062588030,
  0x173f2000cc22466800960c5b3c001808079d901055c80c6082a3c70000a0815649228c0142080095513fd10804208008ad00ea9c801e08008594fffb0802a08776990000e4801a25a348001061c428000e180674001808043330005ec80ba0ff33801140826f4b0002e08006080541300035c800a080051512f8408066131c4c00920801115037990807008001c9042630809ed9609401180857efb0000fc82ac024d5c0048080018501d97c8060081872100012c8008080a2f700023c805e08026290443d080120643d400da6af988018a080032b024654815204880000ca080770500a38c808c07cef4001e080361100072880ba0835cd100038c800a080035f006b10802c19a0f8003008026b3052cd88028030d68006eb3699c0004080029300d43480506ca6dc000a0800bb71999b0800808450d10003e0801c080004908003e50eecc900260a4c8c00420910e800a8,
  0x475b5000a83aff00003a15336c007883e104005a4c5e28000e0801c09006ca48030087ebc00240804c5700040480360801a05009f588034941370003293c994000616436000340800dbd00f2b88008083a97f0002a8806608043570390f4806c0800067080016f03244d0046080083f052008808001c528016c0803f5f01f3e084ec080162501d4a8801e080002b062604801a1836f8003c0802975089660801042dc8000082eb950000c0802b8d009e78801808415d9000098802a9b224c01120235b002403c3ed000183864000086080085d3e561c800a0800ddb007860802c068408000a0800685501594802608009f7001ce8804802c398001c080107312eee0801209675a300000c800ea431e0001e0fb4440030b2cb2c005a0801a1106c4d0807205b534000a2afca8001803913803a480e3a0014e0a9713900000c8032,
  0xd6565400300800b990872c4802a08004fd003b588014020dd0008808150a7000d208020080788b00542080de080025106659c813e0acd680738080023b5c564880d20e4214000c08042d3005bac801c1006bc002a0801c8d00813080120800b2d1d09ac801209c828001408004b1062a40804008192130006c08048080673701c83080600801d4100d11080180800c9d5483408060080028d5a8700802c080019101fd78802224195c000c080008b05dbc480aa0800ef9008ea880fc207d0000e808236ed000e70804a07612c00160806b0500e790803c092568002a026a3c005608016f7003c68800a08003351dab1c80aa0994c290000108130080922f002c7080141e8618001c20fc100014589dc80070036d3805e803949801e608001010c939c80200800e4b0481c480480801223017e9c807883eff400040245940078780f0c007a0800ad9605180800408000bf08002d70a80d90014,
  0x80071f05716c802e080093548bf408104110d5800060801a1700f154803408244bb0003b482ba08000e53620908190ad83b000c808008e98679a082804cde200120278fa00032080343700282480040801ab9004cbc80021466f0007c062ec8007a30c5b4000a100004308000950595b100320803325054ca4804e0fa310003c0800b8d79bdb880c00805c7d005bb88040080044342a398800e0f186400360827e4b0009d0801c17a6d800305954880014080aa39000350809a080464300107480380811ccb0001c48070080f1e70008ac800c08068630010bc812c0b4e04003208023d50091e8824c08001c9178cc0830604b7ac03e20864105000270805008022ed0566f080420892bd30000ac80580ae17400123156780008085538000c20fad0000a024dec0014080732100620c80be0931980020a7478800700a95780018080031d0a4a788066080d8910003fc8018,
  0x25a6400021713580004081719d000390802c8abe2800422b5ff400040800059080082703a9d5003c28ca4c00481d6d0c0062707200001e08002a1064274805e0806c7d001698804e080250100ff3c8036080001d080010f2d90010054203c8800385a5a0800640aff20000e085f0ed00002c8034ae702c001ecb84a0008a080aac500039c801a0800107080052f029969009a041bd400380805cc3000c648082084dfa700027080080800a13a800a08030348500015408007f70180d8850c3a0dc000162952b4001e0ca03800ae08051a10054cc810e0802d1d002be0806e39fa4c006001aeac00720387e000340804021051f18801e0800ed500639c802a0800b3f1a5a28806030f438002008000fbbface880961cf624002a0c185800f6278494000ab7f528000202df14000c0802615000b4480a6080011b01a100802c0800c5b0207f88006,
  0x38b51c011a0800eed029de8802a0800c730344248088081c4fb0001a4800c08015f700600c800c080079d0039fc80ba080095f9531c0819208051df003fcc8032539018008a080032929e1a480120807381000b00804601f5840032036c5000828ae2d401a012353c004608004c16d49408056082ecb50001cc807c0802fc301ca6482362050d00004331c98004a08009f5024b74803441a12c001e01a6d00048cd6020008c64f82800100805c77000d08801809829ab00001880d4b7ba500060080100f5aacd080c6082808500040c800a57d59000020806d7b00157c80124dd72800e80d6998006c08001b11034a08060082ae11000ba080f8758f3000520800853033c6c801208003c70978a88024080bf5d004fe080c80837b670000708028080335b06e580801401d8e80040600e88056c05780000040800191044508800e0800b5d0019cc802a0762c80166,
  0xc084f0003204fff4004608005bf0045c080382443d0000a08042f10064bc807e1000c73001a4080262f5d7400a253a430002803cd20005008000a308000e976a0c103220820b5d0008948012080214901cbd8804a25df9c00100f4a4c001e080b4650016f8805a091f10500003c8008080006d06363480101a316c000e080264b0007e880364e6fd4017208d6e83000018835008001b702406880460e4f84004a0800a6f002d5880c40ee11000ea0810b5f0015fcc04208071f5000ca8808c080694900262080046591480014051c10000608e2bbb00006480120802a4f08230080340800c89010ab8802c08039a101394080a6cb3e8c001408002e70082dc809a0802db30090a880240800cc7008d9080200800f470c69b080700e94f00114080201b099b88822408000650800137064f41003688c03c005209d1d001d00800859021830802206194400b6080045d73eca08078080490d022fd080ba,
  0x80065b0023dc802a8156d0000208005d100d4fc80420800233080026b062189001c37cbf0003e0806179000884804e08010030186e88010080103d002388803801f38800480cf218004203227c003c5cd6ec004808000a70547cc803c080e42b007634801e0800509018a8880044c965000aa080028700d54c805e082d9530002a080fc08018c1058cc880c008002b3080051700db19051c080f18d005eb0802c0812b6b0004a880303bece800420805f77005e7c80540830f8f00005c80300373ac001c080c24b000bc4802a0800de552eea0811a1f0e2402120b5100d0000088028877c08005c080066502810080180c239000180412a0006c0803b4506443880780800fad0067e8806408073e5000e108008080020900b200801808006070e9090801c083ce80018081129900394880380800bcb0013d880b208000a35882648020080026505f0b485f408032f3096c7c801008002775a1b6c80185c343c003001e66c0006,
  0x8035b700b3f4806e08005db024650805a021d9c022e6191000190080de2900036080480800139033ed0801a13955c0046080b6a5001d10800c08017630b5ea8800602964c005035eeec005a080444b00062882140800b7b00717080f80800c3100310082fa08002a1506dec802808c501d00003c8002080014b01fb88804c132c60002a08010bb00d9bc8036023e20007e08008bda94a0c80900800b992ebbc48018080076d135054814c4647f400544f5df4008a083226f000340804606f72c0048164664009208001c1872f8081ba0800611002934802008011ab0188b48004080103900207c8068020194003404b3cc004209733800bc0800f7f008d70801034bbd000140b5a19f00000880640801cb700498080ae08004935f83bc801a082fecf000130855006fe700018117d200056080aceb00070480a008003d10599f4803008051b90003548020190e940054683c440034,
  0x72a48c000a0800fef004fc88060080004f08005ab0462d9001a14dbbc003a0225f0006e080a4ed004ef4802a08028610b6fe080400800aa90089a081b8100fd0008e0256d402124424b00118061f80005c0802ff500ea688006080386f00130c800c04fa74005e0dccc8005a0b50bc00ba59cf40000e4c478c013c080016f39e9dc80f008004b1214ecc803608010fd02d3608120b420a0000208002cf0056248024080682d000604800421e484002c19ce6400280804109001104806804acfc002a03b180007805a6b00310da4ed00194100438001c2e8510000c080016f058f68801408053db0006b0802a080183b0579ac80a008aad01000084810208017b300df68801e0837f030003b4828a04e6b8001e0800e3b425aec801c080089b029f04802a080bc770007e080440c1fe8006408055fd0020d08048091a40000201ab4c0028,
  0x80075504dcd882560800e4b01601480fc137d24002ad4b500000c0801e4900c168803819eb78001c067a40001e78c1a400740800a3122192c801e068c20005a30e66c0058021a44002601f310011a07fb0400120dad6800a8080a7d700ac18803408009e30841208072b6d06c0038081e9c7001004804e3a8910000a05dc9c005a50140801042a63a0002e1d0cac00740800d5500652c803a080020b3bcb3880de08022a313662c828a10ff18012685d12c00184e9c2c00c009c7ddf00001480282014440086080279d00148081e6080044f03733480040800139168d4480ae080038f00b370803c02eb78003c0e6160000608007c300b85c8030081fca300015c802a080227f0c9960804401cce8002e0202140086bfe43000280800649005b208048034230006860000026f8438c12408000c7012e588296,
  0x3706f000ae211fb4004cd629840026080118d01c31080600856249000170800408001c108001d304ffc900b608398e70005ec803c080035500c5248012028e200030081a8f7001b80800a08000a708006df02b765003229d128006c751630005e073be40048505c74000608001f30a7328800815c1280028080411101b3a8801eb42c3400d81fc2540108070cbc062c88dec4002e317f580024080036d15f180802008000ad08005c903a04100fc14abf80042081b18d0010f480b408012af000dfc801e0800ae5669fe080280800493008f70806280d5fc000408015bb009e948062080038f0454c0808e17157c00060e33e8000e08019db003d348030082277d0009c480120800469019108800604f834006a1bd57800ae04cbfc015208000e30291c8800c0a2980007c080298700079880e6094bf7b0000348106080013900ed3082762da014009e0805beb009a188048,
  0xba3f700078086c1090000e080100802635009c00806008000650819c0802a08006ad03908480ce0ad690004847284000160800175080044f021ccd00a20802c0901fe90806c01d118003e080006108001d314068d0046080098f1415d0810e08020c5026d6c814604d648023208020fb0060fc801a1d3830004066e190003008003d7295d1080f813e2e0026e080037100a62c80082ed0d400840802e85028b0480123a038800700802485000618804a0834d090000d480f608002a512810880f40800199184e008008080052920d070802a09bde7700001c8028080788b007fec807e08007cd176010802a080508300069c80080807a0f01039c80347140fc006602c5080054081bacf0005708014231e08008208052430011dc814c2885fc0550200000542df448030097d9d900000c808603e740003c1845f80078081a2c90000e880640803299011250801e080517100104480506ff7c4001e0800419080062b005a590084,
  0x81e757000160801c08006d9016d58801e1750ec009e080122b343550804005a3f000b4080044f08004630067c9004208005ab00ae9c803c08000ad0231cc80200800481232d9c803c0801cb5010abc806a08132af00144081dc08729802d608132a1000104800a08000c706cc78804e0800fef28cc8c80c02bfaac009e080a2890010308064051c780036553fec003c080038b00795c808a080009d01a1308212041a8c00309bd76c01320807e79001778801c987690001e72c9fc0006080028703df38801a0801e0b0056fc801c0868c47000114807a0801a11005558800a080b3cb0007ec804a6d5bc0001608008331765ec808c080010d08002090185ed0030025c0c007008002570925a4801401afa400ca3a3c80013406ebb801ea080139f0610bc80fe101138011201a79c0188080075799f5d4805442553c000a0812725000a388018080690d000b88805a02b6d4000c731bbc0026,
  0x4d2da80016022f2c003208002a5021508802a08005f308006d3002add00241a25340012668b48009a1c52f4025408098f50008e4806601be9000580800751005340802007648000c00809000070080010f02a9608006083899f0000b4803c08017b30a62fc800c38190c008a08e17000bc912b0800f0080028300df8881ae08012b303330c800c1eef4c000e5b96480004342780003e08001cf023dd4803a089c42b0000308006a2dcec0006041988003e0804eb5000d248034dc08b4008a05088001e206367c030c26e43c036606fd2800100813b2b000618803c08002dda39bc0807aa375fc001eaae0f0003a790d4c00080803cdd02da4c803410000e511ebe480620cf22000f436e418001e080308502757c802a08000fb030be8801408015cd00afc08058080035900723080660801a3f008bd480240ebe24000e,
  0x8050fb00ab8080340801c27012f4880087f2898000a3c9384002a0800713ca90e0806806bd70004c08014bd001ab88054de00f0006e0ed4ac005a022000001e08055fd0049cc804e3c2b880580053c280302080739300454c80820259e0007229cb5c00300b6fac0038695e3c0010098abbb000024801a7604080046075c2400720e770800080800593099238802e0800a9362f9048002080199300ac5880548611d0002e03c3fc000208001b704d0908058080055d01ab80800e080079f035cbc804208000ad0915a0803a08005290a7334801a0ee35800220585240006112278001808004a955b738806e080078b02c20c844265680800180802b8d001a88801e08000470c1a7c807a080353b00aa18803c1bfc80001209acdc004608000d3063b708024529638000e04fe4c003c08003552de014808a0803d1b000460803c,
  0x153acc008e01bfa8004408001bb01ee00808e2e0eb4000c0800c2f004e3c800237bcb800a0afc248003808e695900002880301e0068002808304c70000a88038080394d021a58804280389c0022080057700d590802c080018d016888804808009890061a8802a083696500019c801c15b6ac00140e8d8c00360a4d68005a084c03300012480d248947000960801a031f6f34802e0808680002ae9614002408020ab000a2480240808c3b00a3548024180000546636cc3ccc4e0bc0420080191b02945c8040125664003e01eba800040ab15000180802e5b00a860800608102f50003cc8180075aec007a080015d00fca0800a080153d014124806c27246c00444d759c0040633114000602e4a0000e408244001008179bf0000b48062080098f444a60802e0262bc003608031db076fc8801808003291cb3488066080022300aa4c800e,
  0x8035770407208010646c80000815fe30004c0c5fe800a2247f5c035c8c35ac00960756700048080a49b0018208166080332b00099c805a1f40a0004408006110038d880fc0681a0003456cd78001e08087bb00285c80500800209080028701450d002a080120d000c88807e1a660c005e08002cf0885f080244db6380012364fbc000629017800240801a510086108054081bd25001e1880060803899001824800e1a30c00082127a9401ee0800acf0e53a0808808010b10026108206052e6400fa08009ef004f50803c26df4800381497f800242b69a0002408007c3005f7880a008001a305566880300253f80038147488007c0800923bc5e9080de080035f04e96c8126080115900a2788204080430f04bb40800ec73f04003008f6acd000034800c0806377023c5c801e2e213000121510cc006c035854000a08131cb000960809e,
  0x48418c043008002a509c68480ec02dfdc01922bd330000c0805171003338805e01f8b4000c6c591c00080ba80cb00000480100802b3d06db24803c094087900000c806005ee84009e0394a0001826ed90000a093943900000c804e01af400008085af0000a02cae400ae0a05c0004408007275ec018822e080276d002eac806a022818003c10611000080809a4f000e8080a60801f1b016824836008e3d1f00002481b0080011b06542480303d64c4006608001a502191881e00800ceb84826880146ac900002408006f70035488048080296f0cc1d8802471a0a0004c095172d000018800e435004001e23b3d0000a080362302157c808c1738b4001808a3d0b00005c806c426ddc010c052824000e234548002a0808ba900109c802208074b900a890805c08027ef00fc5880280bd5880116080afbb00548c809c0b9b8930000048072,
  0x234f8000280802ecd007bf080260802a97008924800c0802a650072dc80f0053734000a097368001e08044a100072c8042080266f0702d8806808001c90b0ac8802e0811b5500459c802008002dd01666c80120800f595848788028080001f080005953f3b900261eee640370080050938b17c801e0af950057808024a100152080240803ee700599880360b89f4002208031ff000768803c0849d4b00015080bc080690b009cb880040806fd30009f0805608161d70012d4805a0800c8300ac3080300826c7b0002f08024080bd17006c2880102ffc88003c0800ad9002fd0805008dd2bd000050804608000c50dc974801208066f5000300801e31359c000cb811cc00320801b7300da48802a84fd94001c080686b0097a480140822f9900026c8082080049d0dd1308048748e000008080046344647080180802b31023bc0803c080e005000568801008001d308003730270d9006808144670002188006082474b00051480962350a00148067e9000c2,
  0x2c723c0042080dc0d0010f0803610af0c001208000fb34fa808022081437b000c3c806008013690f65f4804408007cd00773c80a6080088320b668833c08004550e2a1081b0083d5bb0001508026080cd51002fec801e080e4af002158801010675800203d380800cca10e30009a36537c00660800af3003cf0802c13b338000608001754db87c801803bc5c0076080229f0065d081200800cbb080250818e04a9540006080864100054880180800eed034bb8807c67cd400044046a78003063f39800340801279000e1081d6137e64049c18dc740020098758500001c8082080015d60ff7880020cb620f000004801c021a140026086341f000140801e0eae84002808000c104167c804430a27c000a0805c4701e6a8814c96cf80003c08002b3080037701ec09001c072810003c80cfe80002067f34001c12ad64001e080038b085920803808000fb01e8308078,
  0x800c730a4d6c8012080df130003f0808c4b1fd8002a080535d0127dc801812def400180800761075dac804220144000b808540ad000030807208026b30bcba4808a1f4118003008037a305f5f881fa02674c0058081bbf900081c806e08018ad00d85880b4080202d14b07080160801f4b00491480a419af5c06bed2a3e0000608293e900021c800208004cf33c8b0800a2de97c0056112f90007e0860e890000ac8004b5acdc001a427388002e087a8fd00003c802c0d8ed400221945e0002c08076850003b8800c1718b0002e08004bd040f74805415335400da200a88012008011d7017818803604a014003a3b1408008008011ab008818803c08012bf026b6080300800ec300740080a20868243000064800a08105e300331880a2080c145000444810208008db2b962082b2080006108001fd02619d026aaccde8000e0800409057b54800c08c16c700007c801e11c0080012,
  0x800065084500802a0800c6d0130ac800408000ef0333548006080042d12484880262d3ed4002a08034c900a41880c403129000cc0800b110b64a880129bd864002025c66c03c60424280016080004048e4963a0001008001250b0580806265cc8400285cd63c002616daa0008a2e033c00160805a1f0058208072082bce50001d480060800d031176f08044080130d01e628800408006d3681ba080203054a0000608050e3017e94800415a65c009c04d2ec008a03e040000c514488000c0800a570021908038080107301a1a080100800035240600802c08128cb000508800c0785f00016081a7f10002c4801a0800053080095902eaf1000c081dcad000488800a080122336d56c80aa216fb00004080043f28711880b403b34001c80800bdd05b1d0846e0800241118c74806c05f46c003e08008bd004e80802206528c0032060c38003608dfbbb000074801c,
  0xf631800360801a51124a04801e081731b002d6080180ce3d00024095b3d5000018803c058e90001490d43800100731580044a64560000a08047170365f4804837320c0038032b04024c08025e1041ac482c2080469d0137d08030080824f0007508024300000389e258800e080028d4e431c81680812721002f148186080dc2700317081a408004a3003448800ad4db1c00024d06b0001c037b48001a7ee204000a087cced000090803259b214004cad615400242fda8c00667bf360000c30af680008066308018c08001a5087ca08070080002907620080e60815a990006a4827403480c00e6080b7c100b380802e439074007409455c010208011c54c72888072080271700146c804608000f100fd6880300858cd3000078802a08071db004c5c8048080064d00cce4808a0a0170005a0804ccd00351c801408148f30036bc8136080035b005fe88014,
  0x6974000b4032d88001808ba515000088804840bb1800a212fe8c000c9b77dc001e0800a93001a80804002ca00002c0828f31000248803abbdf64008608041f3001198802e02bdf4033c0806251007af4844c080059900af94820e09d860007808006ad4ade70803633df44000208098fb006040800415bf2800500805189005828801201c6fc00460806ceb0055388024080017f144c60807208005090073d480020830b05000128803a080191b001434801408cc9c001e4092e000120808e7f0008d480040806983009cfc804e0673c80074183110002808046d30008a0808c08000ad0a7c6880240801fe714be80819e080a2c500a444801639dcf8017408029a10079b082f0080895100a01080460800d3f03ab848140080032906f59c809c080003bdadaf4803a19f8d800b008f3f3500006881da0800061080044503e48d00040e8014006e179060004e059ac4005e,
  0x308b94001801e23c001005283c00e00800107125aec8010546924005408002d7014ebc80e6802b58009a2e260c000208001750479f0802208027770086948080080276b004f6c800c3e5ebc005e08004690074288036c7aa3c003c080774b002a24804408529cf00008c8018080009d08001df07f7fd04ae080115926a8a0803e08014750017ec83b408044fb00038c800c080c2cf0007dc801007b35400200800d8b087854808208000f1080023301944100021ad31400123da188002e0614ac00421274280018080f7690020b88032084ce8500004c806408054d101119c801e0292e000840800355736338800e08260950003c4805408001370ef654800a0b5bc000660800e17005d0c800e1cf52800584067b800a2080796700bae480f606439800140866857000050802a084da470001fc800a283158000c038670006e080d5ef0029fc80460800e59002a48800604b7bc000e,
  0x5b068004a07f82c02ec0417cc0026029ae0001c28c278005003d5c8000c0820ab5000190800485ce48003808001071d61b8808e43a1e4000c72474c00120800a67c8eaa0803e08105c000a0338700030ba0e7000380800edb0821c0806a08035e70019a480ce0809e2d0005f081a2021e64007e08137b9000bd08036080e8c0056a06be800041ccdd000540801183001b78812208010731af7a48012081714100032083e28eb3b4005617f93000c0199910001008010fd0302d08140080545f00097080240800f3104e9c8800601a89c00120b9cc8002809dbe950000188054d100a0001e0806d3901ebc4803e080cb050074f88030021f3800ca080ca75002c7c803008006bb00404480240800bf5026784805a105948002a8ddd94004e08003d7084e58801e084da970000848014301fb400a008004bd779964805c,
  0x801ebb00207c853c0d20ec000a16a640000c080c7c100877880080821bc50004a88010280368004a08003fb080098f003f75012c08003df0039ec80fc08018ad11be1c801cd9a16c021e0800293a5442080120800fb311869c805408004ff01946c803a3962a000440806fb50082a8802a01e794006408017e900210c800e083b875000520804008f6bfb000060806602ba34002c08041ef0062cc8040024924006837b2ec00280801ad700089480120800125488f28813808008a507684881040800fa101c24081ce08368cf00007c82200802e7f01797c80c0042324009e080a3c7003998803c0800083026330807c062028001e0959040002038638007e06e4ec000a31a268003c06a5900020080af09003470803043acb000844ff258008e0800eb1001884803201ec6802f2ac512c004808000f109b244803c08001df09af7480bc0805f99001a8480ae0bfa080238,
  0x19f7400124bf06000a208016c301bd748092080058f0766d8814208045c70092dc807e0800d0302a048801808bb97500004881ac0800a9977fab0805204d61c00b402078400c814d29c001c08001c903c99c80022b6be8001c080175d0014a0800e05b9540042080101f00e600801208110f50013b48024089025f000044806a080002b08000659a77c100a4d6554806e8080a7b9001db8800808008dbca49788004080285b0111f0802c08011e700678880520800301049f5c8044080090701bc6480b408000b302a824801015c144004208005090672008012080071302f8448006024b10001808000bf015ba080a40803dbb00366880062812c4006a4aa0a8001402eab00046094ff9300000c80180800f5b1619dc8014080565d02933c80280804963000414800c37e7a4005c01ddac0016023160001808057af005d30801e0800dff057564802017708c001208e2525000010806608000d301421c801c,
  0x800aed2c78e4800a0a54c801be0ac634000a0defa8002a169efc00080800f310024a4803408023530010ec805608d940002203dcec000cc7c80c00ce01d3f80058602448004a2e02a400ee0802467008ef884f80400f80030080ae4d0017e8802a08045f700501c808014f1a40076191148000c080008b08000b5036601000c0220080020080421900d648801e080013731efbc80ae08000ef019010802808003b303204080f22a6a3401c208001cd080022d0304a900160c333c0032023b88001c3b6af0005c08059e90034888024ceb570002e7e1d9400080801b3700601c80fc03850c007c081d3cf0000cc8020080033db4f8d4801c080a757009534806803164c00120800d018adb5880340800175040b6080662732ac00c224b5f003ac08e42cf00001880180800bf5096b888066049eb400080820eb700142c803008086c500b9b48004,
  0x54cf00036080032b09cd5c805c0e3d04001e0800d0303b870800a08022bd02ed64800e6af2a0000a0805afd002a2480140826605000d6480e87ab8cc00c208010870af030809a0292740024081bacd0001ec8074080419303050c8036080836500364081620b9044001603a89002520229ec0008080047f0a4d7482c20800cfb3b2278817657832c01d4082bb9b0004c480168ed838002008079d90014a8803a17472c000c0a3ddc0060080329f0005dc808008004490038e48046080055100abc0800e0806c83000ca4800608008a507a668804808010510010b8801602e85400260869815000190810e1898cc01da0839253000040805e080244d0048848006080057700445880544aed10001808008dd014760803202ecb400a8086f740016076a400212080156b01b68c8114050d8c002879662c003c0893ed5000054802a08000dfd799e88020080020b01514880de,
  0xa969a400740833440040d652c4003c08114c100072c806c0470f40014057a94001c0459b400c8080a82b00092c802a0421d0002a7942fc011808045ef00327c809e0800925085d9080b409510750000288070ba2358006e036c5c058809f3d401420800f533ba8588030080052f006528802aada5340014020f44005491c94c001208037a9000770803008036610790908040080b6e3006510803c0830c110000d880f0080433901aad88060080950500ddb88018080144d003d0880180b43d800f20b782c002208136e5000f9080320800b5103ffdc80280afd94001a08075bb0012e8801e1258cc00ae08000bf0dd7b0807807d0e0007c08437710003a880b008004d515e6f880c4080004f13ec00806c369198028a080028706d8a482767c730801da081710d0000ec808408002dd005174800a080074b0d37b8803c2347200006259c5c0012,
  0x1ea4640002083c7db000578801e0804f3f012d7c80900271ac002408003014302ec80120802ff505ffc0802405bbe8001008002a1006c4880200374c8000c5000002c71b82c03c03d3e8068e01b5c4038c0956b9f00001480120801d69003eb0802e08020ef00203480260811ba5001088804c080025943fe3080202fe450000c0801ca5001a0880600801223009c28800608008bd16792c800a0800f25001998806002221800363787bc00125cce38001408000e5026540803008494830000a0801c080353b00076880200800f0b29f888800a82ddcc003c0800a8b076ee4800e029840005808042cb000750800c0823e990002b8810a0800a6700170c812c0a166c01441a1e9c04380800bfb0014e4817808024b50327e48072080193103b640802c02130800424844840076547cf800480800e0901ac58800608007ed3bc52c808408014e701d6c4806c08008cb0056f4802c07fd84001c,
  0x14fcd0000e039fac00180d55e4000c0800053046fdc8012080b951002c7880d8054298003c080067f00dba080220656c40086868cd000280800251080033500d44100122817fc02961e371002ee0802ce1000a9c809c030a9c02820827c17000578802a06b9e400309c980c00160802287001ed880060cdc5c0014304ad400040eebcc000208002510674d880b20800fa1045b4c806e08000f1080014b302949004673b36c001a080010f020ca881063bde04002a059148001208004453eca9c804a08000170ca820801c08001b701e6488006080062b0cbed4805c01e974003a080007f096ab081141e58f8054c031fb000ae01f5e403a80809fb30049d4800e080000d7a508880360803e0f0069a4800665395000100801b3b0fb3108012083354100072c800208233ab000398803a0801e0b00858c800202143000400802fdd00063080083cb8a0006a,
  0x80023308003d1016ce500300f760c003a374f40001a01a6a400360800107080012508a9a10016032fdc0014080be93006c34809404d0040024080078b02eadc808a05f74800aa0848359000034800608002bd5a341880480800fa10077d8803403d650003815aa80000c080004908001377cc4c900ae080810500cf1481bc83d544019617aa6800441cc160003a0801b65001734804803dc2c01e608039b30003f081a40802c87000c78800e3d945400ac7c16dc00621e1d50003a021ad4000807d2fc004c0bcf9400080803c530004b4801208003fb358cc0801608945d100008480440a8d54004008000c705f9dc800e2388b00028b071e004e6107de400c008007b500633c800e080188f0049888016080c577000b7c80301108a4005c599aac000c08139130005bc8060042d6c0010080175d00c39c808c0797a400464b24d80024,
  0x303bc4023c0801d1b02875c80180c83a40016080013d08001cf04ec01001e05436c000208007550b0ec0801c036d08003008850d300004881d61635ac01d8080025fbda3bc80260800133084b8080220801c330dc5fc807e088fcf90000c08036119634000c0800151b10b4c80e005546c01c646b870006208076690004248022462c480026d016bc006a080521f01198880561224bc014a8bc3a800e27c2dec00020803ae1008a4080280802335003690801408001070222e880060dbdcc003c080134f3dfc048054081517f00158c801e068ea0006a050ebc000e057010000a0800059080006502df8500320801241002108800c048ce00030087b203000080805a029764022c05c7b40084080050b00ae9c8090232b54014a080151704d8988008080098900308883f0080153d0617d880520800425016a64802a2185b00044adfd3800523115ec0008,
  0x2694c00320b30c800040850a8f0002a080140800971002518800a0802f4d00051c8036080085d212dd8805a336a2c004e0800829008688800c426c3000e4640c08002c0802a730009d0802433696800220829209000cb480180800a97005ed4803619963800bc080068300a370801c2d0f4800060ee4c4000608020ed018d80808608005ad080061100313d0064048fb4007856bd1c00181350e400fc08d652b00003c82880801d71138e9484f2080026547a8a0804a28084c003608458110000e0800601d80c0036b01b0800100270a80038080029302b3d880940800c310198308006099054001a08040a302b970800a0467c400961fa5b000620c86dbb000004802a082bc97000aa8801808009250c21b880169fe3f40096080067f16e630802c027458001e039ebc004206c278000a080118d0dd5a4808c080026500d5ac803c038c840160,
  0x882a990001448026094e08001608015d701c71c803c057f9c001a080134902d130813c0801edd002868808002d688004c0800509410d6080b608005cb0366dc800a414420002a080006b0e4edc801e080195100e550808c0c8af800ee080159722fe0c83ec022c9401a2080003d08000b5065dc1014a0805633000bac80141aba5c002e0801a2f002fe880562c60fc0024a91cbc000a0803167024360803008000a70800137027e41001a080210d00299c800a1e1a28001a5950c40052042a200020aeeea000608fc1e000de02a02c00c008039af0005e4804c080481300cb348072348288007e072f9c001201edf800c0072858006208001e708002f5051b8500040476ac00500dc2ec005a08102f500032883840803029031960835a8fdff4007c083a9ab0000e4800608000e973ca58801408001390161c08004080092b0739088032048eec003a12ca20002a,
  0x80051701b40080e80803dbb01d970808c4e2cf8000408032350016508060329970000208024b50f44bc803a0828480044080011b16451080040800e571726c880300fdf98002a,
]

theorem S0 : RSFrame.seg 52999876000000 52999876997636 0x410400000110500114000114100000414410014410104104000000110045050004115050515404011414510041441455451110515550115411515551554455455555555554515555450155555451555515555555405555555551455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555551555555555555555555555455555555555555555555555555555555555555555555515515555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999875991808 0x0 D0 7606 = true := by decide +kernel

theorem F : RSFrame.finOK 52999876000000 52999877000000 52999876997636 0x410400000110500114000114100000414410014410104104000000110045050004115050515404011414510041441455451110515550115411515551554455455555555554515555450155555451555515555555405555555551455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555551555555555555555555555455555555555555555555555555555555555555555555515515555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999876 * 1000000 ≤ n → n < 52999877 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999876000000 52999875991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999876 <= b) (hhi : b < 52999877) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999876 52999877 RSData.cov b hb hlo hhi
