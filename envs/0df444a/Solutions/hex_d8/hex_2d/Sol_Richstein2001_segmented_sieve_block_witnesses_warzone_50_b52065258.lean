-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065258
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:28.527656+00:00
-- url     : https://prove2.me/submissions/dbcc8b6b-f49d-4e38-b496-12a443769872

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065258. Every even n in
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
  0x2eece4003608000c525c050809c08000970800233021f4900fe08055f3007a0c81680350cc054c570724007017c31c001408003b900d3b4811e080092b00303080240801b25011538804a080246b001b4c803c4dc22400340802da9002cc4805408007c90b7ccc801e8a53100044080187d246118801c11dc3000620800d130019c480180801e0b00098c80700806c590008c480080549f4001008001994c8ffc800c104f6400ea08017630033608018080032b008cd081a00801951000ef0800a58971c0236426cb00594b04c6800240790000010080004308000531f3921007204be34002c08021c7001034800a04845000066bf2bc00060802b270025f8800c05b3e000063b184c004804aed40014080013992683c80ee080c4b70009c0802c22d678002408032f900362080360a98ac0030080011b080021d063d95001603ef880002536c44005a0803a03000970963c,
  0xb0bd4006009dfd402d20508e8007608020650f6354800e062330000a1c833c001417f6b4000c080d99f0004f4801208b4553000068804c02dcc0006008014bd02d30080142c2da800c60803a4b05f0cc824608eaadb000040805808001c90a7f10800c08135cd00049880185d32b8000e0904f4002e082cd8b000150807208106430007a48062021d18005e080260f0085a480301a3eec003e0801381000e9080d80806b95005aa082800808d0d003de082e4135f38003a308f4c002414f5ec00269b43b00034044838004a7f9c9c002a0844899000140805808003ad027cf0803e08062db00260c8022b00d30004261649400e408001913608ac80f0059154003e1a1e68008a08010f1001cb4802401ce1400360812763000fe0805208042dd03d6bc801e08003a112e580805484e1d8009e1132f400240d618400ac,
  0x8c7c000127b384c00260800d5500fc50800401bd98000609f373f00000c801a9c1e38001e02354c0004027f6c00d2082a0f70000608050044d80001608127130001a48026c6e30800642cf0400020080363100fa008130099f6000aa08dddc0012ceda1800781cbd28001608125db00072c804e08002090800295008731004208b7dc000e0a619f5000010803a080908b005eec81ce080033d007d408318043b90003615134400480803ebd00ad348174100494014608011c5001e20805a0878a03000094802208043e102647880800801ec502fdc8801c08006470abf30802c0ad8d8003c985be0004c08002e71af358801a02c584002e0801d69003c78802a03543c002401aa9c00385c2474002419baf4008a1844b00048a9c400064e080060700525480100803bc306354c801e080007f0800359094ae9002a0808dcb00039c803c,
  0x3f818025c0800fe902f190801a01f9dc0168080ae4900bc0c807008005d10358d4807e535ef0000e5aabd400160800829021618801e080013d00cf9c808a080011b01b4f8801a32bf94001e082966f00029880780760b8001e54bf8400042a9174001e08006fb159a088012080016f00bb44825a08003f5003dc0809c0801459066a788004080064901a280804e637c5c0020128e0c017808001071d86bc80b40287dc00241c9f8c00068ca07800140800af3020e90801c023478000e0806571002e648042071eb80010ceb3680036081b9f7001a34800c08031d509b6f4812c4baf14007a081f9d3001448806609bb0c009c0800b2307c75481ce0847ea3000088844e5b44cc001e080009508004ff030871009c296148003e0800e7105528c802a677c7800188936080066088176700006481ea08069c5000f788008096128008408079cd0008208070,
  0xd6fe54002a9c2568009008006830099188042080121f007194804a39fa10000c080090509954880121b984400cc080108717231c80f661633003ea080023b0105f48004190cec00140c83761000004803c080307d00388c80066317f800280804b85009ee880541dc250005406874800320437e400100800cf114291480189ff1d4009c052c44005a0800755053b9880360c8e8c00a40802b55003434802a0807d4d0045a0807603309c00500800c61066ab480840bdc6400044de1ac021805d4dc015a49c320021008080ff006a80835c08043250004a8800c080122b0070d080304c1c30003605a59c008208146150019208026083308f000604800a098580007a805c9c0028096edfd00000c800c080139d00cedc8008081dcf30016f4809c08007d305462c801608074e1002670800808002a5005f6080a004c620003810000251575d08024,
  0x801f6700fe788028144798008404d3a0012e062134005ab3077000283296400002086af1f00005c80241636f4008a848de000241487a800240800061146590800a0800dab00e22c814a0800c9522486881801fa11801d012c96803ee54f60c000e0800d8d052cf080220802ea50b1414802008306a900004c8024080005909fca4803002e40c0028427404001e047aa800200800d6906b468814211334c001208003d10e05b0801408002b3006248808a02fda40006433388005e0800347617bbc81e0d03d34014c08006cd011e7c80cc11f1dc000408000c502a624807e08227690009a8801408422710000b0805808af60009832fcf0001e0381dc0010080010105b0a480da08002ef1563e0802e05ae9401ee5be99801c60801a89001df48014119434001e0275a8003420f8b0002c1ccec8005e,
  0xc889d400b418a71c00080803941003b24800a8d4320006e08138650005148118080159b2edb1482a802b80403c4234c6c003026e76400380801cb500a7fc8034072114002019822c01ce0803f3b0020188036153c4400100800b2d0127bc8042883e48000e141c1c0040081744f0009fc806808375ef0000a48012080952d002378803408001250c88e0803e060a1c00300800bcf1ca84c801602d0480030068c280030080c395003d68800c0800eb703a14080060801c8100309c80b00804855008b0482740ebfec002a0800f470028f8810218ec7c04621aefb00180082236f0006f0803217740400361d9c800006080022d05a6dc802a0804f870006e0801e06caac002808018fd0303cc801412ceec000401abec001a3881500048083e4c50001a080301c62400076050304002a080001108000a3b23e010018086baf7000150802c,
  0x818fc100027c806225f990003a0ac6ec003807a4dc004c08017b300369c800808003470066748430c71c1c00146e74cc00b8080038f011154801e09e0100152080f72d004f9483fc080191517279c8012080005908000670bc2f10004080004f595548800e08b6dad00002c807e57cc50001c080e831000108800808001d3094ef88054148d0000280803c6b01d430803ca6e2280030082a3470009a880060252b400180802e9d0015fc8060081a66b001ac4809c26871c011c0815aab00010c837e08002f9032710813e0b1cc4002a08017ff007d60801009cd80003e4bb144006c082cd190001248010088af4900002480540254c400500834105000214808e080259d025008804e41bb24001e08026050f72f0805c0800ffb00af2880041436d0001e054b3400f0098d8400260804735004048800aa5815400300890eef00003c8030080151100264c8048054204000c,
  0x80792b002cdc80320ddfa8007c080350901c350833e0f245c00640801b91000c548380742d3c010e081cde70002b0802202cebc00080801d75005b0480661bb5f00024197048002a0819f5b000104801e080071f004498801c7f1760005408949070000188008081246d000118800408004cd016b60807e092784001867b4ec001a7b2780000428ae6801080800305043b788006022c74003812118c016c0800e2748066c81bcc19e84001a08225d9000818800608006a10af7bc80a21e2548001e0847e4002e10668001620822937000f24833e49bd40002808010bb006b7080060850c4500011480020800f7f0361a080ac0800823100c38806c88ae500050bcb790001808023ef02f060809c080020b2bef088018d43d3800300802d4d004a188010515c58008c08001f7080025105282101600dbf6000440830c97000128800c08009eb17c7808016,
  0x808a3500fae4834c08009f70148ec80a21ff4700060080052719e6f080a8078ae000420ff6840024080229f001914800c08015412851748008104104004e08046f9001e10802e40215c00120558f000266ef1040048081949f0001fc8010084867100005480027609d00048b8fac00048ba697000129a3e440048080b885006b54806003ecec005e08000d3a8198080f606500400d24157d0000e0800cf702050480b808017cb008364864e19648801b6148f5c003c0800fd307605c802c08038c900cadc805e08000e3080018d17bad1004a7c9114000c07595c00120a3f0000100801229088320801a08010f1004cfc800608001fd4e12e0803a0802267012f9c80540800ae50015b480380801fb5015c74800c02600c0072393ad8001e08004a9072a1c805a1f2428007808000b30887c88058584598004e08730f300003c802c02125c0004,
  0x2e4a0000e0a6cf400180371e4000a0819c8700030080840801ff30bca48800c0224a000260a5c94001c01e42c004a080254f000d58803c057ef0000c09cb69d000008800408029bf0152d080780800293069540802008180d7000500815609b39c0190085819f00006c85f62fa89801b0080017f03d5b8801caf48b00018337680004e080704f0015cc80500801acf05d67480540806e750005e4801208245e1000158801c080c9bf0012c080180800b3f3dd9d080180835a0100006080068fbcd4002401cd7c00020808687000818802e080b10500050480f00205d40018080006d080011b15789d00020804b250020c8801e05fca40022866bf8000208007eb0027ec800408000df02cacc804e0802e85070470801e943ca400441b4d7400224af89800ea08039ef0062c480420807ed30003308006086c52900003c8054081406500117c8128039bfc01080c8267100000483d8,
  0x3cafe000365ffa9c0038301ab4002a081125d0019f0801208136e5000d0480542a0e8c00a00931beb00000c80080801d87003854806611c4f8003008c5755000028803c1d85d000726de83c000412ad64003e0801f97002c3880540198e000580800ceb5b1e5080b645ac9400ee0806aa300d5a880260802c3501642c831e02dda000c4080011902d9a881520817a3b0001348028097c04700000c801408010930014248016082b4e7000990803006a290002a08000834000a480427be7d8003608047cb00dbe4804e08003a103393080080801541002300800c0351e800780889e5b0000b88094d3df10009e0802395014a7c80240801b25031bbc809c080022308002bd017c150034254f34004e83cf7000da0802e5b003b8c80e808072430074f4877608005b323a32080040770580024084fd1b0002d0800e0c349b1000004803a0801e17001440800834a5d000160808c8f0017f48012,
  0x262cfc01e037510c009c0802ccf0011148040081753300024c805a08003cb0083d080428f4534008c08008217c4aec800a080cff7000180803208007c900ad148184645e0400b403147c001e1044f0001a04a1f400360b68700078432d60008808005b300dd70806e080230b000674813008049450007d4811a037c2001a40800de502b218809c080008304c4a0806208049b50340ac8042ae8018002e0805a0100cd14812c04905c000c08006070c29dc8050064354000c08004d503142c8004a68054002c01db0c005a080016fa3000080164c72ec038a0800d8701be4080a40212d8004e19174c002417a044001e04d818001e90da8c0060093ca5700001c803a02e5780026a6c55c001e080006508006790245e101ae0f173402c40806785002064800ed96e20001008006ad2d93c080141ba3a8017e1ea104013e,
  0x8008e9019a20802208002e707fd9480020878f4900003880180a803c7000008802a037dd4005808005774a84dc808401f89c00120801ae30971b88066080112d00c33c80023dbde8004804886800e20804d5900335480bc081138100280c802a0800527005578801c1fa850000208002d71c323480820804b070234d8805008007550469d8829208001fd6a65fc81401e334400d67502b802240803fd301027082b6080098f38fe5c80080802b3f036a64800cb9361400060800119059fb0800a23454c004a0800e1d004828804008000ad02daf8800c251d90004a17e3f4002e4bff00004a5049dc000a08000df021bb8806c0816df3000480804e08cc940066080640300d3c88002020b9c001c080139d004f5c827e0801459010ae0807608b0f0f00008480de1ff15800840800f315a5490803008082df000870800c080071f04714880980ac8f8006038dd5800a808009a30931b8810e,
  0x779e0004602f40c004a0800c250289c08006029cb4001e081449100092880280812c470007c8803602d6240006080246b016d1080321d4c2c0052030a9800145b2700004e7315dc0064080003d08000ef07c4c5406608095170002d084440448f80416080422f043ce4804808156bf0020bc8004080201b0016ec806859602c009c1c53ac001804dd7c00221339c8004408001370750808004023418001808008f504ca888014907a20002a08011a5008aac803403eeec002608000350f4d088028080362301beb8805008177a70002f88030ba3598000c087190005808001a378810080200802dd30026c080645fcd780068080017b0161f8809408098dd00e40081040803aa5002a38816004f69800e01c466803f42067f0004a4a2034014a0802a65000aa880062dd0840082080a27900034880120800d3f00606c8018203cac0092,
  0x800a9706dc5c80480a22b6500000c801808000a7045e04808c176f2c00240800edb163d2c802417c71c0052080051b0dd58080421cc674002c08017c92447248030647fe40318133b4c0012230d7000d208620090001cc82be08090530010d0818c080413f001f788048097fbdf000028804e04819c004601e900006005afc0003008015910173a0804808003291818908032081270d0009ac804e0e6dd000300837bcb00005080a208010c10030048046080dd6f0002a08006111ef400180800053064b24800c080997d0023c480067830c0005a0800167023ba4805a71e9680018080009503325880680a08880414025610035408504850000f880460406bc00120493c800b6080085903d55c814e6d86f000200803659000730802a0800a1f003a248034058a7c001433d8f4006a080001332df488030080030102e8a88014084310001e2450fc005a,
  0x76cf0005204ad2400746712c4000a0800581015330803c080170f0096a88188098dc800b8080033b01129881162d686c02c4080092f1c5d54800418af5c00360819e91000570805402a7c8003272501402d0ba3b0c00be082282f0002b8804e08052db00d6ec801208006df7360f88050403ac8001008004190f1e4880321bd62400120802239002e60802829cc7000020800e710016dc80180803e2301d4dc802408108050004ac808808046c903f0fc809608182ed001e788068082af8001c08067000624070a40070080017b2e500c8146080624b00a22080d8080a32b002b1082e008004cf754ef08422413ec400a0022fd4000c36b76c000eba2308001c4f1340000247312c006076f994002208060e90019f880620800f430a8c2c80be658a580120080024b3ca2a8802c080064d23c860800631f31c00f46ae1140030,
  0x2d990003049593000d401e3c8016ea3880c033601ebe00004081c891000498803c08007611f8120801a943e1400340809af70013a4802008a2f2300003480640a4e140056b31eb0003c084320d00048880f00800a610059d8802268e1ac0062029ed00034080ca55000f188068081816d000a88809a080a4b900023480241e213c00361c7c1000122cf04c000c3c977400963ce2c8004209255c000c08021af023a3c80720807883014fe882100800989006b88833e03119c003c083ddc01b608029bf053548800c9611b000520802d71001f7480260f88a00006080687101beb4808e0be1b8001e0c678c0036080073710cd1080a408000fb080013d0133e900420801ce1002b1c808248b580009c0308b8002a08000b308000df08cff5009e04044800281385580048080045500f5e880082c1fc8000408a2400038,
  0x22fb000180800e17001ec0801a08007ed00422c801c0800bb700174c800c080007f080013d048a4500020806943009b1880100e8e4800d40801241002030801e08003df1552ac800a080684500db608012080ac6100447c808402db04000208001670638f080300b8e7000040431580026088a0910000ec803073ff64002aa64df8015c080003d0af87080dc0803f5f00aa28803c08003a9049f20823a48509400080451ac004608000f10c25508038080010d2e582080040890b80018080e0950015a88164081cc2500026082ca08383f300007c818608006c501a480806c08009f7002f08802a08000352618a4802a080026b1b4a008058080146b133e30800213862c007c7bf12c000c285ec40018092716500000c8014085f56700003480100800407187e3c817008019db003d4c81ba08040b10366f080cc21e29800a80c76f8001208000a708001c102aa45000e08030a900b2d8800478fe40002407e34800e4,
  0x253e0000e08001af032a5c8022080103f057b40803e0825c1300050c80a65be7f800300800185017cb880540cd170001208003010f9024800c080010f7b414c8002042650001204d264002a020c68003a02940c0032097a6cb000020804e08094e700ad5c80661e948801c2af753c03c0082de530000c482e2080136900127081120d7f0400180809805004c74800e5325400012080025130b2cc801e19f1e000284bcb70006848dcc0001e051bb40064080864d0014ac806008702cd00012c802a08023a702c688801e08016f7000c24805633244000346568c8002c16768000220801ddb0022d4809244b37800d0d72188009608005090282548188080112d01177c802e580f200012080944b00900c8074081f9f700014c80b2080298f09e3d085d208009430061b480a60802d49000d80800e6fe4440030080026b08002e700f9c5000402991c0006,
  0x8003a90455c0801016e5a0001808008a503c450800208015c10559c480220803e0901a7a8809c26acf0000c0602b800b0abe2e8002808102ad00541880ea080010776d5d48576072948019208000d30376ec80b602ae3800180800a85001708807807d278002803c5e80002080676f0016e4804008000ef040b6c8008214e64001c1b374400200dcb8c004c04d2d4001a035d700036028fc4000c080686300535c8070551eec00060815fa10026a08056044af4004202f7100012b0f72c005a83c128004c180001341a480810e4cb2f4003c01b5f4009e080089f002d1080a8080035907fb2080125fe34c003623f590035a08013af05fa14825608c1415000030809821aac0012a08056d50002c48042034218005408008bf7d7240809808001cf33b710802a033e5400166cef10006008003cbab8b508018,
  0x807f4b0036d8800c32a4500038080037701a8a0800a2c10240054582174010208009894c31a0804a3d4e0c0286080435700564085e808085510002708008081c9310000a0801c341d48001a062a440018085b1ed0000d4800a0201f00036771084004208000e30ba3c0803e0d134400a816dd4c005208010b10020d0800c080099b0d5e28805a48318c00147de744004c280134002485077c00141270cc00420432b0000c98043800107738680038080146b008518810e08000650800097252b2d05e2081531d0028288216084af400a008143270008c4800e0824701000bc0801008049030115e080541aca18000e080332b0011fc80060803d030053b0800c15cd18001e080051ba071d48046081cf910002d0804408002d70475d880460801d5d00117c804208032cf0009188014080d3870001f0802e82745400e055c5d4008abea0800060,
  0x80060d02a2ac801e2b28b80060080035b0c60a880020800167038d4c83e208250a5000090803233c344002e08070f9006450801e08011f508b1648066067c6802f46f924001460832b4002208098b9000330803e0477ac0016080006d0be81880123506c401b008021a10d581c806c18a07400300800f290148ec800202fbe8000c0326f0001e08003fb8d059c800ac61320003e0891f1500011c80543122ec00780372c400c408009250f309c801805d8ac00020800047080027706419102d00806079003430855e080061f1c2bec802808271a90000cc801e05065800080807b8b016d18800a100ac400ba19a67000981d07e0002a081cf150004948082d6b408000805e948002a08008f52b24e4809408006650047f4803e080037306ed40803c080188f008b58801008071c900bb38801e684dbc0024080acd900720c8012080ac15000d80802a50502c0042,
  0x816baf002a3880760800ab5005124805a136f98005a08003a1036264807a0265d000ba12460c01d8080009508003b908a09d001208003f118c3d880501473c8003c0800581011d5081f2022ef402ac5a346400460629b800b60842fb900007c8004080103f0016a4800c080b6a5000474805a08007f700f25880840800059080006d577261011008008a5006d40801c1f300800ce080071f620224802e08069d300057080440e2d4800820808341015bac800208004cdc4c000800601a054002253cc10000804d320005a0800a8b093254801c08008ef00281481b80bea3c019038a93c01981c016400d2080002b0d8f3081760802ec304ab0c80fc08002395235f48012021b480046080063d006d2c8038030ddc002a08074dd0003e8803c080229f00fc80804e0803b9f00646c805e08000e5031968800608001bb0181a4800e14bf00015a0a0ca8b00000c8032123b68002a08006bb2e31b48070,
  0x80049d00372880160806a07002b74800801fd24006c080dfab0009a480160834093000078806e096b94f000014800a0800b658267e8806e62d9dc0030d3f72c002a0800eef001dd8801205e96400220829297000b10805a081bb3b0006248120081a9930014dc800c080018d08003590514ed001208000f16334e08084ba8fb802d208168970000c480122af6b0003408002d7039df88044080009d745a20805a7b13f400780804549001cdc82a0195034010e131f20024c0802c0907a398801206b65c00161f9d88002a0800047080025903ebbd0006083178f00052880300800b9900529880320800449018f94800a0802969003900804223d77400726121f8000c87bb80001e0800af1010eb4800e08019db050b4880100a5ca800666ebe9c001443474c00a60a759800060800f470a5b3480720800a61002268800cc4a7c0003c0801b4f06bb98805008007d300318880fa080078b0f9114800e,
  0x80edd70005b8808c0805cbd0038c0800a08001eb370fec803873060c006008000c5080015126ca2d001e27ea40004c0801c2d0fbce88018080013908003130123490062080030103deac863c04e3ec000403612c00300802c7700650480080805ebb0002b4800408006fd285054805c08029230047ec80221000025080002f886ec10024bef4580032088d5650000ac802408011051843048028080045d0299dc805c07274c00580816b400545a09e400260450a003ea728ccc012c734fbc0076080033d00d99880800809e5f0089a8803408061c700102080667b039c0008129e7400a08d4c140114080090503bd84802a08023f3001f688080080ff710002c880481444e8000408008ad003e10802408007570129a88008080004708000df12966900660db394001c81bcc402182c89b400d6c9616803ae08004490428c481382b2b1c005c0806427003284805aa44580001e08007e1014b3c8006,
  0x57cdfc002e424f20000806f9d0003a08070c3013ca4801e0801867015360805c07fce8003a0717b4039c0c5de4049a673468001c04ffb0003e0ee7bc002a0800e9b042380801c092310f000018802408067ab001500806e0647fc0024080114707b3ac802e24d380003c18229800020804bf10006c4805208002cf481320801202b17c0008080103d004fc4800c0230ec006c0803a1f000514803c05689c004e03d6e800de60b4040034080079f0269c4806608000b308000c104ab390012080060700dcbc801a03ab2000704d9400023a080004f0800059220ca500840803cc700162c803208002e7080047f005f610060080127915b920802493f47800b40803d0d03247082b80517c000ea0831cf700016481c05846040008080032900481c800a0800b3f2042e880302ad0f800240f5ee00060080001f0da520804ecb92d4000c080670300cf6c802a,
  0xf93e801c6080036d06153c80920800115191758801019525800d40802527090520802a08016eb03f16c8006080026504768080346a5f480024277230001819f0e0001408017d502c0f880d20804b25004f04830a3348c000c80219d000300801bef199b708016080012518cb1c804a080285d00421080600654500028c3f0000062080800b0002d4800428f5e400301214ac00540802e9307025480120960811000018803c0803e65001b908096052eb400c6197aa8000e080c9190021bc804e77cba0000a084c23b00014483de08008830a73d0800c80344800c808031910008188018080101f1cf798811a08000e508002c501453d02a612b788019008004eb911418806608008e911b494801808002b342fc6c801e5defa000ce0802fab027f74801208004d501ada0800c11a328001608002bd029064806e08002f5005540801e21931c001208008ef042d608004105258000e,
  0x82102900017c80a018ccfc007a076fa8002e082c05d0000cc800201ac98007c33db300054131ad8003608a846d00005480200ec564009a0800bcb0625f8805a08283c00ba89b08001d00805b4901a6e080b40d265801e6082663f00106c809c080a699005d34807809084a5000014800a080002b05ea10804e024b6400b020ab740136080150b072f1880c84f56f8004e01e0c4001c81f894005a080033503a890805a406bcc000c030d44006c083f1d900003c8012020868020a0800aa917acb481e8022ec40004080431f018564801209d968003223727400280c44dc00500801d210055b4814e08003b3080064100619901ca1e4f7c0006bb7a080040bdb14800200808c7b000bd88012080079d001e4c80280808e63002de4801a3d8be0005a03b3ec000408ca4b9000024801208002ab031ec080c609063c100002482ae,
  0x80120d003bb0800a0800773aa6c3480180832f630000e4801e08001afd3029080720390fc00540807f190002ac80b607aee8000a0800af300ed9c8072080024b989be0800e044b1c00061a6ed800180800d4f161d38803a08048130261248054041a8401160806dcd000400805202e29c051208011e7005ab881ce01ec7400b20807ca30003a8800808004931f9ca8802a0807e71001714801c08128dd001554808a0801c4b07b1988032080552b002704805208009a304e480800204c12c0024080163903588480040287c4010a050098007c0800fbb0ba2a080441b19a800222d9d5c0032166c7001c60faefc002a080187f0011d080660556bc007e080621700100880660491c4001e0800e350012c0800e080082701825c806024af7c003c19d0d400a0d05f8400d402183c009c08149b70001dc82141190f4018803d87c0030081021700440c803c,
  0xb452f400120e11b8001c022350001429f048000c5e0010000c14aff800d20553c40010081169f00045c801e3d75c8003208009070160f48028080066500d5b4805a82a2b001e20970969000014817208013f9001518824e56a7ac005a08019b10411b8814867b25801e6080071300ba9c80302da494002a10000430a4dd8805a080108500abb48014080127900124c8018080004304a6ec8084080006d05f56480280810c9f0006548044080284900cdf4801808106d9000d94811a08018eb01f41880400800d2d116d4880f60800eb14b8ff4803009af4400321b7dd802440801ee318c6608380080213500a5e0803c080c64f0029a88088081cd6f000138804a0ccc5c018a08000830659d0808c080291109b2e880301c9918004887ebb800120808ecf0004248094080927d00582c80360802ce102b590803c080048b010968802a087504001a023c30007c0806a8d000d388074,
  0x91f44100002880360800397011c6c80960f9050001c08005d5006468803041f2f80008080fcfb003988800414d780000262ec0c00401d9ea4000610179000ba08001cf97c2b48012023f8800841bf0300084089b3804200800b890023b880ae080147505c13c8002080224b0075b88030080b3e300051880100801387001a8880380800e8f0037e8800a08014b7144a44800e0daf0800720801aa7000db4800c3501ac001ec925f0000a37a0f4004208001df1c3158800e082498b00007c801e0803bb90152e0801008000ef83f7c0810808000a30a3d7080564f9174000c082c42300043481029965d8025c084ec95000090823608e3401000014807c03bb74043e0802c09005eb0800e0804be900d234805a080a0d9002200800654aa9c001c3676ec0032046378001052e2580012080af75000f54806c080036d007f44804a1e0bc800040803037000ae0804a,
  0x3f41d4006c2bf334000406708c004e0800b8d00ade88014080015b08001df00aa5100dc08008a5025d28823c0800737031d2080420238c4000a08015291775b88020080025100633880180803383036a488004ab4ad000180801ce10136e0800602046c002a080065501fa4080120800eef01effc8060235aac02601b112c00240800a85285a94803c080203303c3bc800c0806265000e9c802817e29c00620800c6d092a50837c5c2c6801521a1fec00485dd694001c0801f0f000c24802a080da0b0009d8800c08000bf22b7e0802008088850014608072080155f06c25c809c245e24013c08000c79ff11480540369cc00180aa9f4002a08018d70023a0802c080015b01494880760800a810be5e481324dbe78000c0800239869520801e0801ab902cfc480720803c8500048081e80f31f001b008008234707d0815c0800a630348f88052080abd300084c80fe23a0e800ae0e5954026a,
  0x2795480004025b90001208047870047dc809608000952a6000801408006c5051d5880880801025001b4880ba08157a900062482d60f0f7800de05d2c400e408001e73f5e4481ce0801b7300a7b8804408002091c70008030739d2000180800a7b005dd0809408000ef061b4880204a6038003c08016450012b08010089c181000030803e347dbc009a02d5400056cfd6040048088888b000034804e045718001602eb9c0002197fc8003608003b352dc24800c08001990530848046083ba8f000078812e080142101daac80be0800259027990804e0943a4008a0800a3d024d2080560802ce10011b48010086b0a70001a4811608216170013188016124a1c020c080206900121480540800ad934d3a480f4081a53f000204803e080a03f000f08800a0801c191cb8ac80960dfd58053c0800e2f00b7e0802208015f7002a0c807e080032b5d6120800e0e382400180803d7501d1d48012044cf0001e,
  0x83965b00007480540d853c007208002390aa020801602de040054084c9b7000054803e1d73b000a0080521f006090807808005d1d2ee2080080801d210034f080420800ffd002d34801e0800f0d07097083100c55b004440806475005118803ea0e97c0006b34ce0002e0838431000054803008063e90047ac802a7240b0007e0800371148c8c8018080218508d5ac8032080047f15d6c08030080179b0270e080280801c8b0e9b50801a28fbdc008e0805623004ec0800e0805b3d000524801e08001f78ebf5880240253a00022a75c8c00800809ef9006b5c810c173acc00440800a630090ac801e03670000347647d8004a08080230034c4807e0803497000758807002d0480212126eec038a039c70006008f1f21000010818a08004fd013df4805408002e70066b4803eda1a48001c01b84000120802a6b06633c804e080049d03c30080860bcc84003003f3f4001e,
  0x47bb400100800bcf1b4e3c8014089b0ef0000dc8040047f9400560801da5002170804e1cb1f400480909340048080175d010024800a08075970002a0800c357b2800440800a8b014f808006080251906f2e4801008093b5001b54800e080035f00752880362a60040060080b85500032c8054080198100605c800cb432a4001294fbf8000c6f9770000a0802405008ba4801e08014e32f5740800808009eb02d6d0805209efdc0008080e84f000d4c808e08001a302ad20820c02c4c8024a0803a1f047eec81c8080164500b78480ae08085a3001de8813e130cec001408006490086b4803c01f444001232f52800ee08114d30000fc800c081663f0003fc800ed5aa680012081cb25000d9c812a08002a5385680807a080201d0b1004800c2eb64c009015a10c003608133790001e8806a080074f037cec80326ba47002020800407032ebc801203e9b800080811bfd0004788006,
  0x8000c108001f3033915000c02258c00160805f5d0060c080ae082ca8900032480d20877f230000c0803c1a1948001a080035b00770c801008002ef02538c8026080a9fd00023882140800139025080814408039a7000648800808065ad000478801c0cfd50000e03494c003c0a0694000612e7100012080a42100b51c8006080015104d6e0801e0802c9300851c80540fbe94009a3dcc3800e604747c000cda331402a62f306802280800eed002c48803c02a610001222e814001c0808d7900605480e444391c00501ce35c0018080a9b1000764802408005e70096d4804c939cb4005a0803ec5007de880ae080037106123c80181cfa9400923cbbe80004080130700f150802042fa100090027250001808000d3d88200801e19cff40064080266507b86481862976f001c208000671fa0c482a60203a00294080009d08002770a9d59001408005937636d08036,
  0x4eff300030080003d080004710e571004e063bdc00b41716b400140d082c00481080440052080058126a7b0800e03ac6c002e080037308005bf004bd9001a08051a7002f448030080085f1fd9a48006081c3df000158800a080da9f000d448072080017b01332080540800e5d001ed8806c12e3a000ae08003550081fc804a4ed150001601d6dc001e08009230f7a58803c083a31b0000f0804e08177d30010bc800241e5b0006408008e927a03880180802195012168801408002bd00bc50801c07dad800120803aa90486fc803c0d21a40012082bebb00031880020f321400183d8cbc03a808247ab00008c810e0803e6500165880340803a2b02bb9080740806ebd001b68801008078950009788006a8f4bc001e08000b382d700806636044400320810a3300337080b408444590003088228080457f00530882d40800641006150800c02aeb8001208004ff00a314800e0800335844fe8805a01ae4c0030,
  0x8001f708ea548028ac2ef4001e0800301024030801a0806fd70022cc8028082dbcb00006c8056080227500266080d8100003d6a31f0800a0b7714020a60c10801a6664bac0028080630d0023048072812e08002008121d9000848803ca0f190007208013af088a3c80360654800046086b6a500005481da08005c90315c0825e0800295080045501722d01be2b67d800541701a0002a080092f06d57480127d82b8000c08011fb00e510807c035c580042c49f140002045cd0005826eda0001203c5940038080085d00519480220802e370086588020024ce800b290d77c002a25e09000200801b2f09451080ee0800db702abac824e0876991000028813e198974003658721000704442d0001a0800e090037b4805a125b8804f8cf3f68004608c995900005480062c93a0005408000a708000c1d92b59002a0c404400300f3204002a,
  0x1036a4000c0800d2d039c848072080cb990032b880060800fd1000f9c806005ed1c006e080002908000a3086ce100040800133024078808007f048000a08004c100d4dc807a0804f81006730804004b6f0016a38f2ac01c6039450004e080be150090548024080686b0008c48068081e20500031c800a074328001406af0000120829a2b0001f48072087fb80022083f3c10005c4808608001bb19e508826835dca8005608019400283c1d34002c09529c500001c80220800dd50018c080085258f000221d2adc001808001bb1191cc80980812e23001cfc8004080015100bd84826a08000c7123930c2d8080197900aa008028991fb00032083e81f00017c802896cabc009e0806191009bc080540802351002338800a080228500093c800608003d7061f38801e03072c001a01a1c800a6155c34002c2f427400ba08017d5000cd0808408023630225c8808e08057890008dc82d8,
  0x284a401680f10c40022081e8ad0002e88078230838000602687400060805dc7001890806010000254825b0803c0801c3d0381a8818e080037300aad4800408013eb00320480440800c41003dcc801c30beec002007772c001609e6e800080867b8000c0a2e60002acf3b0c005a086b42b0000f8800a08066970014f480140818df700050c802208006f13977e88048080026b080041b01a47900d208016e100d8cc83f00808d0100186c83bc080fb2d002e9c8004be302c00021589c0002808001d300cb708018088a0590000c08012021dbc001a408dd80010080042703d278803c6f507000aa08098fb00bd44803c5ab74c00728075e0000478103800260802195045a4c80c608006072a3d40809008001991264a0819208a5ed100001c8018b06a2c000404cecc006c290bbc0020094058b00001c81ce05a97002b83b6e60005e09eeec0030,
  0x8041bf000424807235bb20004008002ef0214e08002089f53900006480125428b8000c0f622000700801025036e40800c037308001e080037359ec2c803208bc6450000588082a8cc3c07b80868b2b00017c801c06dcbc0266493cf0000c08095e3003f38803a4d1c24002408125030028d4801824272400320801a05010b88800c03edb00010034e90004814e0e0000808003e51b67f0800a4f464c000e25f820007c08126f7002478801e08017b301c17c80181a10fc0002080ce990002c8804c080008308003590794a1001e0bcf3400123747c000200ae1000018a367f00010057f300030114690001e081b217001adc800e87173800481c1ae8004c08003d100e970800e0812be900019c8022080025703cab0802a4cdcf4003008018fd040cbc800c0826a79000c6c807a06e9300084022ce8028608048f701fcd484b8,
  0x804a0f00092080246542c800a6080033d08003710273e502300805b79009a4c82920802f270021a881220800ffd002644812608018df018d18821c01d50000580801a231b09908044689158000408f040004e08000df0800a21010195001207dd000024080007f08000e51052b9004431dab000060804b1f0025fc803c040bec00040ca0d4003e1b5ab800100800125a8a09880c008008ef002958809e080110b00f3d48016083ed1100012080020994d0700001c8082080259d009a9880187e26b8001e08050030123248032081cb8b000098810608002b300cbac80544a9d0c05fa0835abf0004e0818e33d1cc00dc08001f70afbfc809e069910007821e9e0000408002aba1e6c8804a8b2cdc00240b54ec001008017c9005a3c801208047170096d8802a0f58d4000208006fb00c520802a2863e4004e0803cf701de3080600801981001e708028080194500a7a08078ab54900038091f40007e,
  0x5ecc400160800025080021d2156890002080abc10010dc801e0802e5b0007788010044628004223fdb4007887eeec000608078fb00025880362d9864001408056e7000bfc84a2b7bb500008054760006408161e70010c8802c0800d037cd680804c036e58001408549350000408010080035b0056a0803c098ae95000018800e0e11ac0006080696b000400803a09a8d0f00000c80d861743c00240800e21002484803206fad0004c03d7e8001e080026b032f64802a03ecb800aa034354010e0800c251f476880a80db538009022ad280466080024100e8bc81bc214a7c00f607d2080014080038f0311f08094080291100dab8800e080083f02dcc480060802a9d02ba80803602cbe4004c08012c101d9c4805608027b9001510806a08002230317f4801e156e400072082e4270000e4802c080567500bf248018080092b2682f480880a5e04001e08090c10055088014,
  0x1c76d8003c081284d0001d0800c08186d90010b8801611dfcc0060092722900000c80200800cbb003854803a17e6c80018080018d18d9c88014b36fe000f008642770000808088080011b0ea390803208035e7006e0c805a080ae4900aa9880480881359000028810cd22250005006acd000041c01e800380c0638001608023ef03ea6c8116022dc0010e03184c0126b22f6802e20a01cc0004089d840026080011b0be84080161a460c003204d150008808000614e0660800e080580d0044ec80f63e2df800e80806b87004d88801e06828c000c083ebc00380635240016031338002025d6c800041071300072499e9c00aa6b6d8803640202b0008608009f701c3c4803c08010210011b4800a08007cd001f98804e080008308000c102bbb500440800a810028dc81600800f2929fea482d21dc3f00006083421300080c80a8,
  0x8007cd010d64803eab12f8001208001cf0f3ddc808e0800e87004458800808001f7080022300e4890052080c64f002cdc80e608001670c620881500b52e802b20800b1b01e85c84a408008e10047748006083be33000080800a097bcc0062431b1800880800101015618808404731000123126fc000c080cab50024cc801ea5b1a8000c08004c10426008024080259310ce48800c086b66f0001e080081057100060279c70001e08000ef02144c800608025270572d8800a0800ae7004e0c8018080be9f0009e4802408003471efb04806628a6d0000608001910800985008cf5008431d9f400860800745005570813e01d84c002808000e517accc804209f6c00006080006508002e7033565001e0ae228004e080563f000804804e080062300e4c08008148f90005e080fbf30001d4842c0800ceb003cb4801802c994039602d840001408002c508003370185a9000a0807faf009aa480200801ca5016874804e8f34e80060,
  0x800233123464805e09330f100001880e4021600002609e624005a08003a10127008022083b1350005ac80143469b400d8026c8c00040942c6900000c8044486e0c000648e3780078082d001000088801e0802e97003f04802a0b07e8001c08001a500ea90800e08d3df30000348016080dfb7002178803808026b3000e38800408043e70005d0804264125c00aa0801d87028a78802808006ad37e588800e1cb7dc001e2a901000820801df500309c80ea020cb8000e0805d19000854803c083e8400420802b690162e082d603fc94036a080006b080011504b721000c080247f00d638807808037a30034f8800863abf800660800095307c1c8078080f0c00b20800359012558802a08668cf0001a48054080051510a55c8006080035f020ee080cc080357d0036788038080b663002f08800c5ee88000524d64cc003804685c001e080c50007614771400063399480012,
  0x800f4d165f78805a06dee4002a024540005008010b10051e080347ab488000c08009a3010e60805408003470161b8806e08051df00b23c802e024fc0001241d33c003ca92b3400e4080011b12663c800e080092511ee40807e080033b16bfac85463b2018001c08008c3a34280802a080032b00a2e4805a080de7d0005288008080014b0f6ef8807c3a39b00096080202702412c81220197000142039a2c01b208021dd0009288024080128f0c5f50801c080077901a8f8801e5fbf8c0032080109d011f38800a3aecfc004812b8a400060801ec101ee88805a04d2ec001408000e93c7c9c801608009770027c080120528b400020adff800dc08002c50af02080560802b99007054802a0800d790015e0801c2dca9800aa08023f9004e74803433831c005a08002ab00610880c0031ab8006614f4540008080044508004a300b775056e08000d3080022d059b81027608001f71983e48008,
  0x80021d025800801802f370003c5ca258004267a46c00500805fe70298c480467c5fd8008c0806c3500073080360800f290014a4804c088244500003c803c081784300029480440800eb903179c80d80238cc00e208f2c8032a08038d7015c0c812c04f074001208000df1657f8803202b51c00a00809c11007c44802008022a300175c80166bc868012275c404001e0800c2f003338815a0801f3900a9d481620800c8301fec080386b971000244aacf8007e0542cc005808011f5010ac4805a080047f02b158802408124910007e08006089bb5500003c804a0801357004340805a4e93c400180800f7f02bfb4803698cd10000602186c00a2034ee0007808006d908a890817a08012790537a483fc084d285000074805208001cd8381a08090080003508000b36df801000601b9cc0048258e34010407e88400b4156a7c018601c7f8000c08000533209908004,
  0x8003ad008370820aa8551400740801b2506304c803a080768b000240803c02c05800140802d9d06f6a080220803ffd0004d48008707024014208062d7001c0880060d617c000208e5fff00002880280802c4100322880500800b5d02e6a8801806ae08001816fd380006501c1c007e28d02000040800f7f019d28804a0800943063e448070080335b03d5cc8026668a8800ba2a82dc004008001d313658480fe1f71080016089fd1f0000e4801e2a8ac0000680db9400500800d8703b074801c08021af03b49c80200803d9d000d0c808a0809efb006ae88168170a8803ba06e6140046080008908001511237f900420a0415700000c801808001b717dc9c800804a9d40058080642101e054803e08b02cd00002880dc080004907b93080cc3af3c8003003fa680024080403f0003f080c80807f15000ac080c00805c770008c0801c08a9aad0000a8803c08016070317d0804208045ad038bec8006,
  0x80c3650011a48042080cc2300013080101abe90000208059ff0003a48024080187f0380fc80700800175023fdc8030030ec40024086187100005480060806f8f001ef0804a08fadc0012080350902dad88070035718001808000e90111d880200861721000118800a080020b21384c801e0835f5d0006188068268d08002408002650800295040e21005a080071f06fc34802208018c108a94880d208017ff0044c480420eed400162059d24034e080083f006ea083924f204c00240d4044002808000d308001bb014c1d000c080269f029514804e340e9000bc0a3a0e9000008800601f40c000a08352f90002b88008501c8800a2a340140036080019903e048802e03b454000e0ac220002a95d4040028080008b0800101062bed005008006f10098bc801e0c4ea000521e126c007e08003e512ba00802c0810b95000418807004207800620a3e6400a624418804c450ac500040,
  0xc17c40032083fd930000e08034080a3e7000b5880680b7f2800163ac44c0014080ee8100481c80547048cc00044dc69400a40ac8ec001e08017e10023208010080059901128080e6352b8c001608001af03f04880b427eca00080080028302e6a080880806317000d50834414eb28004004351801ac0803bcb001d50807e08b5fa300001c80069900f8002e080871f0008ac800e0802cb7002090802e08000e5080042d03744d001e0a2eb80036080033b00492c809608003b98c7f00804208007c38f064c80620804603000608812408000a708241080cc0801a1100ae78808c08004250070c080040f0e58009008016ed09a068803260cf2c0010080253100069c80320800101a0c7f0802424e608000607ab34000a081019f000d98805001f0b8004608064c700bbbc8108080006110f7648272081eeb1000de88598080181d069f188026089abc0012081165f0003b880540372e00006,
  0x8003710a2144806804e67c001e08050710112f08016080156b015c248014081551500154480b408033a100724480300ff394006cd7afdc0040080669500c1ec809ca3e0e4009eca4cf8000605f9a400d2321a28034c08c8f4d000060801808ad7ad00003082040e578802be077e5c001412a35400700816f5100009c8006080235900cf48802092a298003c08030d101f9a0800c08008a502bc18804e080025108003d700e5c5003a069d080032228dfc00240800277007214806c45380c00300828013000adc802808022f70249b4800207d6c0008e08016250094ec801a0826c39000550800c081d13b000268802a0806d7f015b0c803608062d50009588010080d2f10004988050080563f000908800a08000e5080017b03b425018c6720b4018885915403940a1b5c02583264e40002080000b207ec0c066423b5400a2020c90003608001af01ca74802a0886300016,
  0x61523c0004022014004208013df002538803042ef880006028eb4001808004ff19151480300848e5700003c800c03144c0024080009508000bf01dab5018c269d54048c1ba854001408078fb00eadc809a08005ab01b0c0806202c4d40022087678002c099b20002408006df004598801e08003e5077e1c8058056a6c0098080abf1002d1c80120b4d88008402eab0006a08000ad0fef4c807a36d688002805d3a8001e085a1c001a0807a5f00765880069a81e4002e080008b08001c114622100721de89c003208021d700f7e8803c080045506bb608148080017b00b97080d20ee62c03c83d138c02c406f344008e41f208002c6337a0002e080010f0b994c80120640e0000e08165050000ac803a080127300c210803c080782b001158800229b0cc008e080085100b6b88008156e7800109d72f80060080024ba13ec88036,
  0x184df4006c0ac14c00f2bd0fb000181f0820002e080bb6d0003fc800803c00400160a2558007808013d50bc0e8801808006f72dc5b8802408000c1613aa080da07346c00165c9f400120080005903bb8083603decc005340800251052d58800e08003d15a1d8480520803805054948800808001a328c8088018080011901db5880120802fe700c7c48084035bfc003c254404003c0800c9564e62c8010332ab4000e080769f00020080240804fbb0071f8801e08010f306273480340800713014d84802a0800a31011040801a089121900004c8042087f38000a080028d0cb574801e0603a800141929d0004008000f102cc10805054d97000a60801dc5052254816e08f598023015a3d800de08016930010dc804808bb24300001c8042080f4a90002a8806620fb6c027c01c384002a04e70000ca57aa4c00022af84800100fab18004a,
  0xcad91c037832af3c003c080003b08001d311529d003008eadc005c0865f2900008c80340800e170089c4806c2fa4a40032080268f0150e080300800823a5ef00803c02a928001e0329cc00243c7cac0042080bf8d00938080480841f00006080243d0009348054123c8c004204b5d8006a08000970248648030521ba4005c0801d8900151c801c0802c81051ce4809235fd50000a0d8c6c001a080002990324880600800c41152f4880160801c2b0007ec80c062ecbc06c270fb08003c08006f10907c08006080aef5000f14800a080008903dfe08096080094d068934805a08013eb00a140803e0806ffd00373480a2080914f0002008024080ae800ee0804f6d00b1fc80204c906400120ebe0800360761fc0010628ecc003e269ad00054739978002423708000160800f670aaa54803c08174290012e4808a295428000808012b90851c88016,
  0x80074f3f52c08018083d8250001d0816c0802e3f013fc8818c0a8ae0014405eba8005005e83800ac0805d3d00036080320313f4001243f528002aa57d84001208030ef01a020801607403400380800509099c64801208506ff000220801808001d3037cf0805aa382440030080058108008c3002e05007c08003e503321c80241ac8a40122080003d3a0868800c2d9e80016008001b102d9c0831a3a4aa4002208002bd62758880240804d0f000300826407a32800b4a2549001f8b156a0000e08021850008148024b35bec007223de78000c0c2d8000220806085008e5c801e080008902130080620800985006bd4806008175d5000b6c8028baa44c00020800047052648807c25ed5000180800f170af200807408000b50800443018789006008007db037078802808005ad0295688072088f75300005483f2048c40004e21a8bc000a08118510002708014087ad80172,
  0x80b1bf001a2c8046040b7800080804855017b48800c01f6300274080030101426881c20801d7d00951c802c0801e8901622c8016080018d080019907c5c1001a081ec9100035c80121ad508002a0802737006ff4801e080009d61dac8802a0800c734c744c80160ba528002c04c580000c080332b02ea688046083fb5f00003c802c6741a400b20803b5f0011a0800808ae38b000050805a08002a103785c801c09e6ac003c0800c830476dc80024d98d8004e0830d5100063480340862c2f00003c854009095d900002480080803f79000b0c802e915fd8000e06e3bc005a0800da30293c88042080079d01307c80460811015001a58802408107e7003870809008b9e610000308050080018508001a513717102200802581003c3081380800665002a60800e02f414002a04a6f0003c080083f005398804e0802e7f0006ac80220492d8001409cc100028080394d005520801423b648003c81e6c0006a4749fc0056,
  0x773af4000604f9a000240801c4500e038800a0d3eb400620e9a40001e10b25c004c09d884000808016330013e480ee08002b34128008120081fb7d0000c080c029cac00048019c500008080016f080017b0420e100120806a070027dc80a608093190011108014080f2230005188054080021d0143608046091a3403ec98f7d400941bb214000807240400840829e75000794801c0800cfb011874802a080254b0badb08050080037700e6f0805a1d01dc003008029a700319480220800b3f03a7b880bc08000e50a58c0800c08000bf080013901edb9002a0811f630007c482560800cc7012258808008000a708001672249090004080077901aca0807e0803209009b6480f204f540001c08163250001688032269404001805ec9400586f645c006c100008b1557fc803c025a1c008c30c154008208950803240248700032da3ac4000a08072f5004e188014080dac3000b508006,
  0x9cce4001e026a0000360b01840006080043f3ca158801201d304004e0801b2300a0c8801208158c300017480180800a9901baa48002ae301000421b4cac001e080098f0f37f0801e260944000c0849fa300040c803c0b19bc004e080403f0028288064080148d003480809001c1a0001801d4900060080138b0e8770801e748974001a471d00003a08023bf0019ec80900808f4500081c817c058874001208033d30124d080180803e6301fee08022081110b0005c480020807027000c088048284d6800284662a80030137928007a437a0400588dbae40120089ab40248031fe400100804531028cec800608005a703a398801a080f8dd0003ac802808008f563089480980800989008ce480a26ecf00006c0aaff80052100001308001073b22b500540e517c00423f12a804c80801517002ec8803808004a90a5e08801c080015108002cf0137a1001a,
  0x23317c0022cb0be0000c0e305800140800e4b001720801c08001d3080048b00da290006080085f0110f48038080149f0060a4801244799800c408009ef003cc0860045dbc0032a0741e4004a9adbd8002e37530c005c088d4db000034802e498138002acbd39c002c2175c4001e13d180000a08032290457bc80084de5c4002e080020b0abf00803e0800d3f070bd4801c37a30400140a3cc40066bd1d98003608005f3005224800408067bd0101f480322a398000100805053006ba0802c01e628003c9c88f0004222d91400408628e4000e057730003c0801675001228804c08492df000060803e2a82940072080ecc9000e0080b8080088305f7f08104039718009008098830008f8805808002d711fd7885c609639400160800dd32d690080329800e40018080056505000c805808015250015fc8066b453d0005a,
  0x1ad8c00882821d4008c080064115e62c8054080aa35007c1c818a0801a3f0b2c9881ce083c1970001a484f808010250098c4801e2d6390006c0852aed000168807a080394100048480064e3d48000608004430073c4804608036070009c08036550374004a080260b017440806617278c00300800e6b02aac4806c08001c1080048101219d008e080152b23922080260b962c000408008e90088d4806c92472c00300801475029ff4800808df50d000044802a02cbf000482d8aa0004808010a300f650803a0880f590000e48096080ba290001b0805c080217d000868812057db38005a0813ba30000ec84bc08003f508b75c834e080038b014050800466232800740800fa72ff4408034080002f08001f31cbe59002a0800f471111bc802422fefc006803ace4000a08042050005b880241fa8b000360813a99000234804e085c831000048802a080057700c21c8032080021d0eae90803a08019930046ec804e080e66f0003c0800e,
  0x67f574001001a7fc001e080011b014f288054341b50006008007db00285080620802a2500570480363c0ce0002a08000a3129b2c800a0800e951a31d8808024af88001008001bb0800287019b790072609f54003c7acd0c001a0412d800183981380052084e14b00006c803c08005fb081da4802c1103e400520800c2f873c008012080249b01484480420800b2905596880864dc2340072080043f0800511004239001e080351d0028cc808a0b8b28004605a9240206080383301ef80835808000e511433080720804b5902d3e481d6033340021c04be08004c8e4af0003008000c701a5b0800808065f30005008076080299b000abc803c170cc40006080875b00d23080060805d170097a4800c0800517010a9480a208002bd0ae978800e080050b0ad7f4800608000d3044000801e88030c001e2ceac80030a872b800520800d8136cd2c800608007f7605bf880020fe1ac000c,
  0x8020ed001ac080460802263117cfc80e00c224c0136080005304d8f881e805d868003c40d440001e080350900107c801c0800503003ce480381d3804007c080ce47005874801a3c8d10000a0930d270000248068080136d0080548010059c940026030d60000c0295a8004ebc1e54007e0802527001190800c08072550020a881180801efd002b9880441194e000700800065080017b13c681000208278a50002ec806a0814cf500229883fc36d23002c6080061f025d5c8006039f6800d0080377506d878810e0800a752286b48030022fec0102312fd8002a01ffa40014ad0d04003002dacc0010080042508006a100825d000e0811ec90002e0802e08000a3ba4f2c8036081a68000e080063d02b97c800cd9d1c400a0046a4c0014b7278c00306f1b7c00160f7d7000920219bc00fc26135c002a08059f302bb8082ee41bfc40528,
  0x378a08001409e986f000010803c127df800b24f0bb4005457bf4c00060805323027420802c336998024c080387d00319081cc082c6ed0004c88026023adc005455e24400fa08003050152d08012080b50d00024c801a0810ed90021c883101ecee8000c0800eb9005a608080031ae00028033ab0002403ee380002080010708006170163b500043c9c2400501e142c007613ae50012008000b50321908066261a44000203a7e0000608003596bbfac80b43044540064138c9c000217d9e000340806ffd00040880c8068198015408000fb7b9900814a08000c52c4204847a0ef178003608ec14003872b7bc0046080c88f000690801477751800544657c0005404c76800240801597000d9080120c7250100000480060800241048e2080040805c0500f378803e2fe7a4000608006d30320f0807c059418002c,
  0x80004908001a505325140300801b55028b308048049f2000320800d0306025c80720d58f80064127d1000060801bbf006b1c801e237fa80086083136900005c8024082a4eb0003d4801e080013d012bd8800a040074003608d525900004880120822f210000fc80e422f68c02d80801f0d03fa1c802a080ae9b003a488028080230b006798808608009850070848022274f6800242296e000860330c400d8080977f0007f4805a080283f000c708010080049d00b8b0802a0801e710740c4804806885c00242d71ac00540800617020574805a08002230779b8803808005ad003ae8801208023e303f34c806601ddf801a8094cc2d000018814a080085363084c80e0081bc9b0000d480fa080010f029d3081dc080a80500056881020800b7b68a18480fc080032b0b1d8480720813b2f001d9880280802a6b000fa88056080135d05650c814437187c00660917a8001602783400a20807f6d00343880120294e4001e,
  0x2fd02003f40818bcb0022c880140801a6b001430806a08000e5011bd4808002c65c002a02f878001c08014b7099db08024080413b0024a880921dbec4003a08002950d5c308018080217d006660800c0dcdb8006001afb8003c0800907002df080de52de2c015202c6f0012a080016106894c8122080014b029a8880d80817e570001a88004432d20003c0804a4101e4f8807a12891400300806e03000c04800a084967b0000c0803208005fb01966c802a030ef80004080002b17c400805a2f558400e419728c00622c3e4000ae0c830e50000048022080013700e52081f40503d800282459e803da08002f9007da48010d719b400180802aeb013dc480420802a250009608008c715d000a608000b303dcbc8006635bc8005c0278c0006408000830f328880bc753a0000220801f7b00150c800608018370fd6b0805a08027c50ad214806208065c500af588034,
  0x801ce1000dbc806c03393c008c0800301004e3480343eac3c01a408001fd0f4884815602e890019e093bc1100000c81ce955e4800080b70c4b000008802a0a1b1c008408001f74cbe74800608012bf00c2c0800a2f3364000e080254300b3f0801608004c100a52480260800c41201038802a140bdc0004a5518400a26a65a8003eb1d27c00d80a4c8c000c11957c00b2063870027044d6f0002608013af014e4c8058080883d006fe4803e082e59b0004d8808a0a631c00480a2b5c000c06b45c000608e7b1d000010802296acec006c07db2c01a628b03802be02869c003a080159108e9088044080002f08002570b27f10004d231f8004e14c154002a08043e10238f8802c080758900040080400472800008705a30002a08376c30000bc80c4080835300aa7c805013e34c002e08008bd0802f8809c08001d30187e08020,
  0x43fcd4035c0800bb9002b4c80820800be9001458802657230c001e05ace0002a0809e8f00100c8006080187f0044c0805e0809e230010bc800e0800e0915d388802820923803180807b010004388168d3e618004808001510bf44880560801c2700656c8028080181d001adc805008026ef001c54800608000891247208004086c2750000d8800e606cd4004c0802c7700138c802a080220f005af0807808016e110da608350080383505e3c080fc080668b010b0881200805dd7011ed8802ac34e3402521b65f0018002795000040801d210360488030031128003c0801327130a108062080075502cee4803c08000e30642748034af16940020232f2400a00807939010adc8012080bfe3001c98804e080236b00c3cc80180672cc001e0b17e0001208010790faadc800c15ea0c0008185ac4001e080021d080033d018ad9005408001af08001fd012d71005e6e096400ae022428000c08001070e31008012,
  0x8001150bc464820e0800b57003b58805493fae0004408003e508003fd006bf900c60e854c00d20306c800100800c8902fc2880a401bdc000c40f9cd8002408000531699508048080011b03f1208044080069d132bf8800a0800e7100585c80320809e33000460801e08008bf0055b480e808206ff0006b4802a08086d7000d808086080011b04260480840801c7300157c801c0838809000204805c08056230003ac800a080013900e26880140804625000640802a08002ab1bc51481860800c1100efe082860a929c012c08029d7083f4c800e0523600052204c54004a080103f000f88807c0fc51000800dccd0002824bee0002a17178c00660800295005ac0810a08064c1002774801c01cf7401620800a61004ef0800c0829759000318809c03eb20012e08034a502570c800c0800649010dbc80100800049080012504bfb5002608028d90009808018648670000a0f99e4003808024a100492480d21b25b800e2,
  0xe24e00010181d400062506fe4004e2b57a0002805073000a40829165000d28846608021f100cc9c800e08e2ad5000020802408021fb002738802a0350e400120795e000b20371dc006820ecb40030081396f000ab48046080003b222900803e081ce0100057480420800071029000807042d92000620800ed101c7e4802e08002e308fa008012053094006c080235101cc14810e080083f010338819208012c1050cc4809e213388001e08002f5052274809002dea40060066d3c00520b5458020406b4c001be1bba1400cc0b0d1c00460ca02001b00805e490102c0800c080307d003618805080c8580006786b0c0036225bb0005203204c003c84a59c0026080055d2c70888012080006508861c80d00ddd3c002a08003fb18ef7080025aded400c483d84c02c6237ab8005a098da40090,
  0x301840162080203300625080a24d9e6400a01b4284004a01a048002e080017f0139d4800c1848240024080548f001044800e11fe60004c0800089024fd880480800223bfbf0880360817a3b00093c801e0840417000090803801cca0009a080406700879c8036080010d07fc808048080586d01bd5080a2b63274011a0588d800420250bc002008a1e3900001c802a080bd5f0062e080180832a8900013080ea0801e011231fc8058080f13d0021848126080157d0026a0809208021af02c6b4803a08003b9578418849e8869a4012040e12c003808ceef700002c800a08009c700ece88042080010702f81480680581fc00720975d0005e08038ff0019ec8038986bdc00ae18ccf8000608012cd001444803c20b564001001da840008081da670002748012627050003c2f8f28001c022080002a0803f0d0003fc800808003f101c834801810e1e40006,
  0x30ef40032081a1800120807e790020448054044a740006080acf7001db0801620bca40012080004f08004cd088e01000ecbc65c001e0801159041d28802808006551c3398801408014a100cc70802e69920400480c1e540062080024b101a8080cc0804f7b0246c8801c8b413002cc0811ea300014882f838c9b800ea0646740006080016f01333880e00a1d663000008802a0cc46c0028080337f0218ac802c1b354400065f5480000a01e78c005008032d10004cc804008079c9001224804a0e82980118080410905140880bc08086d1000370808250d4bc00e4081267f0000fc803e01df3800123840f40034080002b0c330c8012080086905326880540800a930020108038033b0001c801f2b001f232f09c03780801da51844e4801c08001c14e9dd4801a02ab50002e3408b400440c3876300000480460812a8700084080180c98d0003e,
  0x17e4c000120800da301a3e4811e1f25a0002408002cf0061c88146080028d17d20c8046080017508001a50bce810062dc1ef400de7ea400055896fe30002e0800f29136efc8080105de4002a4e2ba000100801f7b039a8080300804043000720808408002931173a880a2080c293009414803024831c00a401bd7c000608002cf08007c30060e10034080007f08000ad0a0ff90008295748008203bc7c0084080743f00330c80126a0068004a08001df0800779007ccd005a66cfd000ba04c84c001c080069d0155dc80180800515080094d003655000c08002dd00575480421e499800200412780046080006d08000e3042e35013ec11b5003ba87fd4400724222380002080074f00a9c48090118a6c00a0094dcbf00000c803804cd7400369a1c38004608061f100063c805009fa940024080341b004bdc819cc0639c017c56619400780cac8e100000480ac0c468c0030,
  0x80075501930c80a02c2a7c00260800b2991793080be0801dd7000b9480c804d5cc0084080227f029af48126042cb004ea40de4401b808041ef00dc2481144ed92400ac0a1e1400a8ac8bac0020080a65100cae4801e080832d0128e0801e5a0c44001608046790014888012080099b00416480124b3ff00006025e24001e04de380018080245f000a9880485908080048081dfa50000a8806e08096d3000464804c02942400f605587800682283b8005a08032090006ec81740801acf00431c826a0804193000ae882280800ed105016881e41df2200018082457b00063080780803f3d02f7c080200800e1d002300800a081949f0000b4800e085943b0000b0801c10db68003c037f20003008093730003c0800ccde4c800a25264c4003005259c000c2f87ac00b03d983400a208019db0027b8801602a72c00245fc1fc004a,
  0x18817000160801733011f3480300809bb100adac8018080284903a97482b2080d6c700057080f6080f23b000a1480085771d4002e040d28003008003c754c7c8801a50ebf4006408003ad008724807a08017090062488094449dc00042b0af3c003803be34007202f1c8009c080394d017750800403616800e65674fc0054bcc7ec00fc061bd4017405cc6c002e136c68004808a1c170000788008676a48005ada40d4001e080082302e678801008005170172388054334da0000e04daac005208000c101ae20800e1909cc00d2024aa004a22fb71c009e0b18e000460256bc008a0800071045600804e2bc0d400780800167068544800c08009430142bc800e0801613020a40801869a3f0002a4e1e34001ca0011c0048081c4930004ec8018083b3230000cc80060801ee30b94d880080ef7380066,
  0x80fa6d0003dc807208000c102bad8803c0697f0000a08005a78bd3f4802006f5cc0012987c280004378810000623bf5c002007545400f4080289f002b44807e080052f00b220805a01a1e4000c0811e8700129c80060806a75001c08800c08012fd24a1d080d439797801c8022d38018c08000c70bfe6080b88d1f50004208001af032ff4821808000fb080011500f065001608003e5263f10804e0803775000a148260080254301e9dc807808056150143ec802486845c005a08018d700f3c880d20800139287f2480f60815d1b000de8801c2a1080000c0808e5100ccd8803e08011d716f744801c08001fd01cb9c80660802c93040608806608001bb1f7cc480180800b5d258984800c1b6cb40032100000d08000e39364d1004e08af0c90000348132080be0900053080f00800b6f5c5610811e2749bc0036cb5b48004a082d17500032c81ea08009f538508083380800fa7011dd0801623f7cc00081896dc0012,
  0x809c67006f30802008001070e5f10800c0801b73071068800c0875f8b000020801e04bf7c00a81ba82c00106c9c0c00028c35700022156c6c00120802afb001ae880422b1244003c08035dd011b2c80183f1d04001e1e98a0003c091c54f00001880f8080025fb1cad88172080f563000654815e1bd07804b0049c280018080189d000aa88006021dcc00ee5d80a0003c05716800360800679002cac804208000b308002a5031189001a080392f0016cc8198209ee4002808172450010448014086c8ad00004c80640800dcd02217c801201a31000660803127027264808a080010f0c0b7080200f07100052c2a8ac001898e32c009245baf80004208cb00018080158f010260809808013d500793080580800025074700802a08008ad00372c810a08034d301218886b80381a8007208244bb00096c801a080103f03a430800c16a2e800583b7978000e,
  0x800cb3073aac8068081102d0005e48064080ba0d00018c802a080150b12993080a40804b6d004d38801e2be49c0046080001d15cae0802a08042970005dc82581d310c0014be954c00c008026c90299ec82260802ba9001a288296a8745400460574500018080079d1a9ac0800e6cadfc0016065c28009e11b04c001e080015d05f18082560805507003f84805008008f900f9c4804e0f0cb8002808007090022f8807a6776cc00040808a410019d480681bc0640006507a90000a098e32f00000c8060895b0c009e051fa0005e0a35a1100000c80e60425a800100834b9100040880020ba694001608006bb3e65c8810a08021f5005a0485980800a750065f4803e0802135077ac8807879b7480132080085f003acc80640ed09c001840226400061016d0001808013bb36b7c08012080013d0c240c801865b68c008c5c288c01a42be574005e,
  0x29fac019408072d7015d5481121ab050008a0805cbf00c2c4800c08004fdc990248032080107b020b60801268b85c008a09dc1dd000008800607ae8400280800c11039534802608a3a71000080802e08190bb00051c802a08009a9036330800c08010a3002fe88042080008925cadc8074021c340058080061f0fc8f480d49e0ecc018415be8c002409f32d900000c800608027370012d8801a1c613c0054080051b118f3481b4080682d00981c814c080357107910c80108af11400020800283214c88804872720805740801edd04bf60803c0fc2580002144ed400280807eeb00594c802a0803daf028200801a4446f4002a08013d902a3c88018b7bcc8006a85b02400b4788124000e0845ebd0000b08040091ec03000030801e08035bf000444809208009590f0e508058026b2000200813f870033a080a80816c490004d080ba2d7a5c002215bfb800200895f87000038805e,
  0x3b1fc010a3d05d0000a24c57c0002023758005808004690960a8800e0c83540012da47d8001c08019ab0b97f0800e0804357005e0c800608006ad080083f002c190010080103943d8f880500abef8003c1d01b0007608014750df4dc80120801e2f001c208012080006d0fb13c80060317d000120b748c012201afa800340811bfd000de0801e080011902850c800608007bb01e34880d411a1f00076080023b333a74811608001f30800355008cf9038e08062e900168c808c4e1d540024080069d0033d482380800443080049300a77d015ecf0550001c0800a7f03040880180801b3b1193e8800681c93c000e08043330018a0800a0800067096e64801a0800107040768805208116db0033e4804e076818001208483c500008480021e4d30000c080644f0174b8801eaa02b4020a05c2a8018a0810c03003b1c80069bf328004a6a7b6c00ca065040015e08000ad08001194a73ed01e4,
  0x80b22d00ac948036024c880010084471100043880de0800fa719b42c801e080138101596080145477d8004c0800175067ce080182a5e500062080ace100049c800a08001e7007e18804e234e1c000e2330e000dc080031321eef8801208031db017994813a08026c30618d0805408001154c25c8802881b1a8000c080139302fd00803e0802e39008fe48064038f1c003e0801cb50007c0823ea7796c007e0801877016248815208004c701a17c83643d4c9400bc08985e100002c805404cae4002a048ba80058080065b005568802602220400300800101080021d04571d0072080629b0008f8806008029d5000c98805203e97c00180800409006dd48018080037701bd748048402a2c0068b6020c00400800a31046fec801a080030102833082b80b13a0055e03a2ac00643482ac00420ebed8003008000ad02428880240800815005970809c0801cf300c1988018820b480012,
  0x800ef9000f188164080b5fd0016708172080022d080037700b6ad04f208002ef06a3388044261f2000040811a250002e880300811fdd000168802038d188004622d66400320f171800067ad86c006005af740076080013901d610803e0801345016ce4807c080062b26229c805a080467f007ae880b6cacf2400c0084417f0000bc800c083907f00014c800a08138ef0001b0800608b0ec000208021c1001c00807608008410117248032082c6fb0002308076082fba5000114807a11c510009a189504001a08001df0d62b880662f5804001e08045bb004b2080423d2de4008801aa6c000e7cc4b000366c2fcc00300803aeb03e4a4804e08294dd000098804808039af017e5881de080044920a264800c080011b02e11c8032b97f80000caddc0800520d21740044956af400ee080010f19e4208030081aa8f002100804a08023bf053e9c800608001611e1fa082ee08036bb00d7848390,
  0x41b224001419282c0058080033b0b564480fe08011ef0fdc48835a032dbc0058084e04f0000b4800e0ce46800820803071004bcc8006134fe80018080016108001a5014a4900121886f400120a1c70002c34fd68006a0800083059f4c80200803c6500110c80fc01c90c0072080cca7001048801e081add700104c80228fa4380030080e39f00052880540800977003a8080a808293b70005d081380800c95018840809c3ea7380230798cb801ce080a2d7008734805a1616c801e00800137080060d01247900a80242980084466dc00006080014b4dd7b4804c08000bf2213648030081c8bf0005f480243a1eec000c914b14000208006a312af28806a0800d216a362c802404283400060374100032083193100042481900bcc64005a080075144b4e8800c5f9520001a080758b00359c80161f068000540800e6b00dff880300940080020081898b0014088040,
  0x801a051bd30c80de1dae50013c6f7d88004212b9f403446030c4000408007c3001ee480385ad3f400e80800751166a1c8048086511d000114801a0d2a00001878d15000360804dd700030480480801f510f30348030053b3c00fc1c61b400520833c0b000108801e0bc1cc0074080060d00916c82b208000d335fa1080460806bbf00698480240fbe5c004a0800371018898804008025ab00bf288032038f9c00121f09a0004e08003550383b4804606abd8007e0a9f9b300000c808c025c7c0094080d1d70004d4833008029c300104482180806e77000634805e022e30004817ade00018080146f0b7d50800e08002bdafdb848054314884000a5b2438009e0800f310017848012144788000c27c0e0000a080162501af04801e080d6030020d0802618703c00cc08016e5002bcc821037549c0216040ae0000a08012731f89cc8030,
  0x2764c002a896c68007608001bb76887c8078bffcf400664b68400092386b0c00220803ec3001cc8803c080321d06012080082cb130001e257384001c03f5ac001e0800e27007620802a080279d0d7b8c8006586bc000d80804061056eb08008080f4df002b00810041f100011c0808c5300b4e8801c080033d2e941080540808867000c7880440abda0004e08015912f9fcc805203eca000c0080023302f6a0810808007b50cc9f080240808995000a988008117fc8008e094db6900000c801a080002b0ee3b880e44216a0035208161690000fc807a08000bf026228807223608c005408011e701639c806a081375100022880140800aa902950080761355ac007e08002bd0800773007129006e08003fb00def4814e0802077025e6080d808020c303a0b08138100000b080001d797e81003e141d840064081c20b001a648048081df7700009c803c08126a7003b948026081c09f000e088024023b60002a,
  0xe1478000a08bbe07000024800e13f70800c09fe668003a08023c9000984803006714c001808001b114633480128c05200042080052701d1cc80b608001df008a70800a080001d08001c9162c55002015911c006a080240b0796c880320f39ac024608549ef0000c880280812fe9000ca8801e24ea3c005c2f0b24002a032e4000120813c0100244481c002ea04000e0801a21035f8080f402dfd8002a08002f5004ac480b4080008b01e3fc80200801db7098584838e11fb80004208007f708a48c8006080300d01413080240800071080042d02e249004463b420013c087b721000138804e08003470c038480300800f431d202c8134021734001807756c004e080669b00098880461e2d3c005a080006705fb68802065f2b8000c743f20001008004a9107340803c0808207000258804a47e2ac0004081cbdf00018c80ce080113901b43085a075f73000820369540008,
  0x80625101bf38800a0aa9dc002a080008304335080321fafcc001c03c1bc001e080043f1a3c2880e00804513005cd8821005106802e60805d7900465c80b0139504001608001f362d90080180398d0008008030a90035b0803008053e900041080163a8774002037ef34003c07f9240040080079d02c904801e08005db00fb10801e08002ef18fffc802c080043f00e5b480a653fa9000247c564800084725f800704f7aa800bc08447dd000040801008007c94b3ba08020019be0001e2b91fc010e38d998001e0802089008d2c81c00805d9501b39c80740a7d2c006a0800c89065c7080c009618ff00003080320c90d40034085b6c0012084f96f0002a08066080aac500219c820608004c700cb788106080155f00251482e4082a34d0003ec80040800d850c573c801a08b043b00003880a891f088000608003970800481008abd00520800ed5011f58801801a4a80068,
  0x72be8002a080a10f005a84805008003df004f6c802e08002870800529007699007808000e5020328803c080038b019320809605498400300801d9500867c8108092a35700000c83a2267600005c0d5488000a116b8c003008001512559b480240f26c4000605b0800050080153d00112080720803941003ba4800608022f70008b0800a08010870019d48032080083f0a292880820a175b500000c80c21d4370014e0800ceb10afdc82d869701c002820ff1c000e12d4f8002460a13000280800371355020801805cf10009e98938c0030081f65700080c8022b7b0700062593c5c000a08003350800407006589001a0b218400840801d7118ad4480e4062b64015a0800d8b09960082c096ef80002e20f154014a0862f1d00003080f802bb2000280437d0002408015d70060d8801a08002091e2d2c8006080564d0003e8801e0acdb4001c080376100669c806e,
  0x8006a301d8d4804808010a502664c804e08341290005b8805022f478037c211290030c08028310028c8800c080261503cd808050d3f760001c080501d003228802608031db0011fc802408ddfc00f402bf7400ec08001b13d757c80100801df50078b48008080043f01847c804c0804c330003cc800808034d300514c80340800d3f009ce4804408052eb0003dc80c00801b5501be2480ae090e2ff0000108046091b3c007e08002570186d8801a0cdb04001c0800a9f00489c80480800871b2da54801403f46c001e08096fb003c2880ac0801b65001fb08006080c7bb0040448048080006103645c81b808002e30322e4821a08b52350000308056080015b07937c80580800dfd00bc94812831532c00de0899b7100002881e00805bf100db8881b008003a909fc0880c469b6a0001e08000b502472c802a1000013492690c0080a6e80002e1741440006069258007a080034706a9ac800c025e5c001e08e88dd000010801c,
  0x80e791001478805a56615c003a082425d000bd0811008017b906c4d0804e0422a40100092fc400060811bdf000168807a138cf4000abad4a0009c01def80018024378002002e138003695832400240800df301dd4c80240801271021944805a0800869001ce8801e0800e1d03730c8028080139f38dccc8078080035f08007db0044ad002c2f852c000608013af00a16880be01ad9c057808011390894a4808a5e55a8013613ebf4005c080856d006f0480287b58a4002027475400423a31f0009c08018c1117bd880600800d0f084e6880160816147001ac48030029a54003608003b30c2b808080918f800078080db910001f0804e0a93940022080149900c750805a0805b2500810c801e0323400006080051b002e2c803208003d1077150805e02ac0c0006bbfff8001897219800060800b11206ebc801408051b900535c80040d2ccc0054,
  0x80fd6d00043c81aa08007c30132b8814830d81800ec0bcba000040a2258000c080013781ba00800c150dc8008a08c6f4001e7e3d08007208028db00131480247d2bfc001e080011b14e830800e1f2cd40010080046397782c8050b2073c001608000e50db55880242e0b600038174f700036025c340022082148d0000c0806e0462f4004c7356b4000c08018ad00fa8c803e08007d3022028801008a654d0000188078443fe800c807dd8801fe0f8a7c009008000bf1c4b54821471da44000617cc58000e03c7b4002e0af41000120800737027bc480241ecbdc001a0833ff50007308016081091b00023480380802e0d002fb480220801993010170805a080d7b10005ac80b008016d90017e48066080031300695080a2082b0db00023c858075d6a400547610f4000e1d8fe800340808939003480800c1e66480008,
  0x27220004c0801ecb001c98801e9939b4005a0805cd10008e8808c080010d08002bd00d481000c417308001c06f63000a40a09a8027408012c110bf00804e21a9440444479094004e060cc0002008016b50029008028080010d00f630801a03e7940006080a41d000ad08012080f38b005bdc806c461c8400460f8868003631e66c000e0800c6d008e608048023ff000fa035a84012008fd8a7000024808408524ad00003c8050080093502dc44800a3c41a0002c0804e80012080068500cc5c800a0c60f0001a08002d701cc04804635d21002be0842a2500012c815208002a505c810801e09372c100003480d2168fb00108183680002a08041110284fc83240af42c000a082e30003808082810035e08004166698000c031ec0002c3c47a800280800101080023b02218900600800223010428804e08058d302c30480420804165000558806e,
  0x826940010b3eb0c00b002c6cc0004080640100045c800c0802047003cb4800c77d78c003e4f5ec8000a042b64005406e4fc004803456c0054080075701182c81d60c305802bc08da227000030802402bbd8006c080d1410018f0801e9ee05c002008009c700c634805a0800fef0017c080300f446000223472140020080060d05b0c480585025b4007e11c8b000921b706c0046080097100270084161fc44400300800b5102473c802a1046e0001c0800bdd003b58802a081a4e300198c8008080357d0374b4800cc35a8c002a8f9e280028d3bb5804ca080440905195c801008012af002ed4800e330fc8001687146400300802861012c54803e080016f1f3150805408033b9001c58801808000e90ed628804c0991800092081d77300044c801c0800409044a6c800c080017f080049d018c550134059cbc002208028750132608020,
  0x8021f10aba20804248267c00069c9690002008003970442d0800a080040904d76c823a080009708000ef6dcb49008a08005030132cc8020312ae4007842e7740006080017500c368804808bd0800b4081443b000640809608003a145b744806432cea400aa0804b3b0030e8800a03b93400c0b1fffc00e408041bf034cec803e0805a770009208030080b2fd000140801e081b9dd00008c80b47dc83c003602c950001803748000be08002c50261fc806e0803b9f036ce8815402e080003818389000100800bb7002c10801e080068500a104803e0801ab900ac7880e2a7af9c00e61e9bf8007c08027c50007b083d4732ab8003a09ca2c002a080254b0068408006083364001a08000830d4c00801208003b302482c803a0898def00007880080351b800880802ec3004d88803806d628019e0eabd4000667c91000660800449017a6482ee08010f10101c88186,
  0x80010d080018d0633b1002e026fdc0006036798003c53fc10003008000290800061080c71401a073b3400160813019003750802c08003050357f880ea052a2400160800dc700cdc8800e080615b001204800a130b4800aa02707c016e01989800e817c928002a081c41500017480380955240090087b3df0000ac804033bfc40018083746900009c806008014bd01397480aa0803b5f00040083de0ca0a3b00000481e40808dc50002dc804e1035600030c8808000240947e8006008016ed2a5238800808006b9007538801e6f4a6c0016080007f108600800e06bd7400240262dc001e058160000a0801ab1005ab4803004665c00a40800c310ddf84802a05e25001a2080b39300417c80080800b6f0c06ac80220969a800440800e1713d95080fc0810159000808801c0800371027f00847004bfe0000c080b989003638804875e198001c89f9400030,
  0x5f33b000300800cbb003ad0802a09ad8c00040800d8d07c29c8024080028700a2fc806c0a095c00740853e4b00013c800a08003e512e028805c0800035064a0080d2080611b0190dc800a5908f800320800d032051d4804008001bb03a6a4803808058a90091dc805a080149900334080c641234c00d66b3e08018802ca580058425ef8008438a6c001b205784402c83adbbc005008000838a7a1480a054441c003008004a900ed9c80480817ae90001a4800e336fe0002208026ad0158648054302f04003c085578700006c80069546f0002c2505980010080ac390031f880b603ec7400360ab92000e208071c300198c800c689d0c001a127bb0003608190930006ac809cd2011c0036080b26900658085500e21a00062be6c3403a6077c70000647f8ec003069cc84000e08009c70461a8803488abe00008,
  0x80044916cd54806408061390047648038024694001c08002f53010a4800e094e28001008001df0320b880682ae558003008307810001b88280080097103f5e880de083030700009c809e08004b1012f2080360802bf3002eb480600c349c00a0057c9c01d6080bc6f0002a8802a0801b3703a3dc800c020444036a190728002c082d5c50000b0800a080dd15003c0c80622e5a18003408000c10156f0805a54582c006c0800119017ebc800201e3e0004201b5ec003c08000e5080cbc8082080019900a920801a0832c4500011c80180855c6d00027480c47101fc00900819db30001bc801e0801543150ac88174080016708006f100af5100d40807c37000a48806602e544024a165be8013806eb9800260813f690001cc8072081435d001868801e1903f4001c59a1440038803e6c004008115a9000a2c8404080a4e1000334800a0816abf000ca880500805c0b000f2880760804d830118448056,
  0x8ac95100006c802a0824e0b000078801e0a0014005a2800005663df8808c03e8a0007c048228004e05385c0002080258100879880040800d1300864080901184a0001a01e57400160800061041640833c08305510001f8837408077210004a0820e05007c00fe0a490800460805ea50066248008b03984006c01b0a4000c0801e2500215c8034080248508087480380822483000454800416929c003040059c000e02ffe00012080587300ec6c8030cd687400660806065022bb080280804c5500b4c0801e0806a8700087c80605b31f4011a080217d116bb080320802351019dfc805a0803be30011a880227a8a7c009c08083e900083480e6080119b04a650844402e2280118080034718a5a880d8434cb8013211bd4c000808003cb1aee5c801ccddb74000208022ed0683d8804e057cec006408002875b1814807811a8dc002008028d903a9048048,
  0x80dde9000ad4801a0efb1000049ff1f8000e08001070c38a48048080098902a58c8054121f1c005aa81e80007291a1c40364080d9b500012c80c80d62f4006c50903c001e3340300022367e0c003208009fd008df8802a080385f000a9c80465bc7b8006cb50a7000f003909002a6080094d00353481440278dc0008080535d00a2a480ee0813e770013b0801e080264b003b4c800813105c00840801ff300d0fc800c08025ab0cc19c8070601d1c00260800e35001e38801c0801093003de0801e3090e4000e8fd788001e080174100127c8082cb9a48003808001eb168028804008003a10800517005929008c080586d000340841a8ab7dc019e38bbd000c0034fd001980802c41007be08072080e1c100014c80280801d390043148026080155f0317e0800403aa580008080050b0215c880160818ce300126c8054027384000e080da59003e18802e,
  0x85713c022a080007f080038f0315e1004e1f6c9c007c0b198400c60800e9b141480800801ddd00036586e14005e0249d8006008024b50038e8801a1a55a400280449940002080178d0c5200803c0819f27000f98806c0800a6f02bd9080660803b9b0024d480a612532801aa080067f002e8c812c0c342c0008080052900641c807e0801d53001060801e0800c11096664800405f5a4008008003f1248aec803408000fb08003d702597503f212ea50001cba925800f851e0a8007e080136d2dfdf480120399c8000c0802f4b07abf08018a20c4000160802c590017ac80802d88ac0082080006d080009552d6d10078182be000020658240066080b7f500035080160b4eac000608112a500016881205ba7d8005c08068ed0146e08082080160901449c8306080353301d43082580801d69007320819e0800c2f001c1480140b75bc0040080052f018534802a080043f2dacc88072,
  0x8007610370e08014525d58000c08034d301ea60808808777d70000f080080800a570037c080460807d4500023480200800b3f00170c8102080094f07e3d08046080188f086bd480245aed5400120800241073218803805be3800600800c77097a088040064e78005c0800ae70473b0803c22143801ba0827cbb00009c81b608037a9001ab880d4d60210010c081eff700052880ea080243d005e4480500851bbf00005c803c08005ad03182c8184080099b00feac81be08012970f776880060800f67005cd4808208000c50189a880383de6680016123654000c08006fb02bbfc801a73d2f00076080036d01c9a4802c08cb39b0000948178a6164c0048080aee5000a14804e077eb000200803cb50005f0801808004a300304080040b305800360801d1b07365c801a0800139018a48829426b4f002e60800557008b7480480800059293004801e0808f71001b18801408053450166f0803003179000ac080f9610014e88042,
  0x2f9ac400780800bfb04c7bc801808000f10800151231f95000a08005150082b0806e080fe750018d4804608006fb011ad88098bed1e8027c08009355c8fa08160db79e004b0080017b2d75c080320803cdf04936c801c080729500021c800208033730012a080064f492400100818c6b00009c802408067c1000834800e0803701016ff0800601ccb400a0080254b007a1c801208004ff0580e0801a08004191ec974808808ce62d00003c80cc0801c4f0881f4800e5768f8000a08000c7058c74802008013d9001d9c80844604cc003408018670bfb74843e080690b011058801411ef40001808007d307327081364eac2c000e080b56f000158802a080121f00157c80340380c4008c08001d302228c80060dd0d800060ddc14004c0369840050080013d08002bd04d24d000a0800a8507afd0801205ad440006080003b08001af080e210068bbdb1000360802e85001a74802403063402c208007571aa7f882c4081c4a10002108078,
  0x801a2d0029448048a1d4ac003a080099b17ff28801e108d74004808002870323ac801e47b440001408051d3005758801245218c0024124894006a03f13800140800e7501ef5080160884527000024808408049d303e8ec802406a194004e2e2198002a08003f10800755003d2d00200811333000704818608012230252c8801c08000e5022740800c08007d300b2f8803008000c505bba880a8080056500493880243fd6b00092081b6d3000c44818608007cf36ad80801e080051505aa3c809a0805671002970801808004b107a8e0804808010bb00c7b080aa02dc940016080021d10cad0826008593c300005080b2433a7c002a0807b9b000348803c0c1b600036127f44002408018e50038f48090081dd230000fc80420802fed039738802a080005303c48c800608199190002b88086087633700011c805a0809095000218802808001190aca28809e08006bb1169e480360801de1002650808808008f9414060805408044ab000828804a,
  0xab18000620802a7303d8bc802a43a008004608e1d5b00003c805001f3c400e408df20d000074802808001c100900c801e031d88000c043ad0001208105d90036b4802a0801525001ba880722c78ac0330080036d00551480080809b770070ac847a080a8a900017080b808005cf02ffa080ae0803623000b1c8024080154000c080107b063aec806208013190054a0800c0800745493e28801c0351300072080be2500522c800245fff800240321e000043b6f580044452a1000100d7df000b408067790169988002840904003a08004cd026490803664da54001a08000b3080038f01ed11000c01d218004e0801433000d7c800408000490800139051d45000808006df0fd64c8076046338009c4eeb80000ebe5ed40064080017500decc80d8080004707e5ac818e0800d5504f55082dccc77380450083dead000188800a08002e34f0e3c801808006a1004c4480061cefd8006e,
  0x800241080045500bded00cc03b0d40030024ea40058080010faac0948084a12464000808037df004f9c8018aa22dc01300803b110024fc8060be42ec0080085954001c080368f0138e480308c1b7c012c083424007857d4ac00a2080066500db6080e046192002e808d8f0004c080018d080028701bf7900ea080079d04c8fc801808000a7103224810a0e81600048081589f003250801e08143cb001edc805e08000c1022ff8800810212800c408007550195c080deb0b56c0018080701f0014ac8038080002908000672810a500120800fd902ce40807c080024b00622880f008001a30284b8804405a0a000a81dfff0004618e0dc0090d808ac03fe8e91680180080268100ae6880deb469dc00d2024b080082080007f021534800208000c5059800802408cf6c1000058800a080abd70002c480140ab61400481acda400f4082462300006c8032106e200010,
  0x8086630012e880b208000a354ed0c800208086ef00023080d2668744000a0802e9d0026e88062024e54003ca36abc000c08046c7000d0c801c09a1f400de35769003860bc63c017a0801ab900cc10800c0800f4356ea9880108b420800325a635c0016980c880036080647500050480aa082d6730007d880ea0802141000efc81420e9610000e1576e4001e3b93f800f6329bb40054080015d162bfc80061af79800587d75280032992b0c004c0802e1f0092c480360801f1b0163e0803652e90c000808120830001f4814208008ef0034e0815e08001cf08b514804c08093b5000abc80900801c1307458c824c0802fdb077b8c847c0800a93006fd4801801a1ac000a302148001e0812cf700338480121218a80008267c680028028db801040800e3500d4b080341c8b58002c080ea350020b080180492e00036063d240030,
  0x8ff70007a0808d23005e9480c008000fbbffefc8022082e9c9000198802408008ad35c0d0805a080d55900015c8036095125f000030802c08d4c2300006880e80806ebd015e888038080021d0192588052080232f0007148030080235301cb24812e032a68002808039910016388170080061104e098812008004d50589488046080305b0552b4807ec2e2c00018080033b840e708048080025902508080868d2744012c04a21c00b4080878f00b03c829208035bd01a97080380823461000d60808e0800b290147e4800c1ca334004207a1180024081bd3f0002a0803808001e7009290801e33548c001208000a3080018d040c11000a081680d0001d48072080041b2bb5288044180000dd54670805e0801ad7009714801209b85000de263664007408001af1bfa1c80186b2c9c0004242754000608005cfce51e8802602e03c0100432ef40006096990003608004a902316c80660803611000ac8810208041650004bc803e,
  0x84afb90002d8801808012af00b28880420bf5dc00b2080038b0186c0809e157d2c0070085e0c00c8086bd2f0000d480661579d8001208ebe350000348052080003b1a4c00802c502358002802fbc8011c4b1120040c5e66f800d2080955f003bf480420847cb30000608012109be40116080125304457080480807ef7000400804612231c003008006bb002ea48014080015d1a27b4805ec25b9000260b93b7d00000480427652e000ba080036d010ec480780806ffd00025c80d21f4408002206bbec003c084025b000054802c084b22f0002a480349013a400b4080146f004b9c80ce084a0c30001b8812008004c108006a3005199002e0800c610fe91c800e0802a55002c208034c680b8000c068460009e019d0c005408005771f39948286080051b006090821e2a5e64016e0802bf307af18800a10743c001485792c003408002a514805c8084080067902ff34804e,
  0x80083f00485c800a04dbe0000c08000e5080018d0c2539008c0360b0017e08002950c4b0c80e408000b308009a301683d0126080135706f4e0801408000df08001910f6ff900960ff31c011e065e5000b40800bfb017598800829246804840800647003f90800e036b9c002a08001010431208058080b0410093f0802c47b7c800465f007c00060800443006a8080d2096ad3d00000c80020b50b800120a5ed4002aa348a0004e29b2f400ea0800a21002390804e080158f05e4d4809a08003ad11bfe0804211d384002c080628d0187fc8040d12b84005c0801c1900f24480ca974628000806b8780046a1d024003c080b21300030c8084080215f064df4804808007cd0032c480320a2a1800400218280018080184d11a978801e62955c000c080465d00fbdc80da0806ff500b5d08484197e0800482c8a580066080031d05169c803008007f70892ec80300802fc3000b94801a,
  0x37b0940028038ae4033614cac003f8080599902dd70800a080138702e98c806c08178d5000bc48002058520002222d43c000e8a2180003c1678880004080006b02b5008002274dfc001e0803b5306de40810c04591801a4080696b0003608060080107900de60801e08001af0800277035b15000e01d2e800580950880002081546f002344804803eadc0030299b8400340b3784005608118210023f080fa08013bb2f9cac81da30433801aa08002d7060054803c08004fd013f7480026fb908009c080143b2e59e0802a0828c3d00060480180817203000fac805e03d3e0007a0f067c009608002695b1080801e080064d00d4bc83f00be5c400360220a8010e1aa0c400100438e4005a09da280054089e7790000608002432be4007c04449c0048080cc590005dc804a2e09c000b80802a5f0143d08060080690d003d50800e,
  0x806c590011508016080076d79e4d4804a08039e500dc30804c12b2c80056080e8ed0003ac800a0702d800480801e6d04d868804803e0b8002c080020b034c0080242c9d9800360803af300074c8016080151f004560804a0e1f04000608001070800293095381023a0804b65027fec81022a417804c8080207d098db8805a080254307fa54800c02d93400760800d3f1542c0800c28e79800ae099a5f100000c800608042b500e040803608172e7000d7480060800779428ef88050080015d00ab9880900805b870009e880220966b4000627a1580060080b1a900028880382e5f68005808000671b469880840804bb503e850802a0288e40012084151f000078805045d0a800401bfa68003c08003fb004a4080620802a8300061c8192152ac800760801d75062b2c80840986afd00000c8024085a8bf00003c800c0410f4005c5de3e40010080078d86f39480120818053000108803c080394100abf0804a,
  0x81467b000624810855748400241c8a440158835d0c001208016cf0d5700800c09a3b8000c0865d0006a1ffa0400e61326d004a892d8a000060806e7b0018e480ae0801f9100d12880200801d99005798809c507800000c08000e90177f880d2080202900093480e406fcac003625e61000ea081f8ef00127c80100801b3b008d9c80127a5578005c080990d0001c0800408009ef58ea988024019cb00044080aed1009788800a080240b004104800c0a2c6f900000c80d2080121f0b89f8800808049730004a8802e1fc554002008005b31a296c8076080019970b300801a2ada54005e0801db70f903085fa3339b401bc08050ef0004d480140801d410012c4801e080f0010001c08034080030131fab8806c080bb91000300800c01e40800260e52940010080425b001f5c802c080201d017bfc8046039438003808006490028a8801808edbf5000038803008009f5bb22688084,
  0x80b6e10002d081d64364bc001202f5600016080086900774c804e0a0b48005c02dfa00066084b29f00013c800c03ee940064c4ec0c00086aad8c00060f587800240898a1d0000b080966137fc004c26d9b4002c10f4fc000a08012310125a0803236f79400ee58ea20023c0f7f2800240802da1044f20803a08002390c66e4800e08a2900064022698000c10001c90196b080d203e93401340801367004084813202bd0002f40891c8b0000b88006080033702301480040e3a24001208039b3001aa0806ca6c368006608111e50005c480080801349002ddc811208000e90800355024349003c6e4990009c080019902bcc8802608c9f5b00001c80340801f850031748080088596300002c8028d337dc00f6080ec4d00010880066085ec002c03f6d400400868d6500002480840248c400780803a1500416480080800bcf00509c8028,
  0x803c5b0003a8806c057ae00012080003d03ba24805c080334102d704805a13e2b0001c07537800a4ca0a5002bc147f1800ec08000ef41dd408046080062b03af5c80120870c3f00003080141eab58002a04930400540801db707723c800408006fb00c7d4803c080052f00de3c803e2729f000300da27001f604d9f4026c21fb7400303d3a54004621b0a0000e3854d40016042318001808082f1000498803c08000ad037ef0809608002bd011dcc81ec1570d400da0aabd80040080022d12c1f8806e08000f108001eb037d8d006c035444008a1162300042026aec0058082f5130008c481ce0800727007fe08018376fb0000e0803c850005d4802408001cf3cfd9c80061f5c80002809b5b00008080f635000b20802a0ed03400a002febc001e47fdf0000808000672f144080840802d1f011348820202ea640462,
  0x169040003a08008270188c480fe08004bd015530824008ffb470000108130484e30000693f00c00cc589d94005049eab4001609738000560803ebf00286480340b96c4006e0802a97063c70803c063a4800100805399019ba880142cde5000460543240048080127914e2cc800c08003c7249b1c8066080b66f00207080181a7ea00020080080f0028a080360822ab70000c4802e32cd7802f00801f8500096881f04f489800542222d0000808008e9125660803c9ea9f8036a0cb13c00e0033b3c007263cdf000100822aa7000150803e080038f08c56481060763c80032325a54000a08af63300003080241f1a48002a84d53c000c966e1c002a391338002c080cca3000310800a0c282c00483547ec002c09677f500001c803008057ef019cb4809402e3ec01ee143510024c08068ff0132288160,
  0x6f282c001819f20c001e08001cf010500801827d4d0001e08008598982cc801a080008b168fe0803c08006d9021aa8801e0800481018094805e47fb50007e08003d1044d0c8036035328001a0b627c00120800a7502015081ba04a634025e08002e7006900809604598402ca08002590800581006241009208014a1003d7c808e080055d1cec0080020894e7300004c804003bbd4001a0803d790041a8803a088353900005480f803e65c007254580000d6079bb400500800a7b3542e480401ef2c400260c8ca8006c08001cf0f45d08006080008308005c9026fcd00240800971008ad480281a2b2400140800dff112cf4800c080078b032a5c805a01c9e80046085c39500006c801a036ea80022b2161c00380b8ab39000004804c2b8a74002c02da6c002808008e935b83c82a22fdb800024019fe8000408023090014d08008081919b00032080ca08013450154d48026,
  0xd6800c007a08690c50001608018080a3ff0057b081720801a050eeac4800608002950800665006d810086230fe4001e080116f0464988160080c2e30029b883ec23cba000d08da8000240080279b001c808020c8adc0001803cc10001e08000d31a788c804208001a3080059901a5910030cc51b000160800a7f966d7480680800095080032b01dffd0010080cfa9006f54803605b0c8001a08004a932ecf4805408057d1000524802835dcb4001402978c00a0080024106e3dc809007c764002c0894d4002803369c003808012b30012ec80280804ec102e38c801e080052700bbb08048053e80005016e0e000283c22b0010e08004e1543e0483fe0800d87091978801e08358a500059c8058655be401c40623fc0228081b8ed000afc807c09ae540096770670002008002a1008e30808a0397cc00660896787000050803611ed440010396ffc0012048540002a,
  0x57a5a0006040d120003ab0c40c00180216fc02f408098b10072cc800e08008f90026f880300801d890796588072afa5cc005a0802203020000811e080016700a2e4802c0801c8b0b0b9c809449b7bc008c08059b30036d480762234400014c8f7f8006c0800c0b00ca40802822bf900056082e3b1000734802e095da8006808017b302e9d881980da7f8003a03c7bc002a0800047037c2080200801d210e0de0800a080018d0800223041e15005a08069f700316880fe030bbc007c08000b5042bdc8224093b0c02f8100003b080006d049df501c2080ea6d00016880140803b2d005140804e0802263000ac4803c08011a100425c8016080001308003b310e001003208011c300760c802a6ad9f80012095983f00001480340840c1900006c800c04e8940078041bec00622f56d00010080007f080043f023011005a080047f45bea4800c71b3bc0008086db890000a480600800067045cac806a1b01200066,
  0x81799b00019881caca924c010002fdcc002486562c00300815f9b000144801490fb54001207f6c000460aaba40156128598009e08034e1069bcc801e08004b10034d0806645d8340046080010700f58880380b2d0050000088070085b867000078811c08001cf00b870805a08009e3dbbbb4801e080015b097b40801e02828c0028068fac00c608001e701efa881520966ae90000148316144588006608018b30045e480020800167024278805808099cb002298800c08004630417c0800e2f25d40052280000308000c1953f81013e96cfb4008c0801e1300383c80f60801fff088a008012ae500c01420801c99137778809e019cac01de1bde6000900801039080940805a03bba400328146a800222951ac000208005b301a860801e57ecfc0052080b005001500831e0813b0b0001a48080022e7c00460aa1d8003c03d740007a050f3c0036,
  0x8044d70141d480104e191400180803d1f067a048026158498002a0806b2d010834810e79a2d80030080cbd100020880947e24c0000c04b618002c86d1f0002e019d34005a01d4c0006cc87a98005c02021000360801e950014d4801e080013d080064d00e0a9002208023c902994c803e08019cf00651880661d1ea40088080229110aba4810a08019fd0569a885322cc58c00120ca1100024080022d094fc880180687a800ba0800f6b03815480c0058df4000e02d2d8007806d478001e080589702e91c8010081296100012c814011bcdc003c0817e5b00026c801608082330001f88006080094f1e17c4802a0800305018c18800c0391e00014080549d001e588024080c4330003508006080030100c11c800670785800121ffb4c00d6080017b18097880240261c001f401f7c800d80512a8001c0804b1f00c0908164080010731f6b881f0,
  0x2847c00061be8c8004a080038f01cf6c801208016e5004790804008113e3001dd0801e19965c002c081948f00019c802808025d9002eec802a08002930802c8801412bc9000e4080221b0c0d18802208103bb0047c481320231c0013806d47000a208086e90008648074080132d00352c80b4b5c774009c94d1dc016e08056ad02316882e20c92cc0048080224b0913fc80160800095080013d04a749003c71a0f0002a0819c450016a480500c0e40900000480be080022d08004a901bb4100d202ae940008050a440012080df7300039880160af4dc005a18a2a800b602567c00280a79c4000608000350ea240806808242090000b0801278f1340058080306701c23c80e40800df3266d5481bc11649c006219c7d800300ada8800700869e800ae100009d64403480500e396c0060987484008208000a7034ff880aa01ebcc02b6087de430000d88242,
  0x22f39c0004080094308547c803c08000954c8d14800c08003df005dfc80023dace000600876945000020801646ca940026086931f0001588004082cd550000608008523af00040091e3000440d4fc8042c08001a510d330807c0232980006080b46500945c80540801565000aec801802730c0552084764b0000f0800e03e08c00240803d03010b44800408007270213848096084d011000318801a01a0540030084b8bd0000bc80107778ac000608050e301c27880020800c77140f9c8060080187d002d7c804c0800a750ec6ac800e0802c810012e080100800c11003e408060080094f75f3008044080510d000ff88046080048100b37c8018080a03f000e7c8032a4a6880070113c88013e0804e3700063c8026080074b046e10805e080215b04ddcc8036084f7890000d880d49b55a002100470c004fc080d27f001e18803002b488000889ed38000c2ed5c000de41474c0058,
  0x663e24001c3132cc002423ee2400360800b470377a0800c08021fb015108800c080074f117a508002b305b4003a7f8648007e47145c00ec40aa8c00902d2b94008245f180020a03dd4c00ea0912c03000048801e0802329007b24800e080102502b640807e02278c0010080030504a8bc83ec0800a63001654801834401400540805d4f000d24806c0800151080038f012fad0066080015d3840d0807008002f508005d500ba31004408016cf099608802808097f7000678805678cd7c000c1f41f40046d61a78006e2bd66c000a0803b8013401e7f000420800df32a404c805e3b09d0029037a0300060986570001605ec5c002408037f700cdbc8042080e1bb002628829a08010bb002b5c800208009fd00422080ac9b1f4801580801169002ac880b4080006d0d2290817e49e684000e0e7058000a08ca681000024806e0420c80096,
  0x80188f00281480260a9ec80054080078b04a6c0802ad37e9c0036080151f046700802808d099f00003080360801b410363b48030678f54001203edc000a20e97b400a808005cf00270c850a080003d07f90882e80800959007218800602382c000e0800097080010108cda10034082fd35000378800e55a32c005a08005d1012f58802a080a00100044c80522b4550002408008bd01d0e8800e080127d00f22c8028080220f01238480200831a4b00014c8078bbd2ac000a745ae80014080c64f0017f080a8166d8000160a6452300000c804ab200400018026c90003c0801da7001228800a05b3440062368bc001980569b003ba0800e2f08dc1c803a79d9e8027801f89801020801505306614804008001752b9fa480180d5e04001a08001fd08d3d0801021741000900245100044201a1800c633719c00364caf30002e4a75f40014,
  0x825cf7000620805a66a75c008a01af680034080033508004a300d5f100140800a615c6288808288fe9c0260055834007250a860009407f72801aa08005154901348452081a0e1000800804c0803c8900142880127e21cc00180800773003744804856f1fc0012019ce00008080d2fd0001908040080b6ed004f50803204a824000601d060007c0805e730003a880082bf70800169d751400080609ac005a081dc6f0000e8804e4c9384000c0302a4005a08100fd0002008064334cc8006c11ca60008c363d28007c080091d001fb082120800e3b002bcc8376080002b08001013a23c102e43f0458001c08000b308001c91dbec10014040cd8005e081eeff0006e4800243d518004217e10c002a08018c10032808012080064d163d5c80343a9c44001208008e1c585f080726cfbac00502620f400061afcc0000a08005d101d9ac803c,
  0x96f9c4000409f03c002408598070001a4802a08000e966bc88801e0e6034001e08013f30019b0802408e12dd0000188038081165d000838804e08005d502ac7c807808006d316c60480340804e190032ac804201f4a0003e0c36ac006408000df080013713137d001e12f4e0004241196c0020080bacb002c748016130ef000620800e7d008b9c801e0c283000540d4a6800284e7e4800120526bc00b40800a4900d01480d4422324006404bbac00c6022a7000c60801433000f3c802a0803299009e10802a183e4c003608000c501821081ce080018d25731c8530080057704ab548018d6c63c0010082450b0000fc800208009850da48080120d5ff4000407d7540042080001308001670c663100422fa93c000e0800b9b0655108046081c8910006248002080006124c8e0801808003550ab250803a03cb4c000808003051d9764803c0800bf500143c801c08015b500d4f4800e,
  0x169f10000ad086540006080103f03bf10800808004271e5920800a04989c00180801f850abe4c801a040888001002611801040800185015c4080180979a55000010800a2dff840024d5d224008a056ee0000c3360d8002c021dd00004084a4eb0000d880de08005650e8e84809c08007f74c39d4833c08007d301319482ac08003a10480fc81ac080042d00a604800a504fd8005002c7680096080bb0900547480c608000b308001370a02e100480801b3b004510800c08008bd0b4908800c024be00094080044f005fb8800c087eee3000060801a0814f210033a4802a163558000c60f980002805a63000060805e39007044805c080020900a39c80481753c4001c082decb0000fc80120800647711d8080302d516000480805bc90004b080200a155c7000010813c347568018223f0440208081f27100035482420803a27000ac081148089580282080061f00571c80b4,
  0x2e564012a752e08003208365d70005248034080138b00306c800e75829000660e6adc002808006a100b4b4803002564404e6c00b880030080006d16fff8802602e99c001e9228a00028d2fab00020080043f01f8b0804e08002a12c6bc4803c732614004008035dd0414fc801208007ed312e2880200800871150e688006080886100259c802e080011912ccf08062091581300001c80f00325f4001c9bf58c00020256d000840800db7009848802e0800011535854800e0800cb5183fb08088c34380003e2cd7340052bcaea00056a2667400400468e4007e080191501abf8825a080170f001ae480a208002dd3a94c0805e08000c708001613ca3ed0092313a200094208c68018e4accfc02c41d93b401aa02a740008a080300d00352c80165ddb00004e0803b5f04f884800c6db3b4003608005bf024f608096081867900096c8092,
  0x8bae1b000050801c0800d21043428801408b1b0009c3916e8001c0820b5d0002a0803e082852900005c800a08dadbb00003080240800f07071e08803c08000c7080011501761100180fa7a0000631c5cc000c38946c00600800d2b0508a4800e080003b080017504cbe1008209c60c005c08b054008208000111b68a0801a0ef54c002a2a1648002a08003b90332a4801e107e18002e080103d07a6ac8078100002f8bbfb4801e0800f470f474080301eace00014750568000608022210006bc804208000c1179af8805208033c1005bd4809211d3a000540b5df80460087f9b500004883089a349800460aac7c0006cac7d0004a67fed4000a474f180002081f49900067c808a6c1f90000c080429d01d768802808021e90a0cf8801e080227f00819c802a080055d0085388066084df2f00027c8006084c61f0003c08014080033d0ba74880280da688008408000e90800223051841007a,
  0x40261c00663b73a001fe9fb644003402d33c00600a134c001808051f500044480722d9438004a01cb6400340f117c0072080e6bd007488800683445c0042c7774800440810f690000d0800c0ea5d800781b30280288080138b0235e88304080025103cc30803c310308008c0802b3d000dc080361c48c400ee080061f080062f0058c902600800a3115cbd8805a080125301159480167557480042080010701cf8c8006903ca800448afbc00006160fc4000a50c5e0000e01d44400108b64940038042d9400b8080a27d0048cc800e0802e3f00a8c8801c04b4b000a42a6f6800461d5bcc0062203d2802d0080581500b1c8801caee34004e0080006b255600801808993a300003080661151c40006155658004a7a08fc004208000c508003b3016761002a03a9f4002408085fd00bad4802a,
  0x7959ac00d20807f31009bc080f4080230b017658834e0800265048f0c800608016d30033f0801a08025f7030f348054080654d005b24807e08004bd00944880665f180c0028aef8c400260800359080045500d431001e080059500c314809a08000a3126f00825819a3d00012048bf4003e0800287034310802243b18c0042080025104d778802c08031a9003410804808008f90028008078080077900db108018080107932cce0805a7d6594002e080001f0883b0c062080b76d0004ac80d2c5318800ba0c94eaf000004804e4045b80322080546d00867c80180801a6b002eec809c0a31f4002612f860005a08086c30036ac800a0806179017bf8807a08ae31900003480ee0800ae72f7e288278c7d038007e0800a21008e1c8016082ad8b0009f0804208409c300006c80320eded8006404620000200888579000140802808000c571895080140800fef01ac98805a0804fb700058c8016080060d023c288092b0b69c01ec,
  0x70e04002236ced001f808004251a84a080de0801ad701ac34801408cfff10000148082080179f00ccd8803e0800067080011b2913d5001e0800277026180801031b7e0007a2f62b4001e0804b130011308036083f6bb0005e4801008016bd04d10c801409d277b0000148018dbe89400180800f6b040ae4800c08075d10090ec812c0800d5503607480301c45b4002e0890f2b000090803c0800b5d686aa8816808046cf0293588122a789dc024c0801d4b00af9480be0fa17001400350f000280801f4b002e80809e46cbd401ce080020b05d0f880ba080011b080014b01b08d00841465540064080091d001eb4803201d600001206ead4002802841c002008000950cf38c807651c1e00024080096b38ea5880380538180022080008b14c0c4804208001b70538e0804e082b77500063c804808010e7000fb480369254b80096080035f03e40c80120805eaf003d0880a808001a50800449009a39000c08000fb8ad3508056,
  0x80009701cd20800a08022bd001f44805a3db4c8001816da48004808006a1004cc880e07a09a800b80801709000e28820008012fd2ba87881de0f810c00a2080004f080013732905900320801ebb000c5c804634ae98007e082e5b50001a4810e08000c709222081bc08007d31276f88080130b38000c06f19000104ba7d00020080047f003b3080520810c1900242480080ed41c0012088b65700002880360a4314003a9d8cd8008cb565a0006008401770000e0801e1961b40036090e18005a08003e518f46c803002bad4012ca4c98c00b20802f45010728834e1d853c00360800167080029305f2e1001408000df1aa488805a0800d1f017e048070080016f00cf6c802a2e2030001a059b54004203d618002e080119b00227480440800ce500203c801003a2e40006360c18009807ce58008808035bd03d66880208106c80022aee9c40038,
  0x8033a105aaec8054131ae400140800137080046903ad1500040809b2f00036c80420800edb008f8880200746f800662da1b4004e080031300a1e0816810469006ee99e91c0008080044988243c80060881fe30000b8802e2383d400140823a430008bc808808000c7058c1480360eaa98000e053474005408032e900830c803a206ca00078080048100d2f0803c08013ed1055b8802051b278000c0819a1b0017608076b0ac9c0032076690003a08013df0032dc801208154d3000e288096b300f4005422bd2c003843ea24000c08001fd08866c804605ae10032cb5332800d00996d803ec08070ed000b0080180801ce100461080400818c0100021080306d1af0000e9d7dd40060c0bb9c00280801cf903366c806e0800b1500c238803a4d44d4000c0b81dc00120801529023a488020078578000a080010108002870ac5e5005405a6b4000e,
  0x800301080055d005725002005265400040a632c002417355c00420807655002fd0802a3d7b5c001239622800360834f430007148054636054000c0444e4007a08004cd0e9ac8800aa03e24002410e774003c08002ab047d6c801808420d30002348056080202900a85881c6080969d00360c8032068a580012080375d028bf48012080028308003370073d1004c1ccb7800120803457000ffc806c080060d006c84800811918c004264ab88004008004fd0113b880aa080077302e00c800c08039a102957c800a057738003c066b70007208079af00054c82581416cc049a0a0bca3000008810e0806439025d5c804ea55ff0003c0825817000118800c080016f08001f70a0b21003c0807c6900b7c8801227b4740034019ac40024080122b01358480421376700036080032901d28c801e080678500b598801a307a5400102041bc00de081131d000288810208fada500003c8018,
  0xe744000460803bb701047c803008a45c00020827e590000d080b45130b80042047f2c00580bf6f4000c0800a490269948026080457f02cb70804c08104bd002c2880da084d44d00034480168ae68800a808027a70f5b38806e01a1f4011a78fae80060080051b0106a880180800907005a5881b6084717700004c815608057d301b3d0835a0818ca1000a9c813e07c4c000220f30cc002408000290800061187b6d005a6c408000260828eef00022c8016b9c5f80012082276900126c8018084c663000324800c08000530d5cfc801802298c0006080035f01ec6080240272b800541128f00060085899f0000f080fe08012410033bc8006080085d0025a880340804a570192c080240803bb9052d88802a18810c009e0864d27000038813001d568006608002a12f0154805008005bf2f9a4c804e080003d53e0008016b68eb400320800aa9003a90803608284b70000d4869ccc5bdc0034,
  0x86eddd0001b8801604ba2c003e0fcdd00042080098500517c8036023cc000d8ac1890006c080005308003fd043d390010080010d2bd9e88072080050b029c94803e48b7280046081244b000384803008052a50115a4800e080493d028f10801e0804f630003dc809c027c6400e8080033b0556a484c8080164f000a5c805408010a50139448212080010108005bf01cd3100164a1294004a0b9030013c08003cb0fd9f8814408006fd0603f0801a0819c93000424804e081068d000100800c080005907c808c03c080030500a550801c08011d1371868803608001f30a2e34800607dc40000e1fcbdc00100802011000c84800208033ad0057808012080017b080032b02354d0024b65c64003cc3918400a80802b3300115c8048080385701b344802208064850006d88032080033b0292f4810623f3e80072080ac3900ac5c802608044290004e8808408002a1029990821a9aef3c04c20807a9f0007f880200800eb10057b8800602537c0006,
  0x7d98f0000ab578740026080099b01b670801c0800a6f96b718806608006fd01926c800808004b100a43c8016040290006c079f0800600800cb50057d8801e01cfa4008c08001d308002bd05e96d008808001670497dc841008021c1000dac83be0a40280122080317f007cac805202ffd0003e0750ac00280cf474006c0800edb0032dc804408003d7080055700cc65000c08074b900058c801608036bb001380805a08049e1000dbc8038c5e63c00400806aa30005348084751f2c001208168110001508002c83144009008017ff14a5cc800408168ad000aa4808c080041b4a41dc803a08070cf00025880140800f314a91b08016a0c2e400242a288c005c080024100f244802808001d36df68c801e08001cd01cea8802a080184d0622bc803c200000b2b5b94806e085518f0000b0807806ed80007608000c708000df115b0d017408020290022d4867e080023300e2b08078081f693000540800e083e08300055c80520801edd005a008014,
  0x80b28b000a6881140838bc70000c080ae080f95f004d3483da3a69d000360c6fc4001208001cd2246608022100f44001a7fa698001c129c3000140bd638000a1a32ec0002080006b055ff0800c08011d7057428801e1bdc3c00a0ca368c002608051e300bdb08034d35678008408003d12b7520804208000e33d42bc810208037030004c88006080538700228c808c37777c003c1f3d24001208024dd0386d88070028ab8004412445001a201f5cc005c082ceab0004648012080015d02d410801c0816a9f0000a8805427d23004160a5a840294020c44002eb9ce80001a080098f0066448028062a84002a01a80800240800eb1016c2080b608026ad0b075c803608002511250d880100c66d80030080037104f158803c0819379000f90805c08001b108001b707b0990096a47d9c000403660c0086086fed100005880f608339470004dc804e,
  0x270b000120800d8b0158d4802808000e9c44d548074c834c4001e74be3802ee080058108006f7002dd5000408d033900002480360806f530030a88024080041b0403208002080259f000ba4803c1f5784008210c020000846651000706fb0d00030080055701719080360837ed900057c801e1f0d58005a08014e3001794806208001cf0ab59086240800175080061f00e2e9001c080aed10002d0800c0800043061e78804260d29c004ab2b2c0007e0c305c0010080065508008e100287500423b15a0000e0800eb900146c8004cb0cc4000c062f34000c0aaf28f00000c800c080421f03468c8086b1741802aa01d04c001802c0340006047748000c08009f7380700803c11a1c800022703c400945a3bac001a390ef8003618c4f40064301fd4002001fc540058b04f6c00a20636c0001a08001672c55c4804033816c0012,
  0x35eb44005408282430000948016351c900098155b6000a8ba473001f80800c0b0071e080cc080100f006458800a0800bf511b59c800608152bf000cd8800608a96c0048928974003e0b2310009a082976d00008480145b782400340800907006dec8026061480004801de7000e808003f50fa0e081560802cef063e6481f210d07004bcb95e18000e0800be9010eec80100800f5900156c803614ba70001a136dec000608006f100799080960286f4004601ef78004408082330020b080480222e0003603b3ec006a08002832ea5e0803e086870d0000ac800c0caede700000480125d2af8008a08004d528913c80041903a4002608107e7002900800c487108003c080395b006190801e080c7670001e4801c031cbc00fc0a90d4012608007db4a1918802c094b34f00002082b808003d101355080600800923005770801c080bab50067f88134,
  0x111fc8004009d03fb000018805c08ea80007805005000ee0819d05000a5c80ec05962c006a0800115080024108a319004e49f0ec019a34a1f8001608010af010464805aa2640800a20801a3507c14c80e40800a7f0aaeec820608002e7008a4080541c0f88000c082dac9000080804c08002232b8d388050080079d014fc8801e080bbf700544c8018081517500010c809c08085b700b0a480645a2bd4010e080fceb0003c0805c08011630d76d8806c08001991f7930801608075770021b4805a0800cb3089730809601983c003c05223c027237ff4800960829f5d0002d4802a08004552da208800c518990002811ee6000120e220c003c080154902252480367fd0e80008083e3f30003088166332304000c08009a312b61c805a090cf0017c08014b700bf7883dc080008905e3808020042340006c08016bd0a2788803c08005ab0093d0809a1bc804003c08051b90002f48050,
  0x131db0009a08003730554f4803c1e822c045e0801327265d68847e19fadc00300800a3d129b9480140804e1700fa1c802239f960000256806c0024080055700d73c800408001670517748026a15ac00028080fd9f0002708024080032b02c5c8801a0800f0b002914803008277cd0000ac80100804c7f00491480060803b2104af288056166214000c080152513699480160803e41004878800e39e45c00842413dc003c0802333002a1c8072d453d8003c0805ba300128080904ebb60036608d03400b808036ad0378e482721121c0019e0806db100095c801c0824db7000744804402b7ec005e0800e87098ad880780808cf30002888044080a4930037f08070080b111004e30813e081fa350001a48014344a2c00042c81040006080098f02f41880200801bd1104f38801c172500002603e474001608000290dcb188002b249d4002e1014d8001e93f8c4001a,
  0xc7ecf0002616447c002a080139f01f6d080be08001370aa6f48030082eda700071480240807c69007e3c83f0083443500009c82ee0808d91000630822859bbc0000808002090778908028922fe0000808009430ec3b0800a080988300a5b4803008001df27a8fc800e080063d11e340802a080be270021a48004080025716b294805c0af8d4007008082f90020dc807a0805d65008ed880c40802d4d00069080980805ced0018e0802ece175c0032a78a60001802d31000120824cd7000104800a08001b10d3338806e14abcc014a08fea801b664f4d401a46b1c5c0018080430f0061fc824c037d5c015608001ebae8de080a2084ff5d00029c80460801529001cb0801e080022382acac8042080011b09abf0807a0ddd44000a080835d000648800c05a27000064680fc0012080042d01f50080180800371111c30802029251000305f3f90003c08395d10003088058080a6c90046c880bc,
  0x80042d003c7880327feeb400220800e2f07be10801808003a100ed60801a0803f0b035654803608001c1b5f8408004101c28007a082cf2f000b3c8012080112d2557a0801083088000429dba14001a11ac3802a0080491f00033881480800eed00151881c20800095017f348174080166f003d5c804811559c00a8047a84001a0d44f8008806feb8000808057e500537880600fc3f80040026628003808114d3000328802408004a30147e0808808003fba47f90804a0803209001424802419e13c0012075b3000100d149000369141e4002c08030a90005d48178081dbfd0006fc803c0d1364028406bd7c00c40800c310018cc828a10e26000ae0803b4500e57c817a84a6700064b4c198000e076fcc002808018d7028b0c8006244f50003c97beb800aa056e64008a0802ea301b6d08036041f4400160c59580024,
  0xfc7100070027090018e08043af03320c81300807d6300a47c8032160c30000417f3e8007202502c002001e2a4002e08000e3080015d02104900c6088e240018a6a40c006e0a28e2f000010803a024b1c0032080741b0013888036083ead10000ac80220808ad7000a0880a4080122301e4a0805a03b014009c0382f403c6084049b0000388274189300000208051710339ac81e6084564300041080040808ec70042488012070fec00060a9098003c080022d2c2c808014082d2a50000b88034cf14d0003c08116db000258806c080cd510091e0800c08023c9076bd8802045e6080028080041b006bb880381253c8003408004e1016da08014080052f01529881600800ce51ac8c882a808008bf033b1880ba0800dd302a4fc8028080321500570c810408196550001e482020265f80006084fd230000cc800c0800e9b0095c4800e642f68006a08030ef0059c482f6080089b0b6d888070,
  0x806571012cec8040080164f00597c801a0807039000b5080400806f2f00033080f008000950256b080a2080063d11075480861fbaa0004c080003d08000430598c900180800dc70035588020357118002a01cbdc002408004d522d65480660801ab105eab0802a08082df015a3480300809a130051a4804608543370000f081a60800ed11c78c4834e050558032411a10000160808131007d7c803801d1dc00ae080406d000a1880580802b4f0020288096080f1fd00171c8074080b8b700032c80843857fc001608020c300b3d0801205580c0014042f2c00940811333000144800e0312800016d57674001e0800af3125cb8802cc81c4000c408005bf05b0088018321be800cc0830c070002708078080ce0b000a80805608000431bb3bc800a08004fdaebac0803c05ec38000c080028d020670802a080004708000532f8fbd413e220ce001880800071080022d0688f10088080975b008940804208009f7005bbc80501639f40006,
  0x3efa80004080083306381080380800f670071c080fc080364d07bf68800a081d2cf0002c4801464fc84002e080076d035d30802a78f99c009828269401ce0400f0015c084a44100005880241bfa10003c08009430031a8809a1e921c00aa08004fd008b30822c0801b9d032268825a0a1dec00646ae0b4002c08002c5007edc802e080083f02e7e880320801c4b0361b4801808022e113aeb48082a96650009008083d7000b10800c08006bb084cd880780809751000bb880025fa63400160803cf705b9988086b250a400dc08021fb00132c80fe5e17c80094080c4f7000870800e05d524000a675f000062084054f00004c809476f0d4001414f12c00720801181009a58804c080025770959083ec0798f800047ed950015824866000060ca8367000004802a280000d18bc80804e087035b00003482445a9e7c0018080155f054b048030080047f092a548044,
  0x254180034080156b057ff0801e082a4510000cc8030209e1400080aab0c000403abcc0020085510f0000348036080138100b6b08016b84f340048080046300e55c802a080004304f680803c08998c90000188024080127d0030c080020800529135c1c80340806871003f3c804e100002b1974d8804e080116f0019148030080049d00b9348024047574004e08033d30019388030080122300acf880080802fd10005a8800a0811a250028a48042272af0003c080055d0607c8804408b4ea7000070801010689000360cae240030080944500ce7c80620824ddf000da0800408005cb06b35884bc19bc600258080013d08001cd0578d1002c030da800520807121001644804408042dd009514805408000a32b7434803008008db001964800409841d700002480aa178dc8009c167290001e1ad57400ee08004c700457881860800841003774801808001e79efd84800208027a70428c8802e08e434100003c8020080e6d50049548012,
  0x8010e7034f4c801e01c400003095a160003408000c70793c8807808880010000a880920f94840070083441b000144808a084db490000f0800c080049d28c54880740372b0001813b200001c2032f800200a48b01000008810e04fe2c03227088b8012288dce403e206ea6000920800595331afc8028143f64004a08001eb027988800a0a271400202ec354001c407214005a080071342eda880380f3ed800040800b570103e08014212e18004606786c003c080036d07a91c80028381f0001e0806c5f0002bc80120a462990000108016048c9c002a08085000747c3358000408059450016e0800c030888000e0601cc0252080317f00f9c88012082856d0003d487f80d13e400540803ec902f20480040800a85ce83d4804209e1c000140801cb5004738800408003b30253b080244aaa98000697e8ac0032,
  0x2c9d1400940774e400120806dcd00052880b40800dab105450803c01afb8004802c7d800fc09c8d000e605a8b4002e08009430084a8806e08690c00480ad62c001208f7e49000028876208082bd00404c8040080028d018abc804408063c50031848028080016f0f0a2c802608004430070d08004080a03300c6a8801408012370012a08004080029300b268801a0800b236cdf3480a60e74c8001e0801393024f54800e08000530e75c080300378a0001004b5400020080076d0e218080340352380020080f871002848813e08001f701c49c801608001333f0f90804e0800a1f7ad1ec8030080051722419c800c14aaec004e0c4680001405d1d800222606dc00680801ab900799480be080031dbc4588807808017270a34b881801942c8026c01f100012c04677802740801c550021c080442799b800160319d4001808001a30799bc8008083e71700040c8048,
  0x14e6680042424e2400660802e0d08a82880261b16c400763d96b0001e6020f4016438b12400f4080dff3004cbc839003ba24002c025dcc014e04d730016a08337790000648004087c2cb000084800e100013d011638804c6dee40004e080112d01c56c80b6309758012a03138c001208001c91bc9c08020080127304a800801c08d798003008042730474a88006087672f0000cc801a465cf8000c080fcfb005ab0805a0802ecd083c54802a1e32380028586ae8001860e1d8003e46a44c014a081efcb00048880fc0d7a80020a1996f4004608057d100d8608036a2d404053c08005c9027d9c80a026c48400740800bb9001ed4800408002090800419029f1d004a08004a315ba2880346828f0001e05c2bc000610f8d8008a080006108001010c5e7500020883849000050805a02074c000a082a289000078804a080ca73003bfc8078,
  0x800ed54bd28480120261d8006615dc5c00140800683006a94809c08006410024dc802a602908001820bca8005a12847c0040084b6400ae0804f91002298806052f248000c0801d5d000870804408059b1006e488054080040909040080fc080149f00498880121d0b34002eb91af8000e996cdc00b20723a8001408000890800095140e610054a29698006a08023f305742c8020080089f098084805a021490002e0801b47001404802a0800011080003bb3f4c1003e08112b1000124800c3b8da4007e08006c530205080224d6ab4037a0800665013e68818008051f70015888310286a88001e088e6fd00006c80120800d0309c88880360802fe70006e4800685020000f208015c505393c804e080004708002cf07cd8100841cfb080012b9c92c007008004c100a7ac806e09d5189000008806608079250092448024ac4c5c000408d064900005480060800029080004f2b35910044080019108001d30384e90088,
  0x8066cd001438800c0801e71022ab082106b3b70000aacc5b4003808013bb052d74808208018d9054be880180802683004ff8805c0801945006680801808047830048108022080015d253314803e5892b0001623408400240802cb7004b6c81ce08004c10b568080540800083080008901c5d9003c05d96000061800013797994802cb8442c004e080013904d7a08048080009515173080063dbd6400a057ab84006608b267b0000488002080018d05c05c8022080181d05445080180800029362c4081100838ec70003e08100080099b56ee6084da,
]

theorem S0 : RSFrame.seg 52065258000000 52065258997016 0x410410400110510514114114114100414414414414514104104000110114014014104104504504004004514510400404414110114104100010410510504504410110100515455114510555514550514554514515555054555544514551454555555554555554515515515455545551555515555514554555514555511555551555555554555555454555555555555555555554555555555555454555555515555555555555515555555555555555555514555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065257991808 0x0 D0 7575 = true := by decide +kernel

theorem F : RSFrame.finOK 52065258000000 52065259000000 52065258997016 0x410410400110510514114114114100414414414414514104104000110114014014104104504504004004514510400404414110114104100010410510504504410110100515455114510555514550514554514515555054555544514551454555555554555554515515515455545551555515555514554555514555511555551555555554555555454555555555555555555554555555555555454555555515555555555555515555555555555555555514555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065258 * 1000000 ≤ n → n < 52065259 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065258000000 52065257991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065258 <= b) (hhi : b < 52065259) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065258 52065259 RSData.cov b hb hlo hhi
