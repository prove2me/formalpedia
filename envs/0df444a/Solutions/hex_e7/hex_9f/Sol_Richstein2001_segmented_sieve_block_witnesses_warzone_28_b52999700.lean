-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999700
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:22.981758+00:00
-- url     : https://prove2.me/submissions/05f1d8f3-283d-4391-b6d9-f341d54ffaae

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999700. Every even n in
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
  0x1f96000f0085f16b00020080a2080013902333c803007249c0078080045d00e22480dc0803bc30661a4806211f030001c080332f029da88024212f70001e080cf3b00015c800e08009eb005c7880160807bef00029481020800fa3006348828a0bf88403cc2dd7140004081dae300078c8012080032b0a9d10806c0f8c280062741e44007c0812bd10007ec8056080dbad001030800a795cb4000601da9000080a2e600012085444005a7512280082d4801400201554c4001c42c264001e08005959d0cb0801e09d7c4001801b804001e080e38003208000612160dc80d6081fa8002a080da090001a48084080011b024a8c80120801ea1012b88808408017ff0021f08044068858001c08000e3079290c03c56ed58000241cd8c0016192a68006c0800f59026070802a080315d002d0c804e08069a30032a080e00abf201574,
  0x800a21055c14801202382000360814855000e7c801802b6a4003c31fc5c01c8032c64008a035ec80524080079d010de0800a0804fcf01ac1c8032080b3cb000658800c080548f002210803a0801c4500381c802a08015b5339d988002081698d0001948012083720000a0863b290000b480980800751003154800610000712ecaf08018080035f00a9a0800a144f84004808005db0efacc804a01ab88009a02819401346267f400fc05fad4004c080402b016eb4802a291558003c08018710c201081e80479e00040083ea1d00012080984283500028175560011c08151db00045881f008040f7008088806e08035c307f31c817208014b10cf2e8805093a958002408000ef061b20803470f9c8001e10000b542728480300800e21005fdc80205e40740030d2ac1c00904d4e8400041ec9e400903ab50401ca081241b00302080463dd664007a,
  0x5cd0c01280801c3d061e8c806008001c96bf8dc8076080006b068d1880ec0313f0000a08024dd0008f4800e080016f12ffe0800412d2d80012080039700a35c8014080152b01124c805a0807e710041788034265f50001ed674e400b426fcc4003801ad64000c4a610401183b379c001208064f9024ff08006386154004a0800cbb1c78d080420800841001cf481800f09dc006a08001bb72fd9882186594380438068d58001e080251902db2c802a0861bd3000038800c028c10005a8b951c001e0805dc7009400800a0a223400120824d87000cd8800c5eeab0004250c4cc00200808cc500050c8046066f60005c0807f6d006c8880400801a05001668803808067cd0019b8807e45db3400161910d0002a893184003c0c2c4c001a4017d000ea0801aad00497c8102080c383009518807808012290057c8800643921c007c,
  0x802eeb02d558808c08022090093a0820413371800460802fab0023f4800203b7680012080010f129d9c8004080997d000174800608003a102ba10805a08006ad003aa48014040e7c0016057eb800440806d27000400821c08039b301289880040564c0004208054490005c48038080028709926c80120810d1b00558880ac08011c505ea70804e0801127510264803023d96c000c080b7d300264c8012080602f000258802008004bd61e86880ee072e3400126425b801ce0806d0f00189c81a60800eb103251082880800449497d2080120805ed9000eb48016080a76f008d90808c0800a7b3db5a88034080016f06b610c01e688cbc0074080401b00180480240b1c14004608000350484f8c05429f190001a080281f001a6c8072080083f442c188192080e1c1000d84800a08003d763c360801808b02d3000090800e0b9c2c0082080103906b1f08024080266f04de38801e080041b2e30d480080840d6b0000f480846b56cc0388,
  0x82e7b30000d08016080f21b001824800c050e8c00de0801085011cd080140800eb904bf38806a4fdbd4003c08000fb09f63c80360801a89018270803806e3c0001818fe3000e40221180064080058f02a180800c08072d70026588108080165507fd8880420937d4900000c800638ce080008083d7590000588100100006d078228806008006d303ed78835a20f73c00022e9dc00028793bf00048080029300c2a0807e83b80c00380811cdb0007f4805e080085d01087881c28c735400900a3fbc008a080085100f78080080a6b00d000010800c0804bcb000d4880540800da3009cb0804e08167050000ec804601e88802244040c000a208001d3080061700d60d00060bb79000180800509070340806c081b4b70001b880780801ab91e78c8800a080008b080015b01e29500320237800012123d54002a080f1fd00011880de0804177000554806a031758002a083792d000654809edc1db800b8,
  0x801079007860801a0800ad9013bd4805eb8ef3000720800b47007ac480800973f7d00001485400801c4f02ab9c83100808ce30060b4800e084d0590000b0810c0800e4b005028800c090ae0001a0ce164004296788800120d7b3c001012d584001a049e50001c1c7328001e0840b4001e08000ef0800335042601001208073c1003d2c807233f22800060801675021624803208004cd007af8800c0841b55000290800608b52e500002c809a639ab0006e080289f01849c8048080183b008984800a573db0002c1f9df8013208d2e402e80ee2bc000a0b235004640801c270010d880a001ad480020767af80010080006518ffd880721c05cc000e08075770024f88004080fbc3001f2080b4052ae80024080031378b37080180801dd70125408020080119b0032808042375604001c0d044c000e0268d80094b3da80006c08ba047000018808c,
  0x44516c000ac2da500008080062f69c280802e0800119aee4fc800208005cf014aa080160803c6b05f124800805396c005267f2c00044080063d4544f8803a08042550128dc8032080101f0112a0801008075a100174080900805d7902b3208002080771d0084bc809a042df8000e0a390c0034080305b00189c803608004550ba7c88006081cfd300030c801408082b5002fe4806408016972c633480446933440042080bc41002470801c080e83d00136880a86a051803a23d91f402fa0800dc700327080561cfc6c00a2080ff8b002bc08034082855b0000d8805008481670000688012082fb4001c2710d4002c0472c4004c080e44900665480021203b800460667ec004e080052706b4c0801408296a70000b880340800f3107b93080da0803dab017efc80788737e400060860000006080521b001cac809a08019490072c0800e13058c00280302c4000208006f77602508058,
  0x80007f080018d129e5500220475b00042139e6c001e080035901aa908018071460005008004250e7280800683ef3c004616f2d8000208006f7037e5c801008000e92d681c801a73f15000580809af3000ea0804403f278005408085db0076d0804e4da6c4006a08073bd002340805c0804e37001bf88070080017b31d1d88002080098f00db14803001cb04024a0fd7700500080051b01e650802405f12800220801aa7000f848086080017557f1a8805a0800ce3298634800a0801d530abed0803c081dbbd000108805a0848aa900015c80b6089964d00009880a608002cf008ebc80020301a800241943e000240983d800286f0bb80044080026591f60080461d715c0002126d100046264c840024348474000808496930000bc805a08051350012c8804c08055b1027e40808008001156b3d4081a208113bd0026ac80de1be94003d40fa9e800c0132968023a,
  0x80d085000c44804605b9c8002c08002cf0bf7d08012073f34002a036e78003a080612d001bcc8066143c58001e08006830560c48008034a74006008013430196ac802208000251ac6b8800808804b50000c880787957e800300800e170010288040073ab8017c08005930154d082fa082fcb100027482882992dc01b6080061f0071c0801c2965c8002008004bd48447880220801fa5001a6480245f76fc000c156bdc004e053d18005a0942d5900003c801e0ac1e8000e03cf1c00dc1bd92c005608002a10488c8801c75f960000e900b84000c033584002808011d70044dc801e0800c832054a080d808001af8886f080180816c670000c08036082afd900063c8066080051b0e84b8804e08007ed3f336c806e6e675004b008023530055d0826e080386f001af480142090a40022080cde7001e48807e080335f057a44803c01b60c0048188e5c0008,
  0x800209080023900a091007008007eb1caf70809807a860009c0800be90c61e880360805b2501786480a608131b3000b108158080554f000880803a0800373053f3480306d311c005608004eb3a4c008004080028706d3c880ec1677a00088080da5f000e1084a608002cf00682480d208018df14b72080820804bad00a1048032328228003008000c70239088052080007f630894800c080183b070194803881940c001e08067370005b0801074349000a8150d80008a044cdc00144797bc001c0801d39000c8480420804f8500e598800e083f41b00005c80240517940010ab3f9c00300806901004b84800208177c70000a0801c08010f300b35880780d0ba8003808fd080090d2fd2800340e8f80063e0827d7900022480ac7291ec019a080041b007cd880582b7bf8001808009a9005c28805a56b0ec004208004cf1c5420801e3013a400420801997000ae080380802f0b029450801e,
  0x88544700003c80140818011000d0c8066080e311000188803a08002ab00db248036084a6830000a8800608005fb255594800c0800b8d104a54800808006850095ec801e8252a8000406d9500024080074f112a88802a74cf4c00920b2d30006a08019b1022bfc8038134c3c005208230290010988012613014009003ce6401222253a0005e01dba400660430f8001208236f300006c800ece58e8000a080102b00660c802a080377f010a708122080357700c8bc8022081522d0001c880980aa258003408002b304767083786c1920000e34e61400040843840098156e54003a0801ca3119cb8804a03f9740016083b74d0002b8815e4354e401140868dd100008c81c2080878f011cb081b00801bef000cb080280800ab5419280803205de14001c08328d500099c803002e16400480800a9f056a54802c0805a5b000ebc800a07777800120eea4c001a,
  0x537bc00d20800c6d0625908006029a7c00365aa738004e29f7a4001608052c900f2108018080b6390017a0801447d7580004445d70005a08007270aca3480022c9a38009406ca50032cb773d800047a8c50002a080b3e100056480c60800b1b0081308024080080f00487885b290461400920800b57021740803408001f308002690235c9000e08012bf004a2c801205f81800240802a83000770800a082dae70000e48002080a49300b3d880520800b7b5b11b4804e080277f03d068802c0806155007360801c0800b6f009c788008081c8bf000578803610a45c004c08004fd3c8a84800208024850018d080164918a40030025374001a0800d8d0334d0804c06b62800428b059c004411f66c007e08016b500121080b808011450f7b00815e2df8240246020e18011a0807e43000934836608011a5016ec880420802e1900086c800a9098a000240800dcd00d0c8807e,
  0xb1f23c00580804451001644803cb8fc2c006808820400366d85d8005408002d71692808118120ab0001e08027ef00320480800817f5f00026c80181746dc00580802f0500d35c80320801003000e50802e0840c2d0003e4800e0a8da8004208031ff02200480060a14080042080013905b6e48012080004f04aae08048080d1b1001270802a0cf6040016080038f00ae90807e0800985010b6c803c0801d21195474801e08000c703c960803206c73c000c0804a4100856c806608380ab000098801003f228006c08039eb0022208014029038007834e2a800ac080041b2c9bb08086289d74006a08004bd302730835ad982340002094668300002880222eb12c0086080015d00f8a8800402c340006c080b6a50019c88002081e835001084801208001f709934080b80327f000ae0800b1100522c834a02e360001208035410091fc8018075cdc000601d2000006,
  0x8092830001d880421be5b4005408018ad00145480822c6148004809b52cf0000188026047a94000a0800f31007b18807445c8e0005e08026d500d3ec8020080096b009f5c800408002bd099b1c80380801cc90033c4809c63d4cc00a20801343045350800a0dcecc001e75f6600074034538000c046d20003022ebc0007c01de380026080b3770002bc8172080036d08004cd00f529000c05da80004408007db320a2880a874ab9801bc1f7bd0040208120950027ac80fc1a557c0028080002508003e512663d002009f1ac00285b949400022a7270005e080050b00cf0c804a0d5d0000280802501068130802a083befd00006c80500823c59000d64802263ff48004208000ad53661c801404085c00823719b800080800209026128807601bf6c0020080024b0095148046095a00003e0806d5d01372482d408002d700851483de0836b99000060804a,
  0x68ade001ac08030b9009bc880305746b8005a080007f05737c8010080539501f4f4804a0845cfd000100801808073df0003d0818c0811f51000d78800a08011fb0059648024080085300360c80360b7db000f605f2a4006e080033500fbf8838a03b68c00d2065ef0000c01ddb8001601fecc001a43b188001603a9d4004e08050ef008610802a035394009e02a9e000180800d2b005530808a0880afb00007c8016080045d016830806008004a30429f0804808016af008ee0802a02769c001421340c007608005f30901f880020800dc7039cac803a0462000060d149c0046208000a3033a2c806611691000d408011c30046e8801c0ca2f0007408018850275f88028080010f01b858834e04c2240012080013902dbe8805006726800062d44e4003608002f9064ac0800a7193c4003008ae1c004a041a9800601338c80048,
  0x947a870000148234083b60900004c84867701d0003001ba30003c2b8658008206cb4c0020080c8e3000c64801043d48400060800ac101000880062bc1f400788c472c006808069f700be0480225f1af8007208082fd00cf54805a080f8b3000420802008001370e00e0803a08032ed0004d4801208001c9a3efa88098080144500207880b43760f000100303f000601c8390006c08069bb00031880b419dc1000d8080175d241c20838a044e8c005a0828ead0007c88018087ace90000a8802a08008f50570e4802608468470000588054081b2a70001a08030080008b080048b022601000a083a71b00021c801408013870ba8ec8018074d1c00ba582e60010c80578800b0088b5c500003880c408000290800115443d610020080274d0bfb60801e080042506112c8024047f9c000c0807e2b00399482c4bc077400160805e2700fff0805a08071e101b33c80440815bd100284c801859d9ac0082,
  0x80263b0028f4801e09cf28001e0800233225e3c802e086f7690000308050080690d00a330801c0804fd9001ed88098084a25700005880400803c85004cf880ba080b3cb00215482c01910b400640802c3900c384844601fe80000603908c000408422710000fc80129460380068965998000610e94c005401fbec004210acc0009a080079d0090fc80620800f47018458802a03851c004608003d10a687880360212c4001408008e1014cb4800a0801fa5000e40800208001c108001c9026cb5000a07c308004812ab4801e205fac400b408c7e1300002c806a0818929000bb8803e023b34004e080080502f300805e0800b9900276c8006080010f00df98800c0801f9d0350a0803e0906f400047372d400140822aa70007cc811e43c3680038030c28000a0804ce701674c80c0042024007434a584000a0e089800425c690400180fdbcc0020,
  0x12bc30003c080ff9d001ca8800a01fd1c002485da54001e0ba540003e0867d15000124800617a7e800420802573000674802851a1c400080816df300077c813e080004908000c141f07900040784500068080460300080080c402a76800b40806d93001c508042323d54001208097eb002868804a0820a95000134801c762ec4000c080004307bc9c802418fda400a2179f58002a0830c850006e4800c6fa83c003c03198c0062080043f02bc1080ba2dbbcc01f8026404008a08016db115d7885fe0455dc00120805dc10025c8801e1e93b400480604ec004208005e7341778801208003c701d274807a08011450406f0805808d596b0000608024087a6770000a8802c08183250002008036a35f94003008005bf009a4c8046080521500bbf8806e0806305008ad4801cab31d4002a0800043080006badf341006203763400cc0803037027f8c801e080582d002a388042,
  0x802c0f013fec80e6380f68001c0800f47009a80803c0801981250908807a080283f00661c812a2580c0016405b898001c2de1c00080b2bc4000181e80f0006c08007bb001f28802e08014b7266d84803613fc5000ba9b90f40074038ecc0030084189700009480160802d9d00079881401d39c800ae1d6b84000408037f100174c82ae088896d00003880c00802f83000668838408053e90008c0803446c2a8002408039cd0055b0802a0831b31000294801e08003d193030080140808bd50044988082b4ea9c00aa0801c131bb48080180800527050e9080040b71f800420b41ec005008008e91dc50c80045be98400020801b0502f4688048050c48005a08060110025cc80ee62b03800a408001f7008a1080364633e400100d2b4c005a0a24b00006080116900560480ae0800e710e75588072080092306cc5480de080032b080033d0096790156a0785c0476,
  0x800029af1040803ec3f2ec002a475ab0003c080673f018958808a0800827008c548034080045d006e1c8024082dca7000384806c4566fc000e08018350016c0802a01d554006c1cc0f400340810187000264801a080010d08003f102d2a90064080008b0473108020098c300214080020b08005d500d99901c80823f990000788140098244f00002880128d2054000c0e980400fc080059503fff480d8bf80e4029408008c3002834804c0803ae1000894804212a2f0002a3f6b4c00560802e030b0a7080040801fd3001638806263bdd40040291dec0006487d58002a0247ec0032032f800010025b600002080033b00b8c4800a2edf88007a0e49ac001639fee800440818aa30006a08240080062f0068e0803408022e1005208804a08f597100002c8118080227f02223c81a03e8bf4000a3fc960006808006df2436d08064b9164800140f2720002e,
  0x80111515848080fa0807ced000234801e08004ff60039080d21649ac00185de694002a0800f0b002f588044080038f0121a0802e1b129c00423af5c00002c1fc0c00660800293028250838a0800c91002b0c803608004e1797210802e08b2c1b0000b4805c0800883091184803c0803eb9000664802e1290d8004a3c2f7400826688b00048840360006201bafc000a982158002a01f9bc012c3ca50c017c14ffd400940801159073314805a056118003c01d6d00024040098006e074d04007208001c91455b880106fd9680014021a40037e21471400be6f27d800bc08002cf08e5d080640801cb700a578801e080817f0111fc803e24f530001c1d57b8003c2c6fa00032094eba70000148382080b983000648800e0807d09000b6c802e08ac86d0000c0802403aa28004202af6c00540cf6540006,
  0xaaa180048080021d2b14188068080350900083880400803ebd0007c880622b03cc00b808007db0053f4801a049ac00028080109300b4f0825a080ca550002ec80c60802fdd0244f0805407e41803423bf684002e080071f0563e880380dd6f8004e6630f400040809d5500a704806055e8dc007208dff000200ef5300022770a3c007e08ff33d000030807808054d1006f008044080803f00024880d00800af300c19880f21bb18c006017a79c000a080e419001560802a0802bf30725c4800e0800223071410825c3f55f80018080002f13af28801e0542dc007e2ab4f000d80800f310c86a080180800281bfc0d0800c1f204800bc12e02000a6cb892c0290080204d0055dc805a0800a1f06950080283e4270002c0800b03001b3880ea28063c007c08ebeaf0000548056080279d06b66080827ed02c002080a1c400cc086bc750000ac81c2,
  0x2b59e4000e130e40004c08003fb0097688002080058105e3cc804e080f319000208804009c176b000018816408009ef009740828812763000287a51a000601f36e000900ac2000098bc93f0010c1bbda8000c08019cf007620802c0257c8004208033a108a1c480a00830c2900021c800c08003130264cc801e0800d3d1688d08030366ff0002c080127d01bda8806a38250c00120800557006a80800208009a9006be4803608583c30001f080cc0abe11900000881e4080abfb00045084b603dfec001a0800aa908b390801238e6340066519ce0003008f788300004080580801f7503c0f0801e08197bd00102c801e44be480012080bc41003d44800e0800137068638806a8c41d4006e0381c800180800f0d08c2b8804c080022300cba0801a0801d210eb54480361f7740000c0800119c893a880cc29b390007c9bf38800a20802a1d0d0ee4800e0800abd010f588058,
  0xafe9c000440518c800b40fe77002020803a6d02e0d481b811b63c04b6020230002405a3f8002808001332d5148809c0800095080016704aa61001e240edc004e08033fd000a08805617b12400040a33ec007e080139f391a5880320803af30011fc801c0800347073d4c801e08002a50249c0802a37ed7400140800eef060a6480300800449ae8c3c801c0800ac109ff248068963a3c00240803f79006734801840e8bc002ea3e378008c39d870005a0806c1900242c80be02a6c002b40800329032a88820a0800db7130f7c80041fc8fc00960968ed1000030800c08001bb38e1b8804e490b3c016a0800b8d001478801208005cb01658c80ba0800dd5001e10804e0807c67018d848010080010f013bfc809608032b30123d8804208000ad27c0e480322196a0007e0800d8512ba74800a27baf0004aae454c00c4080159b0025bc80aa0800e9b0334a0825608002e3038544800c,
  0x81b6d1000118805808000a747b818800207d6a40288083016100043c80100800a85059364803009df9ad00000c807e080355104f24881a005be3800040803d1b0008a080381389d000be1f1004002c0800a67002bdc80223b20c8003008007b51f1148800c080e2c100306080668bdc04001e080061122b378803808bf75b00002880dc08056ad01851080f20800eed00911c8016080026500cea08146080003d08035482e809a5d4016808134b7000314801c23a48c003803a834003c1ce8bc000c0e7914005202362800800803d75001928801c0800e3526616080060575ac006c080009702e974803c0800dd5025bcc808a08001850294f0803630c444008a080f001006510807e0800419018c0c8092059b10000a080283104773c800e1284e000281be010007e080002908004cd134d3d00625d17f0008208324e300006c8026080005308002090acd0100180a13e0b00001080640813e0d0000d88024,
  0x4438bc001a0822e3b0000b8815c0808b130065c0803a08000676eb734800808000c78e3c3c8010080040f017904800608001f310e0f0809808000fb080014b04cee100100800755008640801802eb9000480693000036a0a70c007458df0c00cc08001070109e48018082d24015a3d6d7000500653f0002408002870881c8805e0821d670003cc810e10ebd0008408a300100007880a409457a1000020813602aec400e6b4bc18003c084e6b300013082b6b2077c001e3d3a580024080144d025680807208018b902a5c4807208005d5041598801a9453bc00a246eec00018080064701483080220808a5b00093c8036b42d60005634433c0054080067f005024806408004bd05d20480560341d800cc9bbc0002b8671870003408005b3045b28804808003a9006e88802459b0b0000c1eaa280050185d08001c47d2a000320819469000134802a,
  0xcb2c8010209191400c008001018b176c800e08013df01a218801e164024007e08001750a49c0801e080671900ad0c801608001f3012fa8801403f470004208055b70002fc802a1a4f28001e080127901db3c805808004cf0e4954803e0800e7d73b3b080a808000b5047020800a082ae8d0002c480de0800fd3015450806ed9817c007c080011b080013d169f1500682a6d9c03f60802d89008740802a080004908003350481f5009408021c106ebec808408067790205ec803c03a13400ce080048b186a2880040554a000626d22b400241ff6c400225f1ff0004208018c70363cc802a0803ae50145c880865d1f3c019e0800125069d90807c0800ac118bbf8806208012df1b59cc80649c9f3c00140801537002bac801647ce3800480a51c8004e08042230364bc8006080792b0062a0802008003fb0a316080ac083226d000048838408dc0001704308a0000c2f04f80012080244d008804801c,
  0x606550004e6a2b4400522c6010004e860f1c00024d6bf0004047ba10001a023764005a08003cb005be880a808001eb00897880ac08001f30085e082e4095d3800582ef18800422376b400601fdea4001e126be80014036680000608000b3025bd48046080080f1b6228807808003d10138a8805a0800409004bb480cc08005ab84e0348092d70ed801745298a0001c080015d00f25880140804601015040804603e79c00b603819800a80800061080026502da79000a251f34005009c8e63000014801808006df004cfc80040812b3b000c9c804a2e63e8004cdbb7600024099cd990000188092019e74000c1316ec03360808af5007ab081720800cb92f7b0480120800bb9025308806e084944d000134802808008ad3a119c80060f0f9000b47d9478000c080bc330013b0803609fb9400440800c0b4b7f24800a08008bd05cc588288,
  0x2e2c00018080913d0034508008080044900700080640800283080040f008119000c1e47a000549252180072082bb4d00009c851e0a56d99000008813e08038cf000f6480900819c2500043c80220bc088001a0802e930094dc804c08036110008ac806801d98c00100800b1100155480a4080229d002da4800a08008db005220801a1e6e8c001e0abb3000b4274f4800340800a9f01c0e0800c082a40300085880060801aab00ce04800e01a1a0000a0802d4d001b3c8080c8265400660a5800004001c380000608221b70002ac8036080027708004d5006a09000c0884a090000f080b4d644a80026080061700aaa4802208017f3002da8811a0c2bbc042208725ef00008081fe243dc4010208360e300028080643e8b18004a080295d006f44801c08001070260c4801e08000ad0b64308006083c6400481ed764002c0a653400100a33a4003208c055f000028804e0823cfb0000948006,
  0x1962c800dc08026dd0021f080b40800a21004f68805008018c1001678800601d9fc0034080134f008de48014080ed110018bc80a601ac4001680800a6f026970809202350c001808008ef003464801e050a20001606219c00120808699000e7080060d1ff400360ef6e8001416bbf0003c080130707ff48802a0800b3f0379c4807c0800c5b08cc04802c080009d04b41c802e08008cb5f9688805a081b9c5001f44804a080064900421083a85b84a001e02b916001c21eeee400b4080f42b000ecc801c080fc370044c480601471440098084648f0000dc80ae2b60d00022031f8c002008002e301ce1c801e0ae790003ab49c840060483174001e0802b27000d80800603dcd4001e080f26900070880a2081acdd000534801a09e2400054080210d003ed88076080163904d2ec81a617d0a000640801d630298c880200a391d9000008801808404c90000388034,
  0x80392300293c8006080028702379881967c79c40126080098f09ec1080de08011ef0241bc80f008ef4400200428e4009c08014a100667480900805bfd0019e480423db308002a0769e400220800125080017b04e7e100fe082823d0000bc805a525550006a6c95f4000823adcc002808021a106120c8030080be2100047480d408012b501b04c8012080621d00041080040800e09052278806e08133f7000904804e019f100042156074005497415c007e08006f7019b88802a080775d00413c80780460dc002a34c0d0002ea3f22400380800b939d72c48030080159b01bb548024080c1e70067cc8018069ee4003a08011c5001158801204e0b4001816b1a4000208a2cc70000e0800a096953700000c80860805d6700044080180d8350008408016f90aa3f880300807f33008bb880165c960400080801f7b10802c82c8040eb400cc080c10900080481ee081fe5b000b4880c0,
  0xa671c001a73b1300016080b8c0014aab8f400a80c452c003a282e2800860800b652c6ee4802e0801fe10edc30807a080051b019dfc801c4b84cc000604a11800240801c4b031a10802a080616f00285c80200800af3011f248028080223100531c804e080060d1d7510803201f13c00b496ec2402ce08000f10800259032e39001202dd1400180e697c000630d1b80060084b59f00004882180800035080010715065901920801087081cc4801c16dd0c002a0802ac500ae18810a080546d036d3c81a40801eef0014ec8024148b8c004c289c2c001e8a3db0001267575c003208071c3002438801001a1d800121ba8fc00480813b95000114809c35c06400840399e40014035b04001c4aff4c002a0466800096083fa3f0000fc806e0804d51010e388148080eccf0035e880480802ecd02a018801a0815913002df480160839280002,
  0x810f6900019881280804ac30013b880182b2068001208000e9080015102bc654018050f2c0012279b90004c0b0f88000208005f3004574819807d284002a08020650016d0800a0526d400540800a310162cc80742771e400ac35f604006cddff7c046803693c002c0358ac003c08006550046e480820802ba503eb08803e086481f000044802e16a3a00012031974002a0803109006f18800c0800a9770a1f08008610a80000420b1e8006008006ad009a38802c080079d0068e0807802e39000300959f6b0000108042069ea4006621a840003c124a0800300800b0302934880224e0c0c002632ba18003c0801ebb0024e082440802c6900caf884b80800a49014858801e080238302dc5c805445b14c00120623e000660800dff00101c801008004090745ec802c057004000a71c53800800444f800e40848b51000040802e,
  0x8094e10027f4800c08012d100160c80ea853a60002408079ff0001e8828e4a741c02f44a3cbc007e080103f0249c8800c511a00007614e3bc000c0f7734002408034970018848036173e080024080002f08000351980010042080061f09ecac807e630d80004802e4d001460c9c7400220601e000026c717400220800cc7003eb8803c0803d0d003ea08114080091d009c48805a08023350046d480081c8c7c0030080475101bddc800408193b500018c8018030894002a080468b000528803608002ef080036d02403d000e1e0e000024080cfcd000178804660717c006008bb92d00003c803608011050c24008006080006502349c80540a960fb00000c808a08092150023e8803002cbc8027052d6e800f608629ef00003c81b62a20a002cc01c7d800360c5a789000004802e080fb1b0006c0802408003b304ce78805008000ad6cd3d8801601b78c005008005fb0bbf0c8082,
  0x800b6574b558803a080214f0034d4800e09dbb8001eaa128c001208b7a31000028803408020630006f0802408a11cd0000188048080052900a398800201fe74008a08002410093808076080c8cf00084c80142b3244009c020464001e061b680010c75858000e08011390de93480128776d8001208065ff01fa54805e12d8a80068080125f1440b8800c080cf9d0003708016080003d080004f7ae5e500aa02c410006608008ef670c848012be2fa000300820f570005008076081bbb70011f4801a2a232000b87151d0025a080079d0125848070080096b004f4480fc080358d009c9c810e08015c5001668831208e8bd100003c806e08002330800335030a49002808000c72a703880180809d1500055880089520a800a008034e100fc18801e15614400060801073001470803628593c001e0803071000798803e01cedc00180802dc50092248090082eaa7000af4804e9033a0000c0800d8b004b68801e,
  0x3fca18002a08006550043e4809a22314000e0be4500002e08007e14871f4806208026270968e0800a08268190001bc801208001a501d53880180c17e8006811bdc800040a5c60006051b52001821035f4007606db9000bc37944801ae2619fc01b20e0be8002e080065b1c9ddc800e0641c000420742fc000c373a2c00705bef5400380800d8d00cd6480180aed7c002275bfa000060800a3900609c80060842a0700025880320f5f8c00303ca7ec00960816e800a6080058124a1ac80b4080023b0e8a048006080164f0129a8803203b27c001c144bf40020080a2d100b3ec80c0081286b00163c8010177e7c0002080562f00cc88810813c198006a080148d04da6c804e08000e508001f3037e79061208079d900039c801e080364f0166c880620800277280bf4800c080fdb7000d04801e082a8e70001a0800c08935e70000388060,
  0x80f95f0006cc809604ec00006c0800e750792a881a0291518011812ca68030c080048b04836080120f5664001a054c38007008005d1613cf880ea08049e5002eec826a0888c0000208011c30f5c0c800652e1d0003c0801079015ab8800a080006b03681c80080803cc700567480066f3fe8005a08041ab001654802408947b10000dc807808250870002e4809a461868008a08002650068348026927458001e022024006407173c003c39867c00900804643008cac80080800b1109dc548024115cfc024005b2bc014e08000592f143880a20804bcb012ffc819235121000080b2c00001c08003d755c6088024080043f057780800608004c7168b7c80020a1ad000a2080009501801c80600800199042a7c815c02cb0402160db3c80118071f88007a6d96cc000a08164390024308038b15c60001e3cb0cc008297f86001ac,
  0x600bc00ba1c419800165a267c001e06c000001e0800cf10150fc80120803d850203a0800808380cf0000d0801e1667bc0022042b7000621f8574001c0800c9500561c803c63b46c0002680d08007c08033f1025560804e080619100540c8008dc34bc0058027cb400022aa9400036080062300264480ba08b420003c025a080276080160922953480400802291001dac81dc080b10500305c835e0800455003708802408418d50000c08014087ac990000588016036f24000e08000e301861080780805945013a208058046590001ab6c054003c04ce1c0082a86f00001e02f37c005a08002ab080040900b431000c08000b302d07880184d3a180008080496d002038804201faec00783d32ac001e532378000c08003a900ebf0803002e15000dc3a1a18000643b27c00d208008e900265880440401e0003a,
  0x80201d043eac805e2e677000421f754400060db600001e08001bb08002650194c50018081975f0008dc800e02c7280036080d43b00030480060808ab300e500800608001a500cbec801c08000c5024d5c80e4080139f031524801e06781800a288947c003c0808fef00116480120816685000258805a08016cf1c715480f2082355b0001c0807e05effc0004a8dd34000208152c90008d88040080015b022548802c02432003a0080002f2e78e0809ecb3d7c005a0801f7b004690805e0801af3013a94836c50b80c00a408010910306ac8012084dd3d000190806cbf3408000a0805fbd005a9c80480800ffd6067ec80260b59dbb0000088022ae39fc001240380000128b7fac008c04e1cc002a68ef7000640803aa905881880020800be1004424802a48cd10004208006df4a25f4806c028e340040768fe4003e080ae8f0019d880b4d11790033c720a78049e,
  0x7619f800ae0bf924000a08012cd001668800608010e71e35f4801e08002f912d7a0801808010bb00d410804a08029e900097c804e08000e3494800800c0803aa500800880300801db30102988040615b58005a0f1adc00c60b3e6801ac0801ad5000f50812adb293400a40802f81000b4480ca01b24000180800ceb00dd7082dc0800eb9168ca8807a080317f028984803c02762c003008040f700274c8082080a6cf000438807208251650006b4803008001d3008184802a03b0d0007e0809073001824803e281c78002457f8b00018080004f080045d0dd001002a0629ec0036080022d087ac0803423d9a800aa08000a301f70c8064087889900003c802c08fc5c0108035bb404d8080863f0005f4802a080438b008d90802c08030790a0628800a085809100027c80308e92b40026185d5800524acbec000210c8d0006401ac880050080219704ac9880d808068ef002be88216,
  0x80275f000ff0805a0800773693e1c802a9ebf6800b008003590fa148802208002810178148002080026501fe20807608001a53ffdd48104080206504ba04812a0a8d68006c5bcb00000e461ddc03ae080f02f00180882e20800c31001f9c809c9812240034080158f00111c80720800a6f0303c0801a0d055c0016080518f0004e0802a08380e10002ac805a08000c508000d31e2fe900383021b800120804483000cec80480810d8100033480b4228cc4000a0b8b7800440811c71000130800408004cf164e088012080891b0010a480722d642000ba0800251080051b00cc25006608000958f6160806c080008b8f8248801e080091d0116ac80480800b7b0037748044092bb27000014803609cd49500000882804ea788008608096e50008a481e608113000f0081d5eb000110818039d8d0008824ff0000300801e2506eca08026080043f025184808e08003fd007128808a08003c7008a84801208001f30b6400805408088510006d88020,
  0x8006fd16a47c80280804133051fcc80180ad0c4001e0800355080057700db31004a14203400460800107120db0801e082211b0003e48006266e38001a0827ccd00006480dc0800bb702763c806e0800a85004c40816008021af000d8082101b5ee0014a08022390661d4828408023dd00529c800a0876cfd0001b08024080062b006c4880200834b19000638800a052d4c000208020c50cf7f0801c080f7550038888060037548002c148b400024080086917c9488022296e7400662d79f8012c084d7a90000908012080004f03a6bc8026088b2470000a080480879ea300007080a604d49c00f2080958100032081240804e91018fa8801a1cf1bc007207a480004808029750207708234243068030c0b1a90002a08104a10018c480160807019000ab08006080c3d100603c8020080017b080023b06d025003c081956b00062c800a1805880012080031d07f6ec804a0803f3d003fe080e207ef3c002a03a9f8003c,
  0x80010f020c94803008015bb02c76c807e0800a97001e60800c08000fb201228800858d7c8000a080501d000f6c80540800047080004f040be500062b86f00086080655f00d484803a1800005baae30804808001a504f32080f0080141b051f00825e049dc402ca821a30017a9959940066080c145000e708002080f5b70000ec80cc03ace400c00800f25006694807c028854001808045310043ec801a080b2a900333880101d49a8002c0800269322c00806cbf16c80030080605f01268880300806727001e98802e5aa74c000e0800dff0374308006106874001208023c9054dc0802a07bd84004e0800c0b0b87f0802813ff80002621df54000c0807d6301144c804e08022671461808136058764005cd58efc010608703000380341200070326100023625309403a81703b400ae083a03f0001788090944df80010524a78001a02fb3c0024,
  0x1b4a2c00708519040044234e840034080236b0300e4807a0802e7f006f088024080050300401080480820ba5000080801008007db0bcd60801a0805b1900187c807808021f514fbc4801814677c003c080e2bb00010c80246377b4001808006834d31d480ca52cd58007808017c9000bb8805c0a8560006a8736540066a02e40000809009bd000010804608391c003e0800257040da8809408000b50ea000808608016ed03705480de051758009c080011bcddc0080280805fc500d110858e0800a7f2a663c805c2d9cec00240800f47010a2c800401cadc00780ad90400c608006832f40f0800202e37c0004080147129b4ac809c03e34c000e0972d0001608088370001a481345533e4000a0801c3d003df880240800d8d08c4c0806ca43028005a5a9fb4001a2ee7000006bc664400121004b0005808008057b2820802c08b2280046,
  0xcb2d6800a01b931800300807ed300b0b880200801fff0a12b8802a0801c1900586c80ba0813d000120800ceb093754808280ccb8024608004b1421ddc82780e6dec00b401f1cc002e080dfc700784880021bf5e4002a0804771035e708028124c80001a08000a724d714804c0a5fbe900000c800e0824439000088800a9e48f4004208027950030008014094f1800ea0800977336e7481ea1be2b000840800c0b01e61880080803b3900b4e880062aaa2c00420812ca30000c8805e08d779100006c804e3f4b30013e1abb8401760800edb0802d8805a0358b4000608016e11255e8804008193fd0012788054080e35f0047a081864ef2c4006608027e3009858800802d598007e1a2e2c007e08002938386008022080661d01887c804a08204fb0001a880480657e800be080828500a4c48342765528017a32c4b40002059fe0001c08006fb0234488026,
  0x800f29332780801e051f1400060253e8005e08096d3000da4804441959c00121a42b0007208000a708003d703efb5006057a9c400105b902c018208001d3080035503cc59019801abe8006a01cf8c00f808028490490cc801602b5a80060080008b08000c70b731900120945b6500000c801a0234d000227876a4001a0d9108006c2f97800042080109301891c808e20ac60018e1dac9401ae0800241054c7880fe01a00c006c08003d1677654801c15411c00a20901c8003607c74c007853d98400240a862400442d500c006408074b9000354801a08087f7008e10806c080016f022318800a083f68b00054c801408027730237a480e40787e4026e7cedc800022312b4001ebd33f8001c08544000b49154c80092576d34002295f0d002dc08c1d80008080c4bb000418801603b0640062,
  0x80207d00d998800808075d900f028805e0808f83000b1c808a0801afb01333880b40800b932419b08396032fdc017608047cb000e0880120800ffb00415c80700fd044002c0808225016d2c8046ac4370004a08018551dcd2c80100807b3b005b44802403fa4402c00cd814003c1bf53c00660800a970a6810800408007730d9d5880060811129000e4c800e05b6a00004080009d080028d01ba39007e038d0c00740800bcb32459c8072025330005401a528000a08685c000c52ba5c00120800905624948800203bd1c00b4080109132b1e480668372600178080049303f2d080de04bc6c0030080b39300014480ba0850e2b00006081d408042c5000fa8801e080042d05a72c80e60805e130040f0808208001cf0800581007d0501b608005d559f8808014080340101bb4880160800d212c510480444cd54c0036124c18001208044a100091c80a2737830002e0cc09c0072034dd00008,
  0xe4f20007208004b161017480540802795000e84807e795de8003008025f70005f88064090bd00002080a29b00047c8022080006d08000d306532900360800515008c7c80b4a9050c007e0353e8001a080160f0f52f4802e081fd8004e0801741000ffc816a08036bb03207881ec080079d00584082fa0f37fc00361c5e2000820802f81079c2c805a08ece3f000018801e080031306eed48042276a980012080135d005ae4800608001510626288018d45308000c053eb0001e07328400365b3c9800383e7f98002e19dafc00c209c4299000008809a0800f0b3c069c808c39a394003c24379400905f9e4c0046080480700046880a808005db254b0880720813faf000234827c0802dc700bd9c807a0800e5d0c86a880060698cc00360802f7d000670801008003f5004710805c0476f8005e0c0fb40012080172316a9e880029e18140040283efc00ae,
  0x80a44d0002b08028080006b582c00805c18b858000605a5140004192f5400421b021000020809a4f00bdd482d003db7c01ce1af0b0013208000890375dc803624f020002e08012370682a480020803e2f002ec080161ccdf40074080a0f1000d0c804604236000e03556a000180bec7000a60805e07002c7c801a0800883bb1cf0803c0809557000578801c061c800060053f40000608002810f5d0c800c08001511d681480740ad4f4005e080671f0006d8802402d4500078084d5570000c08018080202d004d7080c6080e879000e4c81da82b8d00432104f7c00020812e0b000208805408082450005c0801208069b3000704801e0803fad0012a080480466300042080074588a1bc80645eed2c002c08118bb000a04802408033d3018a4c8012401fc000160c6264000e6dd3080006081208b0000dc810c09be44005c129314001e,
  0x4cc7c000608002d713d8908186093a507000034804608003cb036e288020021c2800340c91b00012080017b08007db00eb15005a081863d000e88804808196f70000a8809e02676400d2083429b000208821c22d3f000540804f2500bdb8808ab4eaa401d412c1f4000c15d1e4008e8aa398000e080371b0023cc80340801d99001dc48054080074f00683480120893713000048803c100000db9eef0805a0e6964000c080004f0fb2a4814671c578011a3f2614002e0219480006094f57b00000c801208040eb026c58801e0800ceb0276e4800c08002e300d3ec80540803ad50075548024080d17700048c80240805afd011db4802a2dd06801b80451d800ca1a6dcc00121920f000081c2140001c08031910390d8802c2a863000420801c4500e06c823e080743f004170816e96561c002008026f5000f14801c080263b0009e4801a104db8001e058c24004e,
  0x80bd610001b08038080654d001fc0802206473400320800d0f001508800408020110d16d0803c0801223006be8800608032ad03e2d4800608000ef0963008024080014b01c908803c08001af0af8c0811608280150003dc81a80800ab5007614806c0804783000474802c8ca54400062d5de8002873a2080068082941f0000f880040700e0002019cb20004e080f0a9000fac80640837e410000fc80ea08035a10030a880322173b40064080093501eb4c81200800035c50904c0fc0495b4017a08002a16e901081da088a64003c0e1d14002c0802e5b010de4801e13c190000c082f21b0000c8802876cfc8005c0806500048080ee090007a0803c08014bd05fe488054081e8d5000100801e084db010001e48078080130d13dc2c80e2a563f0008a2de27400c81bd2740070369ec4001a0800119142508c03a02307c002c081f415000a7c801e05bc90000c2c6728004e,
  0x800bb7620a5c80180816c0f00031480820800593699a8080380938f000360801b2301085c809a3b97300050135f700054065cd80006080303b003bfc8018de0b24004608015650231608014186b4800b20800295300bc4801e026d1800aa33dd6c01ec0455fc01f008006070151ec80020449080064052bc0005408013bb274e1881f4080aa59003dd080d6080013d02e854803c080050b00471c80320be37800485dd74800d00801a1701fb48803605d63c004e0801ee30040b0808a16e5c4003e083bb990006e0801202a0c4001e08001df027680800a01b324004808002a528547480ae08002939c7f80800e0801115003cd4802208000e390e8208008083f58300041080220b808c01980803983000444806008005030c08ac800e089439700004081aa08f7d9f00004481141577fc02b203596001bc022b68002e773e8c006c0803a510005948042,
  0x9d49a80012902b3c0006bf38b8001e09e884004608001610c699080982b6c40003a16d4e4006e08102bf0001d0802a08183070008fc802a0e4968004608006fb004ecc800601cfb00042083479b00078c8006039c6000320800d1f50821480722cf79805aa0984d5300000c809206cca0009405ab580092020b6400281d7f2400927512a0002a2e7fcc00840d525c0022080011908001fd0aa881006816615000061dd1e4002e221e980078080080f0c7368809e047534000a05b818001e280ecc0026080c0d7000c80804e0800397031c4c8016080001f0bfbf880aa0800cb5003e6c808208001670c576080fc03b56801b02d17b8003001f7b8007809ec965000018834e0f1fbc01bc44b05c000608017270436f880140800a1f003350804806dba00004080136731efa8802c080393d007d808066,
  0x8009f5013f98800609ceac001808003470230ac805008000c708000ef174f0500227f3548002404f260003e0807fcd0026848028080082943a97c80480803701000b648038022f5400960801db7002e2880c00801ce10ce5b8805e06d824000e1ae1f00036080497303665c801e080b999000238802e3846b40042096df80008080021d1d2088803a093a87300003c80b608007370973188048080564b0174e8800a67dc4c001208014a10656108044059f38003c0800e870023f0801cd4db5800aed88274000c0995bbf00000c805a08edbbf0000308090144030000c080452b00205880440255100010080051768f490801808000c708000df298f21009c080325d09b1a88330080292100340880ae080139100204c80080801ecb00d36480940809b9500155480620800a1375d1b080b808003a90261c08140081f1a70001c0806c034dc8010e1054dc00040800b65009d14801402924c00580801051038c948002,
  0xfaec4004e0800a75607858802e0802d1f0008c480da0801ead0058d88070080f60500010880aa02f50c071a01b3700034563058000608015110f378c80080ba7bcf0000048070080023b4d655c800e04acb000b2080dc8500011480120800679019758803094f5a800060aad6c000e70b40000a01215c00020080059f007a808004547848001a0300d400b408e27400840847b8d00003480348b3af4003c1b9bdc00300800acf001584801e046d580012080307d004614802a646260000c281628000e03ec6c005203f5e8006e3d958c00120804bad000fe880d602232c00242f9d840066072d0800840800cf1003cc0803808012bf0013f0856a0883340046080005308004a905229100a807b06000127d4894000e06032000121c5f2c00ca081b7d9000be8800e07175c001608001d301cf20806c,
  0x7076ac00c20800265015ac080c6080263b00071c807ca391f4001e436e000012081e67f000144805008035c301b6ec801c080ed79000ec48134080642700c6f48132080b9150085588022080019101e084800c056f04002622cc90002231bcb400300802d7103a9bc80663a2ba000c6080032902f97c817c080016710615c801c1951ec005008004b10857fc801e080006d09d1d8805e0820af100033c8020080346d038f3c8042095a607000028802236b43c0414098dd8f00000c8180096e11500000c801a16ee18001008003d10800503005da9002c0800eb70832308006033ee4003a08a0f0009c5a4668007a01a8c40030082df9d00011c800624837800f60ba2fc000a080020bc0e3888062280774003604e248004c04b1b0000c08125b9002b98803c080c97d0007808008081320b001ab08018082090b0003408012080cb9f0027ec800c06f95c000608061e1014eb8802a,
  0x800083c1d5e081687286700008080434f01c540803408000590800191077cb9000e0d6c9c00420801445012fe880280800aa904c248807a0850c450000c480600b819dd0000048082080003b042210803608034c90055a480b457e27401ce08023f3004d40806e0810be5000124804e080051b008758803a04b0b4008a0815cb90006c0800c3e25d8000eada1f4007e080b989000370801608005ad107e74805c1ade54005ea6c65000bac1f8e4001a0800a7bb5f65880120e4224008412f50c00480beacc00b208032cb0412088026033a34019602ae1001f8111b40000c08008e10043f8805c08002b30242b08178080002f080040f0bd7810240080006b14bb00802c0844509000038803c08005ad007ff080062710840010087fca300003c800c081ea0100045c803e37133000b42da79800120843c4001c520f44003208169d30001b8803a083a0df0002f4810a0f9440023e,
  0x119e3c00280c9b940002299698003408005ad011100806cb41968000872b16800306dd43800dc0800107503400806608004193fc384802008139bd0013cc801e080ab710059a88024d1a7f0006408160730002e8801a081d2430007648010117dbc00b60e92b8009c884b10005215552c053608006f16b7fe081c0080210d005b20802099a7e00054080468b00077880420ef38c00120801e3d01837080160906fc00120808dd30015c0809c2c41980050080594b0005388016817f2c0032080c27b0099e88034106410006c082f593000528801404e7f0002a02120c006c080008b08001a51673e5003a08014e700723080500b16b0002e0800449b5a4e480e4080008344cd5482ae0802acd000e3080460800373346404805a08a0e67000030800208889a90000dc811a080285d0365f880660805d13003b1480ee0803161001350829c08007eb1e79b88090755f78004c,
  0x764ffc002808437e1000054800e08198590001c0802a0cec0c007009c15c0362b1ada801c208040db00476c80180801afb003cc480640b0364001208015490c5238801e0800c2f00f21c80084fa9540078081eee300052c808408011591b2f7483881fd46c000e0ca2680042082283b00029c800408002dd00bd6c8024100012501b024801a05807000720816997002bdc806008fe333000014801202756800520801e130025bc800c080035b011e4480600bd684004a0803b810010d8803439e5b000060800da3004434804808010252ed9c4803008001f32917ec804a08020890054e080a678468c003224775006a608001d3018c0c808011123c0004080b573007584801208011d70158288014a1b630001c28ca5800080805cc900047880ea2aa5c40024080125f000d04800c0d4c9c003a080050b0b15a080681623500006547ef4000408009250038648080,
  0x806e9300356480b008010e701ce6481ae0815ea70005e881be08056e70008b481cc080102b01e53480180808fe100036c803e245e28001c08044590024f080020800a1f004aec8018b3c6d4002e0801ad71b2c408020080271900100080a60800e8f1dae7c802a0659a002a80806fcd00451080d608000a7080036d04cecd00500825b37000434803c35cb8400060800593012d40800408006bb202d8880620803481000b24802a68336000400b6a60000610620c000802ba9c00c6080025900fde880523450cc0008080af7f0015a480048c2be40072080044f08005db004099019e0802bbd00228c8030087ef0b00003c823c02e9e4022c0800649728124817c05ef1c00223468300042080683900f60c80c2080236b066248808a4330b40054044524001208003cb44357880460800161095f1c801208037d502eba880360325440032080249b02a6b880900800c73004198801e08113cf00034c80480cc8440018,
  0x82543f000824800a080008908001a301a4610092021fac0076215eb0001808002ef080058f00afe103024a46bc00ac08029a100162c81e608003a1a982888026082ef40042083e75f000298804c0800061080038b079b31000e0802231001a448040245cf4007408000610257fc809a0805a29003b5880f00800e350db558818c01a8e0003202639c003c0826f8d000134800a102db000080848b710001a080300800e2f003700803cd37728001c0800af31ef6308020080b07d00799080400b8710001e08536770000fc801a080a200028081d8cf0000f0803008131150005d081040210f80228021458035a07f73c00a202fda001c60248ac0012063ed0001208000952e854c801e055f500008081efe50002008042111d240012080026b08ed98800a10ad6c0008028a3c007608046a901a058801808097370008b8800c12600000720807b37004ee480b608005ab00eab08016,
  0x71fd4041e0247e0002c652088008408009fd180ec0802a0e72ec02403e69d400de020cb000527bbe74000608043b5005b8080962dcb04001e0805219002028800608070ed0049ec803c080156b1f644c800808001c101c514804c0800eb103cdec800e073d90000a0800ce3008ba480e408012710010a48066080076d5036b8803e0800fef0017548078080017f1352b481aa0800d0136d19883b808009a30503588020a54018001c08000a7017b80802408027af001f0880541762b00014080ce21001c58805824e028002c080122b004d6080100800c1107fbc080260801273032c5480040e95a4008009584d1000014812c0800be91414b4817e0800f4d00e6888002668bb400280808065006ef480360340c8001a0ff6ec00108d7584001808013f30380dc803c0288b4001802517c000e081db790003b080ca02f70c004a08042830019d88042080132d00271c8078,
  0x985e6f00001880140801b4700485080040800d210118f8806c08017332292f0806623bfd401c808105850005348006080004908002ab1bb3e900540800139122400801e0341f4005002a5cc002a0832fcb00023080481531c0009c080cf89002708801008004bd00526880240800053033ae080143834e8000c08002230faba08084a2fe3800064c62ec001208007516994b880780871cdb000038800c080036d0119e0828c080315d08593883c037c8a80026b2e6ac001e0e6f00001208005e700847c810e01a440008892af3002222414f4000e163cf0006040a4700022750024000e08f85bd000010805227504c002a08013812950388042080125300a1c4800e080014b0851f8808208001070232748008027e5c0022087e92f0000c08014084d22d000158801208a2df700001c801006411c004208000170b1e708006080032b0071ac80260800bdd007ce880662a155c0168,
  0x60ae800580800fa34c82b8805409fa800134be0288006a06d01400a208000e372e7008090080621d0028e0801ab7bd44009608097d300cf80804e0804d650009048028080003d3c327c801a0800e7550bc60803a06d1ac003808072b300230c801808d5e2300005c807808003cb058f9c801c0800f3117756481ce29e7e8012c0807d3900ac5082faa9b9b4007208003e5050aa8807e080092f3ce34c8014030224003005b5c4004e08257a70001b8805a0533cc000c10b0c4001208036370041c8803c081c7d10001908030563b10006a0801f0d03d1dc80d208003d7475b1880080e15d8001e0800c5b0013ac804e910870001e03a55c0096080070900d408801c0800755001f5080480800d85085b60800e08625090001dc804209c040013e17c5cc0084080009d03910c80120803a8700ac1881e6080d6a50075ac801c080016f0380ac809c0801e95094b3c826c02293c0136,
  0x8000df08002510369e5014a0802b33060f30805a5b31f40006080567500c210801e0806ae7014c1c8026036c88009008005bf003878800a08006f102e5e4804417cec40036090f56100002081b4053d1800a2080204d001434805c03a9ac00dc08005512508e480d8142a1c002c081361300050c80240ec6440030d28f6c001e08750c50000988052080974300551480080808acb00aa448234080010108001a50184f502aa0805527001ff8803008017e90663a8804808008834b59b880b008005ad04fe98803008370df00056880040803635000cf080b6027fac009ca0ff6400cc244b940004165f54001801bb7c0042128b98005608000df02b8ec81c008000c12ec974803e0e02700088080003b1c8540801408006df017ea8803008007f7034b088064083118d0007b08078087d80000208071d100196480040664ec00741223fc03cc08018d1006a3c80f62ff5b800040800071028b008014,
  0x34008000808045ef003178806608014990190b48004088dfaf000054801267e24000080bddd0001e0800455267e24802a082b1210000e081b608003290120ac801e6102380046080b28b0011948012b9ffe8002c080064d00457080464fd70c000208069710010a0802e08b013d0000b4808a092af0005c366b68031003412800ea1a028c021c0800241080037301f0750126c972c00026216d6c00ea0801697040820804c2772480036086ef35000024800e08008e929e180801e0af2ac00540a2a7c001c055b54006205a560002203fe3400080b728c0084080016f011a7c80de082bf800600802c0904841880b20332c400380807dfb00e92c82ec0fbebc001e0807c07008d6080021868cc00880800859005604802ab604d8001204ef0c006e251f48029e080043f00cf6c8008080531502b4d4806a406128005a,
  0xc604c000ab0acd8006e0264dc004c0830745000624848e08130190000c880160800e4b00135c8030165bac00208c36d400582fa95400e6084ca290000a080364167ec0072080aaef0003d0802412ef48005e0f363c007824768c02ae6000002b33eeec0420802ce300422c802828df34001208006d3010a58802405f34000080807e71005b30808e4dca84000618094800480822c5500049880027567c4008a080067f1dd0a0803c51870800104161d8003c122130001408024430007b88070644628000c3f0bd0008a02010c010208011c5010ae880ce08003b9030104802808011c300797485ee4ead700062081150100026c800a0805551027fd8801e0800c7300fb7c8054058e9c00240801acf003e1c801e0804409001ef080080829f5700008080160800bfb018b6480660820c11000d68801a02b33c0004058be40102,
  0x22c9c0004082aacf00006c8042164238000e95b0f4001c01e74400120801a0514f880805c26e828001602328c004408010f30011bc805a0800fbb0352a0800a08003350081248050080236b00427c800a08065530207d880080800b9b053c0880d6080366103719480a80835ce7000744801404dd1400e80801bd70017048002080018d172f3080040800c2f0193688024035640004e082929900045c800270556000763a044c003e0800f5b07ad6881260c43fc03e40800d7952e5e4811e080001d08000352e8949000c08006b9037e30804e34380c000c080008b080055103f4d5001a080058f055e6880dc08000c5029cd08050af5f70013808006bb0118a08082080450501ac34801808086cf00095480d20800265018a988038022448004808018f5000b7880d0081e61100142880141c9580000c060898003a0801d410310ec802a129360008a0591b4005408022ed00621c80140805c0f0033dc8018,
  0x8019970029f0802a1ba24c00a0044c64002c9af16c02ac086f5c002a08008bf003ef880520800cc736dcbc806001f76400023c32f002a6080018d07e3ac803608005950074c88034080ae67000e7080300839cc100009080061b738c002005797c000a080017f328a70801e90a9d4006e080afcf002b488022080392f001a1c823608002e77284b8800a426c2400200de4e4001c08b12f500003c8014081171d0001548028080078d05184c80e004a99c005401cc9400880d09ec033c716fdc01c208018fd0218d080ba03c174000e08094c30004008064080160719e9a880142b33f000100314d00056027cc4003c08010e700cbbc805a1125c800060803dab008d04800a6d936800440861b00108087860001c02d34800260c5bb400c48439cc013a28efa001442bb008037c08072cb01362081ee,
  0x80a1c5006f3080060816ed700144c8038080fb8f00581c802e08002a1d6a35880c00804d65000318805c08018d10011c080281432b0005433625800866896d400587cddb400a23e49d800aa08003a1073c4c804809b714056e63fe8800fe0802ed30a9f3c805a0805789000a88802802149800020801885006b6c803c042ff400cc080184d0e73f4804201d6f0007808003d1026480801c0803b23006468800c3a4c10004e20c304003608250390003a8800808034e100f988808eb14b3c005008041ab000c7c803a080024b080033b00f0790044080386f0026e08006c0e99c00b20824797000090816a0f13e4020208d2e7d00001880ba01c97400f670cb78006814c8e8009a08018710593c48126704e68000218cdb40010080005908000b54610f5009e19571800240800949007640801e0800f6b0e747c804208003b9009100803c09d6e8002a08003c7003fc48042,
  0x8003ad0293d8810e080006d5fa26c805836dc44008c03b264002a080ac090020808018084cf39000110806008074e1003f70807c051588007208d5c40020028d0c0016035448003208018d7004ebc80420800cb3001660805e0807f5b006624800808001bb038aa4803413d754005003d594002a2e6ee8000408041bd00351080c00800b116978f0802c08001eb0520b880544dc39000e2080307105a45c81760800e6b542000857c0b85f8000a0385ec000c0d70ac000856602400640802dc700096c80206353140058080009d08001b704c25500440828ead000ab480f4dbe06400720800a8514c34080060aa90af00000c801a06ab80001c080f17b002118803c11db7000560802ccf003514801c1e32340042028e78000c01ea500048375240000c17bba8001e0891501000024801441ad640006080055d5b5e7880040803f0b0144308030,
  0x801a11092ba0800c080319906c658805408f6bef00002081361f29b400b40800c0b49dc1c809008003d71596e480080804969001234803a08001390935b880564b94c4005808053ff01d70c817408146870000e4818e0804729002c0883b22ffb2c00482b6e84002c0e945c006c0802821055bbc801266b9800016533a0c0002080044f00a4308036044cd4002a080011b26e2b0802208251590001448032cf8b58001c0802c3500afb0806c41f118006208096d300266c802a1f93c00034080009708001c90a7a4900740820ad3001610805440560800281181580008080076d0ca41880940dd340006e92df8c00246a6c84001c08e464007483fc8c009608966730000b0805208000bf03c834801eae7590000e037d5400ae1337c800be08003b3005214801a082a95f0004e8846602ca9c0078084528300003c80660801f1b008dc080381560b0000c,
  0x8000a308000ad5d91850016039de00014522478000a080017b09ba84801a0812a370000d080641a0aa800323bee8c0262042480003e0808261008c3c81f608079ab001e488260d9b458001c3cdc20005a030fb4000e08ddf0000c080027705b268804c01a9a000080804a39024e3080100869bc50000908008076ee0008208060f5000444802608b762b00005080ca03df8c00de021cc0001e0800a13020e5c806e08075fb0006c8804618c06c00420818a7b000d98802c08a7400054418708020ac2d4cc003c080112d18482c82ca3f4a3801da0c44d810000048114086bc6300016c80040806295004584800608005cf0137e8804a09c4ce100001c80461c95d80042081db3d0001ec8030093ae4900000c8012190aa0003656696400140304fc007608002ab168120801a1615b4005e080160f00ca5080201c18f0005e2a7194004a,
  0x8bb0c00240800277ade314804407accc0024080116f3221e4800401e96c00204da544002a29fa500070080b8390003f082d61e06cc014a56991000a81713600236080107b32cc14801208069b50004708012080cc43000f14804ec1f6f000603ff3700030080246b0049d08028430c20001ec1083c00080801279133bac80640821691001554816225f3080044080017b08f3c0800c08000973764088018080553d02805880a001cc68000c080ca0004a01e1b40036081740700182080a20801ad50e511480700800b111fb1ec80620800161053188804608131dd0006cc80f20800fef0754a8856a122d94002845666c0060081c4390006b4803211a500000a64ff4400360800acf015d80800c08003f5465d98802608003d700802480c408003fd069a448018080264b041094807809da04005c0805bc90025e4802827450c01b20f94a8007e,
  0x8004ff1c3ac481dc0adfe4006408006df037374834408009a318e99c8018086836b0000ec801e84b64800340cb6100026085b6d30000a4801611b3680026d7f254003c08044a5013f7c806012db740010849054001834b9fc0042231720002a371d3c005a0969cbd00001880200800e9b001fe880127f95c400344e012c00620bbfe80028080358d000b28801e21a0bc007e0804193001c8081a008082490010c082b20835f7700079c81500650540028080076d425cac80e6080139102512080300994c0014e080131900d2e48056080022300a2e880ac70b2a000722e2fb4004e8f256000140800b57009548801e08fdc4002e21ebe00024358ea80024080e08f0078f08068028d800022080005908fab4804208de18100001880120802fdd029c7c80ba08078530002a0800208008db05b2d48066038570002803540002be,
  0x253c8006e0f8624014808019a9001bb48024080000d080006dcd2f3d002ccacc64005e083e44900006080c8080077900e5f0800a758afc00060805efd000f9080aa0b9d7400060c475000123b01d40088080011900e7e48098080058101915480a208360310002388534080078d009440804e1f6294003a0800853106710800c14131800920d417c000c08001b1038c84800a22b8e800360803c5b00933c803c0812ccb003144800802d7dc00120800301017a7080760801fd300f3e4800ed7aa4800340be4400078095517d0000308024bcb6c80026176af4000401b5c400480800b23024264801a080010d0800773018dd1002208a3e97000084801208233a10000a880120800611037884801807baec017621c05800160ef934002a01a62800bc080121f0284b08046080022d10b8dc806608003fb74fe988006080146f0059ac801a0af4c80102024ca40334,
  0x1b772002f408000c103033883ba1a76bc009608004eb01aa38800c1930c0002808002a100de30800c0800c41021918802a080047f06225c80782b57a40024080098f811f8c802a02aa98000c0805ea500a62080861ba3ac00100800f0d0012248030081370b0011f4801e22d71800840805df101a190801a0c4b940136081bf37001590801408000b501d3a8801e01e62c0052bb49580006080b7f5006444800c08007bb004254802608005150952a8804c080094f11a720808c081da05001408802413cb8001cc0802ba5000d9884c2080074501a40c805a08001671951b0802408008f5002dd88078080733d00097880440fe6b000280800107080011534bc61003808007270161f0801e0c37c400dc30cd7400025b3d08000c2b526000068a0eb4005a787360003c0807c73002b88800a17bc5c00200800025080004f0aa975005a0801b411214208034184938009c08000c1054cc0800c,
  0xefc9000120801d7100b2f4802208022f7002f288074c781a00042a0ea1c001008002a500666c800808000b543163c801e0bb8d0007208012b5001774803c0fe29400300803e2902cd4480460452b800300644b8005a0837bd70003b4809005cacc003008001f31983cc800e0c2e580040080026b010b1880980bb23800120868d9b00007c80a22fe9a000d608046a904eb0481aa0800b990023a081da089a5c100006c822e08016eb00f39080a803048002580b8fb0003e0c85f4000a080097707d1c0802402fbf800140801b4f002390802a355da4002a0803a1f003e18803a0861d7700003c80140393dc00120a97d8003c080051700493080220dcc5c00140c5ea59000004808a080102b069f50800c5dbac8001608016a9006bc480500800b5700195480280806d61002d9c8036081039900045080e07b6c700012088b6e7000064808a080048b0805d8803c,
  0x90016400480800805012d4c80600800db70046c480520800c950097e081100911a0300004082aa120bac00c6084f643000120803c080be21003ca880320436c40058080aec500021c80260801b6b002258802e01b3fc00240802f4500191480980ac39400420800c07002d7080b4032098004802e88800124a727400460814155000468801e6a02b400c8043d44000c0db77c0012080079d006700805a0804a89015ee4803c0805afb007ccc800a98d0c0003e5b606c000c080c6130004b4809c43982c005e08f38a50000488084064b3000f608003fb18ee4482e80373a4004a0810217002320801e0eeb8c000408103c300183c80140808909000c6480baa7480000060800223a3643c8058226b6c00329428e00006080c4c9002f0c801801ede4006401bdec00960800061025e3083cc7c3098000e0800fd909a3cc80540a11d40012,
  0x47bd48001e0d382c007601dcd0004408001a52aa14880c00823225000508801c035bb00036080015171a8ac802c08010fd005224802a08048470007a880040594f0007207c2e400740d936c003005762c013819e4dc0270080021d00c80c80040800dc966d50c807e0817a1d000b70802ad5b04c00180800d3d0047dc806c6913bc045c080006708001012a1c2d005c080025f00eefc802a02839000480800067073a20806a35703c002c03850c001c08004fd005acc8014080d83700019480600820b5d000e3c80180bc7c4002e09cfe05000018810a110d74008208000490948308026a2f9ec001608096a1002298804e0818de7000114804e080013d08001b1169e01000c08024a1001e48801e08149f300069c801a01aa080066080085300b73480120800a85017308807c08013af00117080c8bdd60000be080006d06bafc812c07554c015c0731f4000e0802c3500f0888042,
  0x8c31c300001880802643c8000408003c72abc408078080085fa1dbd0809245ce8c001e480cb00004080f58d0001088018080017b01af58802a080001f0800049c8d265006814d65c008898a60c020a0803a130073b080c008011ef02a15082580534c001620800c890027cc81766f27b00010080026508004450180910090080010d08f3708002080314b00563c803c04321400240800cb3001b1c804eac8710001e0ea9dc0006080754d00c778801c080013d0108f08008080ab1100046080540e88b8007c29d840005cc4db2800b2080049d15560480c208001b15550e08028320f70001208096cb007ddc804a6a3138002408003ad29ee1080120e61ec070e02fab0001095e110006602f0c40002080019110fde080040811be7000108801e08008ad0177548002080022d03ebe88004080059316f9b0807e0800b47002a6c801e08001f71335a8805a0800c4116740c802a08005db0c7e30805c,
  0x8025430c82c480be080065b0068d08024080135d002028804a01d8c4004608018b9001d5880080801e07001bf88004080e593000f30805013a1100072081eb23000364805276da1801440800b2d0340208152080082703c55c803c0803d1b00d1b480120800c8928942084d208ea1f3000024808608013c30058f0803c85323800222f4b340078d1ba4c007a04e410003602185c00840808ac700161c804608012731d12d080080800ce511d4c080420801bbf00794c8004135dd4003604135800480800a215ca498801e09174c000e03a4600082099923700000c80540804f67000f5480740800c5f00235483243966ac003c119b34004608011470013808020212240002808007790107108024080015b03cd98800c253dd0002a08000b508001e702648500780802e9700edcc801e0802e3700bbb080189017a00014137078007008006550142f8800c080002b08005cf05b8c10038ddffb00004,
  0x80016f080041b0110410024ae5c58004ad470dc002a095d1000183f12a0003c5a2498004c28fd10004202c40c030e03169000a608032cf00048c8054623db4011608c870010e1628bc008a0486a0002e080006d0aa01c801216b4e0002001eee0005e08001513ce07c803e08006231b15e8800c082c7970006d0803a08094a50005648002431a38004208060bb01799c806a08003cb094380806e0802b8d000db4804608f478006c080029301ecc08188088d1ff00011083b2080060d0cda64803618582000061e2814001e246828002c08000f101a2408022080043f10851c80d21dcd18005c0800ce30015e080487a8b10004e080164f0a085c80943360cc001a080b6db00b8e8801c0527a0001a0815daf00197c802e08148990007508060080371b0816f0800840000028b6b4cc17208006076332dc809c080a651000dec81440e8cbc0068,
  0x3ddd8004808023350031488010080038b018a98800c082f615000960802a05c304004e08026c9001d10801408062db000488803c080008b08002ab0c6891011208303f50000fc8026080571f0008608010081474f001d408020082e579000500801808206d1001510802e0801433001c5c80e409576c0006080010d080067901dca1003208002f902f914802861b7bc01500801c8103177c80480ffccc01e608064c10007b0804a15df0c015a9390d8007a0800a3900c83c804001a5bc018c080169305c81480fe0800757006be0803621382c000419257c00120767280032091348500001480640805f3b002f9481520800ffb32c24880522f3334000202317000580800611062160800c0800e7d003e8880ec0806ca90020f080182020c0005a0808d0d000e5c80dc1388f4006c08013c31863848050423fec0040197ebc007493400401200800cbb024dac8072690310019c08007cf6e56c8806c,
  0x800aab01e35c801c080cbb90006b4800646fb00002c5feb68001e087ca110000c4803c0818233001f3480f08227f400c008000b5020d148174d1e024003c2e32640046080037108003ad008a790012083a3ed00030c8054090c5ad00002480d20800097080010f0e1c7900440800455025690801617db04002c080076d0057ec80ca0821bcf00115880da6ddcd401c204f760004828f7300174087504300006880960800d010024ac801ca5fbf4003208012230550a080040218580036080292107a244800c07d67c003c8ae9f4006c080011941187c804207824001ac372de8034e36fa6c000428fdc4002a080028d012f3080360252b4000e04a7380010057528001e09336c00427f74a800382c52b8001c3dfce0007280d384003c08000898963ac8006055b48007a0910b40034043e8400381f69ac0282,
  0x3364c001e282c080028022cf8002480d7b00050521c90000a0808ce9011fac8006084622f0004b0804a08004190038e4825808003fb0800427004f6d042a04b078000c3d5120002408046e501753881460800a2104523c814e08002411ca4f0801808000470a3f8080080800281080066500ae110028080236300186080e0080112d43bb20802810ad90001408004430800a6700348900046c82e000540818307000378803808047bf001e38803408001cd11526080080802467009a70800608005654410ac80240803acd0310c4808e7f18200044118348004604b9240026038f800216080124702774c80c6080017f41174881840801a8922ddc0800608001af02b5e480123c12f0006231b5b404ba0813729000168811c0322a000100801ad5003c0080440808bbb00f9f880100823f8005408059b1005970800c075a0800181de518001e080429d000e1c80600cd0140008082ae6b00007c800c,
  0x529a180048174808002a0a3e8c00600432c40066043e3801ae0a68e4005005476c00301b8014005420daac0010080028100981c80180806f65005b1480c2080018d037510805e082ff65000954805c083408b0001b4804c08000fb604104804a0e6350006c05bb3800a208013c304594c8028080013d2800a48036080483d01a898804a0805c1d01369c8024080526100059c80f608002230800239038111004008010f1001e3080560b8400b000004809a8a2bb0003628f68c0066483a680092080086903f034848c08001990902e4801001edd4001208f35c3000018801455f1f000169b5bcc00540802a1d00b5bc8006080378d000ff0802c0a64a430000088004080007f0256b08042080045d0093cc804e5e8b10000608001b713538480023170e0003abdf6cc0002092f955000028800a0801b9101818c802a13ef000060020ac0003e05201c0030,
  0x80170f017e408034067db800123235bc003c0e21c4004808012fd004c2c803016071c002abe057800140819f6d000550801c093b16f000018808ca76180008e080224f0025448180045264007e3bb5780158081848001e08b2ea100001c8004084a90b000174806878fe0c004e33c188000c080bf39000170801e129e8c0048080c24b001514808a080040f15be7080a67061dc00020800c2502864080540841207000128804c029b80020a08000ad4d6b148096080775900b1c080380805ddd0017b08024bb5b1800180800035080048115a449003c0ce620007208e54c300002c800a0800a8105515880a80652980234035b50000e837cac00ac1274c40078080228704d10c802c080c3ad000a6c8004080727100f4d480180803cbf0013a480260802fd100055080c64e344c0016088b193000078837e080085d02e944806c0801003008d3c8020080d65d0031848006,
  0x80035b2a1cec804a0800a130682a88058080479900061880da0b1bb4006407cf44001e7319400018080003518a8f0801a86642c002e100000b0800125336f010044082f8570002c8805808004c100949887e8189bf8001823b5f8002408055fd00188080460951cc001e08011f5110c2880180815493002358802008214ed000b688016365dfc003c080207d028df4803c08150f100041480080800b1508375c80040804b25017d24801e08077a700064880260800c0b06db5c803c02582c00a20a0fce9000010804e0531140034072c2400b405145c00060f2148004a12119c0030080392f000554801c080016102d5dc8020056e04005a53b4a8006a0b2bcc030803bfa4031c080078d0300fc81740800eed00e25c806e02d86800244134b000240800a1f0981f880242db6800048080039700f1f080643183a80020080120d018188803c08022a30043108018,
  0x35ebc002c082b1d70004b4803608033b9001c588052080229100092480120800d2b04956080f208001b71f0b4480641d4ad400f269dc3001d408003ad008b888040081938b000318807802056800788ad1b801ee1ac9840384080060d007acc80160803eb9031d58800e1bef440004074a84005402334c002608460510004608028080010107b9308020cbc2700028080003b4e61808006507ce4007488fe4c002408c93df0000148034083eeb1000054801262f958002c08026150c9aa080580803aa50277b0805608028bd00065c80de0801ab1110cd8813015346800a40c0d60022c0b99280270089736d00010880ec08012af11af70801edd9c5c006a1000035172c80803c080a5cb009df8806e935864003a1974d800140800fb32215d08054ae7d48003002573800640802b4f0038408002b7a24c00b208000c102668880123217bc003c,
  0x8077b300ca7c822c02e0ec00260800c0702f50080a62514fc02cc0df93c009c0813d8d00134c805e0800359004638803c080c3d10019b080b404d598004e0352a4001e0801d390072908006080017501c89c80a2080004708001d30367e1009008000350800161174f010026916ed4000676d728004830a40800120383cc001613666800482c266800320816abf00013480285945c400443edc1c0034081a11d0001ec8062064870005a445e1c00760c6ff00432082255f000ad4801208005510047b8809608006c556e884803e020900002408089cf011d088082080008b03513c8084cfab840068080ddc0036111f50016cb59ea800980806fb5015148817a02dfac005a80a640004c0801b3b08d2b880320800281068d348054080545f000614803a08001f700d09880c8082fff50003e880400805a1f000fa8802608014cb02de3c80a6080002b087600802a,
  0x75d81400b4081979b00164c80f60800a75005c30804e810d640016195078008a1e4104000c08006d90026ac80c00800a63003c2480ce58334000de1d7b6c0036035b480064080d9730042f0803c77da9800320824d40004326ed400240800fa30135e4809c0804b31000bf4805a0800035233fe8803008028c1002e0880180800fb30030a8808448d3e0001a08043e70182548142080a1c300022883aa08024cb002fe4804ec6569800101cc998006c080735b00c180800c0807af50098e8801808006b9008ce8807408001d3139b7080041598b80006af54d40032082328d000638805e08002696e44ec80ba0802b69001db8807e08001fd00d14c804408007c3054064801e77ce5800481fe1b80052080080f019f2c8050080222513888480304a0114000476cd04001208bf1770000a88050027818002e9b94240038080040720a9d480ae0821559000ac0810e,
  0x4df980006080a24d000314807608023f3000630800658359c003c080010701896c8060080cf7d0001d4801e080010f0163b0801802b1a000ae09382ad00000c804e080037305e4e881523ba08c000647a0e80078108008003a080001d0b0a248006080fe9500019880200de0f800345a0360028272e5ec03a80802665005e7480ea08004d5554c58803008109670010c8801a0800a97001bdc800408002931b6a2c803c0ad6040062024fe000040800e4b0d5fa88014080032b2b4330801808018d902fc00804224ef9c003c132d1c001e0821ae50003f880060824cfb000064804e09029f100002080160fe394002a0220e000d8080062f0060f08068965ae0007e01a7f4003c0800bcf001da4802aab5018003c2f72e0002201f59c0062925858004606f684003272d4c8006a0806c5900165c801a08068ef00076080a8080385f001b508336,
  0x80095f4f1f7c8012100001190d80080180800c7721a0b080180800fad0043e08014679778001808029f3024278801e01eac4005a0800527005468802e080018d0800407039f3d00728b77780038025b08004c08805000ec0801849006338801218b14c0022080079f036f3080800801e8900181081480dc44003c6080136d0046bc81040800e9b001f64805808229450007d482460d90b000c604854c00123f0840000208d0c3100002c80580801c3d01665c802008008ef04bed480600af82c00060805453000400805408000b50800427074db9000c0831c1f000140801608fcac00840959aab000024805008000e956fcec80120800935020ba8804620cab4000c05cf64006eb6f858004e05b9c401e608063f5000520837e28afe4020419a9a400101cabd400501d65940024080083f0e4b9c801ccb42dc000c080013303c4ec8036106de8003808049d30095d88030,
  0x800049080024b054741001203ae8c002a080b61b004bc88034068be0005a08367030000e4801e61c6b0003808007cd958400802e16569c002c0805c0501370c80c0081889f000b2c808208000ef03c8e88008091ae11000038800a0804e1d0079ec802008000e5080021d13fe3500720850b3d000080802408001cf013718803c0b1bc00280087b4000300805a9d026ee080960806fa300180c801e081bf73000498805408000e901125080060804453000bc48096080d3870027a880ea259d0400de256e1800e41c7c400042dd37e40144af69d401980800be100882c8026c46268000607a9ec003628e2c0008421d1f800120801981001f3c800673dd2800780801b9d1e369880060801f7b006d4c801e020b70004608002f500daac801431af740022080959b0004c8804a080c2a70024c48054080795d0003a48034080064d00753c80b408000c5017f9481b80e677c03d80c74e40004,
  0x19e43c000a01d83800cc0752a0000e0c510f9000004800c08003730140ec802e08007612b60b0802a080025f5202cc803c75a7340012080003d21fde0806e08003a100c3dc800c08000f1100b04801e0368b000641a27b8000c080184304629080120520a400020a484a900000880180805777002f7880d2081f9a900021480ae08029bf00720880ac08026cb09ae60801218075c01b6080049d0069f082580800c41003a20814c224608019860de98001c0800bcb013da0814417c23800020802aeb0a0bec801808c62ed00001c80420802f7d00796080f4080c61300031880360805597019c74801e94cfb00012080085d3a83248008087e0c0054080060733f3ac801208093b5000730805a560cfc005e82152000326010dc004608014a1012c90806e1c1dec0010080035500747c80fc082525300063c807e08002b300888081281b881005c808708a9000060801e080254f0286bc8092,
  0x27f9c00a208012cd000d0880ec08007db00d720802808003710f657080021000013dc3304805213de98006e0803347018c9480584e14ac000c08003290467c4808c901c84001e765670001c080040700d63880a4354a7000b40800607109c888010080f8810018d880202474c800a60c693c002a0800071080015d10d44904e2083504002a08119e9002110800a083acf30000fc806e0805f7b0022c081560604e4009c7c577c00220da6e8002c0801297016dc0805e080028d07c38c8014022b74005208002f526173880567a40f400120800db70018c8802209948c00780801c4f0101ac800c8f06f400060801fe112b3d0804808003c7005b80800608222d3000084800e09d1c8001002fa48004a0800925067cc4802e0846edf0001f880060645fc004e0a1460008c08000e5080016f038b290154080043f0049e0843408069f70038c882680801b550089e880440800a61002920802a,
  0x913cb0001a084efef00005c8010090dd4001408151b5000184804c46ccec000e98c1e000b20801697162d8c80120804de1037ed8801e0809c0100567c8090080455500096c816216c2d8017c0801d4b07f780804608000b30162e480fc0800d3f00b3c48008077464008208125a10007388074080023900b200802808031d5011550808c4c1038001e08002f5776ca480240813fed0015a4808e51b358000c081a863000120800e08010030021bc801e0802755001148800a067314003805e0640118431e7400c8043d54005408007c900e05480700800295151ddc805007f72400f008010af0037b4801c1fca1c00c8081491700110c80e208000a3420f3080aa08fddc006a0801ecb07e1f88018082e15f0001088146080136908627c83a008006110136ec8048496704006c09ab6c001a080096b6f1f908042082c6dd00006480540804eb500069480240813e65000104802a08038410007888076,
  0x101794004e08003fb70268080fa175fec0006033a8000ea08632ff00005482b809c116700000c807a02a238001c01d0d000920803bf502db0c8040082090b00123c800e1daf50000a080454101e1bc8056080078d002db0800608002c50085e48006033928004e0c1e8410000048066d52ff0001206724c0036084840f00008080dc06a63801b66dcf2c004e024240003808006651a43b0801e0aaa7c005a08099850027a08024180001f3d7c78804e08000670800427087c2d002e1064a001280807c810005508136080f07700120c8020080052f036d04800a04dd90003e080eac50016fc8018972274000a080055d01f9b0803878b42002040e0f38001e0804135000d0c801e08002816432a080660800be11c91b4801c0801ac908703c804e098f400024193ba800bc08051f500ce0084680800517005d7080342e7aa8001e0825e2300054c800601b7800018,
  0x8006f7015270801e0dbf24002a0802a6b04e6c0802a0800427571c5c8036080119b022f8082fa080e93300038480c6080032b77eb00808608001cf533c8c800a0825f3d0001208032080061f05938c80100483e400501571fc0096080187f005e7080840801cb50051b880160801e0701d1548084084dfcf0000cc8038081bc5500035c804e0856b63000058802a08002d7080034702e2ad001c080d84001a4158f8006a0800371004f74808409e51bb00000c83aa08001bb010b58804e0801f390009a480480235b400126bcae80022329d24008008179830011bc8096021f980022080387100057c836e0800823013168802844974800261a462c0012571e38000c08049630006e0805808341d5000210801808000e97d7fc080120804c2d029e14800c0800b6502c07c80aa5401d0003a0800bdd4367dc801e8f86800012080005908000611e665500969af0500024893718004a0802831000ac4800a0791400092,
  0x18f760007e084a8f90001e4800408068ef0090cc802cb871dc005289b5600072080020b235644802c0800e1d205f24809608002c509b33880164ecda40062080963d000608804e08009854ccebc802808043ed00918c81acc7643c00dc08034bb00273c81800af6d400080800fa700a5dc8120c2b364011e08137a10000c081f208000a3918edc807e080410b00bfa08038080069d075010802e032eec00c00816c6700231c800208010930f6d7080b408000d34b36988030080eedf000b3880120964abb000014801e0256e8000c0800ab590e09080060800191080023300d2a5005208001eb0ab72080a8080058f93fab08060080206313d3d080240801471001608803612f774004205ce6800b623fcfc0012198688008a02b85c018a0801f970040e080260801675000fdc800c0b1e3c000c0c681fd00000480420829b310000a0804007cda000bc17688801fe32b814003a08001f704c15880b4,
  0x80032904489080041cc4580090199ab80006080d8ad00018c80260793f0004c01e048002c086e4000d008001af54c3608212080da5f00053c83a608cae0d000030802c0284a8008222a10c001e941b98004a128b64006c08001bb0b91a48078080b01500094c805e0810f51000480804e034d1c00421141e00050080831b0056c08064083168d000048800e080094305e684802e0800cb9010380803c081c201000918804a08007c9013e7c8058020b5c00020837c9f000040808808007e102fe50806e0868fb900005c803c080007f31e7fc802e08017bf10890080720802d7100db0c80923a63180078058a68005821466800b617158c0324157294001608133c70006188054080001d08000970c66310042080ca7f00029480a20800551080055700a21900060804e9100096c803e08030ef0a1680803a18ea6c005a08000e376cf98820a0805e5700d49480da02d430005e0800167947d9c801a,
  0x19c60c01e004426402be35d02800a208012df07e364803a3669c0009c27bcb800182000003aedb788012083bc2d000384801e041b68002a49071c008c08b92550000a48276080020b05cc20806c0800071080019940b02900040408c0000e08004b10478b4802203f4e0000608071db0199a4801a768b60000a02a8c4003c08018eb000ef480421563f0003608013913e21f48024080006d08000a70320dd002a44abb800de080003b0736ec800e2c5a300052080008308003970c3f3d015e08018e50032508064082277b00016880da0c4c369000004816e080085365dd78806a07ee64034211c52000bc0aaaf8028804044800f0080022d080074b00d2c90016a747bc0012080010108001750513d900260801d7d0034cc800402ffac0056080963100ef08801e0824b87000284809a051168002608d1471000014800431143c00420800053032460802a080068500420c81280800119019cf48066,
  0x81573d00190c805808009a92cb53c86360800a6f011ee080cc080574d01c308800e819cbc00dc080d1bd00048c8036226788001e0805bf30017c4800208000c101f1d880060800757070fe48030c92984001e0eab200024080329f001ad8801008003b902c808808001e908005274d984000c08000f102d9fc80b0080098900d1fc8040bc05a400380ec95c0010160884001e055770001408008dd02330880183c53a8003601acbc00060801763016240802a38e334003c08023590808cc805a0804a87002440824407618803e039045800d2080d5c7000194810c060dec006808040bd032e6c802808033f1017844801208000c701d1188060423e58000c0800025080016f142da1009e080ba25000304802408028d50007fc804c08001390133bc8012080384b005ee0801e1474bc000e080aabf005a688030151238005e0804bb301e2ac8050080110b0016b48082080033d008928810a,
  0x3cac8003c08001cf600ae08012d924a400d2080c24d0007388306949794019808006553e85b483b4588474001a051d000030bfd460002a173a4c000608000ef09d6c0805808005a7004b30806e01b8e4006408001cf01edec801873b0fc002077783c0036178d3000220807159008dfc800cdae07400780800c4102cae4800808009350ff67480b2080ec4d000870802c03ff08003008017e90085d8801202455400a0080483d00065480c808006f1021f3483d64acc88023008258a300074881aa035ca40046547ae8002a7830fc0002080169304a120804608019db1e2a0c80060dec48002a570d14008408003f5028ddc806008018550183fc803c084364f00009c802a20e0e000080801cf9000850800608018fd00263c80427bf5c0001e0805411000ab4800a08004194c9f50806c8f67a8008c1f8a000150080036d2d84208012,
  0xfc7900040080337f000b7080c00528f003360978249000024807e08000ef03c1088038080b053000238803a0845c4700044480620d9ee00018080180702bc10801008000c101fd1080a808012b339bf408038157630001c08000c533d4888008080015d0d3ce880340804a1d028ce080620800d8b6979cc80365f3ad003d0080443f000e10802a01d094001408008dbb01ed4802e080616f004728803c080025707a40080020332d4001c08166af000144803eac50f8000c08023ef0230b080c60800b230bc2b4837e1cb008001c29e4d0004808112390004e08026081544001208011d100e830802203c6e400920ee6d800340808f6500de60801a0775640004084c28f0000fc80440839dd30000648064080004f080009731403500aa83e3c0000c33ab2800100852480002db94e400a8245e040028080052f08006bb00531d00180a3609300000c800c02acfc000608000df0130b0803c,
  0x101bec004e080101f0fb1d880f2048acc00820800c730018f081b8bce36000180800bcf001e10801808028d9001600801213eebc015c083b31500016c8034080006d99d4dc802608024f70008b080a008009431939b080780802eb708f1c0800696fcfc001a0803ba500640081d408002ab3c815880420862a2b000034804c326f7c00260807e43004750802857bfa000d2326c64006008024850013bc80180805789000624803c7adaec0002c5c6f002dc0811a1d0001788138083a7b30002988004087a32700006080d80803bc300315081940800dc903b3d88156080417b00d6c48018063a84001e0cac90000a0800e75030564809e0948200052080227f00f1ec803c0d617c00600802443000f3c805a284b50001e0443f400140342ec0064083d2fb00003c8012080a553000840804808004e102ed1080a85f0ee0001a0800137d0abdc8004d20ccc000c080045506c00c800e,
  0x5e9e80040127158007e0800fb51804d480301ae5540086080742d01cc60803008007cf20a080803a02ac6c0006080202914e800801e0a4814006818f7e4025e08517d3000058857c080103f021f4080280502b00018080047f21e640800c080605f000a08803c0801c8b04cf5080123f293400080801229046ec4802a049988001c08010bb4b645080140431480004083363b0000c08032237fec00241db154007608003b9005ec88036079ee4000208187d90000f880107945c80012092cd5d000024802a2c9ca000e40802e790050b880660800bb918531c801408ba427000014803408000611f15a4809e0cecc000cc0800623002a28807808004cd00af88809a0a3e3c0002174f80007008001cd2974e080802a49a001740800269006a2880dc0dbc00002abdb3640074082ee350000dc80400801139001b9c80360c53880036088a1df000054800c,
  0x801885128280803008038dd001da08074d502a800220800265c946d4808408c7b400ae1ec810005a0bd06c0320084f07f00005c8064027ce4023044b05400180827cad0000ac811a121630004c0801c09000e88801808016690cbce88030019f380030080058f0601088012080025700857480200823d95000244800c584ec4001008117670002c48024080a759000594805a026f10006808004b10046608010080107b007e008018a40310008608015d70078d480a8080017b0377448096a766380066080cdd3000ac4861e0338c0014a023c8c0096035d80002e5b8f540026415ef800160889f050000548036d0bcc00006081d18f000144801808004d50a2e4c806827e2e4000a0800ac1036d20807808008f5016b3080242011c80002b1295c002a08030a3058a508016080038b004bcc803c08006fdbf2e3c803811326c0046080033d9741908014,
  0x80166f0ac860808624ff4c038e080082706b1d880020800d8700427c807608017d50ad23880141a10e0001608034c902a60c80480a5264003008012c10013ec80260807957000dd8805408000970cbf9080d008361e70006908230081a56100023080300801271000c70802204b1bc009e04b370009a256d4c0050cbdd94001081243c002a080002508001193f439900064376ac000e2215c000d80800b93013c10800c0ac5f8001609d3bc300000c8002225ea8004608594830002048068095c2402260800c83002a608302bc8474007c42152400028173a0001c080010f023bc88020080067f005008802201ee1c0014198fa400784fa734002416fa9c004202e18000a20819c1f00037c8064024cb4005a0800b5100cfc0811a2016fc00f627d62000680b8e1000061ed8f4001208019a3011660800c080038f08cc088004,
  0xd3acb40028416934000e221e40002a364e1c000408001af08008ad00a2cd009608003ad0290e88018022ae8000208013af00114480040ae0fc00444c14bc00640d73dc00020826a170003888040080079d43ba68801a06556400040803d0d00303c8036080010101dd0080a2081036300494480cc080059f079f5c80aa0222d0005474cdc80456051fc403ae04522000640800af346a778801e0800eb900c72c8006080bc1d0002d0802a08a60ab00009c800c458d8400782ebaec000608001c1684408800c092378b000030802a2142b40008cfcb74001e9c75b0001610acc40006086da80048080003d102af880021dbf84000a22b2100060080020900c5d08030039150000c0804b3b006c48804a080080f73f61c8006b226b8001e0802969048e2c8040503424000801e66400125642a800a82b04d8004c,
  0x73d1f001820800c950188b480180800a7b001564802808000b505bbb4800201aa2800be08003f10315b480620c32c8007677e76400360801ec111c910808a08006ad3727d4800602a6300038086b600294624c280190080044f0af03880600800acf0aac58804a646fb4002408002bd0e0f9c8016080991f001d70802601ab1c00360800d218988c8804c11d0000008bc693003900552d000c05da450001008e770009008015c500db90801e080c82900069c804208001a5180f9080062fb6d40014080279d078b848010080001f516c2480260d49300018080059500c98080165883fc006ed753d80022030cfc00420817a53000930800605d3cc0018081bb5900033c800e0800529003bf8805e0803b59035694800c0ac0bc100000c83926c95e0020a10ff5400640215ac00500800d2b0f760c803a0800b29007d10811a0837bd30005dc8248,
  0x8002f92afad0802825f620003c080d195001d8880540738000056635344001c24c42c04f8080142100120c833208014b10036988042161aec002e0800a3119af28803c080174103d3b080cc03e8f80008537958000629a93400a608002810d28d0804e08000970cba3c8020180001144d46cc00a080dca900018080180800419134fd0804aac00fc0006080026b024710801081b6d000420335f4000201fcb8001e080022d0dee5c8006080072700224080420ca4b2d000004804208002cf040ee880ac0800295061ce0814c03dda801b602990c008264081803e606f874002a0804c1b000a488034080597b002cd081440800a211a59f88002080002524dc54802808620090000b4802c0807f6300223c8018080018d041e34805aa4b6a8016e08019ab00478c80100800ad91214ac8062aff3a80024102eb0000408051f501ac28802a0860ae10000b4805420e68c004e,
  0x26280004a084fe0b000094816608200b10001e08044a4cee801ea1af6ac01221a96800006550a9c002208003a1005070802c080166f001868806607a30c00640355ec005a0803f6705ca90804e080035f08003df00749500a808bed3300003c836e061628002e08113ad000174802608013d90077e0801c080486b010338802c080061f00d6f080400b54100038ba7d2000060804193000514800c0841c47000364801013445400364c683000f20593840054083bfd70000ec800c2b76a4001608042050004e0801203b2a4000e080028308003f100b1a1006c6516f804120800be9475e24806c777b34007808000f1021e7c80600800925942b34806808027b900124c803a080142f117c18800e68fa5c002207e378001408000a308005ad017bd100100804bf1020b5080ae0800745510d2c80020810349000550800c2077e8021a6af194002c191cb4005a08739cd0000588024,
  0x1bd7400080080007f095ec0801c3a75080096080351d00ce64804a042698041206bb2c002c0755cc004c08002dd1b04ec80560800ce3005d988054080e1830004a0801891ed70005208000ef031bb4800c0819fb100018c8008080134f286e8c80580d0d94006608000176879788036080c77500053480060804a81002670803215011c0052080727700ded880262af314002808b2cc005008005ad0a5ab480120820ac70000b880482c24c80082080a837000474812258db30017a0abaac00d644c790003e0800a630018448204083a07900008c821a0800c5b67b3d880183dcc08002a08005290921848050080085100694c80120800a13004730802a1562140004080035b023fc4808608056d50002d880580800eed001f6880f019bc480026080815300091c8024080933d0003148004524f34001a0800955006f08805805eae800240801c270380d0805005bb500118,
  0x80164f00142c804e080010d1e46d0800c08002dd015728801c06ccc000140c25b800280800595b52f18800c8e3ef0002408d0180090b07d38003c080631d01983080180800043080049305f6a100c00800df337fe60801219dd6c0006080e747001a70804208f2bff00003c808c0824f6500017c801c01a1840048080009708000c51b48250020063f1c01cc08021a10aead4809c08003d100926480ec0d9024007c0288b4036008642cd000024802a2348b8002434d730003208002ef037ba4803652f8800012080172300587c80300800407007ef4805a08022801ce080069d0034cc812acdbf18000e08027b300154c80600803e0501b72480300951ac004c08007e10797dc804e45199800ec35ce30001e08132a1000df4800408054f7022ee4805023ba8c001c2d873c0018701de400a4c6941c03e2082993b0008b880081625380012080037300914c8022,
  0x1a4d54001c08010af0412ec80301fca340018d8294c000e0800a67024a788034086d6c10000f080260804b430130ac800601a638001003c1680090c9bbc800080484a8002403398000a02d33c0001437928800280896d97000018819a082a07d000aac826e08000c5080020b038479006e089f44048006fc2c005808146030008ac80320801b250b6f08801e0801d95107b2480526abca8004e063ccc004a091f18001c385c80000204df3c00100542f4000c07f3bc000808096e500fd848052080775f0010b0806c0800f59002aa8805008e1bf5000028807808009a3004e98802a08e4bc00a00204fc006c08bac4002a0e9bc8000660612c000e081fab700034080120801ee30063c4807827c7fc00841aa54400de0800cf706f238832a0f1d0c0028080999b0104f4806205350002c4086474d0000288126,
  0x8000b50a2180803c8655a800020804c730040b4804c08005f301cc8c803e081ca690000b0801c080017f0fc2888018082cdf50000a8803c358a1000506ae530001e08041cb01abdc801c01a27400980299fc018006878c01805b9094005a0b40ef7000008804e0800d55095254803609d9a49000010802e08002771be8ec804808000830b74d4820008569b100031c814a08114d30002b080300800c310048508010973a700036031644000802132c000a0800065052080801808023b10afe30803c0878b210000a8810a080003d8f393c8052858c60005a08054fd00090c8062087d521000028800c058af0006a08025ab002ebc80200800b5d5b4884800443d34c001808002bd24906c80561c524800dc0801d4b180ae0802408006f70047b8815e08131ed00067c805e0801b9d067ce08018086ac9900009081623eec8c05a2235328006c1a3cb0000c0809581001d78800a080406d00e1248014,
  0x4c414001c0cb94c00209237a400300889cd5000074800a0804aed0014d0805c08000e902cc68809a03f594011c46e52c009a080ce7b001098800c0b17e000e0020ba00052080061702bc8c81ec08107a5004044823c0808a5b000bec801808000a3080010f06757d400a28db980074080022303910080060803ad50004c480584d44440036491148000c0800595711b40801a05fbcc0030062e3c00280801a89011b44803e08002b307d6e080b20806ee900d6d480681cdc14004e080046900a91080b438db78003a1d6a0c0032030c100064080166d00f918801808d33bb00001880bc02fc600034350298003c0802209084000806e080758b001dbc810e06b888041a08014bd00291481ce143b48000401be70000608259910003cc80080800b6559462c8076081473100016880720802231000864805a080427d001890806808000d3043dc0821608041bf00038c800a,
  0x800329005584800a01d2b000968c5b84004a080299b0008f0801c086819500007880fc08002ef019260805008d635700004080a80800dcd04ed90801608a38400140823f09000074804e08002e7037a00803429ce680038080027708002b3020f4900ae1f567c002808001a301241483020800aab01a6c881924a6fec00060a59880064080010d08002d701d881003e0801e8f162d348016082f85d00073880500a9918000a0800151012aa480b4080a6b500054c80380800371af10548096080006b17c5a0805a0806217001d9c8004080019908003b9021505002c08051070003bc80a01bd2b4005a064f9800cea1450c002e01c3e000c008020e70e9b2082b8080143316d610801808016f9024f008014080061700e788804208063670020b4802a0800013080018d1e140100480808465000a708034088668001208000c105406c80e4080429700a80c802008079f70010fc81c207499801782c0e08025a0adfd400123c79d0002a,
  0x8599950000848026751cf0004e060c8c0024194224005e080ba410018308078080582b0004e080184eeb50003004f830005c021a58007e08009d90425b4808808007c35ef31480184d4294001a1ca2a8009c0eef700040512cd001aa0802a970031ec812208103990002a88256080522701e534824e081afc50005b080ba080313900153480882c95d400120913f8001e66b664000ca768a40002080011b080077300ca1100426a718c00a608001f703fa80805008038e3000e20804e1835a4008805fb5c011a08008bf0af5008048032d30000c080090700a6c8801e08016c3008fc4800e080026908003f5011601004c01cc98002c05405000842b13f801ba0805b87008a3c80aa08006fb0705408030080074b0cf9e080d002e5c00114419f58004208000470382d480080800a3d5f64c481421cd400009605501400f2080024b0209b08006,
  0x80009d080018d0c5ce900240804d51001050802c1d1ec800b203bed40002916fd0034e0808095000cec8022080007f60b250801e080c86b00651c8074080820700f14c800a08228950000d880560c87dc001c0811d3b003774807e0800c9d00829880420800355005dcc8012d9d6d000124ef8f4000e1aeb70005e0800a8b84f6b4806608006df0dc1b8806c08007eb0077708006080044965c2a480142d2a7c00060800f5b03d13080dc5da818006826add800420800d7900314c8082080020b034da08102078c8401dc0800c6d002d1c807c8a07440110167524007c080040907923c802c08094e70004fc802e02b1a0000608060f500495c8002080183b004210800a08051df0159cc8012080175d001d8880a4097da49000010810e0800115011af48036082748007208004b100307480a6080032913072882de5e7ee4029a0513c800240941895000020804cda6628005a080041b00bf7c800c,
  0x8014bd04ba70806a057b4c02ea1bd7f80004b34f000006aaa4740014080032b080085d00481d005477df14007c05483400680800059045b5c82380806d27000ec48018385ac4000e69362000dc0dc6c8005a1bb25c00b44275b4005c08071ef000ab481cc080d7bd001fa480660800107025f5080140801f75004148801e0800f7f00158c8048081814000409ca00900000c80920800b110016f0804008136b1000b7081f40b7b48000a08035bd008cf4802a080201b000b40802c126428009a1a7f5400540810e7100357c8098041c0c005a0803775001f58803008009a90030f880f0112408021408232c70000c080ec08004fd007fa8804804b628008202cacc0020080229f03467c8018100007f2f1a24802e152c58003617916c00480c01d400300ea8f400860882f2500002080ee081510f00378c8062081b4f100040083c008000e908001331247810004,
  0x8016d3008b3c80340802f6f0008ac80080800ab5001804807e06b110003601be3c01c2081352b0004408136090075900002481740801d9900083480ea0be218002c08004cd049b4080ba0800313396974806a0801e6d006a68808402d57001e0020f7000380801ee31828c0804c3ea3480008019f58002a1d5d2c003c7eb89c01660801607021d8081ec0800c5f01a088801a0800925505dd4802a0820c930003a080060810b5f00064480062ad83800f01526c8001e333a94004208006470031d880340821ecf00090080020588bc003608010e70d1110804874c200006408c31ab000078803c05c1c00102080875900243c81742a4a04000e081052500035880a6080294700cb3480500800ce5001784805ab9039800300809809009a28803c0806c5f002740805e08011693fa79481340878a3d00015480520809f23000c48807a059554000608013d900be78803c0803c4f016d0080a8,
  0x6ae50000c087799f00003883ac08001cd0a920080440816d270001188162355b44000a08012cd07356080680a2675f00001082280800aab030e80821c0515180016033a8c0006080107b01e2708024080260b002028803c08a7b0002608001371ae5448028080036d013284802a080055100f06080140800e5900a978800a03fc24001208009071ebd00801a084cd530002fc801608006fb02b3e080840801d71002478806208189f500015481681e72ec031866833c000a0800a6f300e40806c48ac38001e82e90c000208020690071788034082ce3f000240805408004bd00334880200900cf100002881600801639019ae880480800bc30028388006087d29700003c819e08152e10000c08042070cec000208103ed000328808e0801e49026784802689d5900058080018d08001f70157210008080b0870064308034380568002a08000a701c11c81048473dc000a080bcab005748802a0800611040c8c80bc04b82c0024,
  0x802f110017c881c208022e50011a48042173780006408014a1001e48802c10e7a0006c082ca490002f8801cc397500042ae52d4007e08014e300933080d4023ab8001c05aa50001e0e16cc0008559804004c08003d700e43c800e08004190cc9508048080143306ffe0801e202a7400220801951013fe0803002f880000601ae5c00240728ac0038037384005208006792d9288809e081a357000d348306081b343001cd083d808257630000e080220800e5d29c70c8008267794005e080018500beb0804a08005cb0b743c802208002771ddd38814c8e3720011205fc4c009c070a7c001a0bab30000a3eef2c00083cf23c00040b00dc001a1702d0002811b56000186fba900006c01a4c0018080368f00276c800805d19c005e080b65900aba8800802d38800166a4cc4015c082e06f0000e48062,
  0x80010707ada0801c0de5280002080026500d96c8066081853b00281880480800a630035a88036080f07900025c82200802c350af52481be0409a0001e1ed234005a0807a5700a610802803db60001e08000e902b374808c080075100356c80062ea000005a50c20c001c048bc400420800097080010d274ef100607b1f5000b0080013d08004d500f9b1001847d1c00090080024b00a6608018080f017000130800c08001850800607017f0900b20821dbb00147c806c0802a2f0474b4803e0800bcb374b60806a080050340b9b481bc151a4c051208026c3000b9080660803c350048ec800c080095900ea64801e0e057000120a0d8c00300805beb00157c80160800151080016109d8610044080221b00561880400800301082e78800601ffa400307fba8c002a0801499003a9880a20802af105532c801408003710043fc801c0800b1b058b9c800202dd90011e162e940056085ae2d0001e880780800407005048818a080020b17708480fe,
  0x804b0b0043c8802a0c1e8400060823f5d000078800e080d757000494804e07bb3000c49cab7802ee0827c1700009c83ae080006716797080c8023000000c01ece8008a1422c4003a080058f244860800608004ff00390c800e0803feb001048802a034d3c002219c7a000260807cf70017b4808a155540007001bae000a83a2c30000c1825f800f008041f9000c1880325bdcec001608816610000d88008080015b030938800657edd4003c8675ec001608001cf1ef52880c00800dbd00d69880020a76cc002448196c002a08106c9000128803408013c30fe7c080ce218fcc0082080001124fae0815e574e1400cc080038f08005e7007e8d0226080023304a700806c1945f8015c0816d170000f082883103e0002a080275306fc0c807803690c006c08039bf01f7f4802002676400042ce3ec009e14b9c0001e0802db500935c8012,
  0x8000a707620080440800f5b0022e880c48ded3001940800151048158825c1d8050002a08000430d1a0c80da0812ff5000128805a08400750001c4802803864c003001a694002c53e5ec002808052a5000f8480ce040e2002ca8f83dc00f62a742000a21ef02c003a080f697000d98800235309c003408001b101f1c48038080129704766c802805aec4007201ac880042080009701820480180819eeb00225c800628a028001406ca70000a220fec00140800c890d96348066a25998003c08004cd01745080e20800ae500494480de0801723055b9082a20800b5d014f0c809c08004fd3e9b1c8016c1eac800204d8268001c080ac09000ab08048449b80004234f47c0138022fd4039e0801387042fd0802a02b804000c0812acd0004e48006080253102ba18802e080059934493480120eb7b800380801cf3003f58800c36d6700034,
  0xbf370004201ef3c00140db6dc007c080082140818c804a0801fbb01e3b880d81f36e8000408008272af18080180252f00030062430000c3a5f7800123aa4e400322985b0000408003cb005508808c0800dbd00973080400800cc7081d5080240857abd000048802408000c508002e3024361003208ca8c00520801367002778804e0800e951ab29c800e08002410b066080300801613001000800c080563f01d828804006b26800420812adb001224805a040cb000360803413000e34811a0800c5f30a4d080c608003ad00a1c480180801c450aea1484860800e590064c8803e080153d002e4c8082081f7ad00079880da9640c4001e08108a7000398803c080a2f7005aa0800408004eb0c0b8880d2175ca40024144894006208060f5000658803408000fb01af4080260800359040454800a0809a5500c720800c080002f08000e910c729004a0807e2f000ed480180803e110065d480643d3554002c0801e49032ccc80b2,
  0x81ef8b00091480c405ef8c0080924d2400663c4480004c08036af018a38803215be54029208004c7248be0829a0802225029b1480420803b45001c9880dadddbfc0040080044500467480140dad8c0084156f2c006c799b34000a600858002a1869b4000e08000f13067d88138125e58001c080716300024080368f583c0042080028700fab080720800bb900500480080995665000014809004f7b4001c08001b70af28480202c0e24001c19d3dc008c0a5c4c001008a9efd00006c803c07662c013a08002b32e02b885b26363d4002208010690702c080ba6574bc002a153e58000208186950028f4800a0211e0000e02101c000408002a10097bc810408202d50003dc8012081068d000f508012080d7b300027480ca2ea838001221dc1400d4080067f05af6480940800bf5001bcc802a0800551033db08012065934007e,
  0x8a7101000024800c05c79c00323de2a8001c080010d01f5c08024080134f23abe880320c8fcc00f4d4d5c402b41217cc01080803f370022dc802e08000a304ed6881020292740020083517100017c8004081c1ad000234801a0800c1132a758800a080078b65bcec801809f517900000c802416a6340026070700002e2d144c0042080023309b0a080123ee13400240800a8100984c807e08005cb18b6b8800e7f8cd4001e4161e000606233600016080044f00494480ba080021d0588008114080121d0014e880a80800b15001bd880e6148b1c03c6027170036a0805a5b00d2cc80060800a57122d30804a080260f02d7ac80300801885117574802a12c818006a0805897001164800c11fe2c00440803b11007ff48018080565f00368c800c0855b4d0001b4806408037f1023484803c08009f509db6c803825db540016335490002405b3680002058a0c00a8,
  0xb9154002090e24c000a05bcb00074080089f00b468804208011ef46798480580800e59001dac80380828fed00052c80dc090bd8d00005480c8080017505d9d480224f7ad800020801a3f03b0fc808a0c19a0005a0834cc30000a480ac08beb40104081459d0007fc8060081794d00088480f41efccc01b8d3f6ac003a0800773013140803004d7600032da7014008a0800b1b82652880e216e62400baa4871000985779000012080690100062c80640eedf4004a3f5d8000120496cc0028adb05c00568a42a0000609cdf4011208000e908001373e2cb1006036b9d001da0d04f40270080363500faec800808023ef00105480280804159000b048008080103904339c80480800aa94f7554802808011fb2363c48084204444000208000e50a7d8080f0bd09a002ca080769f000674803499b2a400da02c2100072437dec004c,
  0x8b24400b4023774028ca637f4000804ae94002a0800a13081650800409ef880038180e480034080241704f3b08008526ac00016080035b00ec948042081b4af00009080240667680036080f653001df4802a080314b062d18802655edfc00280800ed500999c8024080b50f0005048078082da4f0003e48012083686b000570817c142618013c08079ab0020a080560b31f40022080cd3f000270805a09a749100000c814a08002dd060a088194080222502c440803a08361c000c08009890d349480080800be101acfc8028080015b080035f0146f5003208028df0081b0805a57c95c003a1f654800060801b2f1ac93480140800445040dd4809a0804e4f00402080f0102600009cd0d958004431cac0006049e380005a083712100077c800c086418900008c81ec38e394003463c35400d808006d3163bcc821628abc8018650646c00fe3333700016,
  0x3f09400010080060d038220803202ad3c002208015cd079758806e0801d6304645480b808003f103965480248128d40006084ad9b000168802a09e2ec00300807b9b0026ac803011ec14001408002770088dc80700825cfd000924801409964c0040b88f3c00420c9bd0016a082234f00007c84f2181318020a0800185080082700bb950022073680004e080027701aa3c801e08117370004f8803c21cf30003e0807eb900087480600858c15000154806404518c00121486c8002008592f7000028802aa8c9dc000a0802197142ce0801e2f753400060808ed30004c8805a080125f0bf22c80200800a390296e48034080425b000504804e917b20004a080187720fc84803608ab200010080016f2bce00801408003c701b4888096173174002e080008b026d908018a5dda0003608039fb0004448084080348b0005dc80e06b6dec043e0830ffb00023081ce080024b0067248060,
  0x1fb3fc001e0802b6d00669080ec0edb98000a19835400960800bc34b8fe880120df2fc00840e255402101e3e6400960802bbd02aea080380800b23087fd0807608025ab0a829483620804337001000801808196e1001af0807026abd00044925ca8004208152210000f480a20800be900a1e0807c0803dbb00d3c8803c0212d0001208a0147000084802448aefc001a080090500305080240800e6b26fd6880040800a630126c08006ca9af4000c136c1400f80325640046033360000805c5f00036080020b01a984803c081f1d7000194804c06b0dc001e0802c1700ece8809c3e322001acb0888802c4080064d8dd9c0801c08ec67700001880241da6c0002c088de4d000038810e0805b8700ba748144080010d080023b025c05014a0803ae500f8f08028080038b0237608002a76ce40022080a7d10002b8806004b918007208024b50139ec80185e4d0c0002,
  0x31a340003c080664101864880604dcdd8001e27bf04001e8261700018080037702a7e0805a093d4bf00000c8030089d3c012c080335f0007bc801403eb3401187ecf8402b40803d1903627480ac044c04004a12b378005408003fd13e32080481ede50001e0a28d4001808016eb0550e48022080138b00a260803c0dcbd8003c06ea300006081f9e500009c803203f10000f401bfd800240800755006ab0807a052d3c02a008072d9000a3480420792f8006603f6c40022080189d018738805a0810c81004a1c80c68ad8a80008100001d3d8b7882160800b110df99c80280800aab00b184805408245bf0000fc801e0800313011e38801e082956f00009c808401fb6c00720802239007b30807e4e087c02060414c800600836b830001d880180800f53005e78800c08087c500122080367b640400542be9c4000a0851f350001388006,
  0x80035505df708066294a04004e4cb418000c1736f0000c021a28000408005990035d080663daff4001e0ed91800324701940028080037708003a101836d001208004a90037b08060158730001808332d70000608006080cf65008604800e08016930085d8803cb4b140004608006cd00258c8078088b019000054802a054e70001e080559701665c80de080011b00fa0880264a635c0228dc211c0078080116900268c85e808030ef009ebc80d23ebd38004689e1dc00142558d4003a08007eb016a1080960834adb0000548012080063dd5fc0080180805671000bd08006080009d08000a307ac4d00140800d8d0a157c803a01eb880020287698004060c288003608003d70a755c80020802e7f00c7d8801c08002ef080040f01044100240801ff30052c8803008332a10006d8801e2a3b6400600809f8f00789c810a08029bf00080880720809b9300a8c481aa269b30011408024cb0232588034,
  0x4077c0014a53f5c000a080027716e450800e029804001808000e9050954800421c5c4002a08009770b31d8801e080017f080026b0153550008080356501e63480300803805000d348036943b70005808003b30a00808038d24030000c08051f50002f8803c0b428000de7595bc020e88f548002034be08034c562230004a1aaf44004c08000e501b234801e35a43800320ae43c00f004505c002e080024b118fc8804808e2019000048808c24526000342db148000e04c6c4002408002a1009e2c8022985ef0001a08000df069d3c803c08789490000a480100cd17c002abaa9b000082922a000040800fb3001488804437211000a606b9ac000e08042cb015d5880580897d8007827d69801b205b93404aa08001b703e6b081ea553fbc0036080004f08001a307dc11001e0575c4000c35eb3c0056,
  0x83a253000474802c080546b00900480240812fc10001f4802a080078d016858802e0800593704cc4800e08000890800313027b81006c41e9e80058079fc8000e09317c003a08005b38cbc98802c08293b70001308030080031d16ba3080e422deb8014402552000dc080059f004a28801e080008b1eed9c807e080009708d2708152a9311400100804fdb01f0148182082c58019c0800047080095903a1d101b0080011b01aaf08072533ed4000c080b465000384800c08041ef0185348050185b7c00063163f0003651c4cc0052082655b000fc080c608be457000024804801cadc001a0895d0000a0802a1303ef948014096a14f000014804e135ab800ca7b096c024608004eb014c2880381ab1080064080051110f5c0805615918400540443d4000a0814e670003d880209170a800181d2d78003c0800ffb01ffd080040a6038011c0a54d0004c01d5c80336,
  0xaf994002e0388f80068080366d000aa88016304a1c00680801fa50037f48564100006d2a514482d00804d1b00031c806c24f19c00520800d7902f748800608016eb0f60548014100001d09a4fc802a0800cf10d7680803c065f78003adde80c001e0fc378000c08245c3000240802a0362dc00060e5ce0002008ffe0002e8973540002080094317e6c0802801a4f0002a06a8fc001a0b39d8006a080185501eedc8006b86fc800181f5528000e756f6400ae063220007008004c701a100801e048dec0030303d2c007e08028df001398807208006fb96932481d408072b300c6fc8516512af000a808009a900b220800808028bd005ef08004188dd8003e08071630024bc801208bdf05000038800693ca1c0006027eb00040030690003c0800097080011b14569900d408000d3013970800c919408001e367bc40058,
  0x54ed780036051ad400244e4e3c00360f4d880048080002b08001395ca7c90050081b9fb000f88801208309f100046480280800aabcb973c80b4080010108002390330b5006e08027a7002e00808e06699c004a896ff00018080092b07d4a0800a080694005c081dae900065c801c0247ec002a087c043000138800601a7fc00120bc628003e080266f005a8c801c0803b2d002a9c801801e774009808091c90017bc8042328c00000a695b2c000828c4e4004608004430800737003db1007a282274028008001f7080024b01098d021201d4e800461059b403fc0891e9b00003c800e0800481078a8880421660fc0082058a700032593d640012080a4d10003b88028042df8000e0b239c002408193e70013fc800a0818b59001740803205780c0046afac100038080006b2023608040080340f014520805a4eedfc005a0d786800180811fa5001188801a,
  0x800a31008bf8800208001cf00ff5c804c1050cc0018042624004a071a5801741eb090003008101bf000a908048083e1af0001408082080045d003b4c800808205ff00063480060933e000d20d15b4009a22c4e8005c0c69d000640800cb5294e8880321d5de400580800f531fe9e4801405db8c00340519b4006e01d128008a0d66ac00a6081467b0001f8810208445c900008482040806c6500818482040802db500fb34803808005b300463c807808001e70097f4800a080006d398be0800c6cc1f8005a0800b89011c1c8062080009d01abd0803a26d6b400020ec978000c042440003a0806f65001f2c806208000a701901880540276e0006608041bd02dbe481da0802b99008620802408078e500c248800609158c003a661de80006083541f000114803c78c4ec00ce08013492564f885160800593005fe4804812a5dc004c080232f056acc804e,
  0x118d64008608005ad0b0228807008696f70000a8801a0807d4d0063748012080035f06f1c0800a0764040024081bd3100062480740800bf50017d4804e3ff220011e080279d00312c80921a248000360e17f400e4084234d00059c81d4080629f004fc4810c08004a301140c802a01cae8001e0800c9d04536c80020805dc700069880fa080a075003a14809208003a900eea0805e031d6401c2081317b0004e0812e2a74bc0010080009d19ef9c805a080022d2762d08008080062f0bafa0822c0836280062da54d4006608087a1005e48801207cea400c608144410003988040080e1cb003d0880542a1260005032d8000042ae992c00040803109002d6c80900802221022a34821e0801a93050338800a0525fc001a244c30007608009890063848078080261501893c801a134ec001fc5c87b8008408cf400074080204d0012e881d80803bd700c1c882428981540016,
  0x58fe000300826c53000780805431b13800720801655006c54801418ff2c005a3312f8004808000ad02366880122748ac00420801dd7011ce080120a232c00068feff0004008004e165769080120800035080038b113eed00140802c57073ce4803c08029ab00c27480486ef4dc000c133a9c000a69a4d0009e01b62c01aa12fd60023429a668008229fe74002608027b3001f1883004617c800de1fa2fc002808115b10004ec807208009ef071358805608097390026fc801c4e3abc0176080139d01e9588034080009508000ef157ec1001202784c001e081a6ab000120803808000b3080026501def100660802a4f002fbc805804260c0024083d59b000084801ab72d9800124ff36400660536d801e408000471a3dc0806003de000096085dba500003c82000800d8d00115480066be8280010180001d0c4c0880060800c6d00c24c802a4ddd680222,
  0x18120c000e13452800a0081dda10002b8801208009f514d3548072bad71000141df0f80582028fe40046080309101ec48800808008413a76a8800a080d973000234809e077d58004608089db00189c80440a420c00400800257080060d00b4e50060080010f17e1c4818808003730ed364802293d770011408028ed0a1bf8806c08011390120f080360803b4500063c801a08002410d6b1080480803dab023d20807c01be5800123fd3140012060ae00008571e70004c080f5b70041e8806208020fb000b14800a0800ae7084ea0803c080013d080033700fcd9000808001f708003a101d999001c0485a0004a0801115001214800c2038cc000a27a320001a08024d70d4e54806408002330cc2f4807208001a5028b008012080391d003c6c80060241b0003202032c0046080202d0007208068592d90003a02ac9c078c063a8c008a021b10000e1a6284000408002c5221fac8036,
  0x8c794003cd6b67c0040080025747123481d44b4fd401200204cc005408558cb00005480300804b49001fbc800c08f16270000248008080172700df4c80940800d6974214c802605b1000024080b6ef00029880100802a83013038807208125090041f480423d41900032081a7850003ac800a080008b34a4188090080585b007e488006080050301dc7c8008b7e14400420925d3500003880a80805a6700a448803408001cd069cc080740804e4f017b88827601db3c0462080014b05f3d8805808000b5307b1880620802605072f2c80060800407091a988010080002b08002e70c7f39003608002ab02804480380408bc003addbba8000c08004cd12f660803e9d04240024088a4a500005c807008003ad06a11c8012080044900517880482d4308004e08000e3080092f01319500240c88ec004208005cb19a82080d205baf40066080036d29a990800c08e8985000018800e0a6834003418f63c002c080072708272c8004,
  0xbbdc20000c08005f300aa68801270891c00dc0354240096080044f1e7b00c0060c76d4002067d7d4000a0803aa5055320805c0800a63082268800a02adec0012a7e3b0007808000e501a040800c082c5670002b8808a080003d08003d115381d00960804d65004c68803e080eb3100019c82cec26730013408031610039b8800c08023590127f0800a0801669067df4803cb602740014034f94005802b6a400aea503f00024080040f4980a881b20437a400844ce824027404674c0006080033b6da59880181c46b800080801ec10021e880120c7d2c000c78008c000a0800071029ec8802a1a5344001208037c90014a0803247b01c006c4ed444000a0805ba300783080cc7174680014080346d005bd08046080009d080017b29a06d006e0802d4909b5a880d00800d3f0025088008099838033a7010c4013a3925f000642395680002,
  0x2ea88000c3c4590002c093728001e8f251c00f0088a47300003480100800665003414813e080004f080010d0c1441001aced88c00481ce364000c01ebb40058080158f000fb48194080095501e7b481b408009d9b8f254817091e0340150080010f025654811808283c000806542c01386d951c003608917f9000068801e0804639003d6c8016080d4c5001860803208323870000dc800408017b9115a0480240801ddb02934c8078080f0e90003848012080079d0380e88018109e180006592d1c005c0a03f8900001480540e1e2c002403424c00820584d0001208002ef05e5b4827c08028810028ec85f00e564c002e0800251006108802c08011c30011c08006080748d000ba480480800dfd00ec2480460819bdd0000a8801e0816e5b0006b48050c806bc00100807e7d00767480060800a310afd108008043600006002f8c000542e884800062231ec0036,
  0x8d8cc4009006261c00420800bcf05d18080860e62c4000a08001152bb1e0802a08045f7001374810e7f39b000181f8e40007208010b100126c80200a15f990000148028080fdf30049d4800c1240ec00320801979016370802e87b274001808a756900009c806208004ff041c80814a08050b7001cfc862a2d5db800165e27d4001409865c00040405fc002623c050001013b810001e0800e350055a4800c081e0490003fc80e627ca90001805a58000b8088e1b30000908024129ca8000e0801307000c8c80240819a1b00046480f4080758900054c8018c6ec34001a0878077000058807c0800511010f2080800800c6d018ce081f6609eac006e08008330c3bd8802a0800a81004d5480a00803f0b026f94806008faf5b00003c83b008003d100a46c80184fa1d4002a3017e0005e081d7a100018c80960800335398148804e08006a30230048050de0bb4000a,
  0x80399500185c802230007800ba0804369018d5c8002080174100d0c0800a08005c90074f4800239009800100378a8001808002810ea648801408220ed000bf0808808094090002a0809c080385300bb98803c0871ecd0000308006080371b000474805c081ee1b00038c802416f96c046c0e5a4c002a087b6e50000d880448ae3f00004cef5080044a656e0012409ff18017008007cf0cd2c8806408005fb13d7f0807e030b3400360800a6f0bb278805008002e308003f100a539004c08005d12e2690803608001e70e20ec80200e0354000a0830a910003f080924dd15400ae08045c7033bf0803a0815eb70000fc809209cd2450000088034080009d05ca30806c08084050095e880240885f000ae225d74000208023c9003f70803608548bf000044803008040b1016ad48492080529d02ec6081500800683013b4080b4082b88002482ecb00096139d840010080085f858f54802a08018d92297108066,
  0x803457004a28802008037d50052588064027060009e03dc9402940aa9d400061e7db0000a08005d10064bc803008008710038648026080129701c3908058038d0000c046de80000c0811e1b0004988060080226702d0a880240800fbb01b1e0800837b0d000100caf50003808001bb08009f500814100420800e35181ce4808e3de72004da0805dfd000bc480b002060c009402481c00c8080011b750fa4807008001a306edfc81345607f4001e08005c9002bf080160811093000384800c47d33c0020080556f01157c80420803481016be8805402cf200004082fbd50001f8801a1dbea4005aa176700030080986b001cf080060812f97000ca48082080232701fbc080380dd9b000286f840002d802ab50006c080052f002cd883d6032cac000c024474006e724cd80022bb58ac00144838ec00040800301489fe480020810ba90009208072,
  0x80062305c92081a81656900014080f56b000478807c05ccd00002b05dcc002408440e100008c805a08035e7034f3080fa0726b4001e08000df080028d08a841000e08046d30004ac800408079d50004a4800608077d5016c5080720c58bc000e0846ce7000170805220ebcc0008066104001602e41000060803f3700e8bc803c03c30c00800803191000a248042080074b2e9be8802408000e908001150aa1e1003c08083b100bba8820809e3b800800804adb0003b8817808000b50230588378080970d0068b880140805b4900b2d080480801c8100fc40800601ffcc0036266968001008003f50052f8802c2c40b00022b08bfc002c54683c000c82a084005a080041900a2388022096bc4000e08325db0002188034084d3d5000120800808028ed017c3080ca9f590400060c837000e6082431900042480b808522730001d4815e08017e90082a882b808934af00002880645b8240006c,
  0x776280036a1f5d4001408092c00120800d5572c610800ca2d2b8001e07c534001c6ab02400140898e9d00004c80165c08b00044042cb801ba9b502c00086e8504001c035d54000cb97ccc00080dd02c00300802c170063f480641e6eac0014082c5eb0001b4801615c6d8002608007f706e8c4810e0800061080009d03e4a1002204f3d400b008004cd009f5c82280801f010044d484260802f45041420803a080107b000f3c800c0805273014a54800629ad680048080010d08005fb0235c9001e0800f5b000ec4804a41f5b800220b963400240800455007cbc80c60b78d0005a0c7c8c00780803d9d02fe14800c6baf3c0008cc1cc4006a1cce30003e08000fb01e794808a08065390003a080220a2803100000c80262fb7500022080293f00f6fc808c2bf3ac005e0804111017568802c1c7260013e08c6ecf0000648522,
  0x8001eb00b34c80da082a9790000b88006080c86b00063480460352e001b808008cb004ed0819e080068500f91c808808000ef01c6bc805408016ed07098c8020080184d005e2480220800d21129df88008049b6800100800e6b005538806e0800d811ab8bc800a080134905a498802a0801c8102376c80140805ba3004c7c80821c7f28006e0b1274014e802860002414e6c8003c21b6a0002a082d70700042c81f2080035f045498806e080069d02e23480480800b15002384802a080006b0974d8805408004fd00c340801010000350f55e0808c0a3def9000008801c1c3e3000260440840012071320000601e574002e08007450470b88054080201b023fd08032080031303598c8112082926f0001c88174080015d05c76080140805215022088803609f01c009a080721901036886c60819051001e84801a08002570218d8800c0801f1b072ec08058cfb010000ec9073c004208024dd0f8030800408023ad065d788030,
  0x844d680030263c48000408005db047b20817c0808cf3002b588010080e77f000bb8801808018fd06e9e8806226e28c009c080052903242c802e50a540004a0801ba70024148054095494000608006790026f88034c4a130009e08262c10000a48010080188f03987c80c60806511004bd8800808000a7080023b050759002818eef80084080080505bec0804402a8c8001e08005d100bcfc802208037ab0012a8816408003f5a40bf080120817e870002d4812c03ad3c03d606ad88004808adf802420800fb3039b5c80460bb0f8004e0808af5001c8c80180800d8d00ebbc80320a4d121000008800c05306000120812515001cf480060355f0002a080240507cd6c801608156fb00057080260803a0301bc4c8018428a14001008000bf08002cf0c842500300800065030e34805a375c000054030fa80200080139f0014d8809a8799cc0140294bd400c408e22cb00006c8080da0b0c0058,
  0x80bf8d0039e8801c08004190266a081680a2810001224b5bc0030b0b50c00020801d63006ab8807c18db3000420a51a4000801e8cc00ac55ac94028240eea0014601a9fc02801c0a9402c60808483005df880060bbb58f00000480105adc14001202227800240805e9f0041d0801803eac0000e6528d4000c08011ab018cd480544b8e24004c0801f750042e4808c0800a1300ac64804208032f3061c10801e0804459014474803608010250937a88028212e0800302565a800480801c3d02692880240800551016f8081081c5150001a080427d00bf2c813608033d303435080de29f01c007e0805e13005ef8816201cfa4035a0825dc90001e0817c14bce8004e08001a3013b1c80040805125000cfc80560256a8004c080153717694080080202d00012c475fc0016020d600008080004f1588d08066080c5db002104801e,
  0x801ad7005ad0804808003a100508080a008000613ccfc0800808001eb2cced080d002e95000e6033dc400be08035a1057648804e08216f5001254801ab628b8002408001a504dad08054080e22d00461880542c53a0025e23de54014a0800b511bbc908022023bd4003c0a73b1700000c80740457dc00400812b57000234807208feaef0000488030080d48100025880d20800737506bbc8084723f240030080179501fbe480120bffe8001ec7aebc00387fa2dc0018080173309131c8024023224004e08036bb0188388034080abf10008d080da080e2bb00016482b801cc2400fa080259d001c0882d208028db0009ec800c5870a4004e080722500afa0805211ef44004208013070016988054058dd000921609c40060036bbc00300a2af4004e08002090c3910801e080315d03299c80581e422400380816d350016f4800a0800125154740800607380c000e,
  0x800d0104ee3080040801a05013728803801a108000a0800017080004f1b65ad0054055be400e40eac24029a0802513002460800604497c008c08b03c004280d1a8007c0800b3f0024008054080023b05f568800e059824000c217ff4003008033ad00198480fc0800d0f0b5abc80c6080a6cd00194080100800427196920800e0806ccb004534800a0804fb700099080020802fed0018ac80780da9fc0030084a9c001e02af20002408017cb048d48800c0800269bb4900802808082c7004650807a327d6c000608016af00197081860d9784016802f6a4001605f5c800b41d0c4000840823a8f0002b8821e01b87400360804165000b50804c7c7f58004408011c5003fb0804e0802f51017e1c800a0800287022ec0803c40b7f8005c08005519dd810801c750be80032087e0b500010480a04b6dec001817dd5c018eb1459800be080142f0106d4806e,
  0x24a9cc0036417c68003031cd380040080364d084a9880ae01c9ec0018080041b00f324803e08004b100f770803008104e7001a30805a01e88c00a008082b5007b9c80a2080169702dd38801a08009f705a7e48018a933cc00240862d5300017c802a080b1bf002908804c0f06000014080260f0046b880360b98e4003ccfd7ec0060080249b002a0480a2845530000c2855f8001208016eb0026d4805408000ad080010701b8e5003c033a34005e04de38001e0800f0d1e717c806e49384003a248f4dc00160801433382a708018080013323a06080260801b91000dcc8082338f7000620800b7b0055b480d6039ea0001862ded0004a5a43fc003a31b438006c069f30000e097d8400f008303af00028482e60803e0f02ecc880a80817b7f0005e880022e96ac00042ff69400540800ae70035dc801a0802239045910805e47fdcc0062,
  0x8010b10165448004cf61bc000610f8d800360800e271e84548012080f8ff00010880600801a7d00fa68809808001151a529880b2080585d002b748066080004306e898802cacd36003ca08066cd00b66480301a36f400080800cc737f4748090033b140042080457702fff8801808411670001488058029c88004e5bd48400ae2d8a6000cc081b4f7000738802c037e70003a08009590c9504821e080a3a90001c08012080062f08007bb00355d01664a48700036080017512813c80d405b69c002208017e10297188014082d81d000130802a088f0400b808008830044f480140801837003b4480060d04f8003408013bb006e70802608011630346ac8052080014b08002cf01110100140804b31008948809408091db0020d080c80800d8700352080520800977a65774803208009eb003b1884360569dc021034884c003c0ac679b00000c8024080083f02145c800e6a77700018071180004c08116f50013f88032,
  0x800af100515c8060082b8e300008c809004a57c00760801e170022808032083575b000224801e08034d300dd20802e02c3640054081352f00017480326d245801780803a31003018805c0800c11001a9080d208001910506a480e4080597500613c8046026988008c080f6610001c08154174258017c543b6000400aa7600062026ee4000412e30400548911bc002408023dd00084c806008005ab02ef2c800e0b4886f000008801208004a91097cc808205dea0014c0e91e801b404fce0006c0802f45003498805408045e3000720805c11f9c8002437cc60001849a5f0006408570d7000138806808001bb093bf881fe08006fd0c016481c2084721500012880f6810a54001c02bf8c002411fbec0056080026503920080041ba6c8004208013d919ba44806208004c704ab70802e082e8cd00081c804228f1700096bd426c00c2080c64f0053e08192,
  0x18cd4400020800515010bf880360801567004aa4800409b9f400560804c99014048807208015970022cc802a180000b99cd7080280549c001a60800f530161e481920a9b1000b2080008902b134800c080247d00fd74805a080014b00daa0800e080055d010f6c80de080033500b8d881da07fcf4018a080006107c080800c0800071022d5880b629e00400784c9f0c003008028ed0090c4804e6d09100082dc0164008636c700000a1eb6dc000c080445303183c803604e25800201bdc5800340b0c400012080014b1b51fc803c0800a6700981c8014295edc003c08014cb11d17c800a080565d004470812008129610029d080fc09aa880194082492b0000b0801c08001e7022ea880c6080220304662c83fec7819000100806c6700c5708092036d7c003a753ee8003c5aaf20004207aa840036080a0bd00513080c60800065080016f03b93500260814a970003388006,
  0x8020330010e88006613a140012669878002a08006ad052d8c8046b31168001408005b33774408064080019927b20880b601ab54049e09afe8b000010802808001bba66380800611ad8c0068086a4cb0000f480640806839006bdc81dc08253d300017c80700809a61000c9c801403646c001c080007108001012af0e5008c081be530000dc8016080036d18a320802a08016390145ec80680812aaf00221c80e2806208007e0801147092e8c80a8,
]

theorem S0 : RSFrame.seg 52999700000000 52999700997440 0x410410410514514114510114504514514551454514515554515504515414114545555515555154515504515415510555555515455154414514414555514555554515515154514514515555554554544515515514515515515555154550545515554514555511515455554554555514554554555514515514154551515514550554555555515514554555555514515154555555515555154515555514415154555504515555514515554515515154511554514554554515555515515554514540415554554555515515554554514555555555554551555515555515555555555555555555554514555515555555515555514554555555555515555555555555515555551515555515555555515555555555555515555555555555555555454555555555555554555555555555554555555555555555555555555555555555555515555555554555555555555555555555514555551555515555554555555555555555555555555555515555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999699991808 0x0 D0 8011 = true := by decide +kernel

theorem F : RSFrame.finOK 52999700000000 52999701000000 52999700997440 0x410410410514514114510114504514514551454514515554515504515414114545555515555154515504515415510555555515455154414514414555514555554515515154514514515555554554544515515514515515515555154550545515554514555511515455554554555514554554555514515514154551515514550554555555515514554555555514515154555555515555154515555514415154555504515555514515554515515154511554514554554515555515515554514540415554554555515515554554514555555555554551555515555515555555555555555555554514555515555555515555514554555555555515555555555555515555551515555515555555515555555555555515555555555555555555454555555555555554555555555555554555555555555555555555555555555555555515555555554555555555555555555555514555551555515555554555555555555555555555555555515555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999700 * 1000000 ≤ n → n < 52999701 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999700000000 52999699991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999700 <= b) (hhi : b < 52999701) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999700 52999701 RSData.cov b hb hlo hhi
