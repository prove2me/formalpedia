-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999702
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:34.11449+00:00
-- url     : https://prove2.me/submissions/f797ee32-5eb5-4859-87d4-d899d1c39fec

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999702. Every even n in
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
  0x800c2500ad44802e08006f1034ff881200845b51000048800c052ad0002608be8c000c080077375196c8066482120004c08016e5044478808408000673e5440843808023f9000690801837b12000b0065cc000ae03137c003a081d64700021080481be1600018080312700c57080741fc088000613103c003c08390c5000104803015e64400a20801c8d012f208016082abdb000b1c80020800d690012b0801208089390004cc80c608023530431c080be3f6aec004415da3c001e5eb680002a08002590180ec802a01d488002a08013d903a66c801808023e30011b4801042eb44007803e49c004411a9c4001608003c71481d08024083f887000168801208001bb036c3c801a08078d9000310802208007f7549834800e4cb910002a02dd640036080032b4a14f08010056d300006080dfb500012c80683c51ec00100800095080013331df1d0026080015d02e4689638,
  0x44d9c005c080007108001990c466d001208002e300b440816c08001af852a38800ca9f110004e366f0c001aca0900011408008bd0075e8802e0800511080061f007c75002c505b74000471a474000205f708003a0800101211e6c804808089b90061bc8026111f28009a04b2f40012b7c870000808000c508001750eaf21002a08000a30800257032b5501065ba70001e8033a90014402b0b80046080a8fd0026f484740801813000dbc802c2e5484001808085a500745c80102682cc000c0800ceb0720248062cbf710005e08000c705a864803c080658f0003b48006031e30001e08004c10128c480b608008150387e8806413ec000032026cb4002808013910172148134084901500007c80220800dd302dae08030080230b007bc080023c6cdc001c2122bc003c08b1a3d0000b4806e5c887000f00800083080028d09709100403e1690021008006170494708044080135d1f77c88072,
  0x3f3b400aa08004fd1111d0804c0801f49012b58804a829234001808009f70196dc801608392a50000488038080c6b9000208809408000c508000f104b27100c20800d0300b60c80a201e86802bc0802b9700129082a60e340c01d6085078005a080279d054dcc802e080028105b038800c1a44b00078081e63700096080081218b0000408006c50084188042081fbb30000fc802008002330710d480d006e90400608c74ec001a080349d021f70804e0bc6641000004801805931400820fbca0003c08011e70194588030af237800982baa5800420814275001184801e082588f00021881b4079530003808001df08c8c08004027198004e0801f910010d480023f4088009008013c30018c881e401d8b00260211e70035e0855c7f00020480620800e57466a90800c0802e57011108801c11c6a000a20800bcb3fe0dc804203a878000c4ead40000e0fc61c0004,
  0x1ed49800062416fc0084272024001208008e100c2b0800a70dba4004e080358f001740802a08819400180808eeb004e6c8006c75510005a08002a1009114805c504a0400120253a000580800f0b034bf080a408001a50101d880c609c37401ec0981d8300001c801c0800301016a94800202147800a2d306ac00220800089080013313b601003c0804f2d004338802495eec0009e08135fd0000f4803a038c7000c80406000058080010f011f708006080f421003e7c800608020fb00b1a8800808020ff0357e880403ad98800060802531001dac8066080011b02d69081388fb0200212080019100ee3c82380c5b5c001208001cd018e88805611708c014a080051719c6b880180823c2d0001a8800ac23b74005c2a029c00161601400006117864003c0808153003114802a25e978009608005a7032e74800c14495400080b147c0058,
  0x187e90001e05702400d208003a16f4c5081227ca9740124079eb400443491540004046854007808285d300033c807e0800b1504264880180987037000018805c0802329127180800608002770080fc8016080cbff0001f880021acbdc00f611c1c800640c5df0015840ce200504080346d0005d8801608000290a4d6c80260802965004b2080600814a95003220803a080015d0a2cb480663edc60004e08133d30012e48014020c6c003402e08c0012080022d00d47080202542d000c4080aabf00034880120229bc00fc0e8fbc002608000ef095ae0802a07a0e4001e080224f000eb08016bd10a4002621e00800660ea99400ba1fe7e80046080017f0ebdc4804a0810d3f00425880dc080017b212940834e081288900126c81b80800aab0133fc829e7fea08005c080019902bac0801608287b900006c803808170710002a4801608004fd0032288068,
  0x8016db001414807206aff0000a0a302c002c0e8664002216a220000c0800455032ad8802408003fb066a808014113de8000c080179f1571c08048080b99900869080720808dc500029c806a081f6cd0013f880e00302f800700a9c680260080247f08b6b8800c67a4800058023c100182080035f00d0cc81b4080004904194c8320080ed410028dc80280b62ec007a0791e000300805cbf00848080ae080057700e8fc801e220288001203a364001015f0240042080015109bb208006533c340030080281f0e18c4805408008ad5ae7b4805a3d98a800080800b8900e21880520203c40066694e18001208032f902201480ce72c1e8000a08003550b457c802c02450c00640800a3d13956c8002080073700e4a080a608003b92461d483d4080059300411481ceda14f0001c080006508002dd0630d900128e29e400561302e80058080ac5b0082088024,
  0x800611186b7c8036080058fd1bfb080120e53ec01220219e8004c08004c100b0d0800613e48c0038befb7c001e66b0480052080e42b0002648008073d0c002a03c8b00012080228500213480f4080077900789c843408002e30055dc801e4d71000040080386f00228080140800ffd001868800a03f894004a554a7000b40f37b80070083b66500034882e42f1b60008a081497d0001e48016080285d034da0805a06732c00a2080215b0c9a08800803efa8005acc0c7c00160a1bc8001a0881977000074804208003c7080060d005fc10082080030110f1f480120800fbb23dee8801a0801619006a64808208001f30078608414080003d08000430786d90050080794b007e2880de080282100101c8046170010000e0801543000f5c80220801bd108eb90801e42209400021c3f7000185ddd80009604e85c007808002f5048514804607471804aa1181ac0008,
  0x800edb001180803457e3e80006072c6c000222c2e80048080a8e5008e48801c1c3a40005c0b93d8004608007f700decc803c081b36b000144800608005295eebe8805a04fdf4002444067c00120f5a48001a08c62030000448060080195b012e3c8006020b4800480206d8003a081c8af001d4c81ca35f240009a0842b770000e481c21189f80354028b6002c0080067900cb60800a0e520c00200802ea302989c803608006110103a0800608a5fe50000dc8072051cd00054080514902919880160b82cc001408de3c006401d6dc0012340cf8000eacbe24006a081325b00058880320800aeda6b254800494a04c0012080002508000c758aef900a40a418002a606305c0168080905300782c82d608007c314f5588034080005308000bf0d1791002a080044513fddc803c08004250d5fcc8042055200007a066f9400ee15b250002a,
  0xd532800030087b031000160800a08002ab080052f00b8bd0042167ef8002008021c7071f488046d9812c000c1fba8c0066081067500019880600800dfd0010688054a9d7300356080007f775c34802e11332800420a7a6c00963bddc8002c020b60001c344b6800600804e2b03223883f277afd400b435025400840806295015be4801803130400580b8b0c006e0802ddf029a8880c008007f730a98880040800e6b007f5080540804969009f78802608002ef025c9c806608333350005b080120800fa7004a9c800a080015d0beed88036080760f01c2cc80060800049080062b0538e10030691b0000ba5527a40030083a00d0000e480420801ebb0f1a5880720809e5100a824804e065a1801d00800b930b2fa885d69ee39c011a08013bb00200880be1666ec002a0800ef91456c88014022af0008a08555e300017c8004080003d080010d10b715001e11a9d80060082487d0009d8808c,
  0x807207000534801e43617000620c8e4c0030081854d00022c804c0a79dc001a080006b08006bb0281e100365e3a54001c038a9c01a008002ab00859c83e202ffb800800800137018bc8802216c9ec002608a4f1b000038801e86ed14004e027010001e61cc0400120800209099b908034c6e6e800020815d370007c4805a0836ab10000b0806a1142dc003e087ed0900014080ca0404dc01200801c551cc35c802041aa2400660802c6900b6e0803008003fd56ee80801608080ad01616480bc085340700003480d0080010d011b5c800c08070870054e48026089151d00002880f0080008973f9d880d2080019900b50480fa025da0003e0c4d6c03ea0800455037bd08006335734004e080440b00054880060868e85000074801808004190173fc805a46cd18007e1d47ac00280800b9903d47c8024080074b01a07c800c080009d08000c142f96d004e0de99000e60a38040072,
  0x5342d80172080006b06b79c801208195a1000c00814c023a280078197a58013608001bb0152ac81f82a56c402840803ec3027ae4802e12697800080801e1704638881201bc5d8001ca7e53000e6151654004016257c004208024c5098160800207c6b400180815c190002ec801e0804337000a10807e17c74400540b33b4001c087a3f90000548026080002f08000350765e9004008418db00055880300803ee7036fa880963c7a64012208002ef031e8880102a07c8006e0935b71000034805e03834000443162f8004e0883ad3000044802408006ad71caf48082067950018602688c0152080127901d3e0806a058b5403ae0782d00134080040f08006470050490006467f74001c4f42bc003e0803c4303a898809408000b508002bd044d61006208000ef01a39c8036a65170006a0801345005dfc800206b9c80196081af650000fc80183f92340078,
  0x8fa5c0102080043f0b7cb880b40800107073340807c080dac900073880140800fe90030a080160801a3500246c8012080051725cb908048080016100dec0800601d484009e1a1e78007c17bf800026a9135c000a0c88200054c04c380038080f5db0002088054290620004c1d38c8002008af38003408017bf0034e0804403a528070808014e3040138815c080125f03f1108004b53428003c0800d2d1ba2f08006088a05f0000b4808608b5c801007ea608005008116ab0001b88034080009d0319b080080800025080047f090a61000c05f5a8002a08230b10004348090024c9400180800bdd03dd2c8064080a4b900078c8012080534b001ba8800c45ba60000c02716800126a1c34000616f6f8004208749e700015c800e08007cf01647880040906d4d00003080480801edd000ba0801203408c00080806bbf002684802227ccd80054080587b0228c0805c,
  0x95140005a0819f3f00027480060804adb00ef00809a08036610061d480d20802051031458800c08000470755708030080e6e3000c9080500800313034610813c0802911000a98806608000592115248020019ea400100807897004a04802008004e1016f1c800c08246230001ac804e080704f0089f8803a4f26b4004a4747f000b40801f49000dd8801c388290003c0802d71000e88802a090028b000024803e08002cf080035500fe19001216ab7c0058080134f00738c83de084cb6b00007880900800043a3c158810e0800dcd00944481025d8aa80008985418004e08036e300532c800c3a9ae400ac1dd1bc0164080f65300013c800c08006a398d4c48030173f240036080037708004fd0069710028080749b0130e0803e0825feb0000ac803a08012b90072f080a208000b504f58480620800a9f0a2ed8804229fb64002e18000076c73388018080028710117880b00811aa1000ad8827c1048c001725717dc0194080046300ef6c8204,
  0x21d2240164034414000a0ac0c8012218b89c00be0800e75006df882ae0867bc7000064816cbbac3400320804b0b0285408010080004f7517a080202b52e0004c083cc950004c88096084f6c7000174800e0804c8d003d00801e080062b00418480282ea334000609acb6900001880382f01280006034274002a072548001004dad8003604278c003e08000971d6390828608000594f1c94803ea9c70800c4036a8002723bbde400540800dff04ad34806a080050b52f6e08030305c4000c80808b0d003c10822c084827500046880c00415c800d40c1a900024080856d00b038801614c4cc000c71238c001a08003fd0250f0801008691cf00003080302a3cf0000808005575051e080640809de70017e8809e22daf4003c0b64ec002e080aed10002b88024080039706c84080304786e0023007f2800240211a000120,
  0x756fb8001c08003a150550080020826a950000ec80301242ec00181f4f54003608034bb003400806408291830000a880c0080220f00d81881ee08002ab15484c802e2e158002f6080bfdd00057480d809e554003a0800eb90e0070808c08277e1000188802801b7c8009e0803ebd004de480a808006fb17ae9c80540800133072a6480a6119d1800840800de7025f8080bc305948007c696030002a07431c0024ae2784000207f7500012088a047000064801cceba7c0048080038f00998483ce030428002e15471c0014021a0c004014379c0030080970d0002348032080a4590039e080420800959009a64806a0804b13000b28816408027b9075d00800c084dff5000158800a33ae54002608011a73d925880460800f0b1dfb14808008c948b00005c800c21659c00220800449026460801a080422f0010f480046ae9b4004e0eaf48007408060e9005b608136,
  0x8002b306a2c0820a08029e30156fc801410000293f69f48024080011901ffe4803408025190080ac8008080411100b92c8018ccd7b40046534978004e0800313c5c8bc8044476efc0016080006508001159d870900086e4368007008d002b00007881160801a3500284c8358080089b013b0c801808111730006e4810a04cee800429a836400d208001074f6000805e080044f00351c80b403900c0030087e72b0000248272048598005a08025f7002bc4800408179db0003cc803209da4f3000008801e01a404003c080191b06bee4801c08000c728689c804e0804f87000330802a32a3840054080085f7ce5648012080ac4f00015082300806c5b000a10800cbf0d2800b80eb788006e0803e2300c754806a080038f8f7e2881500801b2502c4488134080007f08001eb0b1e3100be02f8ec00744fb5ec004e08001a502b0108070118170019a04fbec0166080a00d002f108024044a18002a08001bb016044803e,
  0x802be7000764803608041e7026ab880f6024a0c00240cb23c003008014d5020efc800a08000a307317080482c7ae00096a883c40008080009505d02c807094ba74004a1328f000040800bb7035b0880540816237001500814c55f238002e8e0c7400260386c00016086d5a300003c80140800373077f7480941dfae40098883c540034100001371b08c80120845f95000258802c01d4d00054080055d005af8825c0801c4f000f3083a40886cbf000038802e6507fc00540814c6500018c8044c57b5c0012b7efa800220280bc004a081409900010080341045c8002c63a94000220800137016d7c80200802047014a1480c6074e3001b408004c74f6f38803c0851ddb000030800642d1dc003e3b075800ee08165e50005dc809608006f729acc08014222c9800cc1cb500000405e398009c0815967001d40823608012530025e4800a,
  0x21d54001627a3980084083b43b0002408024080018d673e78801808056f3004b48800601dc7c0054041f4c002608013ff000f5880120800a3d03daa4805808003fb015c3c803608002c509a7288008040088002a09aae4008e11a258001a08001a54174f4804608000a3050b6880de91833c001e0288300060055fb0011c069038015a08005dbc19cbc821e08012bf12cc58815c2790d001ea4590cc000205c6480028b519b800360800f7f002c1c802608045ad01d75080302a2ab0003408000f106bd48801232274c005a4710300054024318005a9f87e40008080848b00c19c80060807b55000a18800408042d3027b10803c08f5411000018805608010b10bf4048186080264b0a7c00803408001eb018a38800e0818de7000c34800a028c3800085967c800b22d33cc008a1e3420059a02b80c0042083f4570005888092,
  0x83ad6500025c820a080085f4eb9e0803008019b5022c00801608043af0006e4807208002f500c09080783e1600005a0829f5700026480540801c2701b54c80c81020ec002a0368c0001c08746800420936edf00000c800221f20000a00803cc7062340801e0754a4002c5a86b4002e4096b0004e03ee44004a3f3820005806d47000263400b40052100003d0b130080120800ef90294cc801e0800089080009501dd61003608005950e8a04800c0b4c0c0018068f1c00b608000671d2b8087aab982bc001208044bf001c48805406aee000400801cf902d7e0802a080569b00111c80140ac904000a8bbc30008a0800a4906d3a4800208004432937688058081dcd5000108807208002090800493016f7500c0167b740042080015d18876080081b0b900018081682b0009e080a2053eb400cc09affc000a080016f1d8bf0802008aeb3b000050801647463c0008,
  0x44f7c400160883daf0000f0802c080125f157348809a080399106e5a4803c080185506474c822808002c5b0b134836e08013f901cb2080f408058f101c4b8800806f428001808009552c0758801c480480001a222fdc004c08059f30025748018085c80d0002ac802c080021d13df848006ccd220014a48e5dc01ce080f3770007d080a80815dd90005e08042d9dd7c006016cb64003aafce4800200768b80040350e380024082882b0001e0802a08046c70028a480ba09658a10000188032086c5e700002c8424b3fba4003e613af0000420eb780012028d4c0006a53df8004207b57c00aa0800f0d1fa420806c0800b9b4898c8802e0800b6f059e14800601e72000ce035e1c00280803d1b001a7c805c080172306ec5c801201b4b8008e031ecc01040b2a24022e080a37b001108803408581f90001b08020080336b02339080880ad8e00296,
  0x8007f7009f7883b60d1d1401e0080320900658480c6094870001e080bee70063d4802a5596c000881f1490000c0f0e280006b6703c00380813d0b0000bc804c0804f850006cc800208001a300ea80800c0800101217298806a0805a11009e3480308892cc000c08013ed2f844c802008031f7001d6c808408011e701538c80400800af300656480360809b8d003768805c0c3f7000820865440024080159b142ecc80320800df334c88080be080063d0035ac80fc08018a7003e7c82a61d1b4005a0091c80001808066c5004e90803686ec4400241c4604000e0800aed575d80801e0802a8b000e8c805425233400100780540020080004308002a111632d002208000ef01d658800e84fa84007876770400367e4a80004204e78400c03aaaac00182af7cc0030b05424002e56e950000e84d78400463a9818002008022a30302488036,
  0x8004a9a498108076cfff9c00300b6ae40002c1fa00001e42e1ec002a2075900036162fbc000c35c4740016080090500da408012261d44002001b3a4002e0800c910210008048080f95f006090804a08000b302e2ec807e2f80a001c008742005e8080006d08001511716f100300805fb3001170804a08007d3080085d00280d0006060790003c4a4e1800780800053856a4880101fc5d8003c429db0001250712c006c080044927efac804e2394d80048155ce8000e08004eb2e6c84803c208234002808004e1003eac80380801327044f0c801808048310019ac803c02102c003aafa7d8001a08008c3036df480281273740002080003d63dd50800c0801b8319838880640800f7f082590807a080028303a1b4805a0861e07000278803cb8f27000249c99380012ab9a6c001e080308506af888034080035f0800713004921010408001b100881881a8,
  0x800c0702e20c80481aad5c02b44ac69c000a080035f043cf88158080074f09e948836606a9c40048b9eb8c000c17a6bc01180800c83002f04804208023dd0a4d90800e248bac007001be3400085fefcc002a07cc10004c3b3058007208013c301487480140808bff0002248030081b685000394809403ab9c00c2080551b000e20801e0804f81020f2480580bd234001217a93000140800469033b0880940800449017a0080c0080082904998080780800dcd0d5cf080180700e0002c0806b570011c8807e184f94006a080730d0012488276083190300021c84aa08008a5b1c8e8800e02eb5c002808003f5050394800e1b7e50005a0801369002464809c0801efd003ddc806608089110103d88018388bf80006080015d080022d0702750030087e43900005c809608036bb068890807e080001f13e11cc006a92838003408000291b7f80801a0803607000fa4806006632c001e,
  0x8022bd00a2fc82c408059e9008f3480080e127400100800083058d1c8014080094349ee8c80220600d800d8090b023000018804e08007bb0089ac80e4085049100003c804a08efa0004205d73c003a0845589000228805008000b5040378809a083ac2500039c80f0088275f000024806e0820f0b000428809608ace43000044803a08075bb002f5880140712f00034081bd45000498800c0803b3900b730801408144250003688018081ba19000508804808174d30017488028041d480014080013326011083f0080089b016a5080040bd0780066080009706d92c805408021850238a48060080051120f004813a0800a67c005e082fe0802b13052df480380490ac00ca8f0b2000320802923025eec802e080244d09f360801808015911d649080120800ed12b8d7480260807b5f0007008090080305503e7e0801c08005a798ee78803e080c59b009f34803c52849400820371d000ce08000bf1dbfac80220800bb937db5080620e476400dc,
  0x8038e30040ec809612d68001f408018c1004628834c0bdf00007408011a1004ee880300800293201608800c084520300046080280b8470000e0c71d4002206fd50001a2f45e4006027d6ac002a4ee9c8003c08004c720d35080be136e540012074310003c0442c8006e588d24004ed434a000e8080015d08003fb00d4d1009e29690c004cd4cc6400c808000a3034c6c801c0800e271a303484920825b29000150801e0d505400660800d210039488050070178006c08005d54bdbd08028080169701ac408092448ef4004008001f3bc91e480aa03b668003c0f511001600801a17160770803804d8a00078080524b0004108082102084001e080002b30bf10805c0817c63000e6880b4586630012a0802329005a3c800e080062b021da080041608a8001a1a50fc002808030d7003b64801864a82c00ce15e31802ce,
  0x8027c5000fdc800a08000ef080051b034bc1001208151630000fc80687e325c06d620c76000300803e41007440802c01d6f8000a08043690006fc80060801bd702bdb8804a080924700281c800408011470ef964802008003b90161d48034797d9c003c08fc3b3000054808408007eb1117ec801a0800455080073700451100360801127016504804638000038483a8807e04e17400cc23ac3c009c08002e70d4634801e0800649687630802644e75400480801433000c44801e0246f800120802011004d5c804c0805dd70002dc804e10f56004a403289800ea607e9c01020351c00032028b4c003c13ac74002a0800607002c90802e080003bda6cf48078080b7f50004ec800ec945e8002208005e7007434803e1a03380084021d60000a502f2c005a05e2a80008080a0330007a880c0080280d0017188012081210f00071c800c0ee004001e226f30008808017b3037b00802a,
  0x1d83c022812c9440090053dc4023acf8c00025e9bac74008a522430006a08006a10e828480140802b97000874814e08077050102d88026080042d00382c80160800d3d298fe080e60800c898a5adc808a08004cd00e240800408005bf32080880300801d3f17d378802403f3f0003809bce000283f6c30000608085db000fb4801e12f048008c083a07b000050811208000a3080013924fe0501628ae08804fa8175dc006a02c7c000d4032ed800dc080357b0023a0801e082decb00012c803c685efc000e0379f00028080064d340740803608023f9098c04802008013f3026d7c8046081173b0007f880320800c5b001f5480480f9df400061682680078080e98f0001788070178ab8008a02a3fc00424e95a000064075a400020800335080038b005ef1001c05ef3800300800757a28148804208149a700026480740df37c01d41aed9c0048,
  0xb831e300000483180800377004e648024080005908f23c80ee026238007808814f1000048804208021f5000c9c801a08008f510d560803408005650036488012080009510bef4808c080035f00ae74801804139c00100c123c00a80a82f5b00000c806e540d0000900800061048ca081d4ab740801380ab1d80076087f85300003c801e080002912c96080180c83d0001808026c900abc0801808016af0011708008080002f33680080040801ec5010f38804404ddb00052080033704cb84808a080c149005c2880480804d270159d8802608009230618d480580806647025044804a08001cd028aa8811e080217d0fe75482fc080103f00551c81a2080b9a1003ea080560806da500022480542f61440034084af7b000054800e0800df3001a0880280619f8016e0804c150008dc80d80801feb12adf480660800f2500d1a080249adfe8002a080474b002db480021de000006c2515e800347bc6c0001408012b900c778805a,
  0x8019cf00337c804e62b8880006080078b028cf4802e0f6f90005c508348002a080141b009cbc80f4b2f4f4008cd2aea403ee1edf08000836af78001e10b4ac00340948b9d00000c80da8ae6600028080166f1bf15080800800e5d001130800a9a0bb400a40800593015b8480ae0806601001cd880360d65ac00100857bfb000084805608002690076a0805410eec801920db31c00fc0524fc00340b8aac004e0800d03001a5880da080220f0011bc800409aa56f00000c8038065c8400160800b9b070ec0c0122382b40036085cab3000090800e50203400f408029ed001f74805a434c58002a70b7ec00120805bd500f180809643a58c03020800167012f50803a0800a9f10881c803e080071f01682080b208008e15223e4802a91609800d40806539012b00801008004cf3cf1e0804e08008292425ec809808000df011fbc80123055d000ea,
  0x20160000c12301800c6080d17d0004a48002049d68001808024cb0571a8804c0800293012930c06608004632476a48012080004308000531dbc8100bc0801aff006f3880de0806e450115e4801608e6f7500006081c80680d000540801c4b0595c880787819f8010202b23c01260801813005cb880620800cb5002aec819c61b99c01aa08009a90b6c888050101eb80084069a900030178e500048080036d005cc0801c0aeee8000e080032b1685ec806c10fe4c003483a24c0006080075700456080080557b00088c7530000324b493c01800829ad70001b4823e0227a0015219562c005a3b1f28002207aebc003c08032f900df44800602a30000de39dfbc0074161f8c00345142e402422ac2b0001e94ad44000c8dab1c005808009590026f48084080008308000e502a33d010e08056e70010688066beef6c0044,
  0x6de254008e08023030031b08012bb2864001e0800239bbdd3080d8023ca000325d3db4007c11325c00aa0808143002570818009f0ed900001083c01757b0001608080db0079ec804202580000320832f110008fc801c087763b0000248054877c44001e0809fa300018080061fade40002080215901adb0803c080052fb6fbe880720856f2900004c804013cfec0096024d6800180800b8955ba98800605bbfc00d8081963700069c805a028d58008a0802cb7093a2c80d40808d2900028c811208047cb0018a8802a23a474002608033f1001988802a080041903b43480040800805041b5c800808092bf000734815c39664c040808052c70003748120080006b029c5c814e2096880014080061f0635508082080783500024c80260803c0006a0819ee50003b4805a02a76800562c899c001c084ebff00018c801e080d9a5000c788048080220303fe88803211a1b40022,
  0x801e010054b0801603b364017a080172300249082a20432d400043a6a64003e080016f076688807608025b1019194803608038e100459080387a1c40005418000171240b880c008175a30026d8804c0800329040380800c1b27a800660fe1fc00300801d090a4f34807ac470c8002e080004906cd2c80d40807e790004cc8010080009504f19480420845181000120808c01a2a801e008000df0c9128801ccaac70001e0803bff0012cc80740870249000044800c081249700148c805e080074b066fd8802639757c001608000b502cfa08338080169702917081da34171c003a08ac865000078801e22ee9400720802ecd09ab18808c0821c950000b0800a08089510027cc801e1fcb000060080006749b24080180808b5d0005d0803612b16c00b09a7bcc02520803fe90135208040080084157cae080020806139002df480180822391000a04802e080058100f45080360805cc3000bc4807a080f8b7000af08012,
  0x5b494800042954d0003008008150a32f0800805eb20007242c38c005a0803ec50345c8804e0805c3900d9e4812a0800c5b001e18813804ef4801a608085d3000454807008004e1012ccc80260802d610013f0808e0478d4001a08004692129608198080474b0463108018040300006a02c3ac000e04451000642b1d4800da0801e8900f9ec8004080006b0ceb1480e608003cb00404080041fe468001a080014b0621f4801c0807439004944800608015b500fcc0803608002dd00ae0c80aa080199301258082ec98131802280800d1f00472880f833aa6800280c3618003017122800424049dc001a080014b06b8008090080003d21e020815c100021d0c17a8826a26744c001c0800dfd00d59c80422739d800323a6ce400100801181002ea4801208003fb473eb0809c084c6cd000048806eab6854000608308030000508016080016704908c8038b2549c00a2,
  0x800185018d288024080023b00d160800408003f5014388801a08008db01b2ec805808018fd030ce480f61072f800ba0204cc006e082b4a700039880480d035800420860eab00005c80780805cf900263c80d8081a5eb000094803a0806db1001530818c07c5a8000ebf351c006c0e0b6400780800d850019dc801808002b3390934802e080005308001fd0f142901040e150000960809ac700017c8082080007f06b0d082ca0800e71510864801aabfc98002a04c76c00be155aa8005c345280001c08002a50a9d888012080082102628c800c026f04007a08079f300036880124c538c000c081a42b0011d48058080b8190026048032081eeef0014f880ee08044d7003c3c805c080150b00212c806602ee0800249a312002620800b111f59b480c808186290002e481c00800d6902e08c80380800de700598c813608099cb0006f08108026fa00216080c92f0035dc808c01a5ac003408004cdc53844800e,
  0x4d2b0002601eca400a69a5828001801b528005008015410078b8805e0802b6f0671dc803c13668c002a3dce000018080037385d4908048033cc0006e0809e6f00742c8004028d1c005a0807a93005478801e08003555f31848060080210d02cd6c84220412b802149caa40026c0800359022358800408104290002a0803c0800a6735fbc880140250c000540806ffd0023f8800408006552ac630807e079c140006080338303bfb88032080e2c9003e7480460800623041958804408050fb000c7080121f8484003c082b1f50000dc802a0803607001e20800a07f26c00440801bd900094c80480801ab1000e6c803a08010b101950080fc0801e2b00d96883320332fc00be08001073cac0880d20800c8308bfec806c0804229000c248068080163d00338c80300801a9314ab2c8072080026900c278803a08010bb001c74802a0800527045ed0811c08013d502b5288220419ec800380804a230059c88060,
  0x800a6318b220803007a1c00012082154b000204803608008ad83aa50805a0802b6d0057b480122d37c80014083d50d0000508040080045d003e7080a801e8a00038080134500155080423acf0c0006080048147a220801e081219f00350c80640800c5b00cc24800c08018ad020ff48006080010f1afa4880360d13ac00300801a4d0014dc8200053b7c00de080016164d9b0807c0800a9f45f9a8800e080d4e1001a5c803408004d52a030c805a080016f020400807e03b57400089329ec001e3eba0800a6080024b0289448042088363300007880180800ad9006fa8801808027e3006ca880840801dd700078080805cf180013808933a70000508270080026b03187082d00800c8331997080540800fb3027a58808e6375cc0036080139d0016e080f61dfed40036431a78003601f50c00200447dc003a166f68007e080017f07d0ac800822bc4c00342254740014081f11d000484802e,
  0x8015111970a080422da3a4004a0810ad700161880604005c800100801bf70009d8802c0800d85003af080880e484000b62d6154003a1800007792660803666084c004a0800199036b60806a02ea34005402ca3c0068200264010008009f522bb948266080221b0883b88070081df770007688006080056500bf04800e08002c5060140800608002f50a47f48066d62aa802925e04ac02ee626cb80018080009d0800185066ac90026146cec000c080f2f90000f48028031944003295c620001c08818800202bded8001e35f92400640d7a0c008608006530372e8802207ba8c00080801e6d0caf94801e0321b800b28857bc001489e8bc001e0801163001fc08034409638000e048eec0090b03c7400f69d9990076201c454004c08004eb007c748036080e545000798806e53133400120822c5b0001788064,
  0x82a8c900086c80c406939c000c0811fb300198c800c77e6a40042080008b03ff00805c080664d015658807003d278003e040f94009008f476900004c800a0875e15000048803c08744770000c0802a0804c33009114802a0814261000288803010c908000c25a9a0001220b5fc006c9c9804012208007730045a0813c08669eb000048840408154430003a081600800ac1001b608006080017500b07c801e081c1b700052880540852153000030806e021164004eccd3b800ba08082c700052c800408029d50006b48012089ad8100007880840cd2f00116082a2d700008c80643d7124009e0c6ee0001603779400020800a9f0342d0801208001a501a98c8058bfd354008c0800989006754800a03891000142a882800660801f9902303c806c080359b0013b4805a48211000720823a8300012481d4078a6402be0800d3d09d838802e0806157000abc806e080594d0163308028,
  0x80015b0369fc801e08000ad05e56080620805539009f948072926818000a5b61f4001e0802f5107a1a8806c08005d5009c908018078ba0002408012c118571881080801273078798800e080e6e9000314802e080089f007b3080185260e0000e0802665001c6480e20ba6000162080163301509c853a08016ed000bb8815208017cb00311c803440cd4c003008000470800095115c2d00a404be840046080010dc938e880083b7dd800163c3edc000208005fb029bb8c0dc0801541001dd08006069a8c00860e68a800280256c800081d1e78000602690c002adc4b280030ad922800420fb0e4001208044a5002830802e0804bbb002fac80d208012bf000db0807a1137bc0480080015b00b7ec81502c0eb400280ab87c005c08101c900085c8048678d1c0046086b3b10000a8802609b3d0d000014805a080394d0292e8804e080fbb700038c80042474dc008c,
  0x7d3dc002a080004905a70880966ed624001208024170a2f48804a089a73300003480061019f8005a08009ad0057a480660803d91008bd88046080059343e84c8030476064003864a2c40064080fb2d00063c803c08014d500e9948128080082189c86c860c080676f003f1c8018a904ec0034087714002633467000420c21f4015412665400fc13ab8c008a0805e0d000dc8802008005f300b5b8800a08002c5031524800c056a6c001e0800dbd4a7ff08002080480b0034dc80040816cc7000144806e0800be94f4e4880640804f8500114080a4080d51f00155880780e6048000a095003d000024802a443a60004402562800a608000e308001a5031fd5000e87397004680801e2b003b6082e2080636701c4d481c81a4d3c0088080015d08002f5013c2d000e09e060001802b910000a0af77c00202b783400160615f00038081bb3b0016c0800c080470f0021988046,
  0x7a1b800d6080521902d00c80183c30e400260801bd1008750801627eb14014c02002400d6080005908000710ce34101a6081f34b00062c801c08a811300009c805602f8d000dc0805c47001a58800e02135c007e0800bc34e9d40803c173b28004602799c0014d83c4c001273cd3000580804f2d015540801208017e100179480500e1be4002808001f30089f4804a08054eb0012f884361fa4b4004e175710001e0802329005bd4800c8fecec00cc080cf0b00084c801a080004f08000651e59b100340800c110686b88008c3773800760806bff000324803623706000021649bc001e0240a000d01cd340005c03b9380012080116300862c8006033598005e0807039017ae481c411a644028e0820dd10005a8825c034d40003c1af178004e0801c8109699c805401ee6400300800dc70c51e480a208377e70000608014080027705a928805e,
  0x8003c73375e08018080ce210088f080280805a11003ae0800c080052900e53880205d9b6800300800b8d0032c8801c0800083039c30806667d1e4001208001990130808018086299b0001b080d80802875000a2080420a167f700000c802408006f16e274c804e07edc8003808001b10afc78806c042070001008039410300f08002b37f2c008408009250f923c80160d3308002c0800f6703884080700863a0d0001e081a40801a87005c58823a080f6eb001af4806802186c009c0801da705d0d48016080b047002370805008056390031f0804e09a83570000148034089eb57000054801e0802273006d50806c08008294c0c9881fe11e89c02fc064acc0004080083302e704801e08002dd081a80801405175800183894680024080568f0009a0805e7af78400620d75a0001808064430035f0803008005fb00457081485e25400230082e9270000a0808e080040f01a364806257da0000220a9dac0032,
  0x638d801660801d750fa9ec80c6080462701a82081be08074ab00ac9c80067cc0180036080a0d90060948028082a6d300009c8024080032910c8548008025ba4003405dda4001808014b7002154801a57c3080030096038001e0803853046bc480460276300024767958006c6d0410000c080096b714318803c08036530033608050080001f08008290961010280082841d000c00847008003590b95a080ee081d13d000144805408019b10039fc800c080303701c6448032937d600010180000537b000803253c03c009a08a588009c868cb0004403fff800042429a00030081c4db0003c080140800107080018d00e679001e0b638c004e0801709027940800408023c90147188038080d74d000f38802a02a404007008010c103165c80380812413001ea4804208005f3009620802808008a5abd950802c080041b0202a880460eda1400020802ccb08b1c8800a080068322b5dc849a080015d0a28208420,
  0x801f850015e480240818d1500135c8006069eb80054688050007434625800400303480006211cec004e080316d004260801e0810f690000e4805a0800527009d508002080026b006d7c8010080538f000c6c802c080017529b18c802210ecf000140800455030838806608008cb1a6cec8502080207d13bdc88014080088300911080160e652c0054b471c400900837bcd0001d4800608072a30180f0801e080010d1f1ff4802a39e40000a21f19940066099990005418d6f800fc4000b000020c996af0000048228080266f00241c8024080448f0181dc801e2cad580012080ca7300238480360800281009898806a08005b3026ed4800e01a37800100801087044fb8804808039bb004b7880900809d5b000648800e08043b5005324800a080009d080013d1cf06900063b99dc008c08002e30482fc800a08001a308004a3020f41004e19ad3c00420816600176789f64037008000e3033f24824e,
  0x80191b171c8881780800eb10a7da880480815f29003138803c0806b11001860803208000ad08001a50bde85008e0801c2d00d4a081923e8be401ee08000ad080013310426102320e2a040012a32dc8000e04aadc000639ab50003c08155d5000248800c080010713cea080481f5a1000100bd2d0001e08015370a6a94800608d508b000048800808013691c13d8814208005cb002ab480060c46080014080bed900032080549725f80148080007f080032b054a090024083af2d000660801a08356c3000314816236d2b80118856db80078080227f00781880f20320b400f4080aabf0046bc80120800e355892188050054688002408e33000160879d1100003c80aa080017f00a87084ea0805f6300315c8036241a70003c0541f800020800a310020fc8046826cf8004208018df0b313c800e080655f000ad88030083be0d0005f880060347d400ae04c60002f42e0b88003c030920009a,
  0x800b4700991c813c52301402d8080227500aacc8070611d5401040800ffb09e9bc808e0803c29003d80829008055e700dc60800c314f980028080008b08001f7039379001808003050dd0588006055e24004a3f6a7800186cbab8007e082db2d00020c8024080017b049f3480480805261007c64804e06a1a8000a086b7f70000b480260eb388002208000974a2a3480de0800bdd006b8880540802db3012d80816e056db401980b742c009608005d10ec268809e2844d4000419f20c000e080028d042b38819e081e4e5000b9c807017ffdc02f6081c53b000260800a3a53b4007438878c0040080001708002331a1505003e45e6a80024080098500d660802a73075c002e351270001454d1f8006a080151f29819480560800d7904d91880a20c9aac002a28bf50003c07d2e8003a080016701b2ac801408099cb00cbe48010080d4270008dc809c08130d90000e48116,
  0xda5a2c003a080db4300040880445ea6f0005a0802b9706163481c6b3d8d00120080166d000b708230d15a90024a0e5e2400fc08e10b300003c800805cc4400ba0803b89000860800408001fd0800607012bb900200ebd980012611adc01147174ac0024130dbc003408016090162b480140801525009e2c80520d2d500006196be4002a0800fd301755080320919fc00280801af300200480660800355019950801a08007450037b480ca025d8801820805fa1003de48072581c800352082daa90001d48302080368f00b308800c080003b05ca40800458f8d800424a5b84003608008a5001b18802008008bf006dd8801e46021c002803e01c002c08008e9188dbc807208182b10004c080220800f310153cc80ba0800653206ec8800cd06290005a080fde5002a6c803208003f17b38d8801202969c00100afc740038084ca7b000064805e080089b007128815e,
  0x20148000802cc48001e0800be115c364802a2b4198001604f38c0056080014b00cd7080100800e7520c850802cc0fb68005e76164c00081f7e1c004e080223100209080700800373021ed080960800529080070900468d001e0552a800906854580024080012507b0c08012080197901794c80ae08750c50000c080e40facf800aa080008901fdec8058080dae7001cbc81320804fd9002790801e0803085075d2c808608d06190000388048089f043000028802899ec880054080021dc08c4080c6027564036233ef3000c0b030b001c208000fb0e4afc8138080610900041c801c0922d400020800709018a40803408003cb008e68803008002ef4b3fa880142b80700010080416501dc708018080015108001e701788100660805c39008acc8014069314005408021af0083ec80281bb9c400180885dff000054809208000430800067ac3541008408131e7000898808e062c94017a080325908b3f8800e,
  0x377e2c003c08002ab764814806e0804601000370826a080052715f77c806006fa240088790d4c02f60802cad01e920802208da8c000c082362300045c8032109220001e09d9dc0006031da800347a41b000d20800925c2c99481fa022a78000608906110000448004080062f01265480369488b80048080006d04ea088038110d28003a7726ec00c008177b50000b4803ea26668036408010a3004ce0803208002a5017b9c803627bad0005e8770d4002a8a57000036080329f0077ac801401ddac00240280b401f23f6340009a0800167029a3c80020803f67001f488046080189b0ac9d4806c3e78ac000208001a323c4a08040acd2e0002a0800c730021848050080039700805c8058033fe4005a42778800b6080037122ec14827606a8b00426112c3c0034086198d00009c80865f80d00010846f900024,
  0x8008ad0470f48108081799f000ffc800e4b5c980010080280d00e118807408064db0088408046087c07500003c8008080127d0a99c4806a0800035080017b158911001a0804d83000f14800a7e64680044081ade3001f00805215831c002c0806b59001d4480be092f92f000018811612778c00420280b8012c599f80019c080007108003e50463990044080188f00fac08040080149f1d4cc08032ab6de4006402f3ac000c433f44004e9c1f2000a8080013335ccd081bc01d9b8017a080068500fb1c80b0080268f0017e4805e08012cd00448881c41bce0000180803ea100b1708042080079f002504800409505dd00002480b00800a1f003004801208008ad0022c0801e02e72c0042080284903b50080360d500400d2054cb0001e43f37c02fe08152ef001758800e09cdac001c08152e10013ec805a080025900a7d0803e2db164000a160b600006080023902d36c803218c2900016,
  0x8c6a0004208d627d000054801402ed4400820802a83000630810e0801ab11e10d480b461572c03ba69f3780132781e0c000e0800b2900dfd8809c0804d05005b008088b15fd0015208002e700e4c4809c0800e950018d48018809ac40040080802300e4e4809c080d44b008724800e0800ae500afd081380800f290b48e080300b2f40006a3fd5b4007208331cf000828801a0801b9104f68480481b3dfc00480bd32c0064197ff40080080395b0111ac80be048210011a08001392c321482d03deb4c034408084f100272c800c01f34c001e13e5c000161c305c00a82a1b24005a1a5d1000961f278c003204808000300819cdb000fe0802a10a7d4000c0800c91016d7480340801655008ff481400800167009ff4804c08001370645b48054080085d3e1c5480800caabb1000004800c193394006a3c1c20000e020c5c0088,
  0x2726a8000c0378a00048080560b0006b08024080380b00912880ca7b9924001408000bf0800607014da5001e0808cab0008b0803008d6613000050806c03e5b80018080ef6b0017788076080229d04635c808008066890002cc81bc021d4c06480dd11c00ae09a4f8001e083c72700005c800a085ef450002b8804408001df12f680800a08a0ca9000024808c036794001c02fa6c00724dfb380006acf1ac0008182b24000c3e64440090dafd5c004608007e183a708803c0818a0001808001fd00abf0803cc508380018080013d032fb8803c080031300d230801e02280c003c93d47c0024089ec9300009c8014080d04b0009d480ac080e6150001a4802a0800e57348540808401cc6800240801d4b0013b080480804577008820806008002bd05b62080020804a5700afb4812a0800371009dc8800e08055ed002f54800a0585780024080074f09bbb080320800dbd01ecc48046,
  0x80023901c368801e0810337000834800ca6f50c003e030e68006c085b61b0000e0827c0800a9996489880289c5c2800684575c800420801a231e047c801602e248002a599b8c002a080629f0018f0805a0996bb500000c801808005955e6c74801a0ac7f80010065928007a0800d13230534801608007c9029358807e03ff84000e08078d300124080780801163083e1080a60800e6b044afc819806cc0c040808000950800107162dbd00680256dc0060b591a4008e43318802400800b8900cd9880140593b0000606478c0036080078d011a68804c08065a101dca080080800f31068350803c7c37f80010b8ca5800140801c4f0458b0802208540b900015c802608002510dac00801c08005db00bef8802c0800e27007250807e01bf2c000408312110001bc801424aa4400ca0800335100410800e0801cf300f56c812408012b3003e9480500803d2d011954802a080d261004cd88030,
  0x15a01c028208045530007788064028e000060080cb530012c0800208bc35d00005c801e080017500a700800a08002c500876c806008000d30569ac805036cdcc002e080018d02ddb0801208003550800517007b3d002413bbc4000e06f66800700814ad90002b880680802f510482688070083ee1900007880e61169bc032427308c00ea0888d00078229e40002e45e85c004a08005c9085bd08004d1023800260801b41066fbc800a080040fc43b78806c0802b13010a1080600800a61240e70804414d838036c03f41000180647c0002e0800577016c2c8090080047f0093fc80620800c91075080800a028e2400180800329008fdc805a0841cc900004880600800139071868806c0800115218b50802a01ca3400085ca5a4010801e32c007e0801df908fd8083407c7400007a08035b7000de4808a1e7cd800660801a3f003f4c800a1ac4d8000c080001d09db00809c,
  0x80019906b3c4801499998c0004080166f07b3e480c801def4000608040b701adc8800a0800985033ec48020080002905927c80040804c1b000c9c80180815a43000114802407da6c0060558da400c60800de50ef14880de0805705004614812e57898001fc15619800028a9784001e9882b8029208001390b877c80f803bb94004802542c0052108f00002006fac0007ccc982800320805683001d8480280801cb504862480ae685878017008002ab0818a880e408026050048b080a0080179b011130800e0e4fdc0058080006b02538c8068082089f0006348166080058138fd18807e08029f3001404801e080254f0e2e90802a080738d000ce4805008036d100274c80cc0865b43000094803008689b700004480063e27c800b808005e74e4f9880300801357059268800c0800b6f00171082180800053080014b0cb0e10048044e3001ae0502bc020008001d3080045d015b15002e080179f041ce88086,
  0x8057010005d080c80802f050009a0801e082b9870000ac801e08a1f8d00009880704a64a80324080002b43a400837228c31400809fb5040054082fe3f000454801202b070000c080690d002b1880287af208003e0c3342f000004801819900400060800e5d0196f08024991858002203c0fc01220800fa102eca080b4079f78006008000fb080015d011379002801c5480048080326f08197880140811563004b10800a0800be18d3144801408000ad018aac803c08c2dc0024dababc00400a3adc00080865240052080022d08002cf04fe01004e036aec02000801d630033dc81c809eb94025e09b498028e08001b71a17dc803408001d316416c8078080429d000564801e0800c890026e88032080309101a374803402904c0024080112d003864800c080220f007b848054aa2b6c0050d83dfc004025509c004a08021fb001ca080105aef40000e082be19000a7c8010,
  0x80785901079481520802e5b00064080580802ec30080d084ec228d0802be08003df3092c4801408005099e17f480640800b2d7c54d4800e071bd000240819fc1001fb880120823da900031c80060801d87062c18807603e664009e13f0100046bde6c400300801b9d17fc7c80366dcc38005608c1cbd00002c8036080009501be2080300800cb5019dc0800408fb7cb000018806e0815c41000e6c8018080228700667c80360800e8f01bd40808201fa64001a03fce8000c026e30001634925400f808027ef0044d480344651d4004409f488d00001481ba08328a9000390819840000039144c080260800071021fbc80420808e6900761081c80a97e001ae080716300cb3481d00800c2f6b57a4804e2df218004608082330036fc810e059820000807dc30000468146800060250bc00141b3f1400280805b1f000294800e080021d006a28800a0806421003fe4800812815c000a,
  0x70a68003084d258001e08edb400a201a1e800760805abb005514800839536c00523301080012080011b08001c111f40d00020804db300037080cc1cdb18000a08c0667000024803808071fb01bb0c800a08001f39aa6a0803c0800257078528803c7a2a100020080358d001f10807001d9d0000e11f674000c09e6af100001480780800ddb088bbc801c08035c300060c803c59d384007a0801d23007378835ac4918400700800aab02727c80300800dff0014c48002035a70003408ad8d90000a88584080003b04a3e0809c64eb78000a0806341007ecc801409ea47d0000148052161448003c080039708d510800c119cb800420801609029d9c800244a6d0003c080658d005d08801605b254001eb55b10003604416c002c0806a8d016784802a084206b000038801c01c380000c04cd58003608007e113377c802a194718006208032b70040948040,
  0x273ec4008c0f644c0036028f400024020de802160800d130046c480d20d9b2801d208015c50061ec82a6080002f961ae88074081564d0011f0800a0eaf0c003c08096d1001014803c0a638c000e08001eb012850808a080013d4bf104802a1039580012478a24000a080022301a310800c061e7800120804e670021fc808608072d7009e38809c08000bf02b9d080369d726403be082e7800020867faf00004480180c152c008e080009d0219a8800c124a40006e049e7400100807967006684808608000c70a6448806c0800e6b0b8f60801603171c002a08000292101e0800e0961fc0090080033701de5480b208016070083408030080031d08c7608036085e2350000e4806c08007c927fbdc8048080145903ab0c8012219be80068029438004e99c09400ba0581f8008408005fbaa5000812408010af014e088368028b5800f47dc7000284,
  0x876f000020464a400280809fc70034d480960819cb1000630807e93a1ac000208f922300001080587900e00008080eeab00193080a006d410002c0800923002948804e4490bc02ee084d0000ae7637ec013243454000d24a018c003a02c208001a02e63c0046039708000808038c5000718800a033e7c001408d814006a076a88006e021f4c02ee2598d0006055bdf0002232f9f4001808001af0b445c8012080c31300016880720801fe700129c801e144798007e08000d332c6ac8020080064d05d79c80a60803085000510801808132b50026a0806006a5600048218c7000860803463051a6c809408014990458ac800c08000ad0a0d04802c1610e4002a080006d024068800c080045d00c100801008006830031e0800e0800a5700e4ec80880b51640090080067f005ae480a804223401680279840018,
  0x8036af000ccc82842a90440018044234004608004a32dd800805cd15e28002408002ab21bb0080a001a040004404c058003408008bd174f3081da1e081c02ee4e72c0000e0800b3f00703c801e0825a6500014880220800061097014800676573800ae2dd434003864c964006608009ad42b8008076080cb35001ac480b003b9a4012c21926c00120ab208002e08001670fd9ec800608037a3002af08054080ce9900253880c801e868003401ce30000873996000a608000f10333b48116116c380010080349d00b26880140801e3d0aa8a0800a0239f4001808002650103a48050b5c63c0102cad758003a080017b034a4c81bc07fdac0534ab8a84001a3bc9500066080012503c14c804c623064001a08036e900d2e8808808005c990e6888062080008b0866a48010050364001a01a630001808180af0001008058,
  0x802eeb0147cc8072c5ecf8002408013673cdad08072a99adc002a08001fd022e48804819dce8009802eb8804560822b7100073c80c604bfe000840810895000158800408010f3078030800608024af0009fc801a043c10002a22c3cc003a01a1a8003c0800065043cb080481090800066080637f00cc5480600800815145f8c8030abecf40054080a40f00183c80120803cd1005988801837429800681d1538007e2849cc00063f9940006408001250205f880b4114f900188770180004c07e198002002aff8000c9e0e7000465e2fb4002a01c1d0013405a8a8009413362002100801cc91a3a0080f208000710800095071175004e028e8000040803a4b0313c8800608054df00f8dc805671b1c0006a3c7a1c00c2080bdeb00215880d00c148800d208393e300018c80200b994400600802653001c848130,
  0x1cf2140022292ef0003c06d9c800129c2e8c003c01aed4003c08000df0eb854800207f66000880814c450000f080080800a3909320080ba02ce7c002208000c5208f98803e0427840030080035f0090348016080010d080025f040741016235991c0038bac94400ac08024d900197480ce0804faf005ff880c40a91d0014008a1ef30000708498080004f154fa0800a0800f1701ba448048081b893001074803e081458b0037c0804c080020b0800287008a490008d4592800ca1730040026081eab50006888004080857b00a350805a0ab627100000c802066fd540042247b38000a0803481035afc801408073c101bf94801c080afab003c84806e0801f0d001b8880ac08002a55208f08078080002508000e30c8fa1003608030c70012e480140807d0300065c807608394fd000060803ecb392c008a0800115097c90800608011a1010e1c80d60aa3280146080169306121c81da08005f30432f8805808010a516d2f88036,
  0x803e0500a4fc82923f4fb0001ede0d2c00083019fc006c80bfe400343c335400261e19d8004825a788004032f4780006089f17900003c8080080701f00287c8016405e700018080016100aa40804a022db4014208e878002a08013d502316c802a1cab80001a08016f700670c80360800d69007be0835a080100301e58481f6080050300b640821808079f7006a90804066bc70011408001b723a8e8804e080387d013a0480141379440006081381f000328807c343da0002a7533fc0026029800000a080733d0002dc807e082401f00081080320863f5900004c803c08000c72eb4c4802e1251d8006e01d18c008e1ca940003205ac4c00240800137156d6c80a207bbb000b80825bfd00036080602e31a0011608018a70261dc8138080020bd4bd2c81b60802263015c288124081b9910004b083f00800dc7001ad0801ab874ac0024,
  0x8000fbc252748036027f70005208023630008ac80fe080042d08009590036d1012608167cf0025b48112080189d000a20808c138fb800160800ed16ccf2480180bbc5c0072026c8800080807ef10004d880401c8558006825725800100800a57057e5882768b971c02a208024cb01c0888034206430000e044324004e021988001c0800517004740802a0814a1700042c8084020c1c001e08011ef022bd8800e1cd80400182b11bc004e080112d0067c081f80801169002ef080286f1e00003c0800713a777f8804e0f723c00e40800805163974816803503400980805bd5008314800c4c40a4003a0800083080025701bca9000808025b1027c68805e08a872b0000cc803c0802773001224803611da98000c0880bf30000f080da193c340024089d4c900002c801814983400105f2b2400189f3cb400e0056d5c022e0801c331dd878826e08003df008bd480d4,
  0x800a3d8ac49c83b412ae7c002e02a870004e02451c0098086342d0000348186080b867001b38801c08000c508001991e5e81003ccc32e8008c0801ab109e83080b2b6aa4400b6020420021a080007f080041902529d0032080e58b002ff8800408003fb143880805408d618004803991800184aa8b800560804a1d01165c802a18c398002a039014000608006b901029880760831d6f00017480b617d0e000528dc15c01d408347cb00012c802608017a52b1e88800c0800dcd05d4308096080004f3afebc821055fc4c01cc080669701c47c800c301434004a1fe620008a164e24004c080aca9002a0c820027985400840804bf70003f4813807c2ec003a0c58380012080067f3919bc8066a3fc3800080802ccf0500c8804619ec54000c08aebb300006c8044080277700247c81f208259f10001e88022100007f15816c8006081328f0002b88048067bd800fe,
  0xacdf8006605a7ac00e40796dc008e0800cf100211880fe1f496c03f4080470f01269c800e080308500056880400678a800140802a25003c70800c075878001208561f500002c8084080025905db9c800408002a1bfaa8c80360a94580092080032b063374800408cc019000024803808805f900002c80240801e7100332c800a08000bf021a208018080009d0437708018224100002408017ff028a5880360800be100264c8002098198004608167cb0001a4823c080014b1d07c4817803adc4001808393530000cc802a08ffffb00003080260815f7900103c802a07f4f0007e084c2c700017c804838e9fc003408059db0002f480500808e91007064806a0800b9970c3f8811a080030516aa5481e812ddec00d0270774009604fa58000c3517e00008217d9000480801da507f940805837cdd0000614e11c00ec080011b0145648028032604002c082fb0100028480d8,
  0x8029bf0005d480229f20280074080e0710026f0801819af80006418feb800380819ab700063880e202ccf4006607db9801680801ca5047d18801408a04005aa080074b0537cc800202ac680028080020967f4e8801426597000be080c3e900303c800e0806751000268803c8b42600006080079f01040c80300805a1f0226fc80580809851000bf48054080010706707480320800ddb0118a880b4429d1000400801a35016890802008730c90000508012080260f00311c802e032a30003808011ef0e0f60800a26db1c00680800dd308ed7480281beafc0008080ee73001f0c801208000d3088298803608001990120a4804c08004ff03a41c800e088f13500005880280851b1b00013880140800a9f2b23e080f61d12bc001c0d818c002c0801795000ac4803008002d72d5d348036c34dc80004080565f02fd3080a401b68801ae08006f711a45c80de08002a5083430802c5eb6f80018,
  0x80078d696c48800208001b7117d54800a082cd11000b108006a2d83c003840c91c004e1b4f880058080008b0800137025b4900cc08004cf779670801408007dbb05718802408004b1019640801692838c006c08008db02952c8014184f0c02200802f5700185482d61f5e2800f00f6c48013e2dc654014c0804d6b0071fc823e5d2b08004208012af01ae148044089ef8700002c801e0802417002bf080180804d83010e40800c02b768000a086dcc00260804be90004188046080022d17994c806e08894f5000020802a080008b66e3d480100ab48c00120756a8008430a5c00008024050006603cf140072080b3e300478081a208003d707b654802a081937b000dc88038080f56b00011880c00965a802a0080046900f5f8802408000df03a75081c2080123700c29c801c03e8bc000608e0659000048801e0801cc9026e7480420811f4b000ac88032080051500535c804603dc98000e,
  0x5304940034080052952f584805c0800c11062054803a080df2b0002108050083a9d9000290801208029d7023bcc8004080321500c3848060494e2c00141fcffc005e08329bd00036081040800035043d38809c0800c5b0186a081da08e69c008a08004077d087881ba0803e410005ac83602b386c002408008ef0056ac807808f784000808133010005fc800c080258d01a83c804e0802735021608805a6b23ac001c0eb01400fc08005ab00696c809c028554001a0803775029768806a59e0d400cc080032b2d09e480140485fc00600517840018613db400a6080215b000e88801e05e4ac005406168c00440800aab002884801c0803c4f0248c4804a080de5b0019d0802e01c2b4002623af3800880801369004d288032048e8c00220803e65000c90800e088c84500009482ee08093b300111881aa080042705420c80460249180056082a8db00009480280805ba300087c80ba,
  0x5c20e8000a039c54001e08010fd00d128800803d568005e082c423000324827eb9ee40034e08003350b9fbc800408048b9011604802a0a07b80080080443b000d78807e08011f501a1f480820b11f80054d1e620001e08009251dc6dc8006042b280078089e0f900004880b608000e5246f94802202fc2800080465f80016080127d00123c8008080011b080024104db9d01ae243f90000c080035f00dd28819a0801b730248a4800a08001610b1ed08012080636701071c80020802335088a48803681565c0016c48c90001e0800a7f0635c48054084b9e30000548006080004912318080da04e0bc0034080029502cf4c802c0845f0500023c803042131c0042100005313a468c036080c3d1000434817e08000952318408204080016f03d518828408048cd000a108036d5917c000408058d5008dfc802025e0d4002477a704000408470930000cc801a0800cc758e2d8800a08009ef9ebac48140,
  0x44a4ac0010080004f9e53a4801e0810b7d0001e0801808007c3022e90803c080094907ab3880783b4eb800500800a210489888024080269b006d60800a858504001e0801c2d0f7cb0800c0c54a8007808000830a1238803e080122b0280c4828e2809f000400812f0500015080261d53e4000a080025900d2f08014080035f16d8e880040481e00044640b080010078138003602c1cc00666346800024084e2d5000258802a59e95c00480a3d64001205b710002608023ef01444c80ca080089f022950828a08014cb041854819691af7000600805e07005490805a0804a89011b44805608080ff0055f0802a08050a101a984800c080026903452c80420808e7300140080ac0806faf0122e880a865506800de080002f080003505a025029c080043f0800833004205014208000531d26208006080026b0b37e4801a080018d5f67e0801224305c009c08066410032ec802e0800371b9fd18800608127790040ec8002,
  0x20bb700060861850001c083050500040880121cae440002267110000a38a0e400380b26cc00100800aab002c04802c532a44001e08002b3060fc88054443e90000a022af40008080011501d77c803a080f821002dd8802c03e4a000c008011a71cd7e082cac6c4f4000408000e301284c864a08053810005b0803a65e8fc004408004a309dfc480060800dcd020a38800408150fd000120802001b9e0002208135f50001ec8060083bd1f0000b4802a0a24f8001e08000a3080017b35c2d5002408041bf0431f48036befd58001208004d5007404802cbabd7c0028277764004e0809299003450800208008dd018e2c802802b2840042080063d10768880668d135c00c07fc2e4003008e3f2d000024805a0b9268000c08011f5000de08080021fe000b40806cfd00021884f875e7c8000469b1c000920be83bd000004804008002831bb04c80b0,
  0xff50c008e08013d90c1b60802c0a187800b2080580d00044483200800aa9006fc4801008075eb004f8c80326cfbe0003c2c087801e4080116f4137608350080003b106a80801e0802add01afa48066080440b018238801613ea8c006e034c3000103c8430008a081c85b001dac801a0800e71000f888022074244002420a8f4007e024180000e4e6b74007c0802e0100072c80e00800935075b248084082f7d900013c807608002f50151988006137b140038067ea4006a4c14180030693e88000eb61ae4003a0825f91000078801808001b725c1e8804408023a7002540809c865118037603b0340498585f84001e0804b5901d9708018080022305ca0080500800dfd018260803c37f198002408009eb0a0be0805e02775c0008080010d080048b01594d001e20cb5800be4a618400262e65d00078080384b00046080a0080010d080041b03e3a10008,
  0x82c1c700006c80265c4c98000a0800043080019907092d00200802f75000c7c8058080059901bf6c80300801669004ee4817c0810f7900034c801e0904f0002403db3800045a17a0000c080078b023208808c08006790070d08106080076d01338c81880bcbdc0010080ffa70001a4801e3abc1800da08000b522214c8046086ba6d0001c8803e323674001c080b2150045cc8032080016f032ba080fc12bf3800163257f400240800abd17c28c8092080756b0077908060080e7fb00019080400c171000c81276c0000a8f75340014cb6ddc006c3b1a54004c0801ca3007e0c816a08003f1006f4081e0080035901220080a070a1c0011a080d84d00525c81d40468fc02e20840a4b00006080a201f19400029e1248000c02674000120bcf3c000a0828f310000d8804201ee3400320802a2f0033a0800a1b6b0400027a72180036071edc0090,
  0xd261e8007e058eec003c080025702084c8010080878f00281480440b12e4003c03ae4c00960800fbb004868808e089f81b00003c80181112940008093164002e080349101db8080b003622004500800853004a8081ec08005b3007af88022072cb4002c08421c700014c80e80813b6b0013ec80328bbb1800300800805003da88024080084137c79080540811519000ea8800c037ff00022080062f003dbc80240800dbd0026ac80660802ff500466880500b4f38004c03e520005a08fcf4002a08105a1000d988018081def1000e5880ba08002510a98e480c00809e33000dec80082f6f5c000c19900c002e06add000180800239658800800c0996fed0000188024080092f02ce20802a1dc724000c080026503bcdc801e053aa8003008003770091f880243fa29000840800dfd1ceaf8817402baa005060f808c000c08834c000c1175540028,
  0x1b0d98004808004450291a8802c0801a210044b0802202b71c00180fcce4005009e3740012085dd1f000028803a080cfb50002ac814c0801b65000fdc80ae08019ed017e7083165cda44001406a654004e0800fd90362c0804c081d72b0008588018080042d006858806c08001eb15a4a08012d2efdc0002080017f2c8148801c08020ef141fc0801e0d60d4000202b700003408036370014e882400803a1f00b538804820e24800260656a4006608004930f66d0800a080010100de6c80a408024290061f4804e09d7480016025e0c024c082edd10000fc80020805e2d0010f0807e081d4ef0000dc80720800d21002c508006080042d2cb9c480940800355036f54800c262a64001e47cef8001e0804087000a8c81080800c619cfe9482c402678400120800f6702a5d080320801867008cb4802a0a462810000088016048a740062773038005293a71c005006d6840036,
  0x2911800060805c0b00075c800e08a590005808002f5011b20801e080042519e2f4802c0ef7c4003c0258a40040081c6f7000d2c800c02dbf4008aa3dd78001803bbf80042080247f000bdc801a080feb30004008040041b80005a021504000e080035901bf50803008000ef3a7a5080541301d8006435e560001408264f1000238808808010e7001d888036d5abe401040e818c014e080022d0b8698818208017bf000d7c82a429ed3400f09d5e7c0336080009523ee008006080158f00c69c8038053b3c007e08002a5793808803408002c50c46e0803c080387d03f018802608004c1003fac802a05dab8001e12491c00062f69c0003c0803dcf051ef880100b60b8003608104f9000594801408003b30215cc805408cd1c00a20bbac800b2080b1310016ec81dc08544db00022c80340800fa1070bfc803e137fd8014a44954c002e,
  0x19b720006e7c02f400540805453000ecc803c08001a50bad54804c0806f4d00684c80149b46dc00480804705000d3c8028080039700ab6c80485d0ce400f008004c700351c8122080094301165081c801cc00000a0c72540026118f6000640819bfb0001f880ce08003fd19d38481620533f80366081c4db0004e4803401d2a400780806a87001cd4803208267ef000230801c0803a2b000738802a0d596c000c08725f900015c80080800355463f0c80041f3284002405805c004e0801ad701605080060821e4d00042c80f004a3040042100008b5636a0801e08011c5000e4c80ea029c1001f8c5fe20001402db38000a1f470c0024080b11f00138c8038119dc4002a407fc8002e080048b00d1ac80023c93f80018082ae0f00005880241b5e4000340812a010045188056041fbc012608017f30114a08204080095f0815c884aa08018c11ea4e48046,
  0x80348b04bd8080080800b1100421080c602966c000c080285d0e492c840e08001f300799080281d2c20002c0966380010080103d05c05880c64df3ac00ae08003f1008a0080842fb788002c08014710176208040dc97a000380362b0004602264400200801fa5054fc480960d0d68009608003010051a48058080744100194480600b343c00780801fd3174c848032060cf800180859b5d00012880d8086276500005880c6080334100d54c80160808eab000210800e1ce7ac002e08001c108001eb04f27900e4080051b0b1750800609021ff0000248716d65aa8000608016d300618480160a6680001208101c9001d7c8048080016f5058fc802c08022750360d480360471680046082930f0004d4802c1b36dc00ac080108704c52480421c28e8000c08003fd00bd90800609cf13f00000c80060801c270512288006080008308001a30785dd0008036314001008003a90835748054096954002a,
  0x2cb6800020801d7d0008fc80700800a6100eab48044080006b0800295055a15005e0807115001b90801408002e700e3688012840164000a08001b7013230802008001eb00ee3080068b011400520801949158dc08048ba8250009e1048cc00b20804be9000e108348080028700f0008072080021d00d6bc8230080128f0024c4801e080089b44ee8080540800713028a98813808079d9004858803008016f7005dc88064100007f6603c0803e03b02400a805213c00be080017f00b2f8801e0800083020d8480240800c412400b48030080da15005a8480260801051028d9880b2052a7c00020800053902fe081c0051de0019454ef08002a16d73400cc0a357c002802016c00c0083f5650001a480fc0548dc014c0800a6717287c81de08000a7016b3080565a518c00220800a570017408062086a021000064809611f99000dc080ed6b000ac8808402f3d00008534800003012baa00010,
  0x800b5d00211c80720804fdb03474880d2084f4c002e01d6b8048609ad6400ba08042dd007a88800c08005993337e0800e08035770041bc8058096bd2500000c80241c02cc003e36e4d00048080178d027140806608000d31bb6a480e201a6d00180336750017a09f6e400263e32d0004801c8a0000c0800313009098807208003f565f3a4803c080138b348f1c8018080230b000f7480425819d80048037078003014ab7800240800377095680802808248cf00051080920a01a4003a087051300013880200801bf7001b08805804a32800980800c4172c158801e01e1cc002224dba80006115044001208005290dd178806e080499703ed7c81cc08001af080028702b6d501ee0a4782500000881a40800f430070908046d9f07400080803a1f000e74808208016a903d1d0809e08000c5015b8c80180af24c0012080332b00140082a0048a4000940800a398671f88030,
  0x80394101f9d48020a9fafc001c0804a0f011dfc80c0080dfa3001bfc801a082ae4b000578801c080036d005a90801a08002cf017a748030080d7cb005c14800a08014590884b8801a080098900e9748022751170008c73f718001e02057c000608009710089f0804c1a3148003601a8d4000e0804b0700457080340801639015af8824e08004c700b45c80360800199b76580813608001a5025824816e7eed18024e080161502bbbc801c0807eeb000234802408058bd011b7481e052b924004a03a348002e24f8040048080762100030c80081d15cc00340800269610cec8012080006106bdc0806e08051e3021d9c805a0db43000043992b8009e080024b03ebac80281855ec003208028db004178803008001f7014738802e080836f0006b4804a080050391e478804c12ef7000d20a371c01b60800d810027c080200740800006080026bb97cc480540239b40072080233300bd688006,
  0x800e1d00d16080de08052b1000b5c80460800115bf1348801204eb4c005c080399100509c801208009ad01fdd8801c21bb20002a08071c900b1e480c00800089326f64800646c50001620868bb100011485d00804b850332ac800c0804c210031a4800885a0fc001608015f706a8488030035fe80036234fe4000803fbe4003c6dc81c002408001df058294800603db20003c126878002408022db0b91e0807267058c00b40871857000134800a80a180006255640c001614c6d0008c0809a1b00207880ae0800ce3657c4c8048080050300355c801205a2d800040806c55000a208008b1ffd00012035ac4000c0800d1f2b4e54803c0514b401300ab9baf00000c80420804a870017e88044080031d0350f080e808013af00636081d09bdc400100080143b2e11c0820c3569f800c687cbec00f60202d0006408046130025688240080892d005f58817a,
  0x800f0d00b4fc80e06b0554000408002e7080057700584500121465e00014094c2800c6038c3c011a0800b5d04e4588148080274d0e0e68807aa5e45c00a804d8c400880843aab0001bc8012080062b03ae9080240801e3d006be8802c080018d8df85080122d125c00120800509080078b004dd900400805f27007d5882ae09aec40394031a9400260f99f8000c08000e904ade0802e01f20c000e912a78004c081e63d0000f080fe4fc0dc001c064dc40012080556f0029b8801e647904002a021768007e0802c41003fe4800e02ea5000a0080013d021a5080140801a51001c28800c08000c50d59508046080023b0095f4805010fec400be08004070040c880320864f750000ac802208002d700ba0080422157840062080250107d318801c08000ad01d880800c01c2a800de121fa4003c0801b41005c34802c192be4004002cb74015e0802add09dbe08120,
  0x1227e4009e023390018008016ed0020f0802e25be4c00420814243000630801874580002ea08001070400348006080028d08005cb00bea100e40852d2f0000f880cc08007ed007c40801c08000df080069d012a990012089a74700008480140801237000dcc807008004197b7a648012080026b0800281022d29002a080039701f7ac8036085bc9f0002e880900804b13004758814c4b44c0030603a67c009a080163d00108080540aeeb8002a08293e900009c8032080123107ff60801203573400b2081ddbb000708803e080095943efac803c0819db900009480460371e8004e160d640014dd2bc401b63d0df8008e94c104022e081280b0015308024126e58006e0806e9500370c806c4a91dc003a08001df0800269048301002a080332b02730c80f208012af000dd882d4080018501872080140fe1f8007e085fedb00020c80220819c450001088222082dc29000b1c801a7bcdc0000402890800620800b0301bd0c8034,
  0x3aca24007e19d02000360804be90008a480420262f0002208003731f52f4801a08007e112a868803a0802afb00107480500acc1c0072800b40000acd9b24003e080413f003cb0801e08ed25900005c801c0800c6d029afc8024080135700428480560801c2b015c08808808002b3213978802a08097870006b480060800b29258f18801e141534002c0804e1700641c80b208000c70367e080080833ebd000250805401cf280048619e9800400800481035268803cd62d2000326619f401900800bb708706c81c2080cc190001f8847a0e505c01080225cc009c089b3ad000024801406c17c000604cd38003423a6c00020135c80000608f643d0000148070656214000808ad5400300805f35001d8c801e081ba51000c2880180800e2700e888803c08008ef036d4082bc080121f028968805c0ed7d0002e02f724003206e5f0003408038d7057018804e,
  0x80f077000584805808004c70084e4801e080009d1faec8802c02d4a000060960a89000014803403da1c0032046b2800840800dab018a0080124de3fc005808013f90015548162080096b016a8883d40804627036dc080b208017f3004a7c806c08000c7080040f053d55002609f9880040052908002a08005950066b48018a5ecac002446443c00680801f970038ec80ac08001852c0c0480e601d49800f409c75000fe08b694100001c805408000533cb95c800608014a1007d6080063f37540064080166f000f6c80a401ed9400640963907000024800c10d22c0026070b380022711cfc001a400820000608002f901433c80720b377000701bfb700044080040f2b38b880820800d03005ea48050080b11d0018a48106084b673000438808c0803bb9017980806405db8800980801e6d007928808202b9a4038434143c013219018801880843c870000c88036,
  0x800f170311d4802827d26c003e0800e210023c8800a08000530800509031c2d00fe7654b803b40803e33001750800a081afe70002c4800608096cb008af0802408251c30004c8800e083a8c0096080c293000740818c0803d97003668804c08001a3009c90804844748001220aa9bc02da08014210f7de8803e35a8240024a79fcc00220801543031980808c081c50d0003888064080191502f5e0804a080059500286c8046080399101e480801e01f77c00481bffe4009e0800f43003478801062d7380024d42dd0003c080002b26ae5880181caec800380800821241d78800410000298ed1f0801e2897dc004405045c00a6080011b308ca081f804c4d001ca200cec01ec281fbc01000ddd6c00fe02a24801741e49600006097c2ff000014804608a9b2f00007880200803d3f003b18804e03e1340016145200000c080128f0015d8803808023c908f458802a,
  0x80036d2a26dc802c0801a4d00110c8022080210d012150800e0b84f790000048028080033d0065c480fc11744400560804e67000820807011010000fc02011800e60804603002aac8088046dac03a208001671028b88248080afcf000628809c0813747000aa08106080097736ba9c818c0610ec000207730800582997d8000e0800a6300d1cc8006080049308008290043a1000c08002f51bc44880300998a8002e0f3a8c003c08392cb00063c8012365fd0003e0eb0e4004643ebe8000810c47803284305a8015c0783f0000208012d11ffb44800a0800347032898802008014710047f880120b057c002202d21000080801d0902da40805a2c471c002a4c2c3801b40800e8f04c59083866c3b0c00640e4c6c001a358718004803c84800220801f9d000bdc801a080011b036740809408032f30038e880024031d4000a0d5c000026,
  0x21e97c0036523f800050081b0d70009e080100801c8d0120c0801808000a308003f101ebd1004203ae6c001802d8640072080158301b048800608011c3000e648024082d7750005dc8030087e32f0001448050084ee400281862f4000608024290738188024080010f032a008008080062f010550800c0269a8000a01a1e4006c141ad4007e08560b900003080e4080ad45000588807808691eb0001f8808402b410005a08033b9012c54803c0805fbd00c2ac80a8080155f11f13c803c2a8c4c0024081a97b000a2c801a0955400108080032b0070f082dc08007bb01aba8859a03e2dc009608034bb0007188046080035908003df0059050008048f2c002408029d707c234801e0801253000ef880400800a3d0081488012022344005a080279b0974a080541bf528001834a47800068c0d9c000e23cc20001008000b3080025f018f0100440b2e380016905e2c004e63d6500012,
  0x7a9ec4017e0800f59000f78808408017630b205080020801afb0008a480540803c0d002c14810e08287c5000098807e080116f008f3c80280800b9b27912c80c81839dc00400848d810000fc8036080013700be20803e60b144000a0242d000900a209000ae03360c04d6606508002a0839851000094802e5cd6d8000c080032b00e6a0801808100c10001508018080612d000300803807caf00030034570016008000fb1e795080a4080574701f05880520805dd30059c4813804208400440800fa3012a0c801810d5940004084178b0004448068085f55b000034804e5eebd8003a08e55400360801357001ed8809204c274001608005811d431880c009cac6f0000188038080939500a6a8807203286c008a94a570000408072070011b880420801a2d00a8848008086f6c019e08445802a624bfbc0372080501b0123888016117da400800800419061f3c8058,
  0x2307c0096080262702aee880a408122ad0003b0838e080a69300108c800c0800377076df4800e8a6d60000408001750e2098809c080ad810013e0805604fa74001823923c0006080267b01b5f88022080136900404480620940bc300001080162198ac00180ff27c0036216e28008c16ff70007611f10c0096080300d00c4688026c41d2c00720e54a80006080a26b00384480160802a89002df0800e4af69c0010100009708c58c80c2080163d02a5b0800608000b308000c7028a150298219f2400ec5437240058080d46300039c801e505fb00002063cf4008a08011f50058a883a808008e101271880e408044c9001ee0801c0ec5680030c579a8002408004cf01ac408018080004f27057080545bc668007a08293930005a4804c30eea4001208c3ee3000018800e0802203000eb4807e080095900c46080040806f83010f38803c0800a310017a08014019fe80042,
  0x8003df01b3b4807201a8f8002608012b90b93e480780802a010013e48010b68a7c00020804801000578800c08011c5053680802a05e6ac0060dac12c0016080003d080006112fb4100f62ee42c005c0ab784003408009f50ce214800208005150e9770809628c43c002229f4c00020248d8002d00802e79008020810e0804aed00305c83d80801777005ccc80540800c07004c0c80220800a7505afd8801e0800371034be4802a080007108003970c5ef90006080037300fbf4802a08bb301000048810e47e4dc011408004cf08006a300659500149b9c440052212f28000e081fd5f0000c4803c08000c708001512b4cbd0010086382f00021c804e0803a67000f18802c080011b045080802e401364008c02285c001608016ed000d20802c08001e7b55b78807201dc7400d80801741004084811e08000c50ed64880368766cc006e080028d080030101de91004e085471f000034801664d6e801020804997000b6482423372a0005e,
  0x801d230282d8801e19a01c00080801949001acc802a0815e9900161880120bc1ec0018d2fbe40042081a02d000370805a08191ad0006f48018080887b0027648054406774003c0808d230090dc80245a2a7402e806356c00ae0530d801680802e39016f48850a080013301725480580801df5113ab4800c08168130000e480081e1bbc001c08001cf01d2d4800c080d655000fb48018080e1cb0003b480080848e400ac081825d0023f4803801fe14001808001990800581012dc5000a081052f000e4080740ff988001c08000477b096080069283140036033618005c065810000408122710025c880600809b630003488062081bd9d00021480a003897c005414cc64000801d27c0012080d6bd0003f8800a084678d00005480380802f45000b0c8136028698022e93e604052e0803e2901ea2080020800ffd03a2dc8016080004f10a190803c0a22b8002a08040f90022a48024,
  0x137130002a08019db00141c8012059358002004203800160802a5f017fc480560805da9004a608028100002f08000430f96f1000e7decfc006a080074502e4a080980817ef9001c9080340800d3d00295880e008002231051e8839a08162c700012c82b40800ce300c58c81fe13ceb0013e0440840046086ebb700016880121ac1fc0018080170903e19c801a0cd5e00024097988001e08040bd0018d48010080048b295eb4800202ab08003a8efb840008081c23100013480c4080749b001c8c8014024c7400040801537023cdc801e109800006008140830009c0801808000e308005ab018cf1003e08281e100079480b4157dcc00460497a001a408003ad08004b100b749080408000430396f080240801505001398804a0892c7100005c800a08020ed050a608056080244d0009148022486c30001a2377ac00100800313025dac800e08001a51627008024491ea800107de6c8003c7463a0000c,
  0x8002870bda4880480806187000808812a0806989000354800c0800071020e1480500afe1c0004080d43b0007148002036970000c327ea80042027e6c00720800757007b1084a208a36c03ba0d2f18006c080020b080058f014dc100300800b575c69a08048db46b00008021dc0001e0975ac000c081909f000adc802808002dd033a2c80187091ac00140807e6b0065fc80f69c84e8005202f82c005008015290027448058b206740068082536d00065c806a01d4c0000208142e10000bc8088080081501df7c802a0800b891452a880323563e4002201d0d000080a93a0006c08152bf0002a880960f959c00902b711c04241c2e34023008052eb0004ac803a0801d3f012ba0807e087248d000114803604a11800ce080545f00879480be081360001a5274dc00100803af301a16c801401cb74004e08013c33467388036865e4c0076,
  0x8187c30000b4805008000b508000c703a96d00460800b6f00fc3081c4101a6802dc09e3a3f0000108018abfce000cc01caa80102080179b000e9c81200809cfd0002a4802e08001390541f880060800025080022d39aa1d002a081060100181880200927b800580368280006b37b4c00061f0380000608146b90000b4801808072770005948018154464009208016090020f0800a08007451818e48128080003b080010d0aee5d0096080031301ebe0804e081d891001bec80dc06a35c005a18b9e8000c0f1a40000e0890a0300002c804c90aefc06ba058e48004e04b99c0002080378d079918800613347400220800d87029bc8803e0821e6f00023c8010080040f00a3d4800e080c6b9000bf0804e0b44f4008208001b701d4f080021db7d4008208065c50002b8801a5703dc00120850b4300011080541362e8004e22d1ac00160800a81002700803c01a448003c0801c4b0a4250808c,
  0x5fbda8004208007ed005bc480d801b10c004007be3400960800a49002b3880900800071086a7880200800dcd1a2c78800c22fcd000120800fb300940c800443565400ae0588a8000e080094d15c92c801205f9d8004e02117c002abe0028000c2ef660003085868000360803f4100803c80b819e96c000c080b7950014dc800e550f3000540805aa9001628814ecd776c045c0803173006da481800810f7b001dac80260800d0f0085e8803613d2dc006c3aa8c4001234594000121846cc001808c64c900002c8010081ac1d00017480141a68c4014a0808a5b000fb0809c08012b9005eb880180266c8005e08022e102af3c800808004bd006bbc801208321f1000088801820a8d8005204da0c0080287b9c001e031f580016080f88d000354803c080014b01413c8044026f3c003aa65b58004408043330004008322,
  0x2d7700036080ae8b0003648070080017b072bdc8102173340000c08015c1000f788048021348003e082a30700025c816208059b3000bd8813627c42c01e208cbcf900002884b4080047f00da40804a2f42bc00220807f43000828801a08082f90045f4801008011472f247c803208002a1080055700c5510018080110b0bf38080d64644240002080aef500115080720c5b37b000004801808001f705b4ec802808021f10cc8ac802408038c9016194803c09cec8b00000c805aaa45b8001a08007b548ae8c80060a278800181a7bc800280803d0d0005e880f00817591001c0880085c841800660923aab00001c801008004550f0d5c83660d02f002fa02a5f4019208cd4ef000018803808002330141b88004080010d2d9f00808c0800eb7001c88805e07ef24003e0802bf9015e50800408003c70800551003f790042080121f38de348068080018d0379cc8060ab6e54000c65025400061196b000181514c0009c,
  0x800257080033b00bf95005c0814e2d00047c80123ff190000c080020b04d5288004a31cd0000cabaf680008080f6800c40802653002100808c4ee3d80012080ea8500155c8028100002b75af74804204707000748e69880054da3320003c080edd700012880780800eed00126880660800e1d00259480b41e59740022080003b47e0808012080011b0860ac803e080141b0011208130080023b58218081320803f910172bc80ea0800359d9b528800e08010a5274a6c802423740c018a080153706b9d082d60813a03000594800c021e1c00a8082814d00008481fa08072fd000268801e032254002e512430000e4910bc000657ba98001610000c50ccfcc8042093ad5f000018825a3b063c004e041308002ab169bc004014895c004408002bd140b0c800a1466b801160813b79000a3c8018c5879c000a0ab94800609fb7a800140376400018,
  0x8004c703789c806008000e3080013900fb7d000e080425501c028803c08016f9006370807808470170000e0804c084ce6d000258802a080042d38cf648038061fb4000610b57800100209b8000208302fb00029c801e08b5693000068800a0ba654002a311f1000e001e0d0003c61abd80016085407100003c804408000c70316cc80181ce48400120800af10444d08030025e10001808037df0004a0801615b2440006083e84f0000788068080856f000788800608017950b34ac809016b44c005a080220f000f6880d2080013300d3ac8006080660700368880480808551000968802e0804577000d14801a08018370015988054080946d0110c0802a0814f470008fc804e080a033008f90808e0286a40618080037705f1cc8014080028d05747c803a82261800020809bf900094c800a0802fa5003ed0801401ba58004008000290ec178801407be0000b81ea350002cd67fd80012080247f00beb48034,
  0x800c77032fb0809007c0d002b80808bbb0026e08004080771d0004c8800c082098f0015008012cc67740014081132700361c803420dfcc002622c60000ba15cab400ba08918b3000128803c2842a0001c0c7608000c17de70000808020fb0212c08082082508d000a74801208001af01fc98801808013d9022ae880060845dd300003c800c08000a70c062480b408024f502abdc80240801981003ce48066080228508a31880bc0800ac100727081ea0a1518900000c82125702a8001008190850009a880180800f7f00b9588006080151131beac80509d51f4023410000473270d482e0080074f00311480144f98c400420806b95007738803a0c0fb4007e22219800389ef408000c05ac10000a0835e3100036c80087f60fc0018099413b00001c801e797080008814c490001e14efec002a08009c704fe6081fa02078c01360808e6900108081e608023590573848528,
  0x80914f00454c80580928f5100000c805a08b114b000018800208004932398948090082b457000394800a080015d582480801e0820f75000144800e0825fe500008880040820dbf0001208006a4b58400de080019908004e10230290012d4f8ec0060c469bc0038080110b048364800c08077590003a48016080023300b1c0805a2ece8400920fea8800400805e1b0002e8800e08003e500a2c4800a05b3680020250c88025c0800377080061100864102f408008cb01ab08800e09377c01fc08009a3004464807a08001a3080025104c87101c682f944004803000c002a08023f90991e0802a0800e090154bc80180805ec00b604a330001230ae04002a0e5448002a0800469215a6480340810763001ecc80380807e350007e4803a08009f7002478801406d310006417b638001408089cf0004c08034080006702f5f88116080044503aabc80063a88200010125700003e04b1e403180a6e340252,
  0x800d0f0a9670806c1c7828001013eee8002c08003f1007ac0808893ebb000026f9e9c00220802e57001b188074080092f036b00803c08004a30052a881565cf89c00820800115017d4880929bc9b4007e0801ab100428880220223d4000c044c64003208001df02eec88094044df0003808013ed009c20801e59bc24004c080004363dfbc81b008000d33c05f48128029b24009a0803199000a68812208051a1000c4c819208eec03000040803a080092b0e190c8102100000d08000c5c18d39409608005db09ba3c806ea5bcc00004032238001408005bf02c6308054cae538027c07c8500088080017f00f5a0802029902000340b311800364e79d4002a0b1be800320800dd5006d4c816c08931b70000e480f60800209044610803c080089b021c78808c08006230404c0803a0800bb900513c803e0803b890072108004080078b002568801e16ac1c0012080538f0064088026,
  0x5719380066080528100e0ac807e0807c070004b08096080017f014dfc8080499c0400240801b410332ec801e5b29200046023f34016408085870008d4808a8cd06800be0971ca300000c80aa0800137080016f00d1c9004c04ee10001a08033d3000d0c8064193aac000808002cf064afc80184c0564002e080164f038118802c0800f470933e0813608006cd0031bc85c00800f29002c5c80880800b7b077484800e118388002408064490005008004dbc648007201a33400600812adf000a2c806c097e0b500000c802608006d9860c90803405500800749f7ba00036080a29500be248232069b70003805d160000c1a4338000a080277f00174c802a080132d03b3a0805608004270800509007ae50012023c90002e065424004a05d920006608023dd023c44805e1b95e800b40808f8d0001b08060639b10013e62a30c0018080475d021e3483b66d5fc80084,
  0x6f583800c00596b8008c080bab50005808012083e71700008c80d208002830d4648800a0800ffd006a2c80020801f9d001160801008011f5029580804a080079d003db4805201df2800ba332ebc000e3c81c800600b2c7800726deb5c002e08005cf296f58807a05020400f6b7939801d204ba4401040801835002a04802808010f305de04802c08476401780801307071814828a080440b000980818c117f3800340802a5f002100801a0800185015674800a312a0800020a0720f000014802a08cbc4500002080100804d0f0005408014087ae8007e01e37c0166281bb0001e08013ed00d5b48026162e980028080079d68f448802603eec4008408000c108001012503650022080040f881ca080147401e8000a0801c1301f53c8038032564005801c3140050080623b004f9481180800161015954821c080cde500044480020800b2d045268803a0801ea1009c3c8036,
  0xd24b7c005a085def500027880220a789e900000c8056080059f01fa788018031b9800840800821241f30800c0800aab004c488088080121d2da338801e0bbe6c00780804025046a9481c4080718700094c8096080016712c488821c2b29b002be3ef0fc0088028ecc0042026fa0000620619c000c049554000c08131950002f4802c416f3c0016080457d00582080141c02c80192080c22f006f5c80ac7a4024002cb8be5c009608000a708005a701e80900069065bc001c38dedc00300e397c004a01cf00001c080003539ec88806002548800d208017ff000984815eae0f9801540803b2100090080ea21d584049e028350001a0801ca50652fc800a080070902e8d880021e4fcc00160489d8016408053e9007f30803a05b10400e0027a1c0030dc7e5400180802f57004d74803c08926c00220803e0f03b430800c,
  0xcffa800a201be6405d21b5060000a0800d2106af7480240800c250081e4801a092d0c900001080100800283006810801808001c108006c5010b01001a080009d68b85c80a00800e17025c74829c080313900185c803405a03c00126085f800560806377016f54803a04ebe8001a0800f7f001f0c80480804e4f01bcc480340ed0840008080d559000154803cda069c00360805efd0036c8803a13310400e408051250016bc8002081d4010000b8803c4a9770007e031094004808050c9004eac8030080220300117480481d7b440016129a6800b4080013300da408024088fc801c80802b990014588236044a5c00e804a2d4030e0800737080075500331100221c86cc002405c1e400360800f470114788048528618008c02c470000c088cd8002401b95000a60800e6b10968c803608001b700b86880deacf74c0012081d94500067880360288b40020,
  0xe0e64003408ccf40038029c5c004e217de000420801003029abc80fa0801bc50268c8801a08222e90007e4800422dbbc00863383200052080082901359c802a01fc38004e080080f0202ec81ac0ffb9c01001a622c003608016e12c0ce8803c086ca69000030803c049cf800021b49dc001e566918007601f3d40020acf42c00d608140e9002f4080d206d88400380834b2b0006048028080215b0109148032091a2450000288046080069d25d1cc8266080072700df60803002e640004e0820491000ab4816ca0b7a40116b6966000280800251020130803e081774f0000f4800608008e1001d38803c29045000de0802441002f248046080026588ca2880ba2bc16401fa0d29e000040905e47000018800202cc2c001c08004490800971003e650048211d1c000e080353b042a30801802c0000072044f2c00d20a4723b0000088058,
  0x880eb500012c802a08095b90022f880440800139122b4080960800955008c8c809608005ab0809a8801e1e535c002a08014e3006758805208006f700b9ac80c80b632c001c0800b7b00708c800209cc38d000008800a08005cf008a3c802c0809b45002dd480040824ac001a059fc0008e07d8d400ea18807002f60800dbd002374817e0b1318021829f608008e26318400020463b8001e83d41c005e0802077001e608090080d82b0009008044080e357002f088012082b03300058480281a7a44001a020830003a03105c017004feac001608178190001508014080013700b828803c0252d0001e08006a308de74801c08000c1080033709db85006e0726a0002a0c545c01d29e74c8001a080066512cd04803a0809ce3000fc08080138bc0001e080578900314c800a0ae510005a04ed2c00980800fd102d84485a00802c7706fddc801c0800049080016f1072150020,
  0x8000d30275ac803808001a5020c7480125f32d000460808ab300257480180803a130021cc808a23b0e00032081c6df000d0c8040bc4744001a080316702f0a880700800b47002598802a0800d3d005c7c800e080037101d48880520800b6f06d4ac8134062c5403b2286a2800060801ecb0ad8a480540800de5009abc809608b45dd000048801a4a6cbc0040080514701e39c807899812401c80815f53000ec480144607e4000c022b7400420800493367330800602e5140114080353304237480041c998c00508b92ec0010041604002c08086090042ec8040080565d004a7c800e09df00001008021b30145e08048063c9000fc5c2f0800062d9e64003208033a3001ac880700804ed1016b48801e12a5fc00260800611ce31808124080001d08000b352258902fa98a74401880800af3037b6482a41a6364012608e46410000608008080043f00c3d08006065e340034,
  0x8005b3020100807e02970c0072080025f01b96080320807e2f0017b4804009966c00920809deb008348801c05f760001a080163900109480161b558000a208039bf000b1c8030080112d0a67ac800c02805c006e029318056a7fa48c00100cae84007e080002b080094f05c23900180738780072148f7400960808c9901249880420800617003dbc8012080a5c500b490800848cb00001e01b97c00160c1a28000c08001390727808012080035b2855f4800839326c001208007b502fac8800a02f664005c0c88ac00520801c2d04e3a8807e44f9c400ec08038650050d481084edc0400283124d400480804f090017ac804a024e600046b4993c009e0843ae7000068869a08025f70149ac80660800ddb16d4a880140800517005330808a08101ff000e6c805801f464000e07bad000060a48940004080015d01095c8024080014b00e04c8018,
  0x80081505a738807408218570000e0801808148130000b08348080144d07c760838a95ad0c00ae0800df30ead70801008008db14b290806e096ae400400823d71000d8c80da0800107d0cdc0801e88b3640040048084001208025e10dab2080300800b1b385e00800c032fe8003e080085300ec74800a0801e3d01054880063564fc00485b66440066084068b000090804e19073400780800f7f01937480b408268ff000264801a04545800524af664003e080833f00fb48802e080328d01473c801e0800b29145a1080060801e8f027234803208002412621208010080008908000c505208100184e83d000185aeca000840801a0500412880300303d8008c01a8a003fc09d466b00000882220956bc0258319e7c01320801b4720e310802808001330c6c008002894424005a0807be9000238802805320800020800139041f54801c0257ac0048c043a400420243d80054,
  0x80d92500015480460809ebd000ac8800e3b36bc0010b2f2b40018080065501e06c80180d6104000c733df4004e08002934e5c8880240803023002e508008080fe2f000200800a08001eb041964800887de1c00300443b400660843e670000508012021cac00463a080000740801cf3001d18806c8162c000060800b3f0077a4802e0800a5700d038804233390c003208968bf00005080160801a930022448032080010d079c60802a083f9410001248054085ec8d00005c80a608134d700292880b0049408001e2ae23402560805f7b000ab081e60975b4032444b3a400980d352c003608003c700b1a0804c173bf8003e08044510003dc801c080263f0a91dc819808004d513c2b48036080563f00a2d8802008349800546a5fb0002e1245540024080008b0d668c806803abd40006395b70002808029a1000780801408000e30800161145e3900520800b9900303c8096,
  0x8ba017000084801208006df04d3a080e4122178002a23751c00020811dad00020080520804b490179dc80681aef8400488ab36c004802269c032208082d50002b880080801343001028802432baf0001608000c1110814800808003d700832480100226bc01b20764f003b80c576000d208039dd046cbc81ca19f228000608002a100791c801e05f9e000040800eb1008568801e080655700048c800c4a32ec001208001a301d0a08002080199910f2d4800a335fb8001408067df0028a08030080f7bb00010080040800d01096e58811609a2e1d0000148040080597b01865480180803a2700045c8048081e2bd00021c81340955540010080026b1903a4803008006d300b4e4801e08003351f41a88026080e4f50001548018080116312d6c4812a082a3850001088012074cac001e0800017145a2880c20806f7d0022e4824c080158f0710bc801c0800d2100a26c86fc08019b5005d24801401d4a40048,
  0x80c461002888807002cdd80036341664003608001eb0093008012080062f003b4c808c0800bb91b4dec8052d8726001400828c7f0000e082140806a8d0140e881ee084d4cd00004480460804a570012308038081a0fb0011e0805a0800043080063d06594500400817eb50004a480c2080024100c838817e2d8ba4001a3cdb8800fa6b0d3c00a20814bd300018080f6080587b000414803e09378800040804b31001e308030080035b59e3b0800836c5e000041e9c780018080a5df002bf8801a13ba94003c08001af09ffbc80101f9104005c0689bc002a08009a30055d080b4068e88028e225904028208067310077d88064350ac0002003370000100802f050433e0834e080021d0e4bdc804209bdc0001858a3100032080b98d000194801008102df00111c80cc088bcb7000054806e0833c710003888004063090000e15973c002a8552e0001c9e6dd800d2,
  0x800971009984810208004190a0ae880aac48fd400b4126f14000c08110b100017c80402c47d4026a088ffd7000120821e0842e9500007483e2080060d002820800c0800d8b2207b8800c083621b00039080205af8300004a540f8001a023074003608003ad22b088800a47433c005c080152500715c803402a0b40066080425b04234880240801e89003480803008001f301eba0803e08023bf001694805a0800cb555fa50802a08001370eac1480ca0e722800381371f8006627d0c40052080285b00baa8826632b65402aa92c4a800260819a0b0000948072050f48004e08010f30fbe64801e08002a1050f0080341284d8010219fadc00120800fb501cef08024143bc800143800002b5d690c00608001cd080024101bb5d001c080259f0019bc803c0808369005a54802c1210cc01961488c002000800bcf006a408054025ca8000406acb000240800c73130ba88008,
  0x17184002c60800e9b273ab4801e08001df3331e88082080132d00a7dc8012082eafb0000f08096048d14000c0532ec00021103d8000608008e9006784805808005ad00c4bc800c17ae1c000e080024147136880100380b800183e155800121bf03c004817727c001e080683f000a988024080458f02cb5080120f7e6c00060f02a0001808010035005b080980fbe00003a0b556c005405325c002a04f3b001c8062700003612e2d4006801d4ec004c080c2a7000264828a08002a10293788046c90c540108087a5f1000054801e088ec00048080018508001e70f2a3100266215540066171f38000c0837c3900008084d8084b445000030810203f3cc004e055350003e080269b002fe4800c06374c002e0803a030423c0800e07856c006c0247840030080a1750014ec800a0805a1f0005588002080649f00733c8064,
  0x8026b300179c806a080006d05dc78800808001f70162e880600a9c43d000008804e080064d06e0ec80165f2d70003c0647b80024080276b024270800c08ebe710000188074080b3cb000890800c080321702a008805a01aedc005a0257b000be0804f6d000d5c8020080624b008864805a463f600012090844001c080a1fb0042fc802c07281400120803af3000a78802808001c1981408805008030d10004d8805a5d9c4c006c3842fc031003b3ac00a808006bb002bd4801e08003fb0076208026080065300d6e4802a08010511a5f40806c07380800b408016150041808064080722f001488800c080096b055aa080262c657c002a08001cd0a6400808a87a0040126080972b0022a0833c6628a8001c044d30001e0803d03003024801e8fa498000c08005095f96a0806e0805d31009434800a0f663000681a09e0007c0219780048b344f801a60457b40046,
  0x800c77752428803408000253c36c080f64a757c003c08000b52982548054080dc310004448072080cbd50001b0807a080a79500b374801e0802ce10030208004217bd800420800a610056f480140d26a40018080039705c5cc8010084c84100012c800c097887300000c800808000670549d48004080040f00cdbc802c080149f02d4cc80180caa947000004805208002a101b0c0807471e4180054beea70000608074e700f604809a080069d0a3b3080240804ee90016f881940800b89395f008082080b76d00386481ca0ad38a5000008802e2bab44014c21cbcc00400ecc4c004208028ed00af50804a08030fd0006ec813c08053f3009f2480500800fa700139c80700806b2701068c801e08009ef0024a8802a080ba530001d480081c796c002a0800c0b069bf080244a913800180956a8012a08009ad00ee8c81dc5b67cc00222a9bb801b00a12c80056080134f09aa248412201f18002408041cb0016b0801a,
  0x22bb5800740800443004c30800a080442300d0bc801404280c0048080129741b9b4801e0c52d8007c080025702e05082ca0800a9700270c800e1d8e200030480080007c0cc3d80006150fcc00b6080074500275080e2080102100663c838604de40000a0f873c002a08001cd008bc8800c2b1f40001a0825f3d00006480460800503c91800801824885000260802173003a24802422492c00160802333073f5081220429dc0054080007f01e7b480220832dd100042080140803067001c28806060ba38009022632800900bf498000a0805c09004b248002082aa1500026080180804b6501a150809a0822aed000084809c080003b05925c802a080004f08000f11495b1000e08097250017148046b0db580018b23a8800560801b7f00118482b001ebdc03c229b6780088080004708002d70e28d90018081108010e1f67340014080028708005810079ad003c080215f00ad6c8012,
  0x23a06800040800c770019e080200804fff004a60802a0862f2700013480600803d7b00066480c4080032b02598c804e01d8980060ab469800cc3c0510000c0800b4700e1d88080dc3b08002e02417400024b4178003010a258000408003c705d6f080e60c2451f000004800a0801951133a70826c188018000a080044f05cd24809808000e932fe048018080493d011c84802a0d8d10013808090e900d3c080460317c401a00805d9501da64814ac4b46000c408022e5004518800610cb9c005008067ab0029a481e4080098f00357c807e0d7898004a18dfcc0030033e9c009c08e60dd00005c801e0802ae302258080181698d00006082f0230003448004080017b08004a302c035000c2ca1ec003208081b30023c0801c13dad802362032f4015a0305b80108080033b21c3d881281291a800900805437001988807203c3f4000a03a0b0003c,
  0x80013919fdf0801008005c9023b5081200596d00008080074f01d560802202e1dc000896e9ec003a08008bd0b56f88044080055100e810801e1783fc0006080188500b128800621c1040030d5d1cc005a08015490132288028060c18001e080125f003054802c041b24002a083753d000170805e092724007a0800577c496408078063a100048083fa3f00004084ce31465c02f4207094000608000a755b250800a080788b001b24801a1bd078001604485c0048080217d02aec4801e08008ef486510803c82b348003808047dd001d388094080007f08000a33308a1000c5c07d8001208021e500e9c480180617ac00020b88b0004c08000490faa28800e0801c990059bc80360805ebb0039b080ca046bcc006608017090a59f080381db900003602566c007671185801c2c6cd5c030271822002bcc00a0800660800d2b00114c807a,
  0x1ed694002809a0c6900000c80781b29640018b4875400569011d800165862cc019a08ccacd000028807008023630033a8814613271c00dc0800d3d022764821c0450e400420436f8008a08003ad13f46480140819309000c8c80243e83b4001808158b10000c4803a22c860001208004811c6a1c8020091f640012080402b000ce880340802923009150817a08021c700228c80681828b40070053754003208006f1122f48805803d9080038080058f0b5e08805a0203e4003c0805b79013424802410c12c005e0800af100199881260800463003abc840845d2cc00f60800a8b44f7f0805c08007d3004bf88024044f900046b246f4001a023470001c0805dc70004688080086bdf1000028802ad9f0dc00527538a0000801cab0000c49ab4800ea08055f3007f7c803c2c837c00660804a7d016b208036080551b0059448072,
  0x807879001394800c01c96c00580802c0905021480022779f0019008001c90204908030109650000608032f3048d74804a1bf890000c0a7dc8003008011a1008a28800a04a18400de080122b0057a880680827b3f000178817a35759c019608000e9038ef880b00801ec503d28880288163a800184ef4c800200800bf5009f88801e01afa40022080102100745880240393f0006e081833d0005b4817201e2d0013455ac3801a48bfc600052080050947cbec82b405170400b208006b900537080800419f000ae032a2c0010081c69d00009c801e080166f25c48880020736f4005e2adff8005a083bee100042c8038080efc300139c800c2e30b4002809eff400a877040c000208001070800347078c89007e08003d7027aac805e0cdf200062147a6c02760800b8d24e41080122299c40070080582700d584803c1cbccc0008,
  0x705c240084080033501d6c4805c080028d0800425012b450042080055d0057d0800408006a3be4868805a0819c3d00015c803608072f5004638804a08002770262cc80be08988bd000048804ebff6940008033e4400820806a7b001128800c397a10001206d4dc002408008cb006024802608068ef00d328820e05694c032c6858bc01720802bfd068e20804808006a100327081f2082be6b000294801408009f7083554800c08014d501c424802417d7c4000c57349c003c0302140028080049d00477c801417528c0066105df0003007a530002a70b874000c217e1400063f167800220800e3b00e43c802408010af409d04804e080067f00f09080060814b870019d4804a08047b10004d0805208081530003fc81c4325c640292080062b067b60808606bbc40154080015108f544810acb9f08008a2a74a4026208003a1aeff00801408087dd000a1880040824055000090801a,
  0x8003290314c880100800d034f32d88084084a84f0000908066030d5c00620d888000300801b7f13ef208028080008b619770804408021d70107a880be467ba40192080157f002c88803208008dd0163dc80dc080052f005b2c833e0800c6d00a730832e080033b7ead6480080801b9d008eac804c08003b30106ec806e1ef5b0003c0804bcb002098801e080f56b0053bc801608116a50002d0803290a1b4007022f58400b0080392f0009ac8022025218002acb133c0032080022d00fcb080046cfc48002a08000b301cd7c805c01c2a400240809c9700220c801e4d673800ba19697c0006102ea8002a082cc2f00010c804e0549e8008201b954000209b3d3d0000208016d5bb5c00801863ec003a2e5900019a0a66e403fc08021950f5f3c8016361908000208001cf02d47c801e0d02080030081ba07001f588088025f38001a08007453c536c8088,
  0x927b1c00060391380032020bcc0028080008b04ec24806e08003df009c28802e080033b0125ac808028e1e400520800047126498806c080052f56db40814c04b1b803520c5b5c000203e48000460808b2100ca148078084086d0000cc83c8080050b04dc248126081f2e5000188802e080dfab0017ac8098080242904a564801e08ea635000020800a9c6f5400140810e890001b480060ac798000408000b3080010f16f291008c08419e30000688024244bd0000a08211d500114c80601cc434001e89b1a0012208039e500052c807e089c66d0000a080521bfbf4000c08007370b103c801e762dc800440ecf20003a0802c2305535c803008000c70707f483568fb76004c0cfd860001e09457a100000c8018971ff4003c080046900c27c803008019fd00369c8002c2f0f800480ddc3800100808747001428803e081e5270007dc8066770d20002e28c6d40086,
  0x1a1b2800480801b410beed8812205aba402920800dc918a9e0820c43878800c002acf80022082cc050005c480140f2444000408005a730e4fc8038080015b03d3ac80182d3ab400160800eb1003ac8808a0800e355a26948038080025101535c8004080206914bb54800652b3300060080007f01d610801e08005bf00372c837408006f10a28d480480af30c000c0b0084001c445fd40020735194000a080024b00703880b408013ff020a90800c076d58003001e048003c20b2c00006c2a6540014080ab73004b7481120804cf100547880080824fb50002f88012083006500025c8018084de400160800bb900280880140803f8b002ff080d808225770002808072080028100644c80760804021038550801a0800557031f94807e03d280001c2b7a18005a08023bf07c98c8026081053d005b18827a08001b740f6ec80120711f0000217b454001e04f630005e,
  0x9582840002035de000905fa5c000300801e950049a08010324540001e122544004a0805a01000b30800604a39c00660800013080003b3d5fb900220520740032080a057000a10806008019a9006e50837807aec00016080118d0218f48008080612d00068c80060814f390004588028085878003c0800059080010f084a510042080166f04194c8008081bab10000a480520805e2b0146b880260801ea100353c80060b0020008a0d993c005855ec54006208159130000e8840c17748000120c74dc002a0809e23000a68807e074acc01040804bd900788c801806f8e40042080065300497080580803acd008b2080900800c31006a8080300800107058f208050043a80001808044fb003ad080042564e8000c0800b230087f0806c086928001e0800805004104806e07b440010603c12c003208005db00a2d080de0801ec101818481ec53308c00fa0801bef002ec88018,
  0x8150df000150812808005bf4802e080820803161032274801a0818895000938800a08009590938dc802a1014000014081279f003848802a08001b7080063d0102ed007c0266f401c804cbb4006e1556e000540240e80070080725500ccd8845808004a30751d88046081a32d0020c4801e0816b4100042080020450d4005e14b6200020237da0012008003b9080047f00842100a60813c750009b480bc1b0ba40016043290001408001614a7e9880060800e1700206c8046825ff000204e7610002e081023d00054c80484de20c000e05325800ea080132d001bec81423a4df001f408001f35ade08805a607bec00700800a7f0029c48002021650001208004cf00638c801623cf40003614a06c002a08059e900780080c005178005d20815ec50001c4800a08002b3578b98800c080c0ef0023d0804a0c78f4002808005cb003384801a080300100a9a880644e5af00036,
  0x4db0b000244fe8880024080675b0087c08014080268f00e9c8806408028bb00a9508030080b1f500b43080c0094d70008a080045501341c802611765000220800ffb00165c800e0800581004610814e080240b005304850a08085b700a68080f2146f8c002208001f74e28c8801a0802ae300da9c8010084b62500003c808c03a82c000c52af9c0016024078000608621cb00003c805c6a18ac0016a45098002c0810d3f0010a0803c195688012408001c11982a0801e080ad4500030c80a850784c002c0f74fc0042081784b0019d8800c0802be700f0a080040801e49086a1880800804e53004ca880462f0a24013419aec4022649234800aa0a3136b000014846c08000df0800305011f0500020511780012081167d00019c80420802ec3016400800408005fbc0d15880420800aa9001a348048080076d4703c4802601c6a8002a0773e400a85d05cc00165afac8006c,
  0x800e590081f0801408002ab00fe18803408003e5021660802c0803a5b016e88803a0800d2d33801c8032080020914af1080960800c07008744805895a984004a0a7fc0031252286c01ae08173f30003c0804a466124000402949c00aa08005cf0086f080b80802a73001260803c02029800840800125014e20800e01ab34008e0865453000078814008022e500f39881ea08009a902088c801408befb700001480721edf28000a738ec40038080a111000604802a08001330800281095451005201bbdc009053d084003c3dcf8c00a208006d309c45081100801f39034930832a0800a8501fec4803a080264b009d088086080012500e32c8046aff3b0003c148f08003008063b300400880620800d0306064480760802c81003108809608000b50251dc804a02d298002425802000ba01e23c003a08187ed000d6880320b839fb00000480f08df4c40046149598003e08682430000ac80ee,
  0x28cb40048080f63500013c802e08009070628e0800808021950b0c5080540b5bc8013c2c4bd004a008002c5161c9080e83f19e00044246338002808002a5038718801208007d30023dc8014080b0b100076c801209c6aef000008806628fec400120801945003208801603d7ac00505e65dc000a100001f0800065110e6900841af580003203bb1c007e082a0bb0002208208081d42b000cf0806608000e90ccccc800208000d30928c0806408028db002598800c0800aa906d9e08014080018d080027700f839006a0b9eec005419860c04c20800167043db880080643480064080804b0090608026080d0810001fc80820817d2f00015080c808184f3002780801003f420000608008e12e6a1c8014080045539ea0480dec15fb0024c080051796c5a88040081773500022880120bb80c00800ac09400fc080394d013e4c801c112c2c001e080686b0047b8803e0f7f9c0012078a78001c,
  0x800565005da8804a08010934ca74c8046080384b003d08800c0868dc5000030810806eb2000e00800b8d0420a081682cb79002ee083f0350002148118080087107df0480660d1748008a08015490777b48042d6ec6000660cd6a4004a0803cdd015640804c080022308002ab034ff9003204decc0022cbbc80001408393290006f8806408018fd00741080140818cfb0000b8801e087904003012d58c004209ce380034080006508000e9041821005a0815c730014dc8054085d28100006c80146baa84006408002e38209a48072081dd770003f080ea2a426c029c086c31100006482921b108000061c2d140008080273702b834801611896800420d79c40008084c7410000ec80400250a4000808006df0351ec8040062d3c001e1b0a680104a436b000be03af2c003008005db02787c80f0080026513929c82220816f390018908060080232700dcb0805608085cd001004800c,
  0x35ecd4000e08000970d6700804c40eb280014080008b1618c0803a97fb24003c0ae8dc00a28d8430000e194c4402ac07812401b638f6300070080bdef000d508012081bc5500012c8008084ed4000a08000c50895c8807e080063d03315c802c08b5cd300004480160db67800480bf11800a88b05d802280802ba505419880920803ec900424480160801609005a78801e04824c00183473c40044045db40196130c98014607a80c00180250b4001e08014cb003670802e124c2c000e0801b55004a788034080f47f0011d0800c6242b800208b398800460800185012fb480b050be8c04380800329005c6c81240801f01064554806608000bf08000f11b4279003608021e90527648050080e8ed00010c801e080edd9000200807801c6f000a6080317f001254800604be88001e080187700c06c800808eb74007e7d8db00004,
  0x85a9c70000c880a00800209080024b00f9d90066080058f305f948020080575f00752c800608000c508004a301c841404811b5d0019c0453d8038a05229c0080080118316ee9c81f6203898001e080298705508c80800a6cf400060818c7d000a30811e080279b02d1a4802c080025706551c80b2080d1bd003348801e0c7eb400140809a5700596c800a080013d17c1c08020708400001e080c437000e44809408041e701aa24800804e4e4003cb1d654006c080329f007834800a0805d470116b8803e5e6d5c011abaa9a800420800c61001394802828158c0002080006b16a4e080b437557800ac08008330091e080242f8038007a02b994009601a01802da080e0050029f4816ab3c7d002a032f6f002c40804a89000608802e0705cc002a08000c708000f101cea90014080091d163ff08016080004921a794802a080024b01ba50802c08065ad00032880160800aa901dde48008035a140010,
  0x4070ac002413626c0008524e4c00040800bcf02e3bc808c0802ccb071a14804e0801edd002e90803a480cb400024ee878005808002f50082f88024138f00001a08d71f70000148048997e04004808036f700c304824c08003cb1028e480c008215c00ba0f5d20003a1d84c4002c0e1f3400340800f4f009d2c801e26ab700054080fc3700040880240821bc300114080240800c610143e88048081095b0001088014080001345b5c0849e02863c000608334070000c8800408004ff007230801a060e8c0016080a463001c508012080aed10003fc8090080121d011004801e08092cb000210801e07715400240801c7300459c80120802f11031458801e0e7e34005a0800be194f12880420802a55000c9c8090080509f018dec80660803d9102bae8808c08004bd127ff080280804423006ae0803008000a7025740801e7827cc000c1831d400148fe06c007005e6ec0026,
  0x80161b00492c80c0080023b060324801e4eb8080008088c92f000088800c08001e73ac000802a0814a1d00176c8016026580006e080062f003c048010ba67ec00d208020ef0010e0804808029c3037dd08026080143b124184803c0853c7100008c800a1a78b800c603e69400360801525000d80802603b16400b4104fb403b8080032b1be7548008057cc4007c6b14a400540b4f9c000e0801df9006b50800a084ab6700009c801408099c7005444804e080011b0411688280080071325f1e880721ee97c00260803a31001e6880520812faf00225c80320800b7b50a8808030892a20000c0803e65000e6880d801a6a8001c0801675000ea082ae1d53dc00125d316000a638ad2c0042080002913cb90803608001611f0c8c80321a9c0000042202a80014351d70002e095899900000c80b401cb3c001a08000b5282e988058080019900df0881e80ceb58036a,
  0x2f45c00e40804f3f02ab0c80040800ab583af9c805a036a68003c080391d002220801a0c61c40046080008b0800151034da1001e0811989002f948018081cc97000114802401babc001e080076d0609f080085d832000280801549006b70803c22c00800540807267002250809e08051970002e480fa08006fb09a74080ae080562f00267c814aaf437000802106d0006608038dd00088c80c40f3cb402de1288c00168023570009c01d768000408004450a7730804208033b90742d4801408011e70044fc805e0871801000048803c0802fe7011190800811c0c0000a080083f5c63c480560800db7668800800c367a18001608033a30058748042080036d005748800e0de41c003a0534a800a805c568037e400c1400b603409000fab334e4008071db74030c2d162400c0080007108001150495750022080144d0040e0800254fe84000a0800f0b37a2f88012,
  0x80052900a73480aa0926289000020801e08011591cb3c4806a080007136add08012080b32d001f5c8056080002f0800053085e41000603e1d4005808025070a1844810808f481300005480ba08000d315fd8080a4ac9bb80006080a3a5002a6480281a25b400566c29f00006080258d07c27c800c0902bc02260207c0009c16e1c800020802cef03abc480282c147400aa080606b00032082280801e4f00d8b082920800fa300279c8156080774100bc40802608014cb1bbb4c8028080004908262c807a08007610091908016085a53f0000fc8056080191b002eb880160800edb00498c80261cb560004608016af119a548018080048b1ce02480420265200080080094d7f60a0800610000491404f48036083d0c10004a8800608017c90255a48082451d28005a0805e8501f674801208000c1076440804e797994044c136334002a08e5165000068800c08ff60001e80d18400c608018eb00ef188198187b080246,
  0x800047080046304d139004c080007f0ef5b080780800d870021c080c68dbbec0020080061f0a823c800408267250000fc801a81eae80028080016100bce8801e0800a63009984805c080156b0012bc802e0801ad700d608803e0800359004cf480480889c8100004c80640801e2b0f0b4c806008009a91d8cd4800208000fb023c80800404f9680024080116912a6b080f80858c0d0001c083c40806b2d003378826a08106af0001a4801808069290006fc80080b126c004c080108700a0d4803c0a1c94004a33aa0000460806ebd000aec802a0800773079b6080ae080a3e100081c80780f9b1c006e03cc98000a052bb4003c0803215025be4801e080006108001191bd89100685215a0003c754348003c0803d33002e308078082d4b700008080460801241014034801a077840004208163c900061c800460753c001e0801f9d0981a880140800bc30228b0800c08001c11880088016036bac0138080e171003774821008011a7001aac8084,
  0x5670ac003a968b80000e0249bc0046082e4cb000a68824e3bbbec008202c748010408eccbf000010808808067910007e0821e0580840054ca012c012cc0a09c002808062ff00357c8060979a64004a080003b040cc0801c488778005c080a1b7003dd0801c03aab8006c08023ef03f0c080200c9200002e09f92400aa0803e77000f10803408000a708001df03d429002c0800e9b0a12308076080078d003d74805a0f6690003208000c50a45dc830c0803cdf0004ac80e808001f70ea0fc8012080007f074280801296bc34005a0836e65000168800208223a50007f4801c0807eeb00288c8012080108500c3a88048080094901d358804e080153d07340481ee4c1d4003f408aaa2b000018801a0bd8e4001e08001370598a8800a8fca3c00440801a2f02228c800c01f1bc005a0800c7302fa8080727aca1c005a09e971b000008827c080b03f0048d08034080208902f4a88020,
  0x54a4c003a0819c130002a0803c1d68c80060080013907b0a88032080815f0002fc8054a73c0c001e083097d0002208016d850f4008a6cd9e00018807f30001a01eb0c004c0852240056080266f018da8802a080be9f003fa480240268c400720800f0b00281880284277e8009c0bd9f000a452031800461db6bc00660a2b10060e08340e70006448154080096ba09b24801a4542c8002208012cd001cbc800808037f30006ac80120800115080052701b261009604cbbc0072b935f00054080061f012b48801866a498005a580ae4006a588930001e08f1fc000e08024bb04a7f88058080010f0ad95880bc03349000160814e0900111c802a05967000260838ed50003d4802a080036d61055080d0080efad002490801e0707c4000e08000fb23aad881b437695000c608010c9013c7480500800fa301229c80060802e33012ba88042,
  0x800871002100803001e960002a045edc00a8025b0c0014020a9400fc0fd1440016080023904da90800e687ac4000408000a350664c803836b9bc009a08977590000a88084080010f4eaaa08038080c37f001130824c13655800c4881c700018d8546000320800bf5037ad4809c0800ffb2a7634800612a68801da094e8c004008002a5b7c354803e0803fbf01d85883d60801d890034a4801a081534d000128800a0800301080062b0058a5003c0801b730474548050047b0c0040440b14001a0b255800100a213800441f78a00010080017508001b1013d41002a80e134003608011fb060480802c08040f7045de8804208c56f500004480040d200c003e08028750a906080221d39ac002c01b19c000408678190000848012080079f00ef88800e08008711f86ac801c12b6f4006c477da4021c089a15d0000b484a60536d80112046c140038,
  0x8001f7044d3480120802bf300d4a880486a7a68000c0800dc718f7c080b20803d1f05c61c805c0800425034d9c8060092de250000148076314f58004208ca5400440804aef0010fc80240800b57005d7c802a08006b900ebf0802a080011508004550112050024020324000c0809ba700088480280ab144002c3ec8dc004608035a1004d2880c2080e8e100268c83060825def000068805202cd24001808009857a346c80560304e8006408006d3002af0810a08058a30088f481b00a6ea4004e303680017e08243af001014802a080ab0700237080261ac63c002e046d58000e151a24009c03f7ac0034080156b07614c8032080a397000c58814a080055d01bb8480120b6570000a03ca44000c43a1fc00120800bb907c020800208002b3994c248070397b9c005a0800335006918807e2963940074080657100b99c83ee08008f984a1e88044145d80003401a298000c,
  0x801247004374806c107a8400d2080020902cbc880080817513002a288018080183700a408806003e8e80466082c8450000cc83980807f6d0003dc80060346c000126b6b8400340223bc001208029d5000630801e69defc001e041fb8004a089125900004c801c1db9ec005a07fb480080039ce80228080a0210002f88018057b38008289184c004e080038b003f78800608776150000248048080279d001194803c080010d01910480540aa0f400a439b0ec0046058ff8003808061390164088072118bec00486f3e0c007208001f70189a0802208050ef0002c48018568884000c22e42c007e0816d53000d9880f0080048100886881fe0810d3500030c83cc19cdac00da0d6790003608013ff0024948018080440900097c800a080365301b9c0800c19570800122e10ac0036080036d014178802a080019112e844823408164fb0002348068,
  0xe1e40006e155f44001024530400020305c0007015bca0000608002931a40e4802a03cf00005008083b10083e0802208062fb007194803656ac30001801ea80005c0800859368e88802808019150e4b28801a10cebc000408001cd00a464807e080179517afc08048080028d021db08012023a3c003221ced8001c08002a506d590806e028634002207b990001a0801d2304898c80be0805afd01146082c60804087003164802210000b5123cf0809208007d300f66482f40801003001e348334386514007e080003b56f9a0800c3b45b80006080079d19068c804808067030006cc8002082453900047880300800cb500381880726b1e2c006408016e1004aac801202278800200809b450009588012554b84008a01a680012a0804be300327c805c080094d042554801c0803139000cfc802c08034a506793c801e974a58008a0f0bcc00a2457af00046,
  0x37882c0028080002b0fc06c8048081768900072c8002128f0800641395f0001e0805341006a448026082da8002e060bdc002408018370013448056236c48002a08002e7300fec8028080d49500048c80140258a400160800b47016740805a08024af00117c8062500978002a0819d290024ac80460d8a08010a08004d5080063d00526d01240801c4502b62c818810063c031e080377500a940833406802800263bb1cc00040c071400060800a8b02f9b880440800065433e5080360809acf000704803a08001d30220b08090080760f0146108006ae789c004e08003d10d4fb880600399d80060080006b0344b88014080009d0800151060d6100180801b25005270801c271968006e055864008a09dbe8003608078a10047748024850174017a0af3a0004002f5e0007ec54f9c011008223bd00044c82be08180950001488384502780002a0a5a040076,
  0x80072702e40080283086d0001e080127d007cec800c0d65e4003c08002bd0136d4800c0b3f3400500827cc00a868221c0082080909d0002e880600803d1b004f6880180803923001c6880560894b2f00002c802a0551180004094e60002c080031d01d8288034100006740f5608062338a04005a123fe8002e080fef500269480380821ca3000cbc8004080024101f70480060800251008fe8804e080006502e494801827966c0050080299b04fae487862f83d0000c080953900f4d8819e08af27300004c800411b884004a6270e0001c106b48002604951c000408001e740f464802a08026cb00c780801e03747c00540800a9f40782c8072019f0800c005aaf800301b5fb8001ab49b9c001ea217f8000a0801f1b02499c8002080057700c490801803f460009a0803191092b148002080032b03ac78806408006f14655a080260800f4d005fec800c,
  0x80017b01abf8800e080f121001334801c0451bc001e13dbf800120802a6d00855c8008080cf3b0028c4802208016451a01c08042080cf400061757700012080038b005ea48056136520001e2c79d40034080242900aa64806c027a2c001803666c002a08002c521e0a080240306d800780801f6701b0a880720582e4008a0abc3001220800a1f00282481aa080cb1700347881900906a80072080121f0e3424800808017e100814c8106040cf8015c0801085024cc0807a766ce40228082dec002e08003cbb0f5e0802a0800e5d19cb6c801404c4740052421e00005004f1600022080222b0039b4803208007eb5f1e0880420559f400361c91d800c4082b357000240809208000f12f22048534d383dc005808000b3ad190c802a0800ac1015b70802408204910001088014147640005e078684003e0835ebb0000588126174ed400de,
  0x1d450002808004450244808114080249b0009a881862026a400a80800107bad49481e01a8f1402360805cd1001bb0800c080013329c1888064080007f04a790804e1bf56400fc027aec006c081edeb0009b4801ea70538007208011390010bc802603a6d8003c080082901dce080340805cdd01360880320818b270010ac802408888c100011c805a05b718001e080229f003d6480041b43a4005c08001eb00eb6c801e0801bef0011208018404f300042039194013c0802405002724c0e00803b1100074c822208648c1000050837e584ccc00280801d7100447c803c18f48c0074080c56b0015f4803a2d03f0003c0809f2f003b28800c080036d535d40801e0bd54c002c0800d03001f1c8018080128f00104c80d211bbb8008808035bd0021a8808008001c9028088808a087fdc000a080115900f1e0800e02b2c4005808003e500e1548042064ad0007e5501ac0006,
  0x800dab83a890802208161270006b48020bba8dc001c0adff40192082b189000a50800e93c51400244c36dc003c08001910c169c80a2080230900fdd0801e951bfc005a0807a1500182080420800e7160d0048112080838028a0808d4100680c839a08000df0bf0d0809e080c0d70001c48048c2c1f4000a29bd70004a0eb804002819df4c002c08031ed01eca48024080021d080024100d60d0028080fd6f0059ac801a08c8a8001208002f9005374802a0eddd0000478c9a80014081c7450003a0800a08e3d400200cdd5c004610590000080c1550007001ce30003e081b4cd0002b480d8081a8630011548024080a6e700862c80640801ac9000b3480240805399000564808608000b306cb8080427443d4003a080006513027880140800d8d0014e08006080121d0ed844801c083f275000534802a98b008001481e8a001b429cfe800ae0d45740086,
  0xba37dc00300802e010016e48022080033b013c80802460ec58002a042bc400120800a394b74408080080975d0034408048d0ee9002bc031d580260080245f00125880820805eaf000534803e0ea3f8000c080003508000890f4d6100600801bd71f2920801608b14cd00003c804a01ef2000400664200048096690029601a4ec002a0800c070847d080887b2dc0000e3b3344004608224830011e8800603c294003e036190011e0866f4300008480020b1c10001c0451980078080032bb7862880140800b9904688080780803db50015b0823a0c7bf4001019f4f401ac08218c500052c81de080002bb88eb8800e25c744003ab253480060080187f000f1881c241d36c00deaa12e80048051b88003c1845300044116638003a081cc3100015c801a031ae0008a039304002e080130d0d4f10804a0803e0500589c8066,
  0x186f7801d00805b25007ca8803a3e60dc001206fdb0000219d90c00240800133017974804c04cd1c00ce9c2390001c080031d96df6883c0080124100ae18808c08017ff00160080beb2701c0140081c2e5000cac802e0a5ee8004408016b5003fa0800c0d0b0800100800b470b8d5880080b3ac8004008036d10008b88008080706300129880ea66de64008208015970028b082d608052c9000d5c8002020ec000100800de50139e080380800c83004a508018080023944410081320b687c0324080446f0020fc807c08009d94374e4806e080048b00928080820804c6701431c802408001990800241035005002a08004630063608030080001d080019119338100480806e0300f690800c05bfc8005014c638000652009c004c5a599400e604aac8038e0801297036e1c8044,
]

theorem S0 : RSFrame.seg 52999702000000 52999702997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010414504104401115111550515555514554544555554155555550555555515555545545154545555555514545555504545555115545555515515555555555555154555555554554555555554555545515455555555555555555545554545555545555555515515555115554555555515555554505555554155555555555555555505555555554554154555555555555554545555555555555515555555555555515555545515555151555555154551555555555555545555115555555555555555514555555555555555555155555555555555555545555555555555555555554555555545455555555555555555555555555554555555555545555515555555555555555555555555555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999701991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52999702000000 52999703000000 52999702997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010414504104401115111550515555514554544555554155555550555555515555545545154545555555514545555504545555115545555515515555555555555154555555554554555555554555545515455555555555555555545554545555545555555515515555115554555555515555554505555554155555555555555555505555555554554154555555555555554545555555555555515555555555555515555545515555151555555154551555555555555545555115555555555555555514555555555555555555155555555555555555545555555555555555555554555555545455555555555555555555555555554555555555545555515555555555555555555555555555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999702 * 1000000 ≤ n → n < 52999703 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999702000000 52999701991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999702 <= b) (hhi : b < 52999703) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999702 52999703 RSData.cov b hb hlo hhi
