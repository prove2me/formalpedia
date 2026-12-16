-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999863
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:44.19197+00:00
-- url     : https://prove2.me/submissions/2e8def9e-869a-40a3-8e23-101331a9e9fb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999863. Every even n in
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
  0x84b02b00044c8004080055718f7bc803242c910000441ccb800020a2ae400a26dece000847861d800b402eb70007e0858c5b0000dc835487eec4040c077994004203cb10005408163db00028880240800757045780804e08001cd3cde5480300800011080038b32d8f5002a01aeb000085f1220003416d448004208005652a8694801a08029ab005600805e08142db0000fc805a080210d0030f080a40618b8001c23edd0004a23f7640060032a8c004808069df016ccc804e548d50005208051b9026d6c80140801ca3000ac480100800cc7009ec480980803a2b00d0ac801e080041b01812880160900c6f00005480060802fdb0336008050080051b0040a08004080421f002388800660a0d4003608b32ab0000608038080cbdd00655080100800b3f035c70805499ca0800540b010000b033e4e00028080249b058230801a585cec00d20378681600,
  0x80396b006ccc80f63aab08002c06d2b001ae0802f27000dbc85c003056c0172080015b05b2f080063369cc000e0a26280012637a74004c0800e1d003b34803e06e050001e080cbc30011e480120a40703000010808e210f84006e9d65e8005a08002590078148028080002b151404801202253000326fd2ec000646d6800036026f240016080aaab004128801208016db00bd54803c021abc00ae164b5000300815d490000f08008045280009017f4e00280049da005e20802bf904c5e481080801cb70133ec800808029ed0005b4801208073bd0180c8801e447e5c000ca28a14000a08008e900d2f08008083edb300022080228001e4005a0a7b0800560c43e03000004804c0800b15353cc4804a55f4f0005408004ff08dd188034a30500000604d544000e080246708e1c880640bf790001808003fbc622e08002,
  0x808d0b0012f080060800c070017c4802c0aa73400480814e8700082c80f60804723000af080d239ae2c049c13d4540008080011b08002ef0863fd006003ef84002e0813729000348806e3c62fc00b454545c017a0803235005830802e0868e9f0000548012080ff5b0004508042080040f03aa1c800608000d308000e90448810042080103d0030848020052504004e0800293080069d00b36100227f1964001403247c001c043254003c4bf414000c4d45ac000608000fb08001850b23e100440807295008738800a080275301043480980a8fd405680803ca7003e6480e4082dc550000548038a2cc94000a755898003c0478800014c86228007857dc18026e0801273326d9c80bc5ab51c001e080227f00f6f88118111f18000c965370000205b364002e0801ecb02ccd08006b8f884003254bbc0001e0d4d5c0024cdb89c0030084047d0005e48004,
  0x2c454005a08026050037f880320807f15000ecc805e03d93801c408001e74847c0824c0801c3301b09880340800ceb00ce40805c080008b02de18809c08000f1080079d010671001603ae6c000c19542c0150080112d002d248006c40320006c08003e531dc288456063ec4002a08021af005a18800805469800160ca284002c396a94001001b78c000e50fa3800600809fc10003b8800408b0fe1000030803808128a50023808054087bc800341af1300026366ff401c81574d400460d1c8800620800a31769a8c80b2080014b0113a081264751dc02585d8f34005603bd0800540808e510128308042080025708006f7006c3500fc0ea5bc02da08017b90c3720803201ce5c000c08006d33d78dc8030081c9d30003bc806a08002570068d0801e277fec00360803fcd001f388006b1246c005a03f018005c080091d004150804608002dd3d467c802a,
  0x5bfb80001c08018e5001c08800c0800db7060630803ea75c6400a2281d70004212514c01ea081526500223880aa0809c3500da5c803c08034bb04aca4800c080b7f5001f64804608004191cd4d8800c0816c8b0007b0801e01d8d400060800e1d50368880d20800e870330cc807a0399b0002408007cf8afff880cc0802ea5000c5080705894d001dc07aff80106373404014cb90944001e026068003c158c600046080085d00f24c80126b4b70002408003ad01e64880560818d7500009480ea6999f80232080044303fad481da0803b45012f90804408018fd001fa880c4081a62f000240802a085e13300003c800208007cd069b38800c062bf0003008072f50004708010080011508001b70156f100185c9fa0019208012230a560c817007c10c011e0efee0007a0d17f400f07766a4002808013bb03375c800e0801ec5127a2080040802ce10034988074106450000a,
  0x8003a94e3d1080120800d13207a7c800408011470adba4802a03891000c80805df10195208022080146f1155b48038080f44500037c808266d90800080800ceb0f617880420800647004cac80dc13109404e609347bb000030800808002ab00a780801e0802417000dac8012080dd350003e0801608026d5014eec805c16d42c004c0843c87000414804808000c1025d64805a05c760002608017e10b1104802a0620c0006c17e4d8024a080e8bd00080481b2080334102249080481cf160001646776c001a08000b3081a00801808009ef101390800a081994b000a5c800608086390001b0801e087a0bf000114800e08005ad009d28804e08028bb0013c48048088599d0000c4803c0db634004672b86800029d5064003603435802e07575480222080011b03fa5c802a0abde000329a13bc005a01c208001e089a55900001c800c0805d0b004c8480040956c4007e1ef5100038,
  0x3ec0c00180802f29007114804e08085090005008018022ed000d60812cf10002ac80aa0979eff00001080060800d1f02720c8010080100316a72480300800ceb0042b4806026f6dc003208009f50020e0816619c35c02d26a3210000608007ed0172dc803c08037ab04c7d4801c19dc4c005408064f101311c80980800e5718c494810c0e8c5c004208000ad08000c727618100e6233dd4007e04e268014a08044090054ac804c0800b2d0024cc8120080086906315c801a64a2b8000ac1f79400088f5a4400105a180c00320802e0d000650807225b5ec002a386a380060080078d09cab880161327bc0048080139f031c14803608070a50015f082a820230001600819c0036e143af4004c0800b03027b1c801ac6ff9800280803a87000ca8800e08018b900090480246c4b5c007c38b85400140807939001dbc80b84ec96c00a21c82700050,
  0x8006ad002af08024040848001a01f9fc009408042dd01ae5c80da080047f04e68880d29afa24000c08003719c57048058080004708001c10645b5006cc968ac010449f03c001608005ab654f00803e01fb74003c0802fcf006f5c802a0803b2d0151b88544080079f048ed08002080042500972480280aebf400300c6f3c001208000e5080010d04567900020800d2b0111f480580969240018398c34001208062fb00033083980815a57000520801c9f2b0800320800397072a4c801c95aa14003c2ddd34002cd7080400100802e790932f48014080025f08004b1006afd009a0812d9d000900803022f1a0000c03fdf800485910d8001a0809b1700222480300808fb700176c80663d47580058bcffb8002c357a100010041df000200271f0002808000df018ba080120c4e9c00ae0800e1700d26080060800edb00fffc845c2881bc004a0800455057668801e,
  0x80076d00419480360863400038b10910007c0800bf5004fc8802a08002590165e4800208021af011f00800c080023b00c2f8803a08034e101a64c801e080291100acc880a2094d64023459c244000608013bb1bd68086fe08006ad2da6fc8018080c6a9000214801e76ca980052080b0bf0008348002081095d00013080c432cfb8000c0800503034e90800c08d2afd00001880140800fa304d4b080480b17000060aeac40000c0208a8001601bec4003c2ed214001a0808acb00edd0804604cfa4000c447fe40032080097700222880100814999000318804a081133900022c80107d784c001a2dd1c0002e0823a2f0004ec80140803aeb0015a4800c0806f85001574800c080e4d300010c80c6080184d000d0080fc080073700789880460802b4f002de4845c09ed54026c125cb40016080006107a7c08012080014b1ef38480260800dc90082308006141cc400300abcf4000a,
  0x80618b010548800c080018501d970805cb81038006c080001d080009d6b9e01003008000a7020960800c0801ca5007378800408002810184808054080279b02197880200936df5000028807201b53c000a0800b93005ca080788d057000060801aad03a1c480b601c328007829742800ba0b869c004608001a300ece8807a0801a05037ec48012080d21f003410803c0803c9701b65880060820c4500142c801c0608f40062088108f000050803c08003353b922880120801ff30f35548006085f6c3000238805a283604008a080a4ff0001c08006084043b00004480420832459000710806a088d96d00003c803e08000b308000e50321a140245c57c80042086cd4900007c82a6223898021a08011c301091482a84ad2ec01d418fc44001004a70c001202e728002008009070049b8803a028134001a47a7f000482a422000460800e572dce04804808000ef3f3a5c800208011a5086e40800608019150086ec8004,
  0x64bc4009008005d53c2464804c0c06b4000e073fd0002e08017f50b6acc807211fa90000c11e518003c0803f91005be0806207bcac003408074b9001b6c807266d89000245ad09800180802681018be880aa0800c0707f46c80641d523c01800803af300045c852414b72c0046048ee8002c0801051003950800c574a18003c080027706f400800a02d21c0002080044f6546e880460801639002e44807e04b4e0007408011150177e880b2080165500357c8002069110002e0809cfd001cd4803c08000d367a82c801e02a300015e08003ad08004fd007e2d007c0800fe900a47c80da08447e3000098804c08006f1a1df0080206cdcc0001c080430f0183d88014080047f00f8e0804c149e080074789920001808001fd08003f5019f7100280801f750a0fe08012080136731326c801a777c3800104b03d800600879735000168805a080aa5d005eec816808004819d362c84fe,
  0x8554e10001cc803c08318eb00008c8052080283d00ccf0810a62407c006608007378ac23080281ed02000840b9e98000608016f7002e8c80b60801723031a6081cc01b91804aa0800527006b4c81c20800377013a70802609f584001e9a55f8000a7815240026080010705dcc8800c047530007e08075eb00027480a20a64f0005808012df02d9008078080004f13c6b080180490e0000c0800047080015ba083a90026080061f003c44800c1694e4001c0800c0b00e1248014835034000c0802afb00d2ac801e16c990001e080059f006a84800408003f132b9ec805608001251fdfc0803a080150b3328748044080051b00a56480720800161019a60800614cfbc004e0802fb30006c8804856de48003c080109d000d7086ba0666640120080033b08003b900aa150018928ffc003a08003b30051788012080077393af44802a08001c100f6608062083159100062c802a97efe8003c08056170003b08066,
  0x8001610502f88098135e7800a008000f1213cd8804218609c003e11e798002a080cedd00064c802a08061cd01390080600cd640009a080052fa4555480180828459000d748110db946c00760802bfd0047d080fc02aeb80020dc9d3800520800cc70422dc80140801387000e6c802e7901d000a20800a810018fc800852cd440046080026b00e79081344b7b08017408002b30733c0816235206c006a1000013aad4f880300806ff500040880320322c400100801bd70074ac801208006a1006960808002ed600048080001d08657083cc08087c5000548802408005c923d890803c02da28001c080049d0058808054080022d08008ad00715901740d99b0004e0c75cc00de73e228000e0800a7b38cd6480640961c3900000c800c08010e723bd4c802601beb00010080108700621080360800b2d02837480020800c950dbc4080a808008f90b15908046050cac0042283c20001a,
  0x80003b080042d040b01005c36f6f80024080003522a20080340800955007ff880140a4ab0001207339c004808015c1001edc802a08017cb00b5a8805a067bac0094852b7c015e0800371004f1080480805b4b00b0c0803a080007f04dcc48062080135d00159880900800679d940c88012081d6c012c19468c0108080129700659c80180819fab001744816c0801a510925748066056e98001e0a12a400502dc1240076130bc00098057010000408006d344b27880de233c6400aa1f03d802204ae968019e0800b1104a0ac80483604d4005a14fc5800120803ae502b98c809c0439bc01400800617015b1480540803c1f001abc805a039e8000160801f91129d148018080de19000d2c80140692b400ba16a968000a36c57c0068080763f000acc804e90671800be08007099ec10c84760674e000120807c4900038c8060080902300de8c8052,
  0x80179501985480b4080c6cb001494801e080028308002e701d95900020800095080059503c42500580808e51001dac80060803707046998800608002594fd3dc80a863f24c00180803afd0180cc8044092707f0000148016075108000c080014b080015b0147f10096078cb4004e6be6c800e408004ff03a7a0805a083d9c001289bfc800f6a38684005408423a90004448002080217d0f2b708004095d18001405cd4000461b9894002c0800101080013d029955004803b204003a08e75800060869ae500006c802c0813edd0002fc803c080122b0cd91c801e08013df017a40801e05d9c40022070140000c062928006808003c70057c880dc080157f1f06e0882e080db73006714803e080ac1b000bd8801008027950072d8805408001d3015a80801a0829cf500017c8022080485b001cc8800e0807f19002aec800646a7e0001e081c6db00168480100800125090e3480021dac8000580800151310dd0801208003770236948156,
  0x8005fb073b9c808401a754008608001914bc538800c026b60015608005b300400480100a7885b00000c803e08028210094e8807202a914001c01c13400121800011404fe8802608019ed082aec80040803a1f01005c800c09558c0026060ee000100828a110005408018243b1000a2080088322e06c8014080064d015d0c8136081efcb0001c880ba083af2d00012c807a3e3a7000120cf3dc00940860b8d00009c803c080035b770b4480920802dc500128883281352e8000233862c002408011f50017fc803a028e48005408000490800557050f7100023ced5c0036077fc0009a080565f0004448006080079f006300806008002c503b940800808017bf002110809c0801fe70008f88042104c3c0054082a5b3000c64800a0eeb78004a082225f000b9c83cc127144000408000a7082d6480980802ff900f9c4802a080013700bc00800a080100339540c80060800e7d0047a08036156fb40024,
  0x8003590058bc801459ee7c001008048e500563480cc02a81c001403aae4001808012b31252fc80480808b5d00c2a4802408004b102194480ee1c28b8005657c7ac001e01e610005808015830f4aa08024030a08003208021f500730c800c080c5410019dc801c7375a4005608c241f000088804c080921500c120804408034d3000628802e3290dc00900a185c004898b1c4010402f56c01441891e4046e0399a0002e09eb80d00000c80600ca5e4003ea6bbf8010e080a97f00691c807008138ef000d7480420800b11035fe880fe01a5940010dae6d4000e0801a05003410800a24263400540842ab100008480200800829006874800a080014b1e61808062082835d00027480408b0d7c003e0800727829dc080040803feb022698803c08000e5028bc0802a08161050000b480364ecd80011c0801f1b004658821408006cd003a20839208003010064348058,
  0x1013500030080020900c7d0802e83f0940014044c740022038cb800140800fb5001ac0808e0800049064dac8072029ac0003c01b258005408002e32c11208068082b70001008002c501641080c21b4aec0184080bc3b00495c816a0a33300088080000d08001611245c100140800da3003f2880040800c7320bfb0803008000e9151ad0806608634130000cc80426a4b2000b010bb80040c043ff8000e01a03c00060751c00058080385f034dd08032080017b13853c818a0433680008d6eef80072daefb4006408029ab008634807404009c01ec08012b502dd7c801208037a906501880040803f0b04d3108230164a50000a0810e1700090c800e0837e7d0007a08018b899f0003405f83800120e3d8400060814083000198801e08010790034d480d20801a03011598800e0804a5700548c801cb20a3400500800827003d7c80b8080095f004e548798,
  0xb9b3000540ca9e800886771a801d4083f86f0001b0825e0801e4d00249c8020080399b007d3c803a028f80001a3f75940030080c5a10010dc804c35d0e400360269e80062080033b009b14842c088636b00001c8090ad8fdc002a209318005a0809ea1000d24800a08002b30154b0806c136b48004e02e464006c0befa4003c229adc001ecaf6b0001a05f66c007e0217a000dc0800233183a08803608006a3002b4480785d828c00080894b3700002c808208054130004c8828818a5d800180800dfd0010f8806819a88800460803bad002b74807a082c3cf000848800408817fd00012080b0081228f000140802208003590af25480aa1b912800400800dab2a41e88054080030514e980823602601400ae0b7f28015a080457d03d1f4800e08005fb12a3788016080079d00897c808c082d139000754801e08065c500b198830c2b3c900060,
  0x8c83c3000024803e0800199017bd880ea0800e8f00f73480d008006176940bc8326b536e80048d1d41800280800d2d0ff7f880960d389c00122bdb9800722e323c00380800f531b13948016080006b02938880ea0c91a403bc0800f43026ffc8052154c380006081f3b1000414800e62e550000603c1c400424d72c0002e08011e7117dbc8008044e340022080018d428bb0803203214400420803a5106f698802a0ac6fc00703198240116081374d001108801e0801565030fac80a008012410043bc83e66000002d2277ac0a0c4b5400002061d14000a080443f001068800c088cb2b000030804808000e5012600815208005d119ed3c80e20802cad005c2880ea080494500039c816a034430007201d864001e16d5d0004008028490061b08002093aa4f00002c81480800d8b03a6a48030080502902c22c801e08051d300e6a0802cc8fa380012080881b00244c802a,
  0x7fc8c001e089316d0000608060080074f03a92080180800167018210801408ee1b1000068802408000a7022840809a0802519096bdc846e0801445138810806c080b2fd003f4882a6020a84009c08014bd0b559c80fe080263f00c838800c04f4c000127f3984009c077fe400223ac620000227b29400040803c7100c4748008374a2c002e08e93800240802e25004da080085f8e10000c0802a6d00b1b8801e08021b506044c804e082f3a70001a080120365ec00400855f2b0003248152082ffe30000588462082623900013480040708fc00980800b11004f9c807c080059f055ddc8206028b3800100805cd1028068811a194e5c003e0843f310000e8801023ab58000c08024170bc07080082d7100001016176000180c2670006008280c70009308096b7e2a4008605be9800840800d81006310801e0809ba7002774804e06d5f800600cd9280022,
  0x802327082124801c08008db070d4c801a2e69a0000a080151f001044802406ae5400600800515010be4806208002c565e2408114080e42b000148805a083a1570001648292d9b540001408a0f80010036348000e949ebc010c080032900c9cc800c080f8350002348024080138101f7c48006080096ba5af08802c0800a97308c8080840802b330010188118d8a9c8044009f1880088037d5800b40800dbd0d563080e4082dd330001f88014bc9ae00012081b09d0008d4804e08004d5022ca0800c0801b4f0031d8803a08020a105febc800e08011fb1ff6e8804c08004cf0062a0808c0819d21001d088070080044f006798802608073ab0002cc80f404b50400d80806cb3004cec800e08067ab0017c8801e0801fe1003adc80ba097dc8007016492801109e59e8010605c004008601b86000880801ae3001e9080ec466c480018080006503f628804e08093e500034c8030080f68900017c8058,
  0x80004f086ff480300ca56c000e0800833007ca080d09b88c0003ec51e0c003a080033b0184508078776e20000c080010f080045d012f19009c08010fd001b308008035680004c0800d6902e878801e080118101ee7c802c08017ff002b7c8010080048101218c808606377800ae0803f3b00073c8178080026908003a100a5cd019208050ed01de98837201ba2c007414aa040010138744002608005510ad080806408001f70152888032080fc5900462480e20800751218a30805c08000b31448f8820a0804d8d000ff480160806f8f0004c8801a027e5c001608003e500bd788056081846f00076480104c4c4c003075f444001a1e5558005e080044f0038c480121b76c8002612b02c000c0800493003aac80160486a8015606ca2c002c114f1c011e9205c80044158f2004ea086d75f00012c802608015b506b9808036055b8c000a1e4200005c410cc8001e,
  0x23134001801b73c0082080052958f68080060803929068a0c8036084b59f000138809c080002b0a8a508036081870d0019bc806c080094300dd7c826c08080e10067fc80301e9ea4009a0806863010560803e076e7c00287915a4004420e384001c080033b008c64800c081d9530008f4800808053e90150a480342be54c001e080bbcf006be8809c08022630198f0831a0800b1b0538ac80d0080c881000744815e08052930028008040080933d00a080803001c260003859d590008229a30c00a20800eef048918805016a0080046080281b000654800c62562c001e13fc0800b603842c004e08012df0813a08028080001f0b82f08008529b80014a03f8a4003408002ef0800757005fad00ba10000a748c4508098080004319ee20801e0801a870030ac8018081b331000544803c0800a390e794c82d00804d270012c4815c47ecc4000a08d2d0002a080009506f8ac8012395868001e,
  0x80079d0035dc81040800a93d63bdc80dc0843c630002c480e0084fbb500028c801608024fb09b580800608002391443e4802a0804efb000360804804b7b000a8080425500084081e60802e0d06c4d4802a080001f080003b0754e100180801cc9001710804a0724dc000403d104002408cc4c000208005814228b88048910af8003c55760000120801ff3019a8c804807766c001c080062b107bec818608002a105a438804a1cad94005a08003590ff5c0839619dbb400fc3c9a840012082b57d000068808a053624026aa6d090000a01aae400380df4840010080f5f900029480720810c69003eb88042d5258c002a0803071017df080120801e6d078744804e53a990000c0333d8008408000890800107070471009c08000950d2eb8809c088ce000260800a971777b480823ddaf000e405e30800e008079ab007ad880d20c1d34700000483ac0929a3300002480080950e7100002c8024,
  0x3cc10000c08053ef000f58801c0800bf5020640804e08001f3007ddc800e1df2780006080059300d35480b80806d390002dc8158175504027009142d700001c803a081e58f00007880020800f2900187c8034080b48b0017f480560800a7f00659080580805dd7019740803c79a988003c08013070ebad0807e08005cb003f54811c08009e3004e6480d8080062b7112ec801808058150003dc827c0ce71c00ee374f2800062c19540018080046308004a9003c0d00060802f0b0ab8a080240eabb800422b3914028a1000089036740808e08003d7475cbc80060801271001ff8807203743400a808001df08003c70138e5010e0801ca30052f8804e0808af50001bc8024025c5c001a1ba2b0000c0800409005908802a08058a9004a0c801c0812b6b00063c801a01e3880006a36bf400220e4b5800681b434800e40800c73001bd080ae08004c7054b9c803c08021e9027eec81bcb4160c020a0604f000b2,
  0xea648018608002ab00f48c823a08008210499388006080028110d13c80020800c2f033b38808810000490725e8810808018550212e8808a52b804008608001af023558809a080285d00f4d4800c0847f930003fc800815a2bc0006501bf0006c29c758001c0c26a000aa06098c005e080529d003e10802c0800e870024888028092430d00001880380801ead00281880060801ea101232c80160800089080018d062dc100bc08298801080801bd1003a788024063a1002280800a1302822081740800dff3167c8809a4f3d4c005a0cfab002341ea9c800840801247052fe080e0054e600004080adf5001188809e0800cb301e884804e0b4940001e086eab50000d480160800c311f71d8803e054a94000a08000bf08548880120801e17004a4c808a08000491a5110803e080024b01282c807008045bb00480c80a803b75404220800fbb00c32080c00801ddb0c68e0803a0c92f400060810e710001208008,
  0x834a8007e02df54001a03e2d8007081e298001e0a656c005002354c001c080048b00f8ac800e08007553e6938804e024bb4003a0800679018a38802a0f3bac0008080636700204480d045af8c007208000ad080011908841100f008000e30233d08026b16f34005808159c10000e4861413ca0c0042082a6d700011880580fa608000627b0940062080010f0476c8802e0816a510002f48006080244d001380803c09b3fd3000018803201ced4009608038dd0235e8809adb272400aa0800fad00b0b0805e096a8f70000248002384590007e080070940831480120802429000950805e0800c91061794800c08f282b00002480080ddadc0060354cbc008808003b900843c801e080074b052c20800802b5d000060800cb5001dcc80480802eb100206c813e0801f67014c48801002a5b80012081c8f50018fc80780800aed00246c802a04eab0001408008f50083388370,
  0x6d928400b008000fb08002ab0461d500307ad68c004e080085d00caa88214080031d080045d007d1103800801d63003770800a8717c4043209f4c2700001880020802f51000fa4805e0805bc9000e58802405a090007e081016b00021c800c0802ce901f14c80261b73d0000c031198006a0a6953900000c800e0865c77000128803408033ad06fba080140a7694f000008803c08003fbce0f00802e080042d33d074811c0adc240022024d98007e08019c703884480e00800d030067dc80540e6e7c004808032990436e4801208002ab0a81f08010080006d093db0801402a1b80136080061708f604806801b94401240800c0b1d2ac4805603c89800ae5cb8dc01fe080043f1691c084926e6c9c00460800107080013318573100120833acd00078c802608001750416e0803008000ad08002d70383c1000c9e02280096069b54005e081d4170000c08018142470001e6fb604004801c1c400260800053080023b02d3c90028,
  0x1776f800300ac6e800641395c000a40805083019358803a158cdc010408002d702b894812c081cd6f0000a481500802275006df4839c01a60c00061c1fc0001608075a1002b5c801229d39000f6ca364400063da298005c0801229003c40801c080044301c54880500807f430008488004080008908000b53173a10018080069d006b1080380804eb50397c081ea0804f6701fd64810a082603b0001b88004086781900003080060804faf01ff2c8066080083f0020b88008080001708002a509a8f9005e035b2c004a09435e10000388006080234508f54c80a6023dc000720810007000eac822e04fc80045e1ac6ec002a3c4df0002a0802acd00ecbc80903454c40022080002f0800097070cc9003803a898002206276c00a806afa4005a0802a6500a500803008000d308000f1664621000c0802831028cf8800e08058ab0089b4800a0812c710000d8800e0805ed90024ac801e0b12000016d2f03c0030,
  0x8000d3091294808e08005f300c2a08146083c9fd0000bc811808004070e564480188ae91c002608005db041fc880f00854ea50001188012081e053001a0c80a008319db0002c4800e08001d302337880340801b7f000ea0801a080007f22f8bc801e084146d00005080180856371000080801208af04002a57903800f43d27e003cc09de1800140800883022f60801847341000060802d890ae844806615de88008e5846c4000e0351e00006083470500005c804208a4693000050804e0801567001cc480040801693000e7c80805d4a44000a0800d810049988078080096b0721c882be142e0c01dc0800fd12afc44814e116b6800500333b800280afe78003008011c300f52880260d84fc006a080144506f7088092146cfc001c01bf240020080305b00053c803c0810111000a6480660807063001d688006080b91d0020d480340810c79003264800e083eabb000058800a13893c009e,
  0x893509000044801008001a503aee480120a0c50005c08074b70003e880dc080d29d000d20805a08038dd078bf48012097962d000018804201be34000609c4c80012020ebc00720800edb0079b080243198d8016a74dcf4002203939000262b91e4006a08001c90c4bf080060800b9b0c054c800603d338000c080001f08004e10f3d8100660c249c003248ca70010c08024191279f881ec08001e700ace080e685216c00ea0817a4f0005c082583f4810000c08002b34cb8c880160401ac003c01eb34002a080001d8f640080e008008f50040c081145104d8002e206bec00440800e4004608670990001c8802008000df032078801608031730072b4804208001010571088158bdd078002808059b3000768803e0802c09002cb48022c21f48003e080127309aaec80b80a4c1c009c08001070a3854807a0278e0003a08011fb1a499c82e808037f1006b6480b0,
  0x8f383900003084da96dd0400b433a4640014080c8b700274c800402e92c00b408011a7001c44808c18bf8400724f9d60003c06c7d8000c115c100036080607900119c803c08039bf00b3cc803ac6787801e66a12140042081c70b0004f8803802de38006608013ff0456d4802a02ade8001e080587b00ba74801e15e420004e082b4690001dc803a5293b00018080100f48af20803008032b3000600802a080132701c014800e08e34bb000010805e0800f4f0be164801a08001df01d5a0805414dfc80078028798005a424d7400600813caf0003dc83c00fae1c00be6cbd18017c080013301e3e08090081e407000080800a080586f000594801e0801f6701b2d0802008008bd7b931080ba081d5910004c4816c08030d1047124809e0801b6b022af8805808105830055c8803608017e100c6248056082af010000a080d00801bd709b1008018085664d0000308012080de77000744802c,
  0x8026690006f48036c5dc5000180800347011aa0802208004cf003564801408025ab000ee4805a04eec0000c4f04d800043eee6000365bdd3c007e08047b10044888006080c9410093cc80320840b250000e88010080032b024f18804a0bc402700000480400265bc02ca08044a501fc8080780800a39008cd0804e376c5c00260b9b28000a0801d35026e14802c1187540058a33a04003e03c110001c05665800020804d6b01618c803008547ff000334805408013eb3049c4809c080163300e45c83ca02fd00001808066e30008d080861f6c34003685be08002440345000400a7eb0004208006c52fa00c808608024f50029008048080c2d5000250802408061870007a88066080d83700023c80d00803bc300fce482105762340032085909b0000b8805a0800287188a4c8024080035b030e84805e0822bd9000480801e0800af100348c80020206c000220634440036,
  0x801a2d00ab5c81740804dd7001d74808e084c7b900019880620800133a0dffc80044df754003c080982900156c80900805f99027cb4802a0806b390004b080480a896001dc0801cb501e8a8801e53fadc004c1492d400180eb8b4003c080020b11627480420800095080009d35e3f900180800c2f0088c880020800a670030ac8018080394d0261a4801e08158b10015288022428e2c0018080010f080025107fe8500ce080033b0059c880dc1e048000380806bff003830802808001f7021e40801813c8f001bc08001b708001eb063f7901fa2f40bc00e20800335154c2080aac88144000a14b3c8003205acc4004e080052fa642d8803401adf000060527c4000208009eb01c880801008038990125a080a40252e80024a925b004000800419a507b0802a0a464c009042674400360800b6f020910801a08011d722617480060801d2301433080b2080a2290043ec856c08004fd00409c800c080058107724c8030,
  0x3ffabc000c362acc000c03303c009e01f220016c53d7c800a408014e70038808096080139d000c8c800685cf480018b73e4800360806475003e9c802e08000b5066330803208334d30000bc801809c2ec0034080181301121480122e5e70003c37f63800e60805111008edc801c0802f6f01a16c802602952800488c750802f80b4708007a104da4002e08000fb01a2f8801a13447400949112ec05480803dcf04dcfc802493574c000c080030100b4ac801689a420001a01a89c001e081507f000eb0802813e66000721e8904008089dd54000a08014bd005958805022fa780016080443f000534820c702bcc000608dd6810000688006081dfc3000eec805808031c30134c48060396a8c000e0587e0005210000ef0339b48048a07a24001e0801cb702f01081402351f000de02f8540324,
  0x16aeb0001e2b5c540048080501b00e7fc804208254f50003c0809024e76000f805f0b0000a30102c0044091c94002208011a5001ad080cc04c2d8002410002cf014a90804e4c26b400120825c2d0002d080205c3710000c18a918007216b334000a080080f00eca0807408f6f8300003880880895080084089cb1d000060801210c3a40050174db40040080c14500050480c80801fbb05050c82400807ba100044c8426080cd31001dc08058be0b90001801c0e00074bd24280022080878f00d2248018080055704481480142bb8a4007008075f501b1d4800c19b1a40024087410b00009c806e080060d005d40800a07674c001a0800cb50049d8802208004c1080062b002f05002c080681101a00c80780801e2f0012c480240e107c00520804945000f008078195e10027e081af8d0003048250080042708936482be0809ab700b8f880da75178c001c,
  0x800313920ed48018085a5470002ac82f60582c80102da9d4c000c34509400180574fc0474080a2f7007c6c80420803f3b0522b080481a2a00001603183c008601f178000a08835a3000054800c082222500047480ae080026ba76c408060543a80004410701800280800b3f006d08802c080091d01eb50801cd57fc8003e13210400160a1af0000648a404006606a5d800842c9cd00042080694300297c80206cc10c002e06fe10000c0831d6500016880842cc910005c156d880010027678003008007ed0064f8801e0de72c00540cc9b4007497ff9c0126157900001e0948dc03722bffa0044a24e87c003001acfc00e8028344000201dc38000609273130000148004235c2c003803dff4004608c2f800962f4aa4004e080010d0453c08018,
  0xd7fd8003606427400582b677c004802514c002a01efa8004a13dccc00420459b0002208000c708006a101716d013208026cb002ef8806204de9400e4080440900724c80de2348c0002e080114701d46c802a0800595a1abd080660806ff500359480060800017161e9880660219e400182455bc073a0813fed000428801e08064c90163ac800431362c00141a0c9c003c08004d579f01c800a0833a250001b0800607dc4c00327c2ca00094080d5970054488026886e04003c13fccc008208000c711b2f08018c381c001700810a8f0041e08058080ea11000690802a2e7e14003e080dded0044e080900800c91341b40804614775c0128463b94005803e1540012080040f1373108044080042d13b0588034080005308000c503552100960486fc00ae080036d0f2dd8809c08004eb006ae0806e080c7570084bc801208009fd16dfe08036080123118724c8088,
  0x803e6303b38c81660802263000eb8808c08018370177408006080611b002f3c80180801e9515529480126490600072080018d0120ec801808000fb0881b48052080028d0093a88014080064911468080b4c180b8007608006bb4fb1ec8144088ac400020805e0702036080426beaa4004e08092a10012808046347f340084080016f03591c8122050ac8005a4bcfbc01da080307102534080220801d9502121c81440e8d7c0006080592100db48807208211c00b6080071f06206881fe080d3750046cc80880800de5010eb480140802807001a548016396378005a03a9ec001a0808c9900139080280800119080019901bd81004a11cdac00340800c9101bb1c8024080062b14fc9480bc01ad640046092e6a500001880420800fb300daf4800803a3240052080006b044a0080726cabe4002a0802597000d98801207517400420801a170008a0811c08004bd0033e881926f520c012008053ab0032a4801e,
  0x4258c00727e43600006cdd9ec008208001eb0075f0802a0801625124fbc80120f4fc8001408035c3002dd0800408068710089e8807e080860f000aec80ce08271b7000130805e24f3b400b47a813400840c43ec000e080d04b001178809a01f5fc009804566403520801d3f02f94080183636f0008c145dd800820800bcb019344800e08006170030c880040858735000210800608885c5000024803e0800d2d472d6880900800061039bd880220234fc002008307bd00017c808e080471700a128805a6ad604003e05193800040fa950007eacbeac00060800cb51421e880b4080277f04e660802608006230045dc800608033fd000448801e081d4f1000214807e587ff000043a2d68004208000958fb70480ea139fb00096d2a40401ca01bf7000fc0a2cb800d612b33401b008086d10003fc80843a38b4003c1000013080004754ee8d01c4,
  0x80010d08004c101cd71005a080073700240c80427628b800322909cc005478f544002e08007d321e6d0801e080d427004be4803c0917fad000024811408016e105b0a481580808f8d010204809035192c005a99455001800a38d00198080e2ff00014081c608087c70002c480060820aa9000168804808000df0c43988006080031d0399e4817c03991400280809e5f00264c8048080082901d844806805d4c401080e0c3c001808007730411ac808208008830094e0801e1ecffc014c081669f0009f4802e08006bb29a9f0800c029538004208491450001bc80060813ccd0020e88050085c9b700003881361d72940012080dfab0009188026096b03b0000148066080017b066200803c08024a1000728800a09f78c02ba080026900dc00800a08003f1031524804808044bd000714815e0926d81000020813e080042519256c81388e424c010c3c13740036080214f08f8b08044080fdc9004a988046080064109734480ec,
  0x70b4440020030f1c001208001150b6620801c08a166f0000a880c294e61c00e80805d310016d48024507c9c000c08006bb3bdf248056080089b002b8882b808009fd00fd5883a2080009504b1e48046080030113b8288024028c8000141d5c18002a0800a3d0824e4804801c2ec009c059eac0004080197905e9bc80ea08003e500ada0803c080187f0053288042080060d021ccc80b003b18c000a0801aff013a10807808007eb018600804e82cb54001e0801ba7001c38804a5c43940166080025f919998808c080050902f5d080e8081794d00012085e4080181d0069c8802a05c4bc000a100a10007e0800ae50174fc801a1a4680001c01a6e800300800493065bf88032080025701dac4804e73e688002a08059e900b7ac80360248f8003c01eb30004208012d12f3b7c80180804b6d00917c801c0459cc000c0801433367bb480085e8a3400cab8beb800cc,
  0x8036e900105c841c080246b03887c84720800b650062588026090aa550000148016080146b02d450804408cc11300002880fa0801b0500abcc801e0818a43000f7880140800a6300c8508004080010107f6f8802c081f633000a70802e0800ceb03f8c480860804db10003b88054797440002808030d10021908002080134f002c84802806225c002c31c68400840bbfe40040bd708c005008287290006c4801073a58c0008080b9ef0011cc808208067c100097880ea081541f00162c838a02118005960800fa7020524807802023c002223aae0002a22179c00080c8164003c0cc2311000004801cce34fc00262c0cc0000c0801d7500188880400c15d8001808007db0924d8800e07b92c000c080079f1ff4a480122c68a0003c01d4380006c8ae8c002e08005c9011c408042cbd8c400120906615000018809c0800fa3001e6080362296bc00c20383f00076,
  0x67f908005a8f4d14002c045d0c0012032f080070080149f281bc8800814a59803cc08046c90030a0803604b784009a2c8a400038081f5e9000c708016b46aa4001208000a715fc00807e0bcdb40006080690d020418806c08013813f5b20807e0800fef169bb4807405f1a400a008083ff002a6c801e1000005c395408014082663b000b68803608037f3000644800608338f90000a0801e71fa5c006608008bd6ee0b881ae0800a63019fec816408000a70905bc841208000f106a950805c09ac4800c408002832d4cb0804808000bf371400800c152ad80048081945700112880180819c81001ff880180716b8001408010fd003d30801e01c27400065ab378001e08000ef0aa0448042080092f00f0f880420606940018091cb4001e0800c910cd68880220800d7901f4ac80540c2a84000807f88c000a0800c11265cc8806204cdb4012c07e3ac0004,
  0x12d4d0000c08001cd0182b8803c057120018604223401bc03269401043110fc01c6040398027008002410d5df8801a13984c0066080b8210017988012083ae110003a4802a08096d3003a7080460800bf569729c80120800029080025f0a6081007e1118dc01260db4f8006808004a9018ab8800c08002cf0f3f10809c031768000408004e169b43080380803a67072ce08016498a5c00c0080021d1c90ec801a0800a1310b9408430099c60001a0d727c00420800049080006b06def90004918ea0006e081f0690008cc8046756288003216e4ac001008042b5003dbc806281ba100316080020b1baac480da080055d0309d0801c080422900e028805a080028d96d6a481283cb404004e080e28000a0800b8d468d14801202df000014237aa80004725a90000e080a7fb00a844800a080037144592080960806887000a5c80d40800c5b6d49bc82cad7e7480010,
  0x8045af03b688800c07203000a40fcde801c810c6b8009a14f7cc021e0ad09800640801b6510dc4080300800a6303e22080ce08016130058b481960ab3d80152352f34006a0802fe7028fe08074080026908002bd009179003c0800ae710b440807608019db01c824802c02170400160871545000090806c0800ceb8f8e18803c02d600002a02997c004419d27c00780801fa5001034804808069b50003648132080463304a24081f20858bc04500886540034080158f29397c808a080065302484080020800665042074803a1fa4d8001e1bfc3c0044080060d7aa814804e01b998001e434bf400480812fa30024a480280800cb3007fbc802a08511bd000048800609fd2df00000c80d4023bf400300861e070000448112081cd8300024080446018c800280802a55001248800c08001af014970801a3bcd7c001616b930002a272a3c005c33817c009a,
  0x8030c7067a388048080c9890008d88022b16594002c0806629005684800c1976b40030086009100022480e2030300000e08052ff0003dc805801c14c000e04e5c800041d15d00002b7028c00180e70bc006008007f733494c809aac201800140800cb900a6c0804e3fe96c00c608026c3034c8880360806011002c5c80220bdf4800b40805f3b000a808138080058f02193080624f3c64000c080006708003e50bde85000c06729400062e30f000160d4f94019a0801b830018b080dc8842f8009808077b9006038801005fb08009208023dd000764805e0b0fe8009c081d6db00033081042f5c2800e233084c00c006234c00ba084f86100015080c8081d57500034080a008004eb43ef0081648c5ef800360800565035fbc80d2080007108001c9068af900180bead8006c0800fb539b3e0807c0681180014d84400005801eed000b4,
  0x3b938004c08000c508001bb0bb531000c08096ef00031880441d213000661928ec006008009e30681d4801008002f90052ec8024106fbc002a89f838001201d0c4002608000e905150880b8039ca8030c080933b000b7080e408002ef06fc4880e408003a969954081f40884e15000038800c060a400036080a3fd000ff48022080abfd0055b0800c080032b140898802008196b100036880b208000bf056a5480801585040018080f7eb003a64805802619c0044080038f00716c800a08024d901ed38801e02acb40068080e611000bbc801c04c91400c6081ebe1000858805c080170f079450803608017f50290fc803c0cf19400184030f400cc0965d400de08072250103b88418080003d06be0880f0080064125d26882a65714940054080075500cb9480500806731003b0c80402789ac0002460dc00004838c98006c5477a0006c04b25800e008007d30025e88030,
  0x9619d100001c81260801945147d30808a0801e17022bdc81a8081977500014481d008028750018a4801e080128f009a3080400ac830000608079730018b48090030774002635ab38001c816360001804f050004808189ef0006608030080d6c30006c080666bc7b4003008072f500d53c80080800a6f03a9e480222ace40001203d854001e0800a810025e080600800d810373e0805a080a63d0015e480020800949878548801c06aad0002c0805d5b014f08815c082f0f50006e0821408005a7c04a288140026f18002408017d50025f0825e08005d5045a34820408177c00120803e8702b438802826524800180806037008b6880b60b098400540804283000ed480040458040012080067f00dae880620805a950093dc8010092b81b00000c800608000ad01c368801e08000d30350348048078b64005c84fab402103201dc006a080015b0cb46080ba0802d43000edc800e0c0eb00024,
  0x710f8c004e03772000060b86fc02aa06504003b40803a2b0213a88060080b657000f18801a043f6c003634a978003a3b2cbc002408352df000084803c08083ed0008f480722f3ca000300802225001e0080020b76d4000c05ee64007208000df031f00801808a36750000b0803c0803a6d011b188060b29d68007c0800cf100c66080c808002c500691080780826fc30000e0801208014e700a294803a08d70b7000018813824d4e8000202e96c005a08b91e3000020806adcf6d401a40800a39001e6c800602800800148b1d1000180800abd4aca208100080023301b2a080320804229031f1c84ec080b08d000a94803008047e100386c800a0800ae70ea0308012080be8d00279c801e025170001e080ddf50001a48066080127920a528802608013ed0a08ac805208000a308001af04dfe90044aecb30000a02b0d40030090f0cf000024806808056b1009a048114080551b003c7c81a4,
  0x1ece9401320a3038009808003f10a7af8805229a0e4000208001850b233080b80801cc901992080f00800c5b101c4081b208001eb0106848124ce4b3400ea01c2c0000c4c5978003085a478000c08000e928e330800208236c0012088ce80004080ee6700018080260800a31003f7c804e3ebfe800180741c8000a81c87c0032080083f092a50805a178fdc001828c5ec00a20ea088006cbeecd002c2081f12d000bc4829a0800c070038b88192080023b350b5c802403dc8c001449b0bc00486fa69400160c6c18001a091eac002a0800293012f20804e0809b9300256480608c953400127c586000583484b000300b78d0004a08028c100184480121f434800e4080f4bd0058d0803c3c21b8007c080050300882080420a77b4009212882800dc02568000d808008290a6770804a,
  0x8000fb09c33c8132081421f001f208026729724001208018c700ae108076271c5c0006081685b000468801a15bd8c000c01d4bc000613dde00006080011901108480100efe5c002cbf63bc008808001e700a3d4801e080096b01617080480806d99000a8080300e11e0048825ce70002808074a7000b4085ac0803ff10278b8801e5fbf440012080035b007e188032315a24002808007b50094d480620a0a23f00001080066ca384001203a1e0000a0968dc00020800b1b0cfd1880182677e8004808022e10119688058086a71d0000d8800c024cc0003edd7bb40016217ae8000607902c002c080f607004d84804608018e500a998802408006ad00a320800810687000e20df404003608005a70046e080021d1ba4003c0933f09000014804008056750010bc803c080180719ee0480380821a910001f4801803529c006c45c1cc0334,
  0x801bd700515880669480040004080132d02c97c80260803b71057838802e08008dd0add6c8002b0eca8003408017b3018ff0807a13c8f400a80367e400c691136000ae07c0ac005405329c004008002410b0a2480c007985400060800283c46170841403b89802a61d2d7c000c08001b7067224801a080060d118cd0807008005b3007c50807408001f3080037700e559000c080139107e7708004080188f007f988014080351d000b00801c28c218000208007bb2c7d04801e2541b800060800d690b606c8030082112b001174806610dab000544980f800d6090f2b9000024800cd2ce04005c753124002a0801bf7021c08838208416150002f482400a662c010e0801345400d2881b008006a1005e3880f8024ed8002a3197b4001e0800dff0052a8800c0556c000580801bc5000a508002080f9370062e480460805e5701c500800c080076d025998805003a6480022,
  0x800c310089d0801449dab80012080095f51e41c80c412705c003208044a100146881200801b9100261881b0082a30700009880d883cea80282080085d07840484e0080312d000dfc804608001c90173b880720809a2500960c800e07b3e800460800a5722f35c801a050cd8000a080015b63a9ec801279a280004e080260f066c9c800e5d837800060596b4003408002dd014cdc801e049de8000c0800c41004200802408018ad005c58800808057010092c8802845e1780132088bf9d00006c800601cae80012183c0c005a08005d50100b080560800f290a3514801cc4b65400b4cd410c0002080008304ce408006080232f0055b48016081b37f001ed8805a081ab9f000864824c01e474041a24448800440800a31007b8080187c4e7001328c9aac018a08799a90000a8810e163d94002625927000043242280036096bae500000c801a6e87180018,
  0x3fc430008808002f5065ac080c808005c908005db0030d1001001c5f000a408011ef0021088006653c0c003c080033506e7a48006080159b004bc880900800035cc7678802e0800dd5012bc4800e08000fb08001510135e10216407b64003c0cbc1e5000004804676e750001808000d30606c0800808108df00433080ea08002cf1c308480180800dab00718c80100875275000054803644f820002a1b1b9c000c0c6c9c004218f450000c02a9180008060fc800240c124000ee09960f100000c83263b44480280080100f0097c880740805dd701c5b0808808000a3bc62e082880808b000204c38d0001c08059750035b8802c08074000340803cdd0093d8806c0dc980000c080072700ad8880920801ec50057948034080064902b7ac80020803b5301b778801e080fcc5004bf48024309ddc001c154df400061f3d70001a0808a7900dc648018d1e934000a3be2180024,
  0x488474000c3d2bbc0034080b76d00018c809e19a678011a081ca6900034480880e5ca400120802a4f0415b0802c0a812800660cb9f31000004813e0801a23008f5080c008006b900bc5081ea8a65dc00440807d09002354808a78e420001c0801af300f1c8801e080352d05f184802a0800dab02659880843fa3b000602cf25000500306d0010650562c0002080125f002aa08078020090006602ce6c02080804dc902adbc8032080031d0800481009951004671340c002408062ad00747c813a0f1f880076080080503ac448186080009501e9f08084080245f0360a8805008047b1017d98809a4182e4002a08000e5080022d148d410002080044302c35480a8080017b10714c81cc0800b3f01f4dc8090080a55b001e5480260606e8002406b4a00084080260b00fa2880300801c730039b8839a082ea2d0000b4808a080387d0210f0803e0225c400a834a62400c40829d070000848026,
  0x5c698001c0805f570101a081ec531d08000807f5c80028082d1910004c8801a0c1d5c002e08001d308006b9007a59001806d1e8001a080483d0003d4801c1ed31400146601dc000a080002908000ad25128100480800709072c90804412b13800ba0c27c40490441d1400060c16c800140800425177fe080220801a17001d7c800808009f70ad44480660811519000380803a5cfa6c008a14dfd8007a05f3fc0018080052f0d220c8036080931f00041880100801e13001038803c0998d001e008000c7124c5081b210df5400541c61e4003a080e6830011d0800208016130012648076080040f016da0804e01bd74015005783400683bc2cc00540437bc004608772000749fb88800220800b650a4ba4812e0807e350184b8801c0802ecd031b6082d0080008908000c5957301007427587800821b4d64000e8c38a800100804b3b001de88002,
  0x71f3a00234080e68d0003d8803e080013d0e94d480cc7767dc00244de114002e080007f42d740c04e02e59c00380800167164ddc8054080d9b5000664802e08039410615f0805a06c3fc0006080121f00ef1080202fc0f000422322d4002a0800c2508eaf880942ba4f00014020ac8006a08de59b000024808a3fe0a0014c0798e80252c18ae40172038280000202a36400842ece3400600865c6900004c802a0440200018083938f00007080220820c7100165c8050054584005e0802ba90367b0805a47fd6c01980801c81001af4800c8c952c0104112504004c03ea9c001e987198004a4b0bfc001e1e3de80058081574f000438805c516680032201ce54000e080036d170c2080de102214006608004a30adf18802a0665b4002808009f503c7a480620802135001d50804807e2e00024,
  0x80661d001e0c820c08004a90095d481742ef25c00cc083a74700005c803c080064d38c06c807c080004304aff480c090ecdc00122ad350000c08003b3059268800e0df40c003a08007453d37e8804808105cd0006a8801e08007db0062dc8050083f5d100016c84c821dd8400220800137080016f1e583900060a2234007208001f721bfb8802608020c50051f4800a469308000e6ff9f40030080690100029c801c080015d00bf7c807a08012310116b08066089e0870000f4801c08001a3080061f00bb1504580800455380ecc809a08999050000488024080013d080016700c3c100303906600014080169f0056a8801008004ff4c2618808c41a800003671440c00340b63340054080042534440c8006578088002607d2c400a604d2e0024e08006d90b9cec80041299e400565445b001060d2474003c0805deb0214bc80140807c1b0007e480be036948005c08065f3000a1080120800bfb01b79c8256,
  0x3f258005a0800043929d9c815e01b3b801b40804e79001e608044d319480412043fa400c208156590008508004083adab00013880620800175102f34805a08007730223d080ca518dcc002a08005d1006828801a08096cb000dac8028053f34003042765c00240863f3500006c802c08000f10118c4802a083df5d0002308102ce387c0016080299b003480800e080a9d900016c805803588c02ba44a5c000167bbfdc006605f718026c0801f0f000fb0814403053802580800f4f022fe8806a080df3d000b34801e080002b0d14d88062020654001009ec7c001a080009d08000c50ed19100220d8a14007e19329000360bb73400545e0b54001e0325800008086233f00023080281fcf20004a07da94000a08058a900de188056080025f02236c808208000bf016788804e08124790011ac800c0800617014244805c5f8604006c5e171c0004,
  0x5139c019e083428500006080ae0800ad907e7a4800e08001c131f7f8804608034d304e0e4802a080130d0e3a18800e09b69c00420800e5909683881c214b9cc000408001f308c4cc8060080019100c9b482060803b9b005d50804608019a918666c80080800d0f02d8d4801208029030058f0804208002c50462c4801e2b37f000183a50a000640812907001548803234db94000c0805e4500b6bc803491ce840132080119b41985081a608099cb00350c811808026ad0049d48378080ca9d000ef4808c0b7254000c0800e7d24205c800c08054f70004cc801008072a3002604800e080089f0020e080b20800067250c74805a0488280062292814008803131400780800b5d0151748090086a0e7000054802c0316c400a20801d090089d8803a1d75c40020707774001008010f1004e0c8062080052f005290808419c50800ac96d9b0009e0800d8d010d7480180800089080017b1a9a05005a080bf93002870807c,
  0x2465ac0234264a74023a08002ab036b40803624806400388b861c00103bb0bc004222e0c0000e082ebc001e0802d890008a880180e295800222b3f14001a08000a3080079f025cc10052080007f0c1fd480e005da4c04d408001b79f95d48066050008001608111ad0011348032070d980204080283d00221080a04d51700002b284840006080016f080035900d10100101589a0002c08011390912e8808826701800060822e4000c08005990efc1c801a098481100002080220b56d4001a08064f10049d880ba08106510001b4800403479400900816475000d74809e0801ff304d21081ce0801871145f348006079588002e46f4040036082abd500006080660800f2500d1c4814a0828001000f00804a2b3dbc002208039a102ca4880c008027a702b63881400800977002648808a0829fe90005d48046071cb8002a08112550026ac810e0816d17000168801e,
  0x815bed0005c48020080b0530001cc802a082c5eb000238809408000c7080020b019e61003008007d30d3380813808627130000f080660800aab00273c80261ffe280078080003d03fa4881920cc304006a6c6930022808010030012c0809608056b100119483f008010851588a4801447fc2c0004080103f0dbd14801e08018d7003a388050080010d080024b09ef69001e0df7ec003a14e308000808c25bb000068801017bed8002c080008308002330271d1000c051478003c08001f30096a080220802fed04f32c8014081f6ff0006c4807c79b66c000e08018fd07532080300804b07005000831808003d1004910802a0846ec00106b457c00200b888c006a06eb3802f008013870a7eb8813e186e540016022740000e07ad94004c08000f108002e30320dd002a08248e100022880b60800bdd04486c800608006b90161c08064080042d704478802a0819e9100098480021b0d6000280809a75000bd080360460ec0024,
  0x803e570036248012891348005c280e100070080202703b310800208004bd0e0914802e0a2990001e0abb94009e0885f8010e08007db08c39c8066087eb00216080bbc90003448042032b40000a0801e130168b48008080177b001cdc80060b0c300028080037115a5c0803244449400880d1484001409266c003406383400021608b800b80800985001818808408001a302db4080fe0ecaac00220800053080022d07110105360800755007f0c8016041658004e0a1634004e0d593000302b8b70002408000fb0691388042080035b03de3c806e149498000a08005a700d944804e08013270aeca880069da25c004a0331e8001008089b900040880720801c2d000b1c80d4080057707583c8004080118101682480720801fa5156cc0800c08000434ef6d880080801f970019a8802a0b426c00280806f65000d5c803208e22b500005080181568e00022,
  0x105f4c00a60800a3d064bd8806c1c3dd0003e080025908a83c827008049b50048dc80d8080020b041a748030080f4df001034806a2d3e1000020800fb52dfc94801803b78c00460655b000380800a7504a4208046080073730e9f48054080009d0347dc805a08046e5001668804e0800a6709033c806cd7193c012e080abdd0012288444080bc03000620801070bc00004808046d303a17080da080009501b5e4828808ba17f0000a48066af096000460808d5b001a0480120801183049ef08002080410b00116c8046041be0003050a0c0001803ad1000c0080201d0378f0800e0807771000a34800408000950800101024865001211a19800541885e0006202410c000a08022750645d88014053260006a73ac4c001a03a9e801f234c4b4011808037a9009d14829a08000650800125027211002a04815c009008007451e105c80620219880114080060d37135081360800463009834800c,
  0x389c0800c0083b21900005881d206e0f401da0827abd000120801408118ed0001488012039a94003a083e5bb000060803c0608b8004a08010bb0025ac80e208bd4c30000308056080b8bd0001dc8010080064d0bb6d480720800347048ba080c608543590000e480501982ec002e0ce0e8006e080925700e0a4806a080220f001728802427ace0007a08024f702fe0c80ac08002cf031df4820c5c34bc0078020d94021c03b23400de28bd88017a3bbc04009a08114a7000450801212f624004a0a57280028083bf0f0006a8803633e12400b608389a100073080b80800a854cb72081080800761003ff0804a0811f0500457c80d80f9854000450e29c00081a2cb40058099954002047d4840040080a5a300e454802c081064500182c800604d860001c08003d708296882305b5328001c01d79000c20812e2f00061c80a607d6400026,
  0xf6bc4000608006ad01f9c88018080148d0a1538807e080015b09c6e480c608001eb00a2c0802a0800949053fac80680800d0f008234801c25b5dc00f2080a86d000200863008380ad000220801e9c404c002e244968004208002770f6cfc802c08081af001fc4807208006a12134b8801e20e7cc0024080142f265424807c0b32ec003853822c00120800f5b0e268880949984f00096080969d000fb4800c023fac0024080152501833c801e08079570001f880ba49c83c002c080fe630002cc80c408006410031d480060810b83004d58802a50241c00380800329008ac4807227bcc0003008007eb023320835e0800eb132846480120801c3d08520080020800e5d003f9480060803491027fd08028080031dbee4e080cc0802429005238804e01d754000e084aefd000110801c0c40c8001a08001eb0198dc80160824fe30011588122c8f74400f06ab6ac002808004eb016a9480b60757b80030,
  0x230e98002608016250eabd4804c08000a3029754825a0800e4b02ff30801cd19388038012bbd8002e080a9df00198c801e08004a91d556080120802abb012bac800e0512600094080386f00f348801208000bf07ead4800208000c1080011b0a0731003a0800e1d003c8480b0080095f44ee34801e080ce51008f808004591eb800540805c77000270800c331bd80042080033700adac806601d8680026b92b34002876be340048080277f004a1c8002080069d00e578805808000c137ebe8805a0c59640042080002b08e95080200802e33000eb0803ad6fe54002a2db568005a080023b0800905007405000808000c108000df08ff3d002e0803437003a38804e080874700816c803c0800ac1008f648066080006508000b507930900140841a3d000220806a08000c5012a5c80320800355008138802a2c3294002e0384d80036080079d004dc4806208045f501b8c880360563bc013644b770007408004cd00b8888016080280d0006fc800c,
  0x80926b005ce88114080008b04b690802c080001d0c4dc8808808008e107c038805c0f6670004e0800305080035b00a8ad001e0801c4b0c0b488058080062f0c95288086082a08b000224800c2778ac000408018d7001d34801a47508800d202dc34002408018fd02ca4c80460801af3021b10804e0881c9b000054806e08dcc80028b2b3480018938b38003e080032b03dfdc8148080531d00197482ae08066410097f0807c3cd758002408000f111ed7080140811bf10030b8805408003d77e35c08052082f7a70000548026080018501ed90806c08019db0015b882500800abd211608826a0882ab300003c800e01f8f8002e080099b006fcc80328324f80054369c80000a49164c004408008efc96e84800a08001c906f5108014113188002408000a30637a08088080015d07e1b08032082e0c1000b3c800608679330000a0803a3aed2c001e080092b08037080aa148abc00cc0ddd7c03360802c350007788028,
  0x2282a40042027a780012028394002802064c001a0402b00004189c18000c19ef30001402ed48001008002771bb0e88008081bd9d000478802e080010702151c805402d48c0006084ff2d0000d8806c08039950480908032051a3c0034178adc009e04f618002a18490c00dc121adc002c62bc6c005e08003b91054f8842608012530049a481aa08000350bbc3881fe1516d40084095776b00002481860800425050448802008041f9029e8880240bf630001e570db4001208062fb003fb0802808030710073208074080026b210478805e08019fd00138c800c08000c5477d2c802c330cf40012080457f0008d88006080022307d9cc80360811d83003f50801625e96c00082602e400060803143004eb8800a02c1cc001a0800eed02e3a0807607f85400b00803ea10230d4804c082202500096c85a8080281f00202c802e2800003b9e890809c,
  0x951f400400801ee3034a4c806c080075703852c80a4020dac0046082b90900006083f808004d54b52d0808a087cadb00004482e60c747000360636fc0078080440b00b12480620932d5d000010802a1775a4000608000430800053194fb100349628980006022bfc00020800be9016148803c08000a306dba080a808008590108d0805e080036d080062b004c75002011cd7c0018080b9a10005cc8010063a2c016208001e79cef40808c37de7800183b75f80024114eb0004608003770b745c806608000df061d2880848fc7f0004e0800bb700da34802a080008b0379e080600800aed94026080cc99a3c80098080059f2148e880540800cfb002b308006082af4d0004cc801e1842b801000800dcd4ec168815e080834d0026848492022c18008ec7008c0014080204d00164c8016ac5bb8010408087bb000790809a0812fe90008c481e20800ab54670f8801c621720001a08007090022548018,
  0x80033701f610801008c2d050000308014179338002e3201cc0054672f0c002c022b94000c0823f1b00008c80d208000250c805081720809ab7008214800e0acf7000040800503008a18801e0810bb30009cc800e08013870c3f708094bde2c8005a080026b0241bc802a031da000aa2c130400c408004cf01ad8481c20803299083280819a04baf40052082801f00025880300800233010f388068092c38008e5a3c0c005601fa90000c177cb801d403971000ca90fbac01d608016092b18f0814219122c000e061750000a0800d2b0283a4806608001152ab610801808105d900510080080d349000ac08000e503c4f88044b5ee30006c08003fb328e0881206760a8007002afa8000c09b7000006037e840024804ec4003875236c0070080247902c67c8042a8814800500881f6d0000588066b628940030,
  0x80b0e90031b0800208034630010ac800a08011830015788008029d88003a08052e500258c803e08001c108001cf03c57900280264a8004a0801f5100881c802408000df0231a48096080009d6a2f20801c0809e27007f988090080028d294b88808408016690ee140800e0d766c005404817c004202c0f8009008284db00021880c4080199300a29080ce08136f1000b84803c08009430381ac811808013d907107c80380a6e14003cb7ad2c003011ab74019604c3c8002409c9f00030797730037408002e708002f500a2e9003a08001371823c4803e04eba8001c0b02200008081dce10000d0800408150010001988032049904002a0833b4d0001d080280adf400026083f30b000044806a8d76e001384535d00158080002f4fe100805e7737e4009006324c0152aa9d800052067af400083a0f0c0058025aac0050080056502e1ec83f649ee300060,
  0x80263f009e30803008007453072d0823e080575f01dcdc8018b2e93c00780802b99003234806e024cf800160800ffb000e4c802a08a3a5f00001880088a7bb8005408070e5010d80828e080115f01cdb4859808027ef0b3c0480440823a830006948022080015100b59880060800ed50bc3ac8002223d78001e83b8dc00280800e4b002184801208003ad4802e8800c0e1ff000180807fc30013e080380820a110003708004123408001408025f9001c4080060855787000064802a080576d019160804608011ef03e94c804e08013bb0f0bb880b40807d1d0002d0802c047198002208040f90004d4800e093388008a08197870001f48016036e58003207c96400d00894c8d00003c82840810c4b0003dc856e3f96f000140a53d09000008800602047c001e0820c1b001180801e08056e7001bbc800a710070004e0804d3303f144814a278a00004a08754a3000124804e08006230027b0807008000c108000c701be110030,
  0x225f48008cb06860011a06142c00ca08002690c60d880383c4328000602efc4001008093ef00981c805c08121a500010c80520807be9000360801e09efc7700000c8026080082101206880282479c8008008041650296f8804e01a42c0040183264000c0805fcf01ad6c83960800b296d7b38808c17aad000b20db7a40018080067f08006b90028450060102174001e9f6b40008608bbceb0000448058081e83f0014ac802608773f9000028824c08005270a4d208018033af000b208d1bc015801dfb4009a0800be90501d88050080694f002f988006284aa4001e080044502ac40807c08895e70000d8802c0800a1f00173080760801a11205fbc828208006a106c1808188080277700119080fa080004f05e6a4809e0ee3c0002408007b50032f88004093390001e08008f918abe4814a08027c106e16080aa6bd344000c0801073007d74800415629400062d9c600008,
  0x9a7bc8016a081db6100022c801801e644002a0285a00004140fb8009c0c0120013a17405c004608002cf10c9e082100e850000b68023dc01ea08003a9550bc080440809dc300356881321498f401e01fcce4002a100006506cd408022080017b00a344800e27a2a00022080085100444c8006b53710005c4ad05800400800aed0024a880360b286c001e0383d0005c08067c10014c8801e97d3bc004606d2900026080183b0013f480be0808d79002fb88006080006b080016f03ccfd002408002ab8de15482de08010a3040f2882b2056f84000a03c060004a0800427274e4c803608002dd01af60801c08000290ad4a8801e080038b40473c800e12c3d00018ae832000b8022890004408015f70e7608834015ee68001e498abc00240286bc000e0821553000428806408000ad081e40801e0802a8b00084c800208006470422808004,
  0x1ccef00048ddad8000fe02aee400a603127800ec165620017e08001f373ec6c8326080b345001598803c5999600070290040002615199400cc6d81e4003c58e37400a8080016700add4801c080e833000cfc80062f09700032130c6c00220803871026c88807a080004914a44c81080248e400060805f63000fc8802a694ae4000c05a254007608000f1022bc0800c08032ed02aee8800e01e74c002208054d1011a7880dacbcce4001c054fb406c608068e1000db0802411359800060801fb50025ec801804977c004808016f714661c801808000e9917a3c8014080032b562cf4801e081088b0003288042071a5c003476a4b4004e080022d0745e080540800bf52f4d088032080100f0024ac80300800b47023be4803a047f4000201cfa80000a0803bcb02007c800608023450040208006062c4c00140831b1d0001c4803a,
  0x56b60c003a08051cb000678801a0800dfd44bc9c80be08054c50029e88104080023901fba082c208000e501ae8c80c608000170a8bd0c0605ddfb00012096992b000024801a08068ff0008f8805a080010100fca480280541d40018081dd230000fc808c08082430058b480103c861c000c080006b08000dfccca2d00020800d1f02c7b080280801acf02c76080265e7a2c009408004a96111b480060802f5703f420804a0804fd900254c80600ba8e401541aa0e401fa08000610800065062571005e080249b00a46480aa080047f0ceba081da06f094028e080d495008a10822c3f63d800364759ec0032b17468001e081c1450000c4800c01e16c002e15c9a8000c080085d003c60803009024000080d7710000408018ad001578802a0800115855894802c437044003405b5540008080ae8b00023c803c340b4c000a0815a51000228809008017f3004e1880440800335009a1080ee0800653378f6c8072,
  0x8e6a0b0000608074087f8e5000058801008000651aa6a8803ca2c060001e06057c00440817627001754803c02ec4c03e2080028d0a3560804408010f301367880160800043080015d0553ed001e09c6f000420812f9b0000e480e0ceeb3400a2080316100ec48802210000650e8fa480240800751006bc4800e6161c002020800115a0c5b4827c0802a2500071480a40a0054001e7615400006087c00f00002c803c0800d4f00b92c8006090d90001c152cb800120802b55000744805a0800347073e60805c0807b55001a988016080065b00d8fc80560809fc1001310836a082156f0000848144080002f08003f50cd585010808010b1008f04803808001af08001df01caa500ac0809f7300128480080820f5f000724800a0800dd30061388068094748009408009050e66408032081c90100008c800a080010f6a62d880261f01cc0024080058f02de3c80126e4df000520842b51000084802c080006517cbc48028022f1402f008001d3026f0c812c,
  0x209f6c01902004b400124bfc480014080ad050020e0801608024cd0169d48024080419304c3ec812c08054eb00477c8072082216b0001b0800808216050007a080301340c000763e92ec005608002e30e19f8835a0802c570a456c803c081047b00119c80ee08000b501e5a08048019ef000080800b15067480804008030e504620080300802c9f037ce0815073470000140806ca1000458803c0800af10017e082b211053c00e8080283f0069b4808a1976b800721178c400080813dc50012d4809a03f030001e08014e3237984801a7839800070c1e66002a008000e933732080f0022c800014036b68004e0812b230002148012031ad8000a0e9124009e01c4d801320e5694001e080118d001598803a09c69c700000c80261c99b800040823461000f6080ecaea3a8008e081819d0000cc8116323fc0018ac16884010a0800dc901efc8801c,
  0x802b970aa48c80840801c2d0050148030561b14000608000ef014be8801c080f56b0017108038080142f0238a08106080625f0013ec803296f230026a0800fbb04e9f4831c080fef50000fc8014021dfc00422d2828000408005f331ce308008080044f0033a08028080219502fbb08048081f98b000540801e080247d000cb48042355980003e080006714368480d8a786dc016c0309b4001e08005bf002dc0804828000073cf2708038047a4000a008000df169e00803693ef64003208011a7002c908064058e18005608173c900026c80ee01ff20004808000d3080010f013fb100080802c8700b740809a0812b110000e480da08001a300a898837e08034c9004c1c82a608015d7000ad0801e084ff37000124801c08008bd0b8614800e0808b91006880801008000531c25a0801e08004d50233ac801e0800edb027858802a08001b703bebc807801bc54009208004e101b38081680802965026410807c08003cb041a48803c080005908000bf0c45c1007a,
  0x3d73400ae080055754fe58803c27d77000507af3900040cc9ab000140800d2100a0b880960802b3f001cb480660801115290bd08012428b7c00660c4f40009a0800b1b001b8480ec08009fd02f7ec84fe0809ac3002a288138080018d2c1b68810208003fd0077a480340802fb306c5ac8030dcefcc007e0803ff1001b008042080017508001c1015055000c6bd15c008a0224700008080014b08002ef02da4100240802417004b88800405b35000543e44980012080e69500012c8086080052702bb5880900394480028caadd8007a3cf7e4009a08013f915288080303b30a00038081962d00011080d807eb0000d808b862700005081ea088c40d00003c81a401eec4013e03b748002c101a2000c608018c70c7ed4801c092929300000c8078aa75c4007e3fc33002601edab0002e0800e090053c4800c0800a81003e94800c08016bd00c444806e05de980006,
  0x8267250001bc8056080890b00089880044f3e30006208035a1040f3c801e0807e710008f0804c08bc783000018803208180e50000d481d8086a24007a08003cb16e670835a08030d7002b34807c2fa5f4002c0869a9f0001dc800c092a08700001480ca01cbc000022f3504002e08001910097e080f00801147008e8080aa2daeec00841a7e2c0034080306700374481340801b23002dbc806a4786800014080223102f54880100343080078085b1b3000138801a3f64ac000a3ac50000da08019930f93ec80728edf9801cc0800c7700309083da4a6e7c000408334b50001ec804e08000c12e1d7880023508ac006a0808dc50007e080720802e030b382c80080bb364003a2d082800660660e400120585180014080116300b92080b40803ba5001c8880e207e54c001a08004a9011440804605a834000208053e9000470804cbfb398000208c95ad0000148028,
  0x8229a300079880840412b0008027ca100028927d20002a08c1e2500002480fe05d850009a216bac02c608010870bd05084ae0439a4002609fa5c9000008802e0800d8d0014c48080080062f824ef481c0037884000e0371f0001c088bd870001388002a8b1f400220ee170001808002e75e6e00801ac52d5400649b928c001e08015d714fad880144932e000660b066c00360806c5f0027e8802808004d5025938800815f4e800065654fc0066080c179000af0802a03a70c008a0802d71018808803601b89c006a083260f00016880182f1fd8006230dab4008408137cf000cac806a08006d3027fd880268084bc011223bd28004e0800a392fb6ec8294104f640194868c54009005449c000a0800dc9121158801a02b25c002208017270036308042080058102211c801a042ab8003c080011b00e380805e,
  0xe768801120e86bc00360f817800060b7c0c0024080215f035acc80e00800c5b00674c80f40c68dc0368056bdc002e062f7000540691c8004408638ff000040802a08007c91d435c801c080045d119d3c80080803bb9001004803a080002f08002e326139100560800281080033b00595d00d00d00a4008c080a6c90013dc803a080008906376880540800647042330805a01b57c0050080038f04471c810808016bd00659c808e80c550012e2bde7c0012173bd0001e082154001c0809af300180c812e0808b0d000e60800408001a36dcfc88044080e287006d3080100f117000b601d5c401c00800ec32ea8bc8156179c8800c865a068004008118210030d8805a080139d0022d4801e08002f50800301033df900c608003df20c5d480ba08092b900550880860800dcd007f3c803c08172e50000bc80f61ba0880024c1c2a000066b40a400580800e2f03cb948002021b600034,
  0x7501803f2080080f064e3480ee08000b508003c7075709021e08020770320bc8004080024100678c801a0274d000040800c5f108d988138080002b080026b068bc9008012ed68002e08008050031a480080809b2f0003dc801e02291000167dba94003804d7ec00046e9334000e08006f184785080d60e204400603853140024080066579a2a4801408046d504cf948012141d7000160c08ac00062f4b58005c0800241d0dd408042080917b0002fc8262048b8800c8080b07d000598826803dbd800ec652840001c08121d5000288802a0802add0024cc805c0c651d90000048012080098f4c9e3880a00f45d800260356b4000a080064908d198804808000470800223142ff90044cb2ea00078042cb000a25d93dc005a10fb08002808156d7000ac880260c4c24005208008330027d8817c67d6800034080085103e6588254d472500010081a07d0008108014,
  0xdac544024e080e6d5001790822e01bbec00e80804dcf0007a48018212fc40014080586f00034c801642dce0008a08004d50686f48036080026b0b65e08078080031d5a9c3080e608019a30009dc800c0621340042080019905822880160a2eae700000c80780d06d40030080194508316c81ec08000ad08000b5033aed00c824d684000608002410151b880040804d95002910804208020fb06cb0480380ff9ac00580800623005f4c80205075b400240800e5d0099d4805e01ecd80090218f8803720ac04402f00c873400520876be900012080560800bfb00ff64801804b344001e0801475001f28802808009ad00d57880309e43480056080398b05be0480e80802c8100191480c80d604c0090080029301673c80d8132ff4002a2fdae80058080017b0800209026fe900260c365d1000004802e08e52a3000030800808074b7000680801c08054190007f8802a080158f05136c8104d1bdbc0052,
  0x80021d0104b8800c4015200044080277300149880f00800f31001868802a08002a1005a2c8010862f2c006808013d912386c8036080467f001a488078c4412800100800727088d588006080008301f20c804a09f6b190000088078022be801fecb855c00104900d40036c034e00240080016f3a43a08032081fef70008fc81f630051002ea7f700c00100a8669d00000c802c0804253002af4802a026930002203c4a400a808011f50042b48012083e49700034880182b4598000808173710003588048cbe358005e058f740018080008b080061f01d545001e080001d08002e30b4cc100060dbc0c001a0834d350000808018d43150000c4d9c980082c1f9bc000e0800481bf5a08802e082d73100021c83960806da5000bd080f209aef5700001480ca08dd51b0000188002082c01700072480122f7e30002420aed80040080004f0e2818803804ba18001ebb775c0088,
  0x8007c9360e88802a08009a900690c803c0800071080025902052d0006027ab0003c32d138008602d74c001e08023dd0b0290809408001af2dba48800601cdc4005601ed10002e0800eed1e62ac807a08002c50069e08226a0f524038c080bdbb00024480160d5b7000300895c830000f0803288dbb4026e05a1b000ec8dc2d8000646336c000a1d0928001e08055a9002fdc801431d95c000a2a678000329a6bbc000a2b76e800540940e0001e0847cef0001d4800601ce78007808006cd0091f880060800167188f948008072634002408010b100aed4817808490b70003fc800c09591c002a0808e7900154880260c3ae400ba1a86b8006a080010d04853480c60800fb500a5a8809e0800e75140c44830a8b29a801228dd56400c408005cf93209480300d07f400bc08004e10421e4802a60000028ae53cc02a08016af054e74803a,
  0x80425b00849080380df580005e0381b401880800409110ddc81c6193de804341a374000840824ffd00021880129fc11c001606e568000c2f697000240800c6d297f48801e08014b100c8dc802c08007db036764801c1f338c001a01e1d8007008009d97e5ec8801e080e8190001a4805a0800a4941f98880980800d870509988094caa3a0011a08006bb16c47c803e031490005405b238000c3fabb0005e02b20c00183a1334002c0ad204001008028030029ac80200801931044714804e08007c3004810801610827c005c14afd400103c630c009069944402180801c1300098c80220801d870083288152080442900c38c82520800c2f00d4508046758b7400f80bf36310000048102037c3002d01d0e70001c0931c80032080025108959c8024051454004e0801369007690802e08001c103b3048018041a54001e,
  0x80227f01f4bc804208f810001e3c07840018023dec001c08010e701073480540806c5b0002dc8014cc0cd4007e24fc20003ac7470c0128080069d00e8b48030080067f0075ac84ba05a048006c08005953a5ed0813408000a70dc058808e0802419000bf48032080cf89002738801801f26800ba0801ab9002b8480b2067e00007808039290003f0807208005db01f29c808a080006702ce98802a067b540030080004f31f524801438d7f4000c060c4c002a1c3df0016e0803067036754802a02f660000c08139690026c880060c9b6c002ab35dc800287c951800020808231000664800402ff04002a13846800840822d410002108030080003d22b4b0803698bca4002408432df0000b48020703fc400ba082141f000158805208008cb3ea3b480080801f490ff9d48010080004908000ef07ae150012033ff0000c8386380036080153700bc64801e,
  0x4a57f8007c0803ba500102080600800ab5003720800608077cf000234801208016ed078990806c42ac98004e08013871c2d2c80680554cc001218882800460805cd70121ec8080097c1c005a01c708000c073a50003408046a90321d88012089cf830000b4804804b62400481a262c001201d760003c7303f80012890db400140804faf01717480340800347039a2c8030060cfc000c9b0304001205fc580030080098f9feda8802408a630003681fd8c001e080109d04a328802a0800283080048b011545001208016cf003a5080aa08024df006cec81da0740080364080013d023a00822408000e9034ac8811e08055b70005f48030ca91f40024080357701ca1c8032026f50004c0800e0900652880080800c0b00a498805208b0a4001e09028801040801afb05f8a08022080059f003e7c803e0fd160001608002e30080648030587d840020,
  0x4af8480024080045d02daa0807c0800107027618801e0813c5d002cf480360292800024080d12f001548803c037bc0004e08c82bb00006c80560801c990015c88016080013d08001a315a11d0054303c540102b08620028a45df5402e608003b90299408054082e3990003a8803c423de0001e08031b100096c804208058f100eee0800608001e71ae884807a081413d0003e0800c02c8e800b20801bef003324802a080059f10983080060a2e7c0036b0ac180036231aec00544869fc007e080036d0800557004ea900b008013af000c3880900800c071e867880785b6e280036af4ef400ee01ea50000818b7400006507514000a022fe0007808007bb0237f08036023dcc00d40800083080009502240d01cc080017526ef448068081bb3b0002ec84e00805da90016b4820a33eae0000408567cd000048805c10036000540804d51000ff8804608003cb94284c80301d1f6c001a,
  0x85cc170000f880e208040b102b6a48122080146f0fea80801612c03c00aa7ed1000310080013d010ce08170080015b1d4e0080120800dab007f6c80220800199019f38800608002090070bc800c08012af185ba4802008013bb0051448010ad082c003208000d30237d080480824f530001a0801e303c8c0010081f093000084809c0800cb30011dc809c0800577010fa4820608002f9080050b004c8902a4024000003205208400640a7ee3100000c8024082a1130001a480b402d1a4003e0802ecd030dd8800cd0f090004003d6b0003e082252b00015480160826e37000768803008064c9001c9880966f48fc01e808cc74b00005c814208000250800277197aa94048067c9800020805fe300040c801c67b0fc000c0813b8f003aa480540815f0b000ef4802c13486c007605d5e800bc0802683088940825e08005cf234bbc80040800685003ce4805c080155f026cb4805a080018d400d30802a158b9c00280816c370009e48002,
  0x80096b5050188076080253d053fc4812208000830281d8802e08029ab03bc4c80860800d0f34441081601305f001a00f7fd0009078e17001a40299f8016218fff40006084f66f0000f880cc0bede0005a0807c3100c1dc81784492140086bd683000289484e0000c0803e230072d8800c04d61000380e8a000040104580003c08000a3061c088024100009702cdc080b0462160008a127ed400ca0800685003d3881340800c9500b8d0805208079c900318c802c0baa815000004816008a97ff00003c82600c3c2f7000004825e0605f8000602c81c004601ab800012080374904c35c815602bc500012139eb40024080890b0014ac804a080013d02a11080480d53e000520800251018b7c80266ec8f000040800a1301108880264a831c00285c6904008a0ae498008c080031d004f608058068eb000ec080368b02f94880a8,
  0xc4f9400180802969008d948052080384700c0308030080794b000270801a5edf0c001803b35c002e4d9b500074080cbdd0004d880b8080669700178882d8080475d00c33880a6091cd4058408035e70010cc800a0cfc60005a040d1c002a4258c80056080062f00246480221a7708001408283c9000e80800c283fd8001811c7e800288bc818003cd514d000960881dc0020080005308001e70378ad000408460210001448006043350004830a620001a01f00c001e0800eef00a07080100800f290597f0801408003b9025348806a457374002cd35f7401ae0800ae500972081020804417002e8c85b208000df035b3880260803d1b0012048046080083f1217a080023350a4001c0d5f6c000c0802a8b057e7c8002080564b0090f8802408002a521d3c08004229518002a0816cc700057c8012028a40003886b790000c08001f30854f88018,
  0x8000c7024b408008cd34b000b27a9e8c004e1528b0004808011a10b32e08062027694003408092e700783c80320804121002e90802a38466401d409a6eb500001482e808003f14e467c805e03e928001e01da6c000c055e9c00e61fe898006612788c00a89998b4001608099290056a081ec0808bd500e29880a80800199040e78812208036bb0210a4801008013f300a704804a0800c3131940080247cd888000cddf8600016080122b0086ac802408002390bb2848014080792b008b0c801008000df03f3b48018080003b12459c802a080096b047d60811c04b038011817a58803500800b6f005d6880d00800d4f847f3880207664a800a808792a1000028806c0973c05000010801e055da4002202e71001e8080017501a90080e8081c30d0006308242080010f019b7c800c6de20c000a080023908003ad00d08100120801ead02b944800c0802ea5000a44801a083c7310001f08006,
  0x738f1000f408056ff000e28819a0eeccc0196286c6801ee0801a17008234811a0802e9300434882883a67a80012080085110507c80820508200030080076d06bc4080420800049080014b48d68d012008007bb0054548002080043f169898801005cc88000808039ef000b48804cd273b0003208004c10e371c800408760ab00002480900f1524004e4b9c18008c08000a3420b30800a05c9040096080058128221080545f9d48003808003e500548880224f713c00061adb2801346b88a0009c05a9280184080327b0008a0816a080b9890015c4832a080191b00bcf881260d1f6c000415b82c0012080011b5dde00808a02be0c001808065710245c4805a43b498000808019150a83b880340826875000d50803208bd8c001c08000ad0397ec803608019b101dc88801e0b6c1c0054b454cc0024080cb870065ac80600800ce30021fc80962420700018,
  0x818cfb002634802c080017f29b31c800a067cb000260890e5d0000a4803c08009433ad2b4803008c2fe9000014803c2c0d9400ac0829c5f00009c80480802f41004b9c800e0800b3f2ea65080240800a211fd468804e07112c002e0800265080026900a711002a0802a89011364808cd62f7c007c0802b7b03f72c807208003350ff108801e08072b3000774801a2d7b0804b0174fb803ee2da1040008444c2c006a08000470a07e8802608545c00ca01f638001a0801ea11161ec800c0823a650003ec8006080257300c340801e08003c702f27c806006776c002208085eb014400802a01bf6c000e12dc30001c068ce8001208003131893cc805a08000e90d36808032027f4c0012bfc168006a04280400600808ff900909c802a08005ab0032108012039864000204f688000c0e0230001c08000e5320958800c02ef8000140803eef020c7880060801dd70350d4804e,
  0x31fec0002082226b000a1080a00800d2d35bd70803e080f1e7000b84800608051e30013d8807299216400f60804021012868803c351c40005408003fd1bdcb880221406340078080d6c30067448192cd2e4000200805789000880808e0842afd00015c8396034de8005a1dea64009e08096a90005c880540fade0002226b5fc0002081d0770002a8800c080009d031f40808a080016100eefc801e08019a90bab30801208015650ba38c80241209ec001e096088001e08017d500295c8054049ae4001024e99400140802195002524800673c3f00078b96ea00090082852900010080b208001670429cc806217ca280004332730003c08035c3007ae8811408028030015908086080003b08001150de2e504780fff9c028e77d4f8000808013932ab368803008040f900059880660801091010e1480160664b0006208018b9006bbc8018248a34000608010a3018a10800a,
  0x8092d7000b40806e0800377aee1748252041fc0002e0800449004bb480540933240042080069d480dc880ea025d1c00e60777c801680800a6f00b40882f20800e71007f748006080016101ff988006088126b00003c805ca488bc001e0800fd1006b788030032168007605b1ac00141b933400220800d870028e08134145f2802be0d25a4001c0b313c001e080059f137a18811c082383300011080040b2de800726289bc002a032c10000e05cb6c00040814db3000bdc803c08001cf00903c802a080071f0020a0810a080088302deec82b60800eef06dfe08260080074b0647e0802e0800233035ea48006080259d016218800890cfc8001208000e9010f54806486d684000e08000e50800119085361004208018d70047cc810808001eb05d07c803a073bd800126de0fc002a0803b710035a0807e13aae4003c080a7c9000c848054b7fb04010a0a4c3b9000010808e,
  0xd56e54002e0800175284190801a0802ec300829480360832699000130804008003733f9630808401c1e801760eaa9404e4080027700bb4482fc080c473004ef480540f892400060805bfd006b188072b12e1c0006086fa5b0001d88004089a5eb000090801e52f7ac007ec6088800440800685003fd08010356c7000060d206c001408015c5002bcc801c08116bf0003b480780808065015e94801208000ef039d5080500818c7d0007d0802a081195f000c1480829966a8007a0fdd4400060803c17000898800a061a9401040800841af71d48004080274d0718ec824e080116f008a2881da08005ab00f8e480824854c001ec68e9f80278145a0800b46287b0002808001af0174c08020045d000036182d2c002a0804fa900244080ac08007550588a880600800e75169ae8806008018f508e638801a080e5cf0055dc80120800151015d3080280801bf709a2c08066577b3c005a,
  0x8006df08c160800208064c1000ba48144062fa40046080097702f89880560800a99032e24808238128803564449ec04d89d55ac001208021a113789880322f1664001e088a5d1000038800a0867fc001e657ca800600585d800249532e000366ce1b4003c097fb0300000c802008009f500cc4c806c0800fb301c4a4805e02863800b404c20000120353f4000808005170234bc805a05aae8004808008270089f880120800acf002d3480a098c52c006e050f38002a061954006c0802a97003814871e53d720003c0803c1f00a39880206e7658002e08085ff00219c804208038cf048e8880300858c2b000138801408002dd004f4080341983a8000e085b05d0000c4805a09fde8001608325c002c080109337d64480a81181fc00c40806341006e1c80560801d21002980803a09783c000c080159700f3e480085c7874003c,
  0x86e7dc02660801e130009f8808808000e5973b7880c80330b8005408009710f4b70801808002934e58c0804808001eb08006ad00f371001c0802263000fa8802008128d700020881744e02900160080044f00d71081f80811a73000420802a080001313d8148026080015b34108080481f6b70007602b5cc001a080808d000470806008053fb0072108048252b8000466eb0bc002a08005930028e080260803491024394800a08361ed0000c0809208043e70003f480286bba9400740805975000ae48040086ca33000084802a080036d068f10804a08036610025b4809a0806d4f00aae880860dedcc015a08010c900bd78828a080133707c334825c08008dd0045e4821ec9fe80000408017b900b868801812d9380078039108004208000a701f704808c7dae14000472c3cc00020d90100030080032900d910809c07bb78000a0a280400920802b270179e0800a2dbd84001a28b9c8001c,
  0x802e9d018c0c80f001b204001a01ed4800545b88f0001eb7eb1c009005690c0016188508007a08057230009648012080020b268bd0801c080079d002178800e02bb04005a040ac801c88dba8800065f163400bea3ca70005608018d10b6e7c8028143ebc000c08000c708001df0745ed019a0808c99000d2882aa08017cb005274800e1287c8002e074cdc00900803401025d0481940815bfb000704806c02b19c001c083699500005480ae2646a800425b24ec00380801549000fac816840889c00ba0802027000b908082080c73100047480260800a75002860802e082eff10002dc803c08006d300363c800607c74000e005db80005808000b5023fd0818608018e502183480a8081eadb0002948158080058f01599480600800cc72b49a48016aa9a780032046034004604c99800300876e8900007880964679f400d2080021d83d3a8805a,
  0x1e00c002008011c3007f1c809a080efc50024d8801a691fcc03f40800241054f84828a0254c801020800a851c384c8130042e0400060800aab028ed8801835e188002c0800f95018d00800625da94003a02c58000060800cfb00165c802a08000491165208078080028132ca30804a08006650030a4801c08010af33a4ac800808becff000014800a08002d72d834080ae08374f3000084802c182bac009c028c4c00960800a9700489883dc98019002c60a1ffc0046032a4800120801f970774fc803e08042850064e8800c3edda0001c41ba2800c60801f9d0016448116afb17000ae08003cb1c1b84806a2de280004208026290246b4800608946df0000f080a81173600002080004903370c8018167fbc000608b23c10000a0800a0899e4d00003c812e0a18ea9000010808a080aee3005c44807608022e500ac50816208002d781537c806c05c6ac01a603d6e8008e,
  0x80020b017e1481ca0800a3d0039588300bb01c800524c1ea40008142144002a08008710077b080c6080240b00958c802a157cf0010e45a02403000801079005df4806408055390008048002080033700dd18808a0828a030001648052849bd0002a0804f09000f6c800c0805243000eac80061334b800180802a5f00199880365f921400240818f6b001344802401e7440036080009508002a5067fe100600800bb92c826080484ca43000a80802795001e00803008005d1008e20805a1cf734010a0e847800902bae48001e04486400465fc790002a0803cf1004e0c803c080742d000564802a08005b3004a70804415326800467ab6740030080044308005bf00671500140802149007acc802808fc7030000548006080341b0900a88030268ae8001e0800a610026648048046ac400261a3620003a111e1c0048080129700d9a4800c4e782400180805fc501161c803c,
  0x802b4b0102a8814004f5c800fa163fec025e08058ff001248803e0800b8d16e49c800a298668004208252e5000f2480180cf4140062080009519ea10803c080030501f4c88040834a0801221f35440102c396d0012a08a29d300003c80c2080067f051e1880047c5b10001808000b5061c808026240dc40016080047f4eb86880aa03002c0066300d880064d05c6000080812907003b908012cb6114005a081b65f0002f8806457021000328311fc00c60814503003b80853e03bb8c001408002bd36473c808e0801ee300b640806630cbac01520312b0004c1f7448009c08000250e3e80807e04554c00cc0d446c00147b4de4002808011ef00c74480180293dc00020800d0f0f4c40801c080018d07c39880020260fc008e1f93680014509440000601abdc000a08005036f92a080ce19f96c001c,
  0x80015d15ac84819218b5a8018c01bb6001c8745cf0001822daa000220813537001104816a080056500582880c608020c3003e9c8058081aec001208003d7008d7880240bbce000180800c613873f0801803ccc0001e07d70c000812c3d4008406961c00305f745400340807fcf00101480fc74414400ce081685b0009b0804e081d7cb00038c82e60802afb005988802c03181000220c67bc005a01b948005a4d4ffc00420800be12ea8e080183951f0000e08079f7001b2c8058c5e11c006880669c0238088b21f0000248096062538020a0d5e34000e0800053080009d04f659002408010b11afb40800acf65dc004e0817357001710802612361c002a080164f02f1d08048080038b3ad420803c0362c800040810a410034e08050060440002206186c006207d6180066080f15500028c809c0800b1100e4648196,
  0x81e305000afc8010082914700015c803689f460000c2db1a800a46e704001969a392c0002081d0810001d0802801d04000060806b3900027c8042d0b7b00012053694001e0800283080065b00bb51005c0525b8006a081f6270015cc8026037fb8036008004690414c88384080551b0008f0802ac0314c010c080cfb300050480424a03400006365a84006801e3bc001008189b30000fc801e476d48000e0887535000034801654e3400030157aa000429c7b6c001a0818a75000a78805a0800edb01c2dc802a0816933002c20801c0801feb0124f8804a07612c000608030ef004448800408002e342c5408038bf30b00028080009d016f808012081aa7100204c802a080d94500115881925def4c007a08016eb09a730801008002b30d11f080140800af30d2fc8801c0801d690cd770803208001330266d481360800655009ae0800608ff6401a4080186702db1c8038,
  0x802e3301462080462919b4004808002ef09474c803c080035f0275f480060803dbb000f0080c80cd370000408006f1012f7880f008e69cf000018800e567ae4011e080025100ce708012080036d0800883005095010a08013af0699f8800c0317e0002a08111fd004654804cd8e04c00c2430a5001f0080166f0364b082cc35d098010003cf78008a0801025017eec80020801d9f000820803a02b6bc0024080085900cdec801a0800cf7006ef0802208292a9000aa4804208017770ce6588014a2620000341ebe680062080013700ce2c80dc58d964001e049f200036080326f07e36c80500802e25000c2c8094080050b38a18c817c86f38c00481ca4a40216080491f00b308845601c13c0082080017b042d0880842ced40000811743000280800e6b1a736080200803c71000e6080349cef58003869e61800720201bc00522eefc00006200000563f5f48044,
  0x8004bd035b608322a54adc001a08005cb0558f8804208004a90043b4805a9c023001021def6c01c008009ef00486c81fe0773d0000859ff200016080010f9932348014083ee5b0001f4803a0800067053f588038089e48b000038804267ffac001c080e39f005db4803254cb78004c08001e7028b30800820abe0011a01ddac003c041efc0006081d7650005c8803a0800a1f095a84802c080325d000e3c808493265400940802ecd04fd3481320815a69001d2880429cd11c005ab8f4d0006c080193106e86880c808056ad00b9f8806c0800dc911b7f0800c08008510900f880100800b5d36bb088038080102b001ef8809c053570003a0c050400e60800a1387b7d080400801b470154b080420502ec0050082eefb000094837e0c1ff002a6080041b19aadc800a06603000022a0674001208026830592b8803a080109d0029dc80380802f7500566c806a08005cb05f9108098,
  0x8019490e58b480120b0cd0000808000d30689c0802212efac001e256a4000320246dc007c1ef324011c1091bc018408002c5010914803624e9b800321226e400220800e5d0043508024885f780302080043f00a5c4807c53069401f4080475d000644808e08030b9015888802a0800dc90030e4807439b504007c03b9640024082017100009c8096080062f0284a0802055da20001e02416c000c084137b00010c8046081509b00318082880800269066210802601f6c400707275cc00081ba93c00103e562c002608105d900038880240805a13001780805e0802231095f348014080412103f8ec800c0802d49004dec800608b09bf0000288034081dc0b000090801a023b3c007e080628d022fa0804202acec006c05c34400d6316308013808002c501d4788050b7de88000610f61c003c08013bb04d0e480d00800f9500b4248002,
  0x203f800041ddde0002a48282c00240394a40084080ac610003cc80300813a03002ea4802c899fec0240080d99f0029a4808294b9c0001208247f300024c801a08105830005d8803c08129470000d0801c084e28d00010880240802db3004710802c021bc8001614439c007e13137000140abba800040802f0b000cc0806008000df031380800c02d1c8008c028e700094046758000c0802665002310801e080426100f95480146c60f40058080015d0107ac800c0800827d1f874800c319e5400141e087401da081f8cd0015108384080ba1700939881a401a420002a0808b9100026c80044bc69c0012080046922b0608062080010d080014b028295005e18072000cc08078d9000c48815808065c5003b0880e40800089027fb0808e08002f501ef0c800208052c30003d08022080013723cd9c803804318c001013455c001e08000fb021660801ebd41c40018,
  0x807f310084008002031f24000c085be9500005c80582ed754007a080335b0089c0801208000431205fc802a027e1800300802e01002a58800408132970008a08038080071300677080160863ce90000e48050024634003c2a47ec021434bc6c0056d7d90800280800115033c48836e08005e7053fe480ac01ebf402000800751a6ff9c808a081c343001cc080e80801877039ed0803e0868405000034801c6af74c001e080096b005580805a045d8c0056b409e0000c6790a800220800fd1055fec802c12bb6c00280802bbd00057c809209e5b8001c01b0c0001273f1f4008408006836269f480060f0f48000c0800a49077010800c08016db031ff8806c17b3800054080052702dc788012133c2c008c08000c5060cdc8142197298020c080037319840083d80860f000483998c0000605d82c00400802831016f5c803cb80974004a,
  0x801fbb007a7c80500800095080030503cb5d002844b0a4000608000fb48add080141c63d8003417bb00004a047aac0018140ccc00247baaec002218ced00020234bf00058045e4000506eede000dc0802bfd07c338809208005110030ec84e6080048b00347881b058fb38018637ee0c00041689e40030080010d05a5c480600803001019f7480021d4020007202d0ac00b208020e3012888800608019a30190ec800c08012d123f24480180e1f0c00aa0801087000f10803c100001f7c75a8801c081caa500114080320b0764002e08e680006808f9f0001c08082330036d8802a04fe3c005ca2206c00460807835014d60801e080510b00a2b4801e94f3f80030080007104cb48803c0800989009ed0831e26bd9402d8080041900c5a48106081fd800180800a390716b880b008003359081e880ac07ddf0007872ad400060,
  0x24f8ec0190080016f01ea8c804849854c002a08005038ef2c0801208016e1027dec803c420594003c080541300098480261479e0001c08069710008b8803e03c17c00360803d79015c40800a08001510f036c807e5d1bf0000e0808a410035548022080036d01965080360855751000054822e080078b005d488552080565d017ae4802443d184000e080006b02470080242cdf88000c08000bf031ba0800a08067c1000a14800808013d9000c3480340800265080030503a4950002080018d00b6b0800c785108003a08004fd0052148008080049d01348480549266a4007601b1e000a808042c5001b3080480800071054c00801a08013270024ec802a0800a137343a8803015a708003c08020b9000b608054080011b080017f0443c901fc0803419014a0084c81121700030080334700051080420800463013a64807408016f700377c8024066e2c0030082874b000e0c800c0803fd30003d480224046a0008642f6740004,
  0x31bd500084081d9dd000138801a4df60c000c08013c300442480a6026850009c080081500424880621fc4cc0058287a6c001e04c24800080364a80042080d39300023c801c0808a5f0073bc80128a289802d808002950685b882d6047df402e80829da300013480460800e4b019980801408000ef027f98802808076db000be880426b451c00360805855007548802408001f7032a9080120800de52dd31480120802ba30009d880a808056d5024df880425d998400240230640014080085d005b04801c0816a41001ee48002080019988f978808e2c8374000c080332f00f774801a2bd860001e080634f000eec80720800151078f80803016ee2003720804327000c7c817a32870801b6080963d00213480040801999003c0c800608000f108001011fbaf90026080094925feac80285bf5fc001a0800b570e2348802233201c00240a0d0400c60803df300f420814008117a90013a0804e,
  0x5179c80048080009708003fb0201d900aa080048b0519c4802412f0ac00ae0800359296e6080040915cdb0000188050050d38002a081fd5f00026c801e0bfd3800460805cc302801480d208004eb907608803008012fd0170b882a0649f3802940800a811493d0806e08007bb05206c800408016eb033f24806e47afb0000601e17c00a214782000602ef52000cc0533d8004c080138b0036f0802402c0e80006080136900648c801408a05c002a08088cf007de080e408017b9061c8880400803ad500049880600fef880068080285d0ec84880242c52400046080017f4cfdc4802a142aa0002ad13484001e08001851090b080380a5fa0006c0800377007df881a408007791535c08214087e86900016880900800fad3aea98801a08006b900319c834608009d9be52e880140e41d000240810df50006088012417d1c001c9d81a400960804445006540802a080be5b000354801e,
  0xb6818002e082ce8d000414801a080708700e4c881cc65aed00194bdf7e8002802be780006083ce69000264800e08412cd000350803420e9c8011a08043a904763481e2080d85500047080300801bd9009770806408000b506c3d88030bef578002602fccc000a15e9b8005c081a8f7001db080760800823002754813a0821e75000110802415c17800b8a06638002a08001330d8564805408476770000fc807a080028d018a8880840800d4f2d66208052080007f0853d4818c080033d02aa4480500800a3d015fa480843eab8c020e0c3120004208001df00af2c804208098f90055c8805437239000e408007ed0030d8802036cc3800100800067164bf880dabe1c8c0004080109d01e89481704db2dc001c01d454000cba62c4000e084371b000080802e080006d047bbc8284c9d3cc00120804553000ba880066d4314007808015830043fc803c080762100032c814e,
  0x8032cb001eb48096c7fd58003c0ec040001e2ef554004e037a8800ea080021d011c1c80061fb79800200801349120278805208000fb3d2834806002106c002c080359b007e94801e0800209019090806a08008f985d7cc807e0800427a5558080560847c5f00017c81f20801d8900781080180a37c001f0080095986efe0800208028970a8d0480046fa23c001a0802345035a20801c0800bcb067f08801803553800aa027b24007e08009f700be8880e20800683005ebc806c14ed7c031408010b100274c80e816b1a4002008009eb00262c804208001e708ca50805423bad800040801df9084ba08006089f7c006c08007510055bc80442d28640064080016f00e04c813824027c010a1b52780298ad8458005c1057400030043160000c08131dd000218804c596eb000b608023ad000b3c803a0800be1021ed080985d1720008a04a344002a,
  0x8037f7002e2c829c0810aa50018a4802a08003012cef70800c0801e7100c7e8806463b7f000c8080038b04aa20809c3ed03801d208000b3067d6480aa08099ad000590804008c55e1000030800203163c001e08031ed055370801c080044301576880480823ab3000168806e0802eb701859c8040080364f0014948026080044f007240801c01f5180014069be0001cc96d38009208008dd99ba6480d025914c001220f94000c808048b901b53083101c9bf0033e0821e890009bc811e080752500877880083c8b18002a08000351f46cc803a080240b001380803c08048ef0355f8809609b6ac00361c70700006086f8ad000174804a03d430001601df7c002408001370d767c80086d30fc00180801183320504803a7c9db800f8084fe8f000038807008000590802c8801208007cd82a79c805c08003f11f2dcc802a0807673009ec8815638f56402ee08019450008e080d8bfb9900046,
  0x52d2bc010e080007114eb0080020802287001db480120801a3503d888801602a0fc000201b728001c573ab000c606bcc4005c0492f4009408117f70003fc84100800e7522252c809602a008010807461801320800d2100d214807808001391adca4801c2ada1c003c0801db70083948090080553d00c7bc80ec08013870030c48114122e7c00040aec6c006008346c3000054800605ae1000a80801fff0d0ce0802409bfb800126ec0c4000c10001010fa0a4803c080a7b900159c80066de048006e0800a9f00498480120809b27000188804c08000e90165c080680816b170001f08036080a6bb00299c81ec083a6b7000194814e781a10013808002b35dab6081c202457c000c08000d3083454801a3d2f50001e28a254001004ba44002608023bf000b7880120802e330487c480163fa488000608039fb07242c807a08100f1000d48807c080158f07a2208222,
  0x809c4900025c80040800c5f29affc804e08052bb000c30803219ce2c00280800125011904802a0802507001368803273e6ac01f20e3300003a5d44ac02a00ba1bc0264080dd87004c5c80060800a1f002358802c039920002a107164016e08587a700005080a859782001f01b99c000140802b6d00542880100de918000e2dcc8c00280815797002604801a08001372425e88028555348002c6c3070000a087345f0001d4800808008f90115c4801c0795540158346e64008a095950007e08021dd00221c816008001f700e40cc0720800239787410855a7b06dc00420803b23002738801c08000430800101541801001e08010934608e4803208004b10a38a0800a080011b020fc48060ac1eec00500801dc5039964800ad2cc780006080e10100012c80cc0663e4000808012af01126c802e196b48000625fd04003813abdc003014509c00e8,
  0x8003d100649c811e25107000626266bc00909e45ec000c1ef4cc00ae1bec38006621d07c00482f14dc003c10baf40076053d180002080003b2618a48340080309504470c8012080042700e730805612d80400240217f4001cc541d40020097bec0042083182f0000a08028090ab000020920b400280801d8710a5d4805608067c1003910803c069e78003c1e346000100801faf04cf80866e0800c6d044e948016cb6b08004805c028001a08000c701c5d4800a199560006c080240500a69880420332940014021544002e08005bf11ae4080ea02c28c000e0f94900040080025121c3f0803e0836f2500004480040800821041c648036099ba000060886639000024800e536f4800520801e6d0e27f4801a0801f850ba5e08064080061701cf98801e0803173002db4801208001618b3b18800602d5f4011c,
  0x3450c0042080022308003f5027589001e04563c00140800dab0ae22c8030469b7400461e0108004208062e9017064800e08001c1080025700cc29004608007db005afc80180801a2100de8480f0080016701eabc804e080058f3d4dc0803208005fb01417c802a08004cf005858806a5d7d1c02400278ac00ba080025f06234082de12d96c01006c4d64015e0800083029108800a96e8bc000208005ad00a090806008004ff013a50800c291f08002a1092ac00823800003610b0080500846ad100022080240800b3f0019d880600b4d1df00000881da08005110b9234800a0208b00038080125f16f420803a1682640080021304002882cb0c006e13a38000340802a8b0203e88078080a7e3007818805a039b7c01c80802353005ae48066080035504c068806e6eef4c008e084045900036081320801e1700b46c839005669400181a0f1c000e084407b000070800c2041a80036,
  0x80a673001ca0810c0800017080017f55480901260801b2507965c80b09e229400040a1c04005608040db0151a8801808b287d0000388064080047f004770806208297bf00005c803c4457a4000c01acec02e208003a10213c88010026e38003c0804eb3014e8080d226ef8c001808005b3024e04800c087d53d000054800e0800dcd01cb288060165e4800580d49880060080007f0c529880ec6a6e1000780800577002980846e02ae5c0022080fb7d002fa0808404b108001a334604001208011470f8600802e25cbcc004208001a54354e080780800e1716fe90804817c520002a080cea500351c8018081b1c300125480920c0278002408ed50001628089c001405ee1400d8080391d0007f48264399964034860d9ac01380f667c000a080024b0067b0806c0e6208005a091179f00003c802a146fd0007a2c4b5c018c0201ac007c,
  0x37024025808009351aa8a480281a9814006c08001991f13dc8026bf86d0000401a7a8000c081be7b000cf08024085a953000168801213dff4003608000430800223054c790012080ee73000654800c10e234004208043e1000df8801487be70004815ba80001c080628d000d388042080704f005d6c80780c60e4008608009590030288126080179b013f34800a08001d39a63f880260800607080067f00588500ac13677c0012058b6005120800fd318ffdc826e2b2d200090080e2bb004c808030080357b0013e0801a0c7d2400360801ead0009808010080312d04662080360800a9300219c806e0801e17000868803008000490389788016bde3ac0026082e25300014080283682b00014080676f0002a8801808004a302c248804608022b7098a0c80360800a1305d420824e080215f10090480ba238670002216e3e400f6d9b06000182e1cd000a20f2ea400620803413062ff88144,
  0x315cc005a080d033000300804208000df0800251016a1d002a08018df0019388066081ee1b0004a4803c0810349001a1c80ba0803e1100069080f0080060d37569080d40828b8f000538801e0e47cc001c080175d005eec808a0806367001aa0803232de3c000c08021970025e480400800a6700519c801e080116f01db3880441c8560014208014e3007644845208004e104463881a223988c004a05ea200006743e4c0016082200900007880d20da46c006e1ac4f80028a94d180026080279500101c80360417e00006081718b00205c80180801b6b00331c804c3f3bdc0060080006508be6c801808006c5006a74800c080025f6f057c800808018d100179c80160442c8003c08014750e03d0801808000e300fae080540924d57000018801a080096b0286e480c408029e905643c80080815d250004dc80e80475a400aa080062b021f9880ea0857cc054604fca8000a081941b00036c805408032a7004314802c,
  0x81a6b3000974809a08015050031808086081762d00293c8088027e9401820231e0021c08afdef0000288066080006d07fbc4832a08f758002e5c03940014081517500038c80220800d69020f4080a813b2d00002080277f000b8c811e0801a11006030803e0800c25017aac8040033954005a0801fe7001b008008ca2890000a15dc7400a8085a05900003c800812fac4000408e20c0048183ad4001a08001fd019a50803a0800a31006bc4806e082b87d00016082d008012df3a9fc0820a8de62c02340802467000e2c80f6ae9c28008e08016b50054fc803c0804dc900b544800609a2e05000018803c08000e908003df017f410060080002508000b50bb98100800803821051980800c08127130004a8801c0720f0004e02682c00200801d9900526480100a5e9fb00000c80aa0800d3f00b1a08010172ec000620804729003bb4801008639d300002480180247140014024e6c001608000b3016ae880d2,
  0x800649003758800a080061f0028a48636080094900b508801404700000120d2c94000c0805c7d02bf7c802e203aa8003201accc0022a42ec0003c0800167126318802008041150090c8800408005e7022200801e306dd4000eba34a800de0800c77670b2c8042080098f00be788090326ed80060814f480022080085f01fb0c803208025cf02632080820801fa506bed48036119f10002a08002e324f57c8002082bb8b000958800c080111508b90080100db4200036987e0400ba080399105910085f0080016100e1a0829203b10c001e08007cd25ac408018afad30000218d27c0120038d8c000c08028df047264801e080092b00240880220800dab00462c800e080a3c70089388016080023353577c802402bfd4002c0800e71002704806a04aad8000e055dec004e080011508004ff0136c1000a0800239023bec800c0800251192ccc8006080083f005e3880840c4b000026,
  0x800557006dd0806403aed8008a0800061080010f02ea7d001e080007f3463688026080058100eda4802e1f51b0000e0800bfb10268c805408058c70006ec831208009890088788372219e5401024de0c001a421222800ac080042d05ffa080180c5bb00038060680001c080a00d000288801e0238bc002a08007db390378805c0800233080039700da01001602b554004462081c0094080540d02f724803c0f9f9c00120810c1f001ed88006153e640008080095500613c802809d364100000c8084080906d00afa48026422ca8000a28b1740030080004908000591249a5001897e48c004e080082986dd68802008051490079888040057fd8002a08088eb001dc4800c0b9acc001e08067130034e080260805d4f001acc801e080757701970880b40802ac501fdb0802208040910032ac8006080028704a2e0800c0800e87005238812e08514f900004480220801a350faea88084080068300672080720958cff00002481ca,
  0x801307025110822e08063d90026c48362080033700953080067d9e64001836082400c401c2e40090080247d09b184801a3c201800401aec680048080006d07fc38801807d298004a080cd1f00055c8018080279d0021bc801601cb18000608002a10b8d1c8084340b3c0002676f30004e0303c4007e0a75a31000008804c08001eb07458080b40801ad703b7d8803608431a500005480e608003b901d66080f611a2e4002e0801af3005a7880440805e69004810808208090e9001c14845201b718004e17a01c0076080c5090010e0803c0800a13031998801208003fd00cf0c804808065e3000474804e08daf8015805c3a8001e08068170004ac800a0800b1b004068801a19bae400ea080026500de1080068b2c14007ca89d2c00307609bc000c08071ad003d74801e08003e51aa198806c08000c5c97980800802a8b0006a07035c002408008cb16ea2c8002,
  0x8b491100001880260fc91400060800c7700d2808004080058f0745088012098e2c00841c641c001a08030e50869c880fc073d200016081147100045c80300800e9b303b1c801eb0c2c800180800a6f1cfa58800e0800ef90c5dc480ba04bd28001208c8240024081d4130005e48036080236302c5c0800a080127d00b06480307cde2c0102210af8002402b80000089567100052080006108004c704f3d5038408035ef00135c812c0808e6900d3ec80a808084950006fc834826de7c000c7aa1ec00a81d1b4c00d80add2400321168700018082895d0000e0802a08b91c003c08cd44001e142cb800061820cc00301471940006087c2a30000208030080018500b4808138115610000a08004cf05003480246f264c000e07fe58004008001d30382f8803808058bd004bb8804e080087100653c8024080b92f000a8481aa0803cf70008f080a0,
  0x80006b052ec0814c08017e10011d8811408016070273808052080094d00270c80600800e8700e124801a08008bd077ae88046080146b00854480cca6047c01dc0d1aac00302649740424057b1c001a080366d017f9080a63329340018048c0c000210000b558a2f0809603587c003012141400340800bc3252eac803c080063d120264804802ce2c007a080b867007fc0804208c417500001480720801bef003c68806a22f2cc008408a38430000248048033dd4005608002f9005140805413da68002e08000d35f70e48014383e0c001608053990021d8802602533c00342d22a4008a080006106432080680a369000c408007ed05c23880960805d9500038482e408005db0065cc830c0800b0300b57c801c080064704e63c804203f300002c06b0c80040d4c9b800f6c7170c005a0e7ac8003c13161000560805a1300041c801031ef0c0036,
  0x10385404aa8808a80020b1ce78003c080810d0031f08040094c3dd0000308006088949d00002480120801c2b006660803e0800737005d948042144ce0000a088f83900003c8032080041b057c3880160804d650068ac80120800dcd014118807a4e142c003ac29bb00002045d4c00a808002dd00c92c803408010c100c1ec81b6184f98002c0572f0001808001191c6c00807274711c002416414c00220bd21000386a9c600006080029501a29c80100802975045c54800808098410004e48060080424300e29c80180813b610000c481e6082146f000098823e08006ad01d9dc840808018df000bf4803c0801b5913239c8008080ab710002ec80240800337061ba4806408009a932b44c8006080006508000b50df639002a43467c003861ae1c002208009f50b223080622f04a40054087469f0000bc802408015491f839480120801ab90411c8805e02d6fc0032086cbf300003880b208a624002a,
  0x54e41400ac11ab3402ac08014330064d4817c0694b402ec080045d3f0ef4800606b5e0002008001f7762be080189cebd00060291850003a551bec00b40864c870000e480f00802195024a44801e73ccc800140caf700078977960001808000890665508030329bf0000a081a6ef0000b4803608005e70b1ff081041b5d38004e1f5a1c0076080181d0288c0801e080099b19b5f4805c2daf2401fc8f30f400e003f61402e0571b2400e608007d3036cb880d20dd02c00189692ec000608133d30032c88004044fa000802329a000100800935015a808020087e3cb000140800c080139306f868803c02383000664310cc005a0e16d000b40805827003608800a08003fd05820c802454eebc006e0800a391bfa30805806f96000060811d0d0008c480ae0832ab500004881041109b0002ecc407401bc,
  0xa5703f000008802208033cb001bb4802a11a3f00012080062b0091a48018093085500000c8006089f379000090803608032d100f24c8044080006528dd2c801804d75c003a4554a80024114690000c4413a80018080003508000610f898900180802335005b08801808012bf1d2ed880240800a75026640804808329570002d0803c1e25f8003001a7d80128080364d006e0880a008038d70015d881ee09eb7c00be082463d000330852a0803a2b0041b4800a08043ed0073c8803608208010008f4801e0800bc308c2208012080ec0b0004a480ce080b281000da0800c3476c8001c08021c70034b0800c086782900007880360dfcd4004226cf28001819c488001408004c1048d30803c08058f900213880580802ee700076880620983971000014803c08101ed001edc801e08003fb0228d0804eb8abc4002e088b577000048800872914800885d3b2800e00800199303e68808e022c1400860727f000d2,
  0x800a3d275bcc80061f3ce8003601ef5c000c0800eb70272b480760813aed002a188032080010d47b6dc81ba08c91b10000308032080035901682c8010080340f043b0c804481c344001008000e908001a5022e6d003c0802e7900062480141467ec002e0800bfb25726880d4082a109000a40808437607800d808003f5c08848828e06204400ae8ecff00370228690000c08003f10065b8800e083c6a70001348006080770500f9108012c0b09c00160929a0001e080040f00a1f4802604a5280004522cf0003e020cd4001cc9618c000608006f70221d0801401ed1800100a9fc8009008104cb0007c8801e0281ac001808d6d6500005480de0800c950027c080b005d520035408024dd000f08824c0a3660007603150c0236080086900257880cc080737f00dc90800411ed2800569c33c40090ca43a400124bba68001607acac0002,
  0x3f98000720801b4702ad04801c0802807001fd4803c080016100ee448050080d58b00047c800a04b28800300802c69000ac8802c404380002276c2cc002a0800abd00c64880120801a870016a4802a28bbd0004408129610001e88016080015d00a35c80183c4f2c000e0802fab005530809a08004273b562c80b4078c54003e1059e8012c0800047080049d044e010006ac42ac0016080013700cb88802419d88000f6080030500c5348006080eb9d001428802a0804c21000f9c8066d72a28007e080004310799480fc05eb0c025e0580f803060800511005a5480322c84f8000c08013af039130801008002f90163508020080093500ddf0804e08010f314cfe48090d5c68c000608023ef000b18804e0a02c4000a2ba0280068776c18009c356b700010080314b0132f080ae08119390031a480900800a67abe9dc8168080366d00bae480d80853ce300006c802a0801169001fe0803e,
  0x2dbf60029a080011b04f96c8016080169f265980800e01abfc021006b384002e0800199099ee8801e08003354845b4801e080060d7a39d080481eb9a000360808fad0007148024091659f00003c800e0841495000250808208003b310965c800842b93c001e02fec00070048660003208039fb004f7c804c08095e9005dfc82b2023280002641a77c009a08010f31d43008078081345d0009f0800c0802b130c1f0880440d271000101ba410001a080041900c6dc81ccac9a4c01bcbe0674023a08005f300538880a20810da7002c4c801473751c0054039304004eb4c3080012081097f0005b480160810e2b0005b8801e119b74000c712c14004a08bbd00036249034004c9b438400c2081afa70011c8802a28a09c002412c9ec005a0802f41001ce881c6081c93d0003b4802c08cd7e100003483ccd0e79c02a66f3df00048,
  0x80ae4f001768814e77a7bc002a970f680020080080f003c68802808006f702a1f880122211cc00145862a4001208002d7011528800c0846a650000508078cfda00004e0800ae70048f4829808000e301ed1480b40e3ba40032762a88000c231bf00024080c4f10002a880161199c400020800fa109c4888058080088311233880064afab4002c0801ab9015b8480600834eaf00010c823e08c3157000048836c08009554fa4308002080fc59001234804e025b50001e080534100289c80100803d790244bc805008000f10800223025afd00642074ec004a080020b0779a88016080013910b51c80142ffef4000c0f38fc000c0803dc905c4948010080616f0029f4808c080249b0073dc801e08032cb001f40800c2940580034080a51100054080c20bf4ce500000480cc0801c55001b2c80e8080a37b006fe480ce0800dfd0148e8803a01bf0c001e6ab1c800c23d251400240c8ebf100000480ae,
  0x2d2190001a08000ad1ff0f4805e03d3e0003817e85000163420b4005027981400a2080051727d0a080580f97500042bf378400fe080009709bf308006080f4db000644803408003a9007e548020066ee400c00298ac00420294c8001604f05c005c0804e9500368c84740ccbbc02a6080d27f000160801007be40003c1408f8001e37c1dc00060800059040980801808000c7140490800c03946800447e4f10005408016eb0a98388016074f94001e9893a00006080010f0446c480a8b62224001804218c01aa027e400014c3f8380024080446f020570802208023bf04c8cc806606b940001e0804c0d002b5c806e0800065033298800c03a0d00012405614003a1f9d28006608003d10c61ec805c159304007608000b302c088802c0fbad0026823dde002e872c1b0008c,
  0x2714400300800d4f047a548012080993b0002a0800ca93ff800480c10f80020082888f0002188040080052700adb88084cc15f000e00909d000404702b000f62b4c1c034e080008308000fb02fd790054058bc00068100003508000c10d07310028080610f0176a0800208017bf086344806c0cdb34015438add4032a034038001e042c6c0024080147500183c801a083eeb1000190804008035bd04bdb0801a080283f00148c803603e2700006081267100044c80a2080aba700062080065a0cec005a0b79a000220802da100fccc8050080310304db7c800608446270000d080181aec40000a1ead64015038bb9c00480e3f1c00ae080101f000f60801a0a15fb9000014808a080a4d50010a88024037c90004208005090293748028080041900614480c2080146b08eca885b008010fd058ea8802633be6c002205ae2800969c531c003030ae6c0036,
  0x2214c000e0920aaf000010805a081de1f00169c80b2080004960d21881f80d11d800e05f1e18004011cb080186030744015042a9a400f008146870002f4820a01c638012644e5fc000ead9060006a0913d3d000024800e080353300eb1080480800c250ea56080b8080077937a670800808000e508004a90274a1001208000f102ff44802a0821a8b000818801e080127905fe84802e08206f90015f0801ac090340010080050300e13c8036082db4b000b10800608004933b9afc80620802f4b000ac08010080d1c3001e6080320c01e21000004812c08001371b78f4852214fae0001608008c33733a48062098fe7b00001080ae08018e50132ac81e0080006708000a70869b500466a2be8000c080246b073c50804a080003d18ea74805208004ff0c3708802a080098f74f7b4804202a36000064d2df400260817c6b000608801208013af0181b4808e04bbe8000608477470002048020080aa5d0003d4801e058840008e,
  0x80030102d96080ea093702100000c812002ce440012080018d270ee880320441c4005a7c59700064080035f1047a8801402cf600016333f5400260747e8003a083966d0000848104038aec009c0d66540180d7027c025e0805e21000568800a14ba340024080001f0800097098455002a08003fb01c96880441159400052080214107b47481ac081806700292c808a61e6100246080877f002fbc8004ad444400300803fe900b63480141d99840058082498500012c801208002cf01524080185aec1000240828cbb00040880060802a83002cdc80365e7c10004a080341902b4548046080009da1307080240b16180320120998016023b60800488d02b80024038a30001e0802501033744802a080001d08000533a7281006808054c50188b0814a08121c100055c807e08024f70343a0800c02b358001c081824d0004b0802062f0f000d0081c6930006908012,
  0x807ce50001fc807e087ea800b87b1c38003009283800c208035e7000434811208002ef08003cb011821008c080016f014e288010080080f01a5c88086080246b001c1c8156c6cb9002820f9944000a08010030527b8800203a004004008000476d0e6c807e22f6380024080006b02de1081d6366d0c0076440268029008018d1066ae88028030468007e08298610001a4806608347630006c0805008000c5018aa081a2081a5cd000294801408001b108003fd00e4d5001805b0fc003a057e100038020f60000a5862fc000208010c93c8b88800a08176ad00012c80ae0850635000138801251fa5c00b00802fed0005cc802e10d388022408018c700823080340d2b58000e0802b4b04602480400800581002bec801ea22fd000300800971a72bf080cc12ad88001a0801f4b0017d48012080020b00f5e0809c080262700128881180804511018168817c07868001021a5ab400ee,
  0x800125747180818c15394801bc8f019000180978c00090084d1310002a0803808008db01c690800c080024b01641880040802eb70898b080085be80000060809a55000bfc806a100004307c0e080aa0aba9400720c8a98000c080010f00f9b080160801459002a9c803206d0c00064ae58980168080043f09eb9881040801ab1007520802808015170066f0802608035bd024be48084084d5cf000034803c08016b50c0d4c80660804bd901bfc8800608001eb01895c807c0806a8d002b8c800e0800b655c3ea8858c08000e30800161028f81002a08000c70233ac803208002955fab688028aea128003208013f30019dc8018080594d0312c480420873a7b0000a080280383100066c0dee4003243aba0001e02ea0c008408425170004cc80060801e1304385080040301f8008a08000df0127a48014041fd40012029b5800040801ead00ca2080440804e790012c882ec080026907ddc0806e080045571bccc8048,
  0x8007e113f8d8801a246f8c00284ea86c00140803b4500298c8016080038f00843080020401a400ac08628c003c0800fa701d2bc81160807f61003970800c0815869000218801c93bdc0002408015c100aa5880321dd974005208005f3002fd080a4081e03b000568811e1468ec00542c439c0024079cd4002a0811f59000e58801e080260b00194484a42ed6dc020a0806db100e490806266df3c004e0401b0005e08000e9135ec4802008009ef006764801e0802a0100f60880040800fd105a9f080a4a5b008001008005d1338208803e08372610000dc80be08074b90020d0809001b4b0001a08b556500001480280ebf14002c080425b0080cc8042064ff000f41651c80092083651d00080c8048958b940010087cb53000054801414c7f4008208218800b60803bd105891c8076157d1003660800e0900687c800210f90000181556b00028,
  0x80083f38c2508192abb21402cc092c37900001c805e0802e7903bef880140809665005330802a73c6e400100a89e4001e950c40012ca903f800787a37a8014a173b44004a08786bb0001108024081b1b7000b18801e333a9c008a08000a70566d8800c0a8ca00076111234001a081800006008009a302c740803619be6c009001d0140222080011b0800167012591001e080e70500335c80ba02ecc00034169cf8018c0802531001d40803c08027e300aba8804a1ddfd4008e0802c59009138801a08006d999099480842f5514000a01bdf800423cf36c002a0800175015810822446d008014408014bd000ce0800a08012df0e1114807e04acd0008408008db0128b880540800083020e2080089365900024084a44100006880160801085001be4806e4277000016080abbb005bec830e080094d2263d8815c0806859007c0081b00801d891092e0801c,
  0x8010fd073b3080a2080085f0fd6a4800e32e45000a603dd9400064271880044321f50007293aab4000605fb60013c021d080018021c18000e0800c9d02e76c800c08001d302d2cc80d2080058f0561a0810c0801db300574881463ca2c4001e0801c0905948080cc0800bcb008308800c177c70001c0800653198ac8801e080011508007d300e2150134060d4c02ec116a6c006e0c7940004c08001c90b16d88026080df870002cc807e0812b230020e080ac06bf58001e2039c400c608076b5000fc0802c346da800160800a3d0271d4803808002f518eda48064080033d015e64800808010c90040fc8082080031300dbf08050080094920e2108154b5ab68012201addc01001a7c54002403096c00141555cc000a1be5e0005426a19800260810e5300010c802e0806845000570800c080201b000bb880486b0268005a0815fcb002a248012,
  0x814c1100130480de290450002808008dd001e00800c080004f080006b0ebe19004408044a10118a080a003ba60006c080042501d7d8808c0823ccf0005b080fa09db08b00000c816216e228004e5cdb7c00660a42500242052864019e08000d3014830808a080184d084a9c825e1017800066032ec400160bf3e80044020300001619230c000c02a12c003608000e30146d0801802cd60009608bfa4003c08023450028ec80740314b4000cd32c140004080082104a904804402fa04001c0959ac00f808018770040cc8024473264002208090c100019880a4080009508001a303adb101f613a85c001e081f8a90010088054080015b067ce080200809a8b003ca0809a080032900afec80cc745e9c00d4080121f08843c803609cb00003a01fc8c04a4059fc400321e82a0001c0af248003c0802e25009f30803817c4400058,
  0x8004930e8e6c81d4422f34032a08006b90b68c88002244edc00300981f9f000014808e080af57005e68803e0e439400060857d670000a0803008696730000408124080026904b438801809538bf000018801208002d70c3aa480020800c5b1a9720802408002dd04995880160800e3b010254804274b668001805950800bc080124700190080b2b4507c00e643187000100803db5006ff080782d81c000140802bbd000628804e08001af00e6748006080269b039a9080240804955006d2880ba08023290006f480360a9c9bd0000088018029218034242310402ee0800161027ef88064ad6850001ec0168c0008080025744f2b48072080311901b040802e080b915003da4802c120b5c002202cd78000c0856a890000f0800e080448300eb4c809a08003a902c1608236078e6c0198198de4001608000f1595ab8801e080cd3d00381c801e080663b000420801808003d100d9b0801a02c2640018,
  0x8217130000b481620861ebf000150805008062d7014150802208251c300006c801a0800b4707d7e8802e02c40c0026082d32b000850825c08000ad080061101b1090276031884002608c475f0000a0804608038a701110c802c7df6b40082080d67b0084d88086048b9c00480640b400188e003c001803a2c400063f1fd0004e7215ec000c0804fd900087480220800b1b0837a8802c08001eb8397a08016d0ef9c01aa105ea000fe08093f70076e481fc080026b0463148026080031d594b6080128deaa4010608002570eb0508242080142f0d328c80182cf4c400100899bb900009c800c080005308000590ef04d0096109cf80020067ac80030360d5800120800c2508bc34802408001fd042dfc802208eef2700001880560806d61009004801c,
]

theorem S0 : RSFrame.seg 52999863000000 52999863997774 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404014514004500104514410554554545510545154554555114555554555555554555144555455115555554155115445555544551145515515545555150555515144551555514514555554455115554554555555555555544455554555555555554514505551554551544454515551555555504554554555515555555554555554515545514554554155555505555555514055554555505515555054155515515115554555554515555545555555515555155555515515515555555554555555545555555555514555555555555555555555555055555555515555155555555515515554555555555555555555555555555515555545555555555555555555555555545554555555555555545555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999862991808 0x0 D0 7587 = true := by decide +kernel

theorem F : RSFrame.finOK 52999863000000 52999864000000 52999863997774 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404014514004500104514410554554545510545154554555114555554555555554555144555455115555554155115445555544551145515515545555150555515144551555514514555554455115554554555555555555544455554555555555554514505551554551544454515551555555504554554555515555555554555554515545514554554155555505555555514055554555505515555054155515515115554555554515555545555555515555155555515515515555555554555555545555555555514555555555555555555555555055555555515555155555555515515554555555555555555555555555555515555545555555555555555555555555545554555555555555545555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999863 * 1000000 ≤ n → n < 52999864 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999863000000 52999862991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999863 <= b) (hhi : b < 52999864) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999863 52999864 RSData.cov b hb hlo hhi
