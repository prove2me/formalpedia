-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065037
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:39.931622+00:00
-- url     : https://prove2.me/submissions/cc6e3312-a914-4fcc-91cd-9021c9fda2ec

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065037. Every even n in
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
  0x3e2a40008080050b0bfc84800c080125f00103c8012080009d08000b31da5d900780802e19001a68801602534400320800347072ed880580cffa80012080110b004014801a03bc30004c08002a1007c3880182bf1e8001a08006a101016c80220800071020730804e0366cc007e195fd80048ce0bf800264e9ebc014a5513a8020801cf6803d401abf0002e0cafd4001a019fa000768b23fc002a0800a49114ae08078080040702553080183f9fc00038080097708b790806408088cf00ee98804a01f8a4004208020b9019190802208014710098648096057f00000e081ab55000214800a0800ce502ba1080660801fa5001be48044080244300281c807078adac000e06818000040800c77423018802a08305c3000384800e0c2368001228f9cc005a25ddd000600815ddf000130801005fdf000081a29c0008a080018d0ede2c955a,
  0x800223038d30844c07c838005a5c3ffc000a131f10001401b75800462ea6f400240801e1309da34800608000950513d88012076b0c000e0802ccb0a4f188034080042720fbe0800e16e86c03700800d0100327c80200802bbd00094c80640801b9d00fec4801e08010e7003de080023015ac002e080052700450080380815911000a30803a080008b08001e703c95500e650713000702c2e300032bc042c00400800c8903b37c801a0ca1f8009c02e220007608115390032c483680801a0311cac481cc02f10c006202931800fc01cd9000460800cbb0025bc80d402c5ac007e0cfaa001360800209033654801a0800557ca2dc080180e04b000600876361000130800a08001371fb8f480180800455067074800e0228b0001608012410852fc80300800aa9001614804808012df0178bc805a086415700012080320321bc0292080018d08004c700f40904580800a7500699880b2,
  0x98854500000c80360800b23013ad0802c0801039002c18804632699404d60495200016081b4d9000774802a080164f2cda2080240800b895e9458800e17c7ec000408031730018fc80021486100022051084000ea37bf0003643ff34001e1d0068007008001af5cbed880321bc2b4001c0803ebf0368348012080a9310027d8803c198ed0003e0803bff02b1cc806c0800a9901facc800c080669500a96c80d02135f4004a6a0f70001802fec0005a085f4df00007c80a025dcc402643db33c027e07a678003c080052f0152f0802a08089fb001a2c801e01a680030c022268004e080ab01000bfc80640bb62c00140802e6f02c1ac800c9bb964001e0217280046082c39500021c8018080075505b08c804421e0fc00ac2f403c001208565e70002e8801a081088b001844801608003ad03f6d8801e08076b50004ec80540e1cfc00ea,
  0x82eaff0005b0803a080076100309c815c08002f9005d84807208000e9324ae080080997123000010802a0867aef00007c804c08388af000564805c0451cc006608021130de32080222650bc007e08001993bdba0803208001f701594c805e080074fb15400802429a16800082b7948008e14a3cc00300802351004af4800c09660c000e0bc2b8002a022c04001e080009d08002810b8cb900dc1e2fd002a208000f101b35c81e4080009733485480aa662950031c08003a1005cb88038354aa800be0823fdb0005dc800e0a40df90000108004080010100ea788038c72c88004e05915c001608000c5449e5080060e8b84001e04201800b408000df0800277034621001403fe08004827fa78005834c038008c080eab9000be0805208002ab00c48c803e08005e727698080cc0b9b4800ac080463904dfd0804808011e700810080420800a7f0106a4809c4f9dc4027208001510380e08022,
  0x1b7e2c000406b22c00600882d8700006c800c0804be50056f480140ce3ec007c08027b3008754815ed5bbe801a408020fb002ba0803613b3a4002e080742d007f6880380b1a5800280802da1000d98805c080a9930014e0804c02d73800601426f8001ac6ec74004608018431250e8803e65dd54006a1621680092041b2400940800565442a0480960e160001aa081075100069c81ce127f50002608008dd003bfc802a6aff90001e08002ef01ad4c8070202e3c002622d2d801843b5e000156080cdd900198c8014588f7c00720803e630010788028080021d0125288078131e9800ba080024174ab1c8026557978002408092e7007100800473cc68003e0856fff0000648048035cbc002a0dfdf8004ca4970002420c16fc00a077baf4028a1640d80010aed2480026070b140066,
  0x770f80000a082374004a03f6f8007208015cd0737fc80100801ef70031bc802acbd18000141dc6a80046082b0850000b4801208006f701576884d41a610000d208008510046ec80ba08004c7003d6880120800745549bdc800208008e9007e40801e02fcec001c0800a9f249dec80025d09f800a25a668c001003b9040056081bd4500014880060800d4f2d2224806638e7e0001e02bbf4000c01f7e4005e08002b3005a3080200417d000342c4738000648a1f4002c1a9774001e08027c10014d880120824c8300010480700800139014994801e029b9800aa0c11bc015a0800a9716674081aa081434700171c810808035810158dc8056308f5002928ca1ec00661ca7c000740805f330024b8801808b8b8004e0859f3f0000c480060804d05017900802408001cd0b9fa880d00800acf66b4d880f60d235400b62f3b40004e,
  0x9a0e000961cd124000208008bf15637080400800a6130dc5080a40b4cb07000008800c0805afd009df0802809bd00006808002330086f0806a854dcc001a190ac8001c2897d001b8082c5f700008080cc1e57c8016e0803871000a24820ea912b0006c08014b701b79882cc08023c50daa808022103c8c002008067c1000674801e01f240000a0a69f5f00000c805608008f50e150080480323300010055170002c08097b1000ef880b40a2178b000010803a0802add012f0c802a080009549d14880080806b27014078807c04fd4000380cc29000280800047080015b2166010050086a28b0000a0805e052014015c080f1930000fc840e0801247008bb0800c91d808023c281d40002808044230369f0800e581abc000608006d90683d8800a060204000e08c408006608033ad000c448018080cd5b005c748054081f0f30017e48054042b74002e054ed00038,
  0x8000b308001c11e8e45000208573000460800ae705559c801e07d778006c083c0dd0000f0809e085deef000214808405592402e208076f10006f88070080904f004d58802608006fb19a954800608026c30541708072080030500d904802e1267b0001e08000a3080015d01a8d500060801ce1039198805408006d30699c08030cf55e000320800427004384800c156acc001002835c000c3b475c00500845c8f000034807008000b50d29e48120080130d00d404804419899400b208000352b500081bc0804fcf0077b8809c08006bb00fe708020080033d00e3308040084ab670000308024034f08021232300c02b608f6c79000018808056a4d8003008008cb08b49880a20c7cd85000004806a0803383006840800e0844ec300010c80060283d8001601ec6c00203b82940006024e60004242d0b4003cafa8240060081d58700008c8090080039701a2e480240800be9067d2c8048080cc8b00055c8046,
  0x350e0400540807e2b00325c807006d1dc004803147c005608085db0005a880a20d0ebc00720673f000b445fea8001c08042830248d080c80772a00042081d06b00014c82ca35715800e80802f5700079880180959580050080119b003a28806a0261cc0042796170001208006ad0024e48056080147133f70080540803413002cc880221d837401f28e93b001ac10509800041a33100044355048000cd13ab00010080c0310006f08074d3ed2800540800fa3002780800a49f10400ea0803edb040d28801408030df015110802a1e32ec007e028820019808027b300919081060801025002db48108080177b04dc9480380b4e9c001e080135d000d48801e15a48c000c080062f004c0c803c04aec400160802a13003090805a081eac700036c809e08007db06bd4082fe0803ff100f6e481041dc78c000c2385d40028,
  0x38cb50011408017c9087f78806e0801a210011e4805208a6841000018802008009710052e880120800ffd005c5c804c66b13c0234080202703108c80660801343002268800608004698017a48032492a28006cb500f000180397000076081a11d001a7c805408007bb0511a48050208bec005a08083cb0001d88010080289f00bce880500843efd0002f88018247a78005a08008230a41448114020a44003c03b95c002208012972bfb9080ae2c906400500807415002a0482d008001d300d5a4801608001610367688002080089f0114648064080286100f0e48120082605d00092480a20800095020928822e080074f0824c480900800e870051fc80549f1554007875f65400020800a7f684f20802a0934640016085e561000120801e0800923001d04807208000250800089516541000e0ca36c00c6029ba800a808253c7000088800c817f90001e080006508002c506df25003a08002cf05f70080fc080158301f1588086,
  0x8000df02f904802a8bf188004496bae0005e08030ef007d1c803811042c001c04dd54000c081dd8b00021c80080800a1304741c80460da748008c03df100006083fe0b000344810e045008004c0e3df0011003ec900300d4deb0003c050de8003a0800641003aa4802a1587900008407b400010084b6fd000060804e08001b7080052f00c54d000c1c87740080155584051c08006550823ac800c14de5c004e08001753d4f0080360887223000034803a0638a00002080b31d004c248004081480100033c8006052f6800320805b4b0031e48022080363b05e4a080600800649024960805a0285cc0006080019919b3608048033990003c080045d028068805603a24c000a439d5800180800c9d00172880a2081df8100048c8006080033d7f834882840802add0025f0801c025278003811ea38000408043af0055e080240816843000d688024,
  0x42366800066ebc0c00460cb61000140915abd000028801e643124000403f7bc0012080020b01cb00805a0974565000024805a0818ffd0013f880781138f80012025e5400020899e1b0000808118080033d08c6d0817c0869c801240805c050055b0804208004c705a8ac808c080032900d91c802208000c70800241031ad10006103074008008012b500b654804cd237bc01d406ecac010a08004a9009c5080100800c0701a2b0800e08000958cb0348064081c549000174806e0806d39001570807c4f6818001a0801f390055c480660800053067b3880308734e8000c0800b1500ed808118620f7000140800a21006fb88490c69528007a8b711c001215aab0000412bb68003008006d300c468800c080014b08001fd094f5100064dcea4005408052c3011844802002364400ae8036e002bec7c61c00460806ca10065b8801814f598000e16217c00e8,
  0x80164505c4dc80600651d4003619c588000a0b289c0002084e6d7000070809605eb7c0012080179f027440802e080946900a68c813208007eb0c5a00809601aa9c02b268ead0009c08000b508f958804408003b90c3fd08060080e76b005c50803607289c00909e13a403b208001a5768000812208006fd00980c80dc08005fb0083ac800c08030df0060cc802c05dd6c0078027a1c00060810903001dd8800426c8b000240800dab7d8bd8804a458c8c004208018c70130108054b0c428004218efd40012080269f0144a080220803c1f001adc80262a46d000180849f370001a0804c080130d00331880140805323003520805e080c24b0005348036080008308002b3020659002c045da0033a094951b00000c80863257e0033008024af048b00819e0801ad5001a8c80460801445000af880022876240042804cb00016051fe4007e0803571033858804808010f343e6a88068,
  0x808441000224807e0801e71002d08801615b904002a080011525192881c8023058011a0816c370001a480b408029d50013ec84bc0810d350001148078080545f0058448066090048003208006df009e8c803008006bb06830c805a080a5c1000f4080060804285004b7c803c12a9b40006093566b00001080042c1cd80018024828003e080ddfb00093480a802e2dc001e70dcb000600802f81000a90802a0885f400545fedb4004c4612d40068b074b40046093b4002b837e6f0000208002bd0120dc808a75a378002a08010b101aadc8006080012508002f501251900420819e8b00016c803a08051110313e0803209cb5c00120849619000118801e080050b01d02482f8080085f885e6480ae45c1b000140800a1f00441880240800049080033b03b921003c08c1d6f000028800c0800241007930800ca95058004008003ad49b6488074080383500dc708088081c6930012c080300801381129a208086,
  0x8000fb080049d00e22d004406d34c0042082415100103080b80801a6b1b1380803c08000b539e778801a055ed40006082831300020880ac0803b0300c8d0806e7ba414020a080029508004b100b0810210080024b0b6a208046cfdbfc00741285e4000a1c0d880084057210003009129e100003080ae08000430bea04805c08001073b971c80542de464000408005956bbb3c8030080069d0043bc800e0800a310087108028bbc6e00030080032902e38080240256f8002c03dd20001208018d914c06c810208029650650a8808863e9e8054e0810489002534802e1a49f0002a2de5ec00360679b0008008023d5000670802a0802ae30009a4807e168e6000180251f00010b1021000300801d990007b0801408004fd3fa26880060803bad00aa54805e7fb900001e09cef4700000c8020080cac90033a480121687a00022088174b00015c80420800aed5e81688020ad90f800a2,
  0x454a4008408010f107cac4803008000a308add4802a02bc5000181896c00092084a95100035c80ea068ca8000a13d3040008080d15900085480064835f80066dad25c0066772780038e93126c005c080341b00fcc4808a0358a8005235c6c4005459a1d4005c801c7c00189a974401860800841028f8880780362a800f615eb7c0054194bc400a60801cc9023c5880301f05d800369674dc0078080163d150cb480060800e71017940800c080111500e8f8808a3c7e0c008608001d30108f880169ad87401b20800665065d088142080059305e07480b408000df080017b0eb2e500320801bc5004bc88016080006d0800611027d8d0056935bd001503d91b0003608076db000bb480340800d3f5e38b4801e0800f6b02bb60800c0800fb311e1b8802a08218990000e480e00de3bc015a1f56c000b40800c2f0142c8816808000e503c4088006,
  0x82b40004608006d902ccf4802a179820006e03bfcc000c08dbfcb00004480220804f870014b8802c5bc130000a2aa8fc00140800bf553ae8c80160b3478000e0805da900282480ae08009c7007e50801c0800bb71959d8810822ce1803c8080500301040880a20801d99123d54803a0852cc3000060800c03f498003001f728000808006b905b1f8804803b888001c080007f080013d201cf1000808016c3005380809c03d25801200e816800a00800907637c088024079c80002408043f10005e881340800a750034108114080013d09db2880420809023008024802208095e3004b60802008006c5056fe0801c0803f7d0052388098080004f03bd0881360800295cb7c6c801205ef08037a0800805001d6c804c02331c0042083061d00007880261acdec00060428c000220a1700d00000c802a080062b02c8f880a80806ae1001398803e0ab20c001c082b5190003b4803845aa140004,
  0x10b3800042080298f07cf8480ba0213080042a5ff6400962ccd38048c0801f850bf840830008001995bab4080786193d000240803bff001d18802201a7e40006085fc8006e04462c002e080058f077700802c080682d000f388048080013d13edb8801608038a70287dc805a0800f25013758802608006ada01aa4802808017ff00774c801e080002b2bd5e080f0080033716e180803608eb6c007e08007d304e8b88048645198008c01e4700066ac093c00222156a000540933caf000018806208003d70a4ac4801608862f70000d8804208002652faad48042086d96f0000c08078052b90022e081f6750009b48260080368b00409c805a08006530bdb0080666dac0c000a614820003cc50e38000c080006708002930444f100b0080055721539080123b8bc4001e0810769000f7080ae08139db0000bc80a80800853002e0480ca1f18b000380827257000ce080be08000e506cb9480f2,
  0x8004a36b32bc863ed648f000280800b152b2360800e08014e318385c801001c97400363a7868000c1f332000360c2b5c00140272440046180000b1e51c0800e08035c300137c8046c54438005c080d5fb000160804203495400120800dcd0013588016080ac1b00ce7c80180805171001fd480260e54f00016097e2310000248008080191b0019f480c605f7f8001c0801021055650803e38fd4c001613a8c8000205b2ec001c08060ad00195c80500816f930002fc81fe08000b3059870867c0800517002da880b608031a903a414800613c9a00028047e500002081ef2900077c80100800679009fe48036116dc000420b1a8c0006033030000601f2fc003006d0bc007a05fd700034082d553000108803202b274003038980c001208002c500ab8080880818e71001470802c0802eb7007018800401be70001e08189f5001a4c80aa,
  0x800ed50054d8806e14a2e401360800a21034cb08018080daf50019e0800e08008292816b4802a08049e1002e908054ca79f8005e080669500555c800e080014b080070900fdf1000c365e280004080c9190009308018080abfd006d20808408020e300ffd8807e0807efb00f21c815c080002b0b7bac80b616415802b207e554018a08007bb171b4080240801931039378800e504e7400a608003c7028f50800e554c3c001e08040210231f8803a08085fd00df8c801204146000660a692c005c0802467000f5c801017c76c008c0a0b2c001208054b30002c0800646f39c003c05671400040be34400380383840004c6252c0006192ab000420801c81066fe4800e09f6b000547b6668001ea09e2c004601bf60003214f14400b808006830810e480061b1bc00114862b1800120800e9b0ef51480980820a25000dcc821a081fb31000ed08012,
  0x8470150001d081ea0818e1d001764801a08007f7024068806c080ae8f000d10804c0809949004578804e3b6964001e08000bf0800599024d810060080191b001bc085460804f630061a4809808217750006048030ce3d7c000a08014e300f930800c283bd8000e08cf88100001c801808011c3335d8c8022c4819800500804d29015fc8802a080033700464c806a0800a670763e080c202dbec032e080025100aec0800c080007f54b898801416a30000180801cc900f6b0809a054c0c000c083aea9000474800808001eb02627c802e0802a6500a5d8801a08010a306b7ec80d29991c000280801a2d1c827080080985e8d000020835e0800133010824806243726000600d756000ee080138b001a648020c6961c0010080035f2b2294802a053670001a088f8d500004c806408009ad00422480862c55c8002e1f76ac00385488cc0010092e72b00003c801408b5ec0066298f5800a8080003b09701880a0,
  0x8000e309b08080fa248acc0002090809d000028803a02c28c002a723e400084080043f01324880302b252800680f1118009408003970800449013621008021ade00234080004708001f3226b290012b9f59400a6cd52e8004803b448003608055ed00075c80560801ad7001ea080a0100001dc75060803212e74c00b4080044583732c837804a57c001690eef800c60800115025cbc802a03658800120202a4001e0aa838000c0af6e0001808075f500c390803c08023330084d880321b2404001208002cf007a908048080071f00722080ea303cc403b808022e1031524802002a02c00a606d530001e080e41700033c803e080114500ab68801c080007f15972080180885727000030800c080266f0009488042080010d086394801e08027550041288018080163d014e9880328caf94006c0800b5d845924806a080348b001b788074080008308002570d39d100220800c2508efa480ce,
  0x804aed0372c0800e0e542c0016086421f000078806622530c005c0801feb00564480420800167083ef0801e076b74004e11d1a800dc0801ff300246083a2083dcb500006c81ce40d580004808012b5013c508062025b34001808002930ae06480ee0801d1b000ae0812c068ef8015c080089b04be10801e08408a70003fc800e2bf928002e08011ef00f384804437642c0006080011508004ff00cdb900300801aab003938803c0a2143b00001080246dfbf80048081dcad0001b8801e080ad5d007db4801e080064d0029e080780800d4f01f4f0801c1a4c78002c08000c704c8a08034080062b0ba1c8801a0bed5c00be0800a8547254882fc08009e303eed082a608059ed00749c8028080008b05655c804408001df484784805e080700f0007508024080024b4afcb880080800ffd006db8800c0800053038a40802a08086ef00b54c80160518400036080017b01ae4480020c0850002a085275f00004c803008007db27fa9c804e,
  0x80009712e364805408146150021b480da0800b2903f1d08024049dc8002a0801c45007abc815602dcc802e0081bad3001488803e124abc008296a84801f4024c20015c02f48800240803d85010420803008005bf079fc080249fc898005a02dafc001008037a901248c80300804adb001ecc801408019cf16d60c801c080010f03d5cc80da0fe3f000be1c491c003c080071309e394803c0479f4002a08077b3003390808a080ce7d004aac805a2d67c8007a097004002a0800ae504622080240801cf9010aa88004083e0a70002708048080160f2f790080c808016a9261c50802e0802e2d0236048066080036d00cbb880260808095003b9c80ee30b22001e209950c006c28e814031c0800b8902c1cc801e0257700042035304004e0803b21000c908068080ed650031a0801008036cd001500800c080003d08000df052e19000c3add30000808074b7015a40801c08375ef0001988024,
  0x80247f0b2b2480140801d1b01375480460800083080016f026701004e080281b033444804a08018b300391081b608000c7012afc83f40800823003d14818e08001bb01f5e080b80801d75002130806e0801069001c3c800a250b0000445001e8001208004eb003dcc803408091bd001c74804e08001cf116bb0801808012470017a080064b99fc008a12ea00005608018a70ace8c80240801091002b3480040d6eb4002c0801433016f4c8070137bbc009634f9e0006e0800047075bfc807008003d1009b34801a0800647002ef08010080059500ae90802c087390700015880160803119004a4c80301cb0fc055a080078d003058819c08019991be7c08008080b50d00539080b4bf1448001007f8480026080c2e30019fc802e0801c73011b8080aa0805c0f0002cc801003567c001a526b38001640bccc000608014210197a080606c0ba00026081b0b3000124802a0807d630028c0802e2c301c0002c1f420003a,
  0x8001e70091cc806c081f06900020c805a08001cf08003fb02e551000c3a8358001c0805a11001260815609d71a500000c80540804e9502de7c80060800d5500468080680804b59002db08088080238302f6a0801e09e826f00000c8018080574d00afbc8006080855d000318800e028484005a0500380046b25e0400060804d410114c0800e1848ac00480560cc00705878a4007e080406d038958807815b3e80024080194904e60080b0080002b080006535f3e1024c019be80330080e045000458821608012bf09008c81ce08022250a1360800c1c2ba8000a0308ac0012bbdaf0001e080a855005ba4804e080fdeb000dc8800e0935240064202e24003c9c3bac000c0a9c10d00000c8008080fd850007b480460fae180008080191b004e9880046413d00080557410001675252c0006084fa8003ead84d4001007965c002088516c000408008e102d4d48060,
  0x8000b308000f1333a11001e2268ac002806e6f40116d892380142080015d038f0480e4080007117b10480020b70e800b20b0a2400060f85f8003818972801a8080089b00ffa8800e0803d91021c04805a080427300fec8806a082ecc00083e7194007e08030d7065278802a804f4400340804c0102c70c802608000c109ea2080940ed97800a4b5aff003ac08009250e7a988272262eac006a080018515d7a0801248a7ac0062080283100156880ac08002dd17cca0801a505414001008009e300c3e480060800199aad840812015dc8000c008019a301ef008018080069d0036f080420ac65c0002036bd8004e0803f670011bc8048081aa55000134801e08040db00662080100801d3f0f4440801a08076690003148018100003d901d14802a151508003694921c000605d07000be08165bf0000b4805409c986500000c80ce2ef63003de0837ed900006482ac,
  0x80062f0030cc80ea721158001a23d0c4005a0800b8961480080300804ed10014608010080013d029e808002d0954400040ebca40026080033708edd8807e08112e50017b480240d4c84000406a58400420c25f8001a029234003003e294009604ad38003408006c5aa3250805401bb2800500810823000a1880a608002d706dbb482fc082b8550000a480cc0808e7f0003f483c608002ef0b8b80804e0835ef70005cc803c12196c001608024bb01cec0801a05a5b4003a08055c902dd3880060801229002004806c086c5db00005480840800d03635ae480180801b73006c6c8020080ef4d000244808a0801b59000cb88028bd79f8000e1caca400102a0da400cc09277ef00000c80060859de3000048805a080753d012894802428278c008a6ca398001e47ae7c000c083235d000144801e08005a701fc6880240800ae7011df081ee081947d0000ac80e2080010119ee708050,
  0x8000bf42ac88817207c5840020cfafdc007608003a11c4f8880381bc7e800241e805000040800409020dd8801e080002906eb74800608000ef03ac20801406fa48001e18236c0046119a300006080357b0022ec800801a594002a080001d1a680080220802d4d0313a4807e08000c52dec4080a206987c033e08000ad0f1d00803c081b30d0015c880160800da307ab2c817c028574011866e5d4007208033cb00d470814a025074007e081fb7f0006c0803227160c001c47ea94003e01cb0800300804729020938800a0801edd00303c807a08000fb00e0c08018085385b0000d0803c080321700c99880161b29ac000e29afb0008ab7b2e4006a121cf8009279f51400ba02837000c08218d000fa0800071026934829030812c00f4087054f000024801401f6b4000a089d55b00001881aa07ccec00540804b3b01667481b0,
  0x275b74001a0c9770005a3ec2f400c00855a450002fc80340806c9100950480080802195003f04803c15b1f4010e868570007e0b289401da080b6a5000e80813e0ec234004608004c715d218800c0800a9f00ff60805c1d80880094080059f038280803083c520005a0f8f3400121400b80048086a627000168804e03fdd40006214b3001081000043061200801405da7800168d651c000e08005c9003410800a080d68700180c80960804bbb001f50804e080067f0069fc80a80800dff07fa94808408091db01107c807808001cd0800239037ecd005008011c518afac8066080092b212b00805e0a0b18900000c801e2277a800140d6d6000160debac003e080015b0aaf38802a0d2ff40018080071303791c807e41c9c8005e0800eed01644c82dc0817f5f00155480f22f6120002a0800dcd003094803002418400120802a9d0214a880a008025e10030488368,
  0x805cbd000438801e08000e502358c80307cc23c008c6a05d4014a0802fed001c6080b8772a7001ce080023b006fe4817608018a723ad18803c080121f005ef0800c03b6c800ac08016e105784080480c3d50007e0801639001824800235a490009608011690a985c806c0bac34001e081193f00023080de0f9004003a0800b6f0ea9c0801404e098000ab2715400020800cb501f300802a0a6b4c007806c9c400c4079af40030080341300086480de080001f08003f131d9b90036080010f106464823a08025cd0009a88270097ddf700001880fec51e8400a808008ef0046648016080289f0b1ae0808008794950000a0801c080669700ea18802008791a70000288036080042d080059f00b63d004208003a121dbf880a015bc88007808002f9007968804a0373f400180805219000de480b406d28c000c0803a150194ec803402204400260810b00040a0c8300018b266e0007e,
  0x554e180072052ec4005a0800283102b80807e080107b029c1481aa614bd0003cabd628007c2a7d4001e81808f00028b537a000fc08005cb09dde880a408013ff010a60806471044800200801253001568800a08008150e9bec813a0bd710001c08015b5000a68800232932400040804bb30005048042080058f1fefa880265341f4002408002930858ac80dc1b1a1c00ea0fb2f803140800463089e408040a71e40002608025b1000b14803c08004a9428e54802e5351a0016a080afab000334817e0800af300759080203da290000608075f5002224800a08039eb0282308014082116d000208802a0801c8b1c99b480520221d0011608000df0e8f9c809608c6980010081f963000228809c1a0e2000960805a6700048c815e08c60b9000098810c0801945017be08020b866a00010080064103ad40804e08006f1004a34800e080262900270880c40c1080000c,
  0x801a7b01600880365b56840006080035f00cd5080080d7f600004080a2af00a42880060800b1500609c801401b76400360838d8f0002d8800c08002a1bf96208024340a08005a242444000c0872c490000ac802401f04c000c0acabc001203ed5800a616445400320801b470074d880300841c7700014880160800977001adc803208018d70596f880541b6b80009024406005b60b36ac021602cec800020d861c0018081a16d00201480821d26b0004a7dbce400640dbe1c00480801dd7000834806208007550216a0800a22c5e400200803cb5000a64804637c800002c61a908005408545cf000100802e08000c7016bcc801a0800277066530803425396800a8080458f01ef78805a054eac0036091b78002c0800cbb001240803622f4cc001c094e6c000c7315bc00323bb8a00058043ad0002c,
  0x41b9c0024080032910768c800a547a70004808015650010e080a84c5ab0012e0507bc012a08004cf1412a0803e6da63c0052080c18b000a808020041e40001e0804067021344800651e2a80004031ef0001a08249950002bc801808002e30057ac8010080169f01db8c800e7e5510001c08001370800265030a69003e66f79402760801c73008470840008005c900e730802a08013ff0245f48050080215901232c805408743e90000d4801e08005f30026c88046080417b01493480300802c41000e04801e08004a90e81d0802a5899ec00300804255011484800c0698c4001a03c9100036080317f031b5c803c08002a50114ec800a537df800241ba53000364127dc0018080e0b7000d7480c204f5700028080b2fd0033008050090dd7700002080420e7544003cbb382c0084024e8c008229cfe800c01b7188022208003b90190bc86c61d90280030,
  0x1f910003c082022b0000988018019fb8006608001910141f4801e0704e0002a081a6c000a08000a3080089f01dfb9002a08cd3c000e14f9a80010145338000824528800646a6770000270406c0054080605300112c8046080049d00bc58801e080050900516c80740806ee300afcc812603e7c80040020ef8008008007790089a8844e08003591d2e9c8080ad168c003c080092f26c5b480402c29a4006008000e3020d3c803c0363e40080080357104a65c80600800607016acc80040802a7303fa8c8060080170f1450ec8108080555b001a9480383f5f44000a0801003037a40809e6bd5ec0010098e44001eafdda8007e0802629000e348032080c3a7008fa8810e3d17ac01320801f4b00192880640ee200001801b0f000120837ddd00015c803208019510b25f8806a080742d002244807208034d3018570805a08003d1029304804e08003b9055140825a,
  0x1eb130000208116db002bcc801608009fd009120803008000bf012e4080262b14d4002a01aa20003a086ed4000e22ddd000f61a660c00401bfd74001e022a5800e61681340580080014b02d2f4800808004d5177f14800a0800251007d2880260c06d51000004803608002cf0b924080460756540044080063d0051f4802808000e5553aac80129eba2800a408009ad02e91080120932ec01c00800be100c54c8006c84e400006b96f040026044e88001e1ddd6c00487430740028080210d0008348044c6e1dc007c08004ebc7980c8078081db1f000144801e021120003801af500088065fa001400800e09224060807c6c03a803720803b9b007f44805a08003f501b3f0804408009890042c880046c8280003208001b7008164804808a3361000044801e08004ff0030d081080cd0c00016080ea7d00029481e2080811d0001f080c0,
  0x7e8ec002a1e34b800941b12000014080075100fc58800401c9b0000663cdec000c0817a8f00024c802a0803b110196388006080006518225c80142eeeec0094080296f00309c80ea09924f100001880020783bc000a081cebf0003f080267cfeec003408022db02dbac801a0c870800280808335000528809e4b1c4c00222e9068008408003a9007bf080e608425c010c043e2400381967cc0036024b5001020800985107d2c80822412d8003e83008c002e039e70051e029d8c003c03530c00180bf014006408043eb00045c80141345b40024081e9770003a480400214ec0030080685d00201c80480800685002514801e081afe900067880120804eaf009e348018af78bc002401fa04000249ec68001c1e5550001e0d1e5c000e1dc968001208013bb1176ac808a080143b0782808118,
  0x7dae40008080b1bf000974801e080015d080085f00b4a1006c2766880010080177b04a5088026080110b004dfc801008005514cf14c8038a59034003a1189c80044080351705843080162f2ee4002a080003d7aca30c22a0802a8300497c800a08004b100d7e88020101288017a203d04037c08004cf02259c80500800dc701a2ac800408f973300005480360f4968001e081e4f90014ac805004e07c000608002e301afc0800438fc2800b0080065b007ce8807e14710c01920e8e5801542b6b90003eb4281c0042080d74d0005f0801e13f4840022085c537000030804a080067f0064f4805e0393c000a208000ef3c1c74800e080096b086aa080164735ec0048128ba4002a0aea50000e080a93900d2c481320806caf000650807c524e6801c2080022306e07c807408054190316f481000802e97004a4c828408ad8fd00002c8120091c54f00001c817a0800da3030890805a,
  0x802d1f0846e880c6080276b02462c809a38ee180048080096b28b918800e44722c001608000293210908014080348b006338804099a30800062d2274003633267000180800175184aa0802a0800dd53e358c800e0800a1fdac770800a2bd91c00066470d0000202e3dc003a080c23f004c688030245358009c0802065001f80803608027950abec4813a0800e210016a0802807371000a201aafc004e08a367500009080a207dc7c017c02cb3400b808006a100ae6c81f40800a7f0235ac80240460cc0042080b9b7006a90801c08019490039d88036084ea1f000054812c0800557097f448062080058f334870802a01ceac000a04f698005c08089570006d080580a8a800012027bdc0002041ff80084080105100af10813c0800097039738803e08005a731cbec826e0800c8303b2808038080023330d3108064074a18006ebac14c025c08171e50001bc80e4,
  0x38918000408160f70009f080420339cc0024080810500288c800821c0bc0052157c5000bc03d08800c06e76e80018080640900c95880b8080033b00e1488060080f925001de880620d74bc0166766038006810e96800240b74d0001606b43c007e03094800fe05ffbc002e080763300057080aa080c97d001994805208616f900025880e61470440154080062b1e030c82060802bcd006628803c0234a0003408000075cb278c00c080004f04a82080b43a01e8000608013bb00138c80aa08109800548c06f000240a9918002e080360701e33c8072080a10b000288806e15238400ac098a6c003208083d500181082824fe4b4001c0d3734004abbfe800058080481901c59080500380b001ce0802359010ec4830628413800280880b13000048802a05409c000e0803a130043b8804c080045d8cefb08014,
  0x80442901983480b8082b7510000cc800608004cd039e40800274560c001c080006d08003a10742d500120802467000f60801e08002512bff14805a0800b7b986af080ae027774000c0a8024002699c77000100803b890274b0802008001910897108046080061f00eb8c80083211040220c4e75c041c080062b01b75480760647700050032110007e0205ac00d608008f9023e08806e093514002e40adf0005008020ff001b50801608000970a7cc4801402afbc000c769bec008e01e138001a080b587001e14802819ce5400020230e0011808002cf5eb5d0803c08149170003d8804e2cf574009008000ad047e7480080874ed900007480300547cc0012081efdf0000f880541e158000280a2630005655e80c00160801f910044e8803c080044308004fd0058210002086e47d00003481243332dc0482098e7c100001080480821e2f000500804008009c7007c808014,
  0x8000a30c1a04807208c1157000060801a032cec0060357cc40018b31394001ea9cf00002205886c00500800449005764800a08190cf000df8800608bc7400aa0f33f800421cbd54002808033cb016af480127943d000620811b37002684807c1129ec002c08002834951ac80340817671000a1480c8153844003401b294004408005cf08008db00283d002a08ddfe1000020801008492bf0000c08006080135700197480860814c39002978805208469570000b482dc0808d8500063c809805c45c0588080013d00f6a48046080001d08001f32904010014058b38000cbbc840003a01ad24000e0805d9500065080a0080177702ceb0802c32ed48000a05dc240006557ec800387b46e8000a087c9f300003c8030895b2400060803fd300046880080734c800100395e8003c08031c700156080329676f4002401d0d4015008000df050fb4812c,
  0x80143b01cd70800e11a32c00482d7bc4002e0805453004f3880084b5fd80042080015b08002a100dcf5000618c60800b80800bcf004248800e092990500001c801e080420500904080be080bb6d00062480d20801445008820805408343f30006a8803e0aed540036032650004808001c108c78080d02a02a0050a0805a1f02544c811403edfc001a08008bf96e4708016080108700a28480300800301da406c80080800ef902fdd480b49ae874007e3c4bb0002e08016cf06e15480080806427002824805a08004270414d0800cc17e88001e04ad9400661981d0002acbb57c009003473c000c089b0c002a08000b51be6b080460865d4008a080008904cef080140810a6f0001b880120c5fcc009a082d1000440afd48014813be5805ea0846ad100007c802e3f65580024080001d36b5e08024259ab80018080560b01f9f8805a0ab2640018,
  0x1a5700001008114b9000120808408006532abd18809e08019b5164a94806008003b90043b486540815e39000ddc80420803aeb0004108070080024108004490164d100301293f000367749fc002628725800120806f1f016fe4800a080a8a9002580803c0422e8001808002650938b88038328c780028053fe8001e6dd454004e3c8f40000e08028610006ac80760d036800500800175080025100aca9003c0226a0001c08095390007c8807808000c1274a5880181d0f2800420816d53000f0c804a094fae9000010802e040fd4000e42b528000a08001cf2391e4800602e698006608028310839dc809608019ab126ba0820a05afcc0008081495f0003d4803c03ab4c0048080384b013364803c0800dcd001c048088080543b000b6480fc08587750000b484a408003e553df9c80fc08011fb002db480441aca440024080130d02b06480460800a970583c8800e080df330041748006c586300040,
  0x80f77300025480300802659012f048034099e683000024809202dfa0000447c3280024087739b0000f0804a08132970007fc8012464ba8002a01ab64000a613e3000540800ab53539b8802c0803d970114b080240aa7e80022080fa9d0027fc802678def8001e0657ac00f0082278f00053c80180798ac007601ae2002c6080b33f00104c80ca08000e578e2808488738fd0005e08324a700005480140802d4d04943c802e0800be97a5b9080380800b23215fc0806ccee048001608001df05c2ec800e3b0660003a3687840026138da000840801e2b13ea18800a056f9400260e2478006c1a98a00066080110537aadc80be08075e5009c18800e080427d0055848046080f8d700147080420800883cfafbc80440800599004d2c801e0800d1f0913588034080201d00c30080300802a6d006c6080ce1d14dc0046032c28006008015f70cb1d8801808019b1150f788044,
  0x8005151c96c4806029e844003c06c1e4007013dae400fc080092faf67f4801e088c6c5000060803c257e3800060800f4d00b45480ea1149d8005a956e44000c04adb4001e08028490633c0801408013670055e8800602989c000a14827800120dc8e4000cc14454000e08001df029f2080041a50f8000c080aec5002d00800c08004a9007188801ad1ec4c00520800805056c7080180803ba50505e0801a0d915c00340800af300900c801e08037f7001878807a0800d79005174801e0801073047228801008002f91e2508801e080047f00daac801e084577b0003c080120ea3fc00420802881002868801a296e0400ee3a91b8000c019f50000220ea3c006a193e78003c08001f300efa082b84196700312089184013e023e50003816a7e000d254f83c001c08020e30125dc8008544f34003a0c3540001a,
  0x801ec705358c802a04a460001a363ddc00c604c16001380415f0000c08471c7000268804c0909000054080033b0abeb880122604e4000e09392800823dd904001210000df02cd9080141f8058000608af78300004c807e0e8b400028080047f0057f080500814f3900047080220806caf0006fc802408aaf510000848018080051501c734804a281a8000c4080afab00496885d62a0b94013208006fb002a7880147313c000060874eb500013c802e0800133080015d04c0690026671b5400482636e400640a620c0054080667300027c806e08007c9125ef08028080022d080078d007921001e2182740006080443b0045d88020080ec510003b8800608000bf08002870664c500401eeea400120800347c54018807808003df0071e8808602ff24006020141c001c080119b002c7c80680806f7d010c548016080041b0b2a28812615a56c021e188cb001681f496002fa,
  0x800a810032408086081ff3900010c802409fafc003c087e55f00007c804602473800627c75e400340801b0500a29c81e00800be100750c817a080300d024fa8806e0e422c002e08009a32489d080c0100002b2bb510806e0809007000b2c803c20948c001622a55001640802fcf000ad8829e0801aab0269dc808c0fc4b4007e09d1380042080067f06dbdc8016042fd8001a080c0110004e48042082db57000110804e08006850054d48024031fdc002e6c64b00032165a04005a032018004e35140400160800773030e1082d8136180005294704c007208001c908007bb009e89002092ccc80018080175d0251388024080000b1cf340801c0800757002fe8805019cef80022186f84002a03d11000420800445004bb4801e08007614ba5f0802c080187d0472a8801c0806ccb011880863213d2dc001608016250368d080aa080f9e9001b44800c56f33c0028,
  0x8031450022f480c00a8c940022080009d0800259032ce900d216703400540802ba5005e5c800826cf14001e1a91e0005e0800577035244805a0801d6900699080d812ed00001808001df080044f0247b1000608b76550000b4803001d51400540800af1008904800ccad5a400360800065080014b1b9dc9000c3e03a0000c0691c800080b9b1800700812a63000678805c019b2001f2080cb090008e482882455f400c00801ead000b6c80d069ec04000c3cf054008c08181010028e48016c0cd500012082151700039c8044080dc390003348054c572fc001c08126890001bc808008005158c2b3480340ce1b400380435a4008209970800de08008cb00990c80320d81a8007c0815e45000f3080060800119080030505fb2d00c008026c90011dc800608004bd005d788060081b4f70002b8806c031440037a1099fc000a175fc800aa0800b7b0034c480241307d4002e,
  0x8000ad08001f304b115006608fce3500001881a02e272800d2a46884002208012fd02d0308008963fa000340800095021f78801e0813e8b002c1c806808353c00ae0801087069bf0801e2e32c4003a034da0003c0858e2f00016880181f4b38003208000e508006d9011af5002e70618800180800805006858806c0621f000240800827226ea880540a5fc0003e9910b4003c08000d3080017b0947bd001024606c00122d2478004204a9c402f415741c0234d8365400361112b8000c02fa300002080bc33007aec808e3e45d00024080064d24e02880d20800329087dd4802c0802e8500773c801e0a2470003008181f10008f0807008008a502a09080320802ddf024344802808021af12e694805408035ef02118c80a413de64007808000c52c319481b603755000300800871b7c4f0802e0804c6702f31c81580467fc005a08155b90013908078080124135b9408162,
  0x7d068007008218a70002888050350af800b80800869001cc886ce080051b08005d1005bf500be074b80000c0303a80020495428001802d4e8000c9cc3e00096081ab430001048034080245f000b948032100038b0803a8804c33b4f0005c2739b8000c080037108003a101f581002a080068500568c804608001bb250b60801e08005e70054fc807e080ae8f008d188030080230b000af8805007b65800100f3618001a0801aa700e45c804e1a04880006096b74006008026cb03d48c836a08078a10002b8844a08366c10002048030125dcc0104489004000c088026300005c802a04ddd0009a0262bc003209d7a800161006bc00840c045c00140807219004304801e02bcc0001008000e50181e0807a9505c400120800b23979138802e04e39c00440c60cc900000480a60803d7900829880744dd2b000ea0803bd70114d4802a08025970077388412,
  0x807655004b0c802408032b309156c802a080183b098940804414f03800100800ceb001848803808008cb03b218800c07d03000c6080091d0099ac800410001510543fc80562c9c50002a08430c300043c80660800de7008e70802e08000834e09e4805a06e0a00086c56b3c001808012b302938c801804232c00d208030d7023990808a0801ec104699c8106080040902f7f08092041bfc0768080161b003394809c0801a3509905c803aab8a30003c08012b502e5d88014c58c90007c0801afb0a47488014080022d009c50800a2477c4001e08005d103e040804808008330027f08018564d80000608029f3000a7480300805585004eb480087d4a9c00180800ab5019114800a0828ca50000c0803c080011906b2c8802615e6fc003008268c90000dc805201b1c8000c0800397245fa0801a393cbc001c080043f01389c809c0800125250bb48006080010702de10805a0804ac5006a2c803e08005e7036500803c,
  0x10fa58005a0804f3f00deb4802a084fa030001e080180e2170002cbaa3a8000608a7b8d00002c8004b8463400960f3918000e0409cc00300f37b4006c1bee04009c08577930001dc8022080018d0311b8800eb8f0dc04c208004a3009ad88090ba40580226108534003608019a30027908066080025f050ba48044100006b0857fc806002b22c003c0818af30003bc80461ab51800960800c89178e848012082550500010880a8080b1f1000168800c080038f0c534080140c2ff8002a2bb74c000402abf4004836c6e4000e080546d002e30801c250ba80012080dfc7000c6c800c08017c91139ac80ba055db80036863ebc002003d86400180cf4dc00520802dd303ef58808a08000c1080017b012bf50066142698042cc2ead00020b5f09001e4da85a800440800f0d0035e080280819f51000150803c080836500c408801e,
  0xc0f44c002e08001af237438804208009fd00765c80a208b8a45000060802a0824f2f000144800808004c12530548010111b04000e01b7c000246ebcb8009c4c06c0001203b2c4011a08028970006f880426bb82c018008657130000ac80b20801253001380810a081dd610002fc82a0080667d00678481e408016390049748054021c24003c1da5dc00542441ac002a08718750000a8809008004d5006be8800208003a10cd7e4804608002cf013a8880200f893800120803491011cec800a0803901021de0801e04ff7400020800cc70ac360803a08003adb42f94804e080096b0f6b10804808039af000b408002080010134b15480100816e170016ec805c9226c4006608006470e4c588012081ed3f0001f4806402027402a608001250af4a0822a993124001c0de774001441fc440084080045500be24802884314400aa08004b1688f0080167f8864004e2506f801c8,
  0x993ae1000014800a073410005408003b904e0d8800e080179f005a74803608067790006808060080169f00ecc0802a37a8ac001808003290f50cc80580803e05006c6c81c40816d27000fa480061daa88004094e4f800440396b0019008010f10724b084800802f11000750803808a71910000a0804e05199400540802b8d00668c8042080153d00fae8802e0809ac70007a48032130f58000609425c7000014805e0800dff06285080740800281012d1880d00801e2b1a1ca88036080047f141c9c803e08005b300602080240800305004fd880640852f00054ca74d800e4515b20003c0463c80014095a8000960807faf00052c80c6080074b003598805e0c20dc027e68bab0000c06884800102a3ca800c212f0dc00fa08001e70cb9a080924de7d40018080006da0211c80cc2ba4740172830670010e02f2bc0138060dec00480ffda40038,
  0xc0163c00d08351f4022444922400725800002a131d0c0042508a8007a408fbc0036080048b041e28800a080b0fb00023480320234e00006049b74000408017090297cc80740b3a740028393ce400d41070bc011ab8e98800040800355015d508084831198005c080d5490004f0822208072b3000f1c803408001b108003f101a4b500125d21600018080281b0063908026b89ad400dc081e0d300012c808429f5bc005008566e1000284804808007bb00f7ac8184cb1ce401f20802bfd011c8880440876e91000080800c081e1f3000d4880049e30a0001201b6e400800801ca5001a2c803a080994700f378805408000b302bce080020800e6b00396480180800a8501cd9c801608003f5bb0440816a73441c02744741a401520973a0014438b0d800241acab00004080102b2f7828802a080042d04c0d480241e506400120626280002,
  0x34170004808059e90045008002090b40100002c80102524d4000c03b55c004e1ef078002c0804e4f0003108022367164001804c7dc0012080811d007d28804a0803ee7009b0c802e91cc38002a02d774003e02052800580806073007fc8812c6e0a9000b6080094d001dfc83d80c3f44b00000482200800815047a8480420553b0001408254170000688006023f4400060822e73000190800c0805ca70002788034083b3e3000090800e083af1500022480220802afb00e49080f0080008902f1308008080096b4d2d8080700800de7747960802a080013729397c801a080de290002f8802808005270162d8802037a458000c0b839000100e88f0003c9bc6e800140622f000b20818cc500009c8018842244014c1ba504039608017a5003a18806001b1d80022080050300780c80300801139032514801e08001f3076728803e03ea140136080079f0564308002,
  0xf24f800660800b570251cc805808002415b2654804408004cf0309bc804808007db0207bc815a08003e56c1cb0803c08076210002b8803203484c001633dd580122080b81300017c810e6dc56801cc12561000800800529080069d004b11009a0803029046b248012080001f08002bd0797e901f80800e570017888026050cfc00280ebe3c0014b8873c004c08180530003548020080b2810003348046ae3e40000871c3f000720800f5905b154801c0801f49038c34800250ff90004c031a28000e08aea5d00004c801208007bb3bee08801222b11c005e08000970cf0188044058390004e080cf5f0001e4804c2da61402f6667c7003120829543000394824608e5800090080374f013be0801e08002690247dc807c2b0eb4002c0805975001bc4801ca83e64008022f48c00460616500018496da0003e080395b0013dc8042146ea0000a0801e6d0e5074801e,
  0x82b85300015083f2080aac5008fb4801e080078d26f47080403beef000140801025004078804c1e1e30000ec02b9c00ca02a3000012084168900018c800e080035956f740804208003354ffb5c8004080032900c9b48006080359b06f3788032081db0900007c801859335c008a0800bcb007a80800a080926b00fb7c810e08007db57cc90802c081c79f001498808ad61e0c0034080094301be6480aacff18800ae6c8a1c00fa0800ae5004098807224c99c002608007550205588052080668b00168c80240803659000aa4801403454c002e244d58006e248b9c023a24102802c41f04600064167328002a085026300006c80d2023760006c7e0f48001e080dfb70049ec804e086740f0000f0801408a688008e0801e070155ac8042169de8007a080c1e100080c80040804e2b029b2c80261161a00066082d8d5000964803a080ee210016e080080807859010a90800c,
  0x85f6c3000054807468527c00dc0800f2504608c826c508c3c0018a377a4000a06aad0001808003711aaf00801a08069d300b51c80400932dc700002480600a65fc0078080424303fa44807809294c0014158cd400220802b7b009540800205cf440070080005359ee24803221e85800120801ab10ed79c807001b894007404b10c00dc0800dcd009b94804a35dc4002040800ed1022c588406080305b003e7c807e08060bb00315080180800b23269e8080480801d71043530807a08067190004b4803a0800065030408815c0809737001650803808001250ab3a0803a080215b00240c802a019a58000808008290094a88006080165501948c804008003370074ac801e07cbc00012100001d207a74808602e3f0003c080002905ae08805408059b30145108052080016700ce04800c080ab401220a1a337000010801201cb4c00183298ac00ae080041b00cec080484c59500310,
  0x165a08002c0808f1d0025908010080067f7327b08026080007125424c800a0827deb00009080064ea734004408008050a7f8c8064080394104acc4808a0c120000d208001f74007f48062080159b00201881ce215e1c02b60800257009210802419c8780036080c76700159c801a3bfb2800460806d5d0004ec81c208241ed000438816802b548000e08070f9019354804008057230023348020a1f4dc00040831d81000054800e080be93006fc8800a4dace4006826417c003a03d9500120092583f000030800e0c7ba40024081118300089c805a03dee800100a222800141002b000120d778c0006080037312cce080460c2d54005002d784065a0800269006ac0802e080007f11718c805a4555b00050469c90000a0801e0b00a80c802c296824001e0627980028292b18002c08091270009408016080075701bfe4802a1f5b40002a,
  0x80370700e97880460800af300c57c80240837fc000e048088000408000e908003d7020551006003c9f00030b9f8b0000838e0000058080024103597080fc0804c79002c88803e197a34001209b618002203c9e4004419961c00b20801d5303b4488116c9f85403061d2990022e0800a9302d26c803acaf680001eb29704002401bf0c00240800185081aec800867bc9400c402061c002671ecf000426773e4009a083a199000468801214993400ae210be800ec21cdc0009051e3e0007269e57c002e677220001e77352c0024080042d00945c805a08005950163c8805c0206f000a06fc03000a80b3e2000a202235c003055af64002c08719400100806661009c5481f48ee46403465fcf1000200787300030cac910000c9a30a80028,
  0x319a0001c08730c90000a8805a0c66b4005003a4fc00460801f0f137aa880f20678ac0030093075700002c81d208005c90052e0803c01c008003208040a901000c80360800cb5020d0880163f9b6400380802fd100afdc807c08050d50005c4830808d84c7000014806608842c5000038825808005db45bd5880820801e170f9aa48060080229100bb5c8002080097139e770806c3aa3a8000401af70001e02ad5c009203a550001608003ad25bad480260802d8900f53880280aedc80048080010f0c5148800c0802c0f02b740801a023704000a2f575800660abaa4002a100001308000ad7fd8c900320800f25018d548034080127d157e548042080008b080010d03ff49004a08006d325bbe48036080c5090017188040080050300c49880963ff03c043a1fe53800060800dd5002a9480c608004c14aad70810e081b38300052c83187eab1c0004081414100096c800e08002094503e0807c4b78a80020,
  0x425984003a0800a7f1e85f8800c0809cd7000210803208048470009dc805808049b50007ec8120080037394c01481da080183b001b7881bc1409d000020800029080002f1987b500480803871002aa4801e220000008424d838000479c290003e02fabc00fa08180d70016808086080110b00fd3c801008001a59488c4800eb9ce880028080337f007f388038080f4990001b88076092814030e082132b0005f080a209788c00340825a0f0001bc80060800223015d38808603c98c010833781c0034db879c006864aa44001808000fb08001330fd96500be080184900775880b601f2d400a00804e4f000474800c05241c02d86f43fc003006100400041a1ccc004e7d4240003609ef1c00180813ea10003cc805c08004cd15241c804608002ab0e6fa080660825ac900009c825a071ba00088080122b2c079080b43d5c4800020807fcf00310c804e2bb3f80054,
  0x809da5001bb080c408045bb00b0b8802c0c62b0004c0a14780014082ce3f000370801c081698d0028f8800c0800581080064d00636100328d665c012603bd70005e01b23400360800b47151668800208025ab00061c818c080189b003a3480660802eeb0111e0801c0821bcf0009d8801202fa9c0042027b40002647863400e40858db700008c808a2f9398022608007371e242480200800c1100170c8004058e9c006c587de400980803983005ccc8024188bfc00b40800751074d4c8372da9848003c080b4f70049f082040802e9304ec68804c0885c7500003080180800dc7003c60802a03e724002c30a3c40094064164001208047bf0003488012098d94900000c80062a86e80080080244300eb8880120cf364000402ef8c0032080b46700ad788058113c88004e01fd4c00728427a800182ca6d8002a080058f00c9548018103f2c0014,
  0x5ea170009623cf0c0034140c9400500801b2300ea74816608000891249b080020804f3f019ec480dc29870400300801b2503540c80ec0bae7f7000004804e08e96001c00203a0000202fe34002e080538300558080205e90c003e203e49c0018142194008c084dd67000034807e0809c5f0024c8801c0802395003300803c08216b90003188074055a600010099a80001a2442bc0156080085300a2e080e40800f47035d68802808007618f9c8880300f8328002c964f900028d264800032080249b00c89c8084080a3e1001934801c01d904003c0803635001c8c80020800ad900ab208094080011901f0088012ae4c14011608015c5002f6880a6080191b001104807808005e70412ec80080752bc006008013d90f2c14810635ccd000bc62c09803b24dbe3c01e8080025902c3248006897c0800101d05f800060800dff0122dc800e,
  0xb6222400380800a578fb4fc80360831680190059ec80006024b1c00ae02d9f0004208007eb008c64800eb31830001008166850013b0803e019fc4005a080094304160080240207b8015408001c1052d10802020ec7000120800a1f001924804008001b700defc806e0802ba50c09d08192080032b024efc8096259300034c08005090800527004489007a069794017e08000e5022f0880063ea054000e2ed570000c0e3c080040263268005c0804025000500807c068b08003c0801a35004ad08006080393d03438c8026030748001812d76800167b1d4c00240802983002c4c8018106644003008002bd0334d480b008008e9d5df24807208038d7000d4080a8022790018077c5f000a699cb7c00c008009771cdc7c80b001e63400ca080077909c630808a0e981400cc235f74007e08015f7003c18804208018a700cf0c804a,
  0x8012bf006c10802e137de4003e08077030093f880180805c89002a888006080011b080014b228bd5003008011d705fb9c80480801d950f4204803601ab6000460bc9dc001a36e2a00066080132d00163c80523b7030001a056d7400580800e1d03720c8018080103f0034ec80020800d2b06e738805e01c5cc00b408004eb07035c82ea01cea00042080738d0009c4800c16024400122c6aa00058087900d000030800e643f04000a02a540002008018e50090808024081057f00020880160fa68c0026080dcb7006f40800408c46ab000018801a3869cc004008016db007e3c803808007550084948012080044390a390800c242a98001c08005cf653220820c265ac801e60809a6100997c80281b12fc001a08000ad048988801c027a80001e0800a6100251483b69a3f28003a08005c906fdec80260803925000728802e080033501a1b4800e08010790020608034133b480072,
  0x374ba0002808000830df110817c04d87800ae0810a83000b84834e0803401000aa0840608002772cb79480180800a1f78b13c80a40800bdd43723c80042446ec00060808777000828801408410fb000260802217f70c00060800949017130800e08025bd00146c8016080357700c948806e08014b1004cdc80100deb34006e04ea700018080015b7dae80803a4d2d640060080cce900204c813a080bd95009908801c0800d130014a0806c086e6830000a8800c02193001043da8880030080077300bd08801608000c10c5a6c801208002dd080036d02ce39004a081d8a500016c80104e033c000e7ed9b800520875989000054805056f99c00102699040270d7fcdc0032048680000a0892dc500006c8038118fb40004080073701b36c80c2080061f00691081f037e810009c62d4c80200022f58001e080016701516480463e04f00026af62d400caba0c300050,
  0x800b5d002b888088045c18000e080079d385ffc809001dc8c016002079c001e083f4310003c0805c0804fbb01488882ec08020e3017250806eb3ade4001e08004fd009f88801cb5f7a000421f916400140801ca5000f0480280abe7a500000c801a0800295101f30809612ed64008a080195b01fc10800a0c8c34007a1fd498001c0800377018ed08204086a78007e0802f290025bc806208060230023a8800614d334000a461c88007808021b3002118800e9c2b94004815ee4c00040800959002214814010000130800053406ef5003c08000b308006b901519d0036081106b0004c083c4080cf07007188801a0802351000d4c804c0800b930814bc806c08001370455648042049ad000b08add3000780806d93000bc080220cf69c0002213298000a080018504e96c800c13749c0066080047f078a80802c082f8fd000058800608080ad000314805a0800bb906005880220801a690576b48002,
  0x800527022480818a080997d00d6d480b00895215000034800c0801877012c14800408f85cd0000548036082d2db00018080020808d5f010d9c803c0800b7b0015a4801808009ef168e3c80e208008513c2490809e230a04000c081d41f001c0c801c0801003006bc480480800409a3c9ec8012080025f1de8f080029fe58400160820d6700156080261000013080008b65d0c5001c05a51c019e08000971328a08042080017b46db2c80ec080017f08001b7021795041a0802e19000950802208043eb04b7148018080ee0f0013448008080944f0002bc801e08307090005508162081048d0036348042026b8801d8080a5df00238880600348180002a02a1c00640659dc000e29fa5000121acd5c001c08001af0a125c80720805149013d10810808017270d2de0805c080064d015ba8802827e9580012080047f008244800c01aacc005a07e4c800b6085df3100002c82da0801df900ad2881320808a190095648014080480b0004fc809a134aa80020,
  0xaba2400c40800b11035bec80020804561019c9080c408002e3d81bd882cc034150013208308030002bc801c6d37dc0036081923700085880ba0808a850002c48002080006108006d90520310018081f0e70009a0803a0d4b2c001a2e63b800ca83f0040032080067f20be80808e080163d00ff2480420403e00068080010d080013701249100161d954400b0095d6ab000014800a0800107080065501a1310020080009508004c1072131000a080650b0003cc80d4081052f003e2c81c80803e41000f14809a12cc9002d80812ce50008008010080000b7ad4e0801802f79000120691a400aa080356f001748801e02667401ec0800c070a0dbc80240800e750b78d480420805453021aa8803008001a30118e8801c080004f08001c907b84100360804031005ae4805408003010d895480ae5f3fd0004e129abc0018b7caa4006cab78fc005a080025700da58803809d80ed0000088160080004968cec8805a04545c008604b0b80144,
  0xd7ca0009608111e50011c480622eea90005a7c1644005a177f9800dc0436500008080510d00230080460806e7b0132cc806e08001bb1d7e7880c6044a74000407bc0c0048067bb400a866159c005008006b904c7a48058080101f002b5c8032080025100785080e405447800c40800bcf00c7e0801e3069cc005408019db0046bc801a56cb78000608020ab0008d4808459dd6c0046080078d01b5e8807e0801f0d0016148366423960000e0c39ac005a080036d02a61080963dda440006080242900fb9880220801471009684801a790b2000c00249a0003a08007db0b3964800c082240900012c80c803d66c000c080100f028534805827aefc003e08092d700034080120800dbd0beb04801e164ea0007c08002f92e8f78802c08022b7004390800419be88013e0800a391451f4803204de18008408003e501b3e0803c2702080156,
  0x10a6100140039b9000a0080a6c1000210808a14e52400c20803e57000628814e0807bf100fda4803e080d825006c2080302c1f8000520f470400480803c6500075c80200886fb30000d4800a08000ef011718803c0800649058080802c0800427003d58801e03f9d4049201e728004202869c00120815adf000620803a0800713015504801e080a58b0011d08018080121f000fc0801e080a0fd000c0c807408024fb00157c800a022f3800320b7ee40058bbeffc00560b6c180028021438007e080044f009bdc8054101d84005629b28801601427b8017c10b5b0000c0456b8003a1cef9c001208040610003c0803e080009d080028d051545001e02ac58001c081d2030019508030402e7000b00822c610000d0844202610c008608003d1003e0080068c9c5c002e32b42800b4080011b1ff1d0808009dbde9000010800622efc40082,
  0x8004d527dfe0807a0d9d6c00360803599000880808403df18021c080357100064080f090362000dc028b18011602228c00280800df30019a4802a0802c23000f78801e0800277011f1c800e08000890f7d808028080048b070ef08024080018503fa988084928fe000d851195002a045bcd000b4291198000e01bebc0018039514000404e6e400022462f00036080010d028964800aa92870004a040d0c002a0fca18003c08000ef00f1d0801c08009c70a4aa8829a0800469004c7482641a36640080080011904195c800c0800167071854801208053fb0006208006283e340058080d5f50001bc802a08352570000908008080010f29c140801e0be392700000480168699b8008c035ec0009c08024f700e0d881b01c50b8020a5fe69c001c13da240048030bac0036080534b005ca080180802e79004d70807a057e8c0076,
  0x8c0c100018080bb91001500800e0805e9f00032c808208057ef001020803e0803bc300e80c83600f23e401aa080092b0f0dd0801c08002cfa9fa2880020802ff5002d2c805a11966000282448f0001803ed60000c0801069001428803008d40b1000048800c080a3f1005910800808005170038c0802208012bf002c94801e0801bd10e814080a2080a69300015c804419745c001c0a800c002a084f4800d202b134003c03a9740048080037700cf9c80540801639003d74803821a294000408002e3129984803c79cd940084080552b00891c80780800ed104518c80200df9fc005808045f5001a7c805008000e301203480c0a7f62c03820810c9f002238802c08022e500e5408046092a6c003c0350f400800478dc00a228b8f801320e333c010c080003d50741481941b539c002e0876ea7000048800c08001910bbda0804868c550004208007cf16e4748036,
  0x2ad0c001e081451b0018808006153524007c080ce8f00393c8006080230901077080181adcc00024080025900fca8802608010e70015dc80dc056c1c00661e2328004a08d5bb700001c802e08000c1080028d0153d900020816f0f00011c81020804c4b01315080540805d31001528801e2df5cc00580803bb701b4ec801a080421f00047880dc0803db5011a90800e08005cf696344813c30000037d9da4803208001f708005a700e739017e9e253c037808002cf009e4c80ce14521000a6059f4c001e08016090461b880a20213e400840802ba300570c800823fc5400120247e8005e0bc3dc008c080175d17d3f4803a08009fd0994e08038737a10000a76f9a4005608001e767a350801008331f90002d0805c5262980012440cb40048080b06900178c8016055ea800500b03680060309d78005e05be54000e0812f97000c4082a008001014b8980819808066eb016a508010,
  0x14fcac008408034a5001b24808c761b04011401d5c4049e080172704a77080a2082f7430005cc80180800251080062b007d8500160801343009150801e01f98c005c08018eb0208f4803a0c3168004808019cf000a98814c080003b1eb7a080c6080c24b00023c801e035eb8004c08005bf3ae480805c1527c8001c15bb50000c08001750d333880120800a8b0b53d4805a045d20003608000950986dc803c021d14008a0802359001248806852002804740bce9000040803401006ee8803e0802beb000eec801c084227100008480200a1e3c00a825462401720802bfd001440802a04338c0018080485b03585c80080817d2f0002b4801602ca00001e03dddc000e0d1d88002408007510d9f6080100800925020940801e08003cb1ece7c808408000710df4c4802413161c00b6080048100822880b8061668005410cad000e011cc5004d80800257081cc08002,
  0xb79744000844afac00ae08007610298a080b208003ad00ecac8002080524b025fb88006080a56d003d7c801803e5fc011408015650013c480280817a370001a480620800043082d008004080089b27118880060f6abc00680812dcf001834800a080a795003108811008002dd006d7880180bb588001808000a708000f104cda90088080783d00f738803e081da3b000154808a13c4a800168a1e8401ac1ec76404c8080348b02fc3c804208000890da2d0801e5eb9d40088080009702c964801e08001b7024f48808a080025f0e13b480c6080064100241880120cb454000613a9b8006c0266a000140800be10031788010080260b053f58804802e428004a080110500131c81120800a571365308074080172300f3b88076279c9c009c082f5550007ec803e08068ff0002f8803408001bb0191a0800229ba5c003a0998e5f00001880261b8adc000456073c00861d75080082ae1d1c0018,
  0x25a040042080008308000d358d899001205a9e40006388968007e08012970044c4804a0ba1b8019e0801d4b16888c8330080017502cbac84083f7604001e5d0ac00018b4caf000100e05b000364ddf0c0006080556f0007088030081eb0f0003788038029648004c08000e50800293014911000c03d3c8003c156480003e080259d000e5c80041b0a7400740817141001d5c80420801505000af0801c08002bd0055f880060693e400120806f79008ec88008080abd3000488808e08023ad024ccc80120800f0d1281a8805a08208c00b6081fef70000b8811835fdd80024088e9610000c08006080008309e484802cc64a8c0040080353b025f14804eada840000ca7fa48004e05490c002a08030010a6638800c0802dc5017820839c18b9580162080010f035ea4805a081dda7001230809e082b2c000a0805c4b0023a080080800185041a70801814aa60000a,
  0x80254302bc8c856c0807a5f00f86c80162863b0006c6e39b8003822faa8002808007d3174ac8801408008270bbc70804e0872319000044805a0408a00094323598006c0800035525420802c080151f002348806008006a36c6748804804b0c8000c0356e0001c08061ff0279488072d0ea5c00240516e400300800dd50aa094801a4fe47800220800a31040ecc81403102340054467da402e208003590095d882880850d130000e88042354b54003a08005d1013f50801e0802a250860ac80568b6d08003ca0d7b0002a08003775eaefc802208d8e8300001880240800a971279b080025d1f94004608032350011a080d22a129c0048080002f080003d15b2d500ea73f63800661f098c0014ac38d40046038a18006c271200004a184e34003408003377b3a74801808000b5080042d03ef4d002c0809841001e4c8046871c500030080008b408b708012,
  0x803db5059804804e03a5b8002a081f8a300040480640ca9ec004a080f2410018f880a208007790028dc803408000592ae64c8006080026b017580809808085a9000b90815408018c1012a988048288b58000c080002b05e80080800f290000b234e14400cc0278dc00e40800751164124817c63d6cc002408d1f4002208000b301c008800841462800e40b9c20000614894c00e401db1c00580803aa9031e0c802008003d708a56c802e08013c30035408180a28ac002ea10000434539ec80060800e8f0061a08030307b80003a0800851001f2c801e08003e5025cb080260800cf7002984805208005ab0d52a0809008016390a11c08006087119d0000b4823008018b30e81fc804eb606c80004596a3000320801159000fec802a08009c70102b8802e0801e010426e48002690f5800160800469386c3480080802ce103e6bc803408015b500d1f480080d4ee4001e0806295001948803a,
  0x806bdb001554830c0800a614f1c9480e00800bb7015d6c805408079670190e4800408007cf01a64c80f0080ef2700011480623816e800ac08002cf00eca0830804ed3000104dca900006080587b0006cc801208042730009c0802c0806d3f00024880c6080041b0061e4800c08003fd01d4bc80be3a3db8001a04ff84001e0800b990033e880a208065a1000c94805e08007f73a8d0880380707d800c03ba84802a67970fc001c02241c004a08140350013308024037948001616443c0018084ad2900005480060800713113be0802a08baac008409846c00540800c250019bc800208011a7000e38803a8356ec002c08001370f529c80880389f4016408046a9001d5480960d5938023e08008ad33fad4800c080002f0800685097a7d0026081ff99001528805e08080ff0002dc80620852c8000408240ad0003608012080009502c5bc81700802aeb003df482561542f0003c0800925001908801a,
  0x2d072801c0080236b00679880c0080017f0c9d0880bc080763f00172080be08013ff001fa4811022defc004e8d47f8003a9ba33c007e08077b30004988026d32af4000a081ef8300058880ba080136d0049a4801808011a700219c80420b37f00074052798003c049ab00022080011b028ddc80480800a21001eb4800e038da0009608ac46b00001c801c15e9f400b60805e130083b0801208000c501300c803041cf6c00ac080405d00039c82b4027c5c009608018d901ce2080040802911007e788090080051b0146e8802aa15944002c0c3943b000004846208010c904d968801c080554f02f7f0800c0497280014271550003002f2d0001808000ad0422008034069eb80008080034701a1c88142080fa510027cc80144355a400821a107800da03bee400a059cbec00960809fc70001988008056f680022180000b598c448036079728002a,
  0xd6a44001008025cf0009b4817c06a684002a08138b3000b1880a00803c89010068801e28f014003c0841d400080bc294008208005030fbc108036419b44001208020ef024900801e08005fb021c3c80b40549fc006608000a708000bf189331003073fb900044080006d08003f1040839000408009072ce1a0801468be68005a0803c5b00ba8c81a4080229f00e62480d00800c11005244804e9666c00060080dd5300018080ea3e5b3c020a08b83390000788002c680ec000c033b0c00a667f2f000480800b990103208044080055700fed8801e17749c01900801cb502a6fc81581ce8cc00248503f4001ea31e48003c03b650008e1c3494004210f4d000248c6268004aaf1a5c001808387c70000ec801608c5fc5000018803208002b302e6ac808208002e7006b10801e0c6cfc00243982440068080071f0b9204824c047f8c0186,
  0x1b83dc02180800fb50045f4819e080152503390881da07f70c008e080175d018f4880120831f2b00009c80081016fc004008003d11b830480187d12c400367c0ba8024e081b88300032c80e4081c67f00035c8072080116f00200080a60800b032ecf5c808c0806a870008d4801802e45c001c0800c3116db74802a046620001e080622701d64c80120800251014e80802609908fd0000148028080122b002274808a08024b500231081ce08003b908003fb005f65002c080970f00254c812c0802cb70063f4806a68907000d413d6f800a6080050955226480540801625142524806005bc14001a08009432deda0804c08006bb04acb88012067c5c02d2967e400004080a0330010388092028654003003fc2c001008002ef01160480ce08002690a25a880520802dc7019ac4808401a814013404eb5c017a4001f001660a21ec008c8b589c009c080013316dddc80040800ab50615b480a4,
  0x800fd3013d408018558270001208202a500012c8008da297c006a0800233689388812235a964011408001eb01ab9481901f674c025205ca18004e0800d850616a480327144a8001c2549a0000241570c001c020184000c233ed4001a371de8003408017b901bd50804a10000970eaae4805e0800419006f6082dc08266a500025880ea029f1c004e08000835eb91880140806a75003ad08066093ff4900002c801e0834277000248801e02a4b4008a136d080030026188000a08007d3003ffc807a08031ed019a308024163658001898e288001e0836e2d000124803c080004719c7d480be080268f000c7880ce0802e0301cfe480fc0800f6b051f048106272a78000c0804b3100189080061e855c0002080bf6b0012e080acca66c80032080794007e08003d10dbcb880300816f69001088800c0804325004c9080640803119016698806e080002b0ecd4c801c,
  0x7d43c001a0e5a20003615c2bc00907bd864001208002930562708030d00fd0004879f400000c019cd8004608022bd011a54801a0a89c1b0000088024080aca9001fa0807c080ee73000a08830c0829ca10000908054162a68028a0800c89197e0c808e08132410004f8804a033a0c002412d84400ee08006d9c42540800808016f701487081a4194498003a0800c419b8314800cd8eba4000e175240001233e38c002847f544001205a258002c0803b81002c90804e183eec01b4081fc490004bc8018c01794005c08062db0080cc804208010510078a0821618470c00ee08005030da418802a1a8a9400080805a0100c8e4801c10011c00321b519800e41db030017208016d314376c810a08016d9004b6880540801d4b0635508010c5739000180808acd0022208036214014006054d5fc002a0800239011b208030,
  0x800a9750eb288052129a2c004208035410011a0800e080045d1e514c800a0815d450005d0809808002330800313014201003a0357cc004e65a090017a46bd5c014408133630015b480aa0809ac300fb20817e081352f00032480e003cac400060800cb9029998801e4b3c04000608000fb046870800a144bdc003e0814141002980807e07c3340018080102b001e0481ea3094800138045b70001208bf00300002480020af868004e02a49c00820802e33002358805a08016331903bc800c59adec001405ec8400ae0553b80136080c5950019ec801e0805705005610802a08dfa8700003c8066080470f00075083842ba6e80002a5cf6400040eecbc0032326e58004608002872b371c800e080c09b006250802e08016cf2898b4801e0800edb003768800c3fba600014048e18000c080f001001ca0802a0807aa1002d44801006311400140800fbb0010548058,
  0x8036bb017afc80300823c5100009c803e0800f0b013c40847e080038b01539c808c29af2c003090af6400220800097080009d656539001201b0e4002a0801c8d005130802a0818f6d0004a4800e2001e0004208019db000a34822224af1800522c05bc017c081e3cd00046480460800af162e0b0803008001b708007bb00ab9100480a14c0001208003df096f3c80540426540006080028d0fe44880020801c9900577480160802f0500c078801408020b1079e708010080114716d5508014080061f009f8880c6080134f03eaa480040805fc5009ffc803e2c7a78003c08002f914dec0806002a0800090080060d01ef20806a07d0dc04a606eb40025c36475800e0080139f002a8880040b4fc0000208007e1080a14803a1631e8004e384ce4000e049cd00058799fe0006008012370040e08050082f5eb0006808036019bdc00661273780006052fe4005203a1280008,
  0x2c594802b608006c50d2b3480620801087154108801602b2cc00144cbbec001c080202702fab4800c080bb2d000264803601ee2800aa082ae05000964802808002231e5e448006080908b001638806c166080007aaa78cc016c3c4adc000c698a84002a08003552a2748801e08142c90000e480aa08014d500b55880123a186c0034082171f0006e48080080023300a244808e0806cc70038d08032072e9c00241935a4002207ff2003028f8bac01ea08a3d57000018800c081916b0009f08024080007f02e3388018080043f3aa65880260805bfd00049480fc0b79ac00420809f2f0005f0803c0802b13000a78804608000b50175d480620800be102eb88801e3d43bc002209858730000188024080013d9a61a080a218d13400504f47dc00de0801d2316f640801cb326080014080561500136081121d77ec004a49eba800521c6ca4000e1f96a800a6,
  0x224340044080044f09692c805e083f76d00015080de08162350003cc8312262b90029c08000ef070fd8801e082b8af000734801e080071300c8608010170dc0001808005c90060f0805479ec4800b00800a39003ff880240806b0f0016c0803a395e740048080064d2b65848144080008308000951d502d009208027c5017ab0801c04f3680020169cb8002413f6f00018081c763000760804e080293f086554803a05edd003000805707004ad081f821cea00026080353301ab6c802a08056710008008030080038b0074e0803c080254f0294c880303565b8004c08047fb01623080140800685031d688042080909d0055b480223fbf400006a6890c00440802fed04466c8082128058009005d1f8002067e2f8001e0801d990b369c801c45212400ce0bab4800de08005571131a480460800133047310800e200edc003c02a0c40022505d2801dc08fa96d000020818c,
  0x80007f080074502a11104a208034ff0031d48002082d0590001b8806c0802683001730800a744ef400480824ab50000b4800e080a0390006508072080003b08000610b3c750004080428301a7cc8042080021d0800517017221000e0819ee5001864802e080013900eb388014083b845000100800a0563f40036942180000608010af00147c80320648d0001808002410a5c2080a8bfdbf000304f6f30005e080269b0016d4801e47a7380002080841100214c8094080011b02b35c802a080012504fdb880120800101042c54803e0800ad9064228863c0cce20006c607148002408057a1001880801e08005170085b480280803e41005f7c802c0807a7d00037c80641545fc001a607a60001003a980003608005cf0041048018859734004a0803bd1000830804208000ad09277480220d94e80060080025701bf48800c06bdf0004801f32000420801e2b15e13c80540ed29400560800fbb0414f8809c18a130002e,
  0x80006b13233c803808e1e3900001c8010084a45f0000b4801e077bc800084be978002e3e9c1c001e0b9c70005a0643a400ea0810d2d0022f8800c1d691000140806b39001a68800ab690f400080800611007d7480060213980022080aa3500240c801412d45c00960b1140006008015c11a150080060800f3100242c80a88c060c00dc08015f726abdc80de0800151122af080ae4a2e6c008608003e50066c882200801b41015ca8803c0800a490a0b3083800800293129f7080481ca980002a08060cd0021c480240800655003ba4801008923b700006c803016a57400a20801327024660801208005c9073b3c8038449b9c000c20e43c000a080014b21822080480803c11001cb0800c3d73880014081fdf3000ef0806c8ceb6800120802c23003aac803c0820717000104803002a24400be0800bc3272dc080b608004a308007e10049850028aa20bc00c008010c90054fc828a,
  0x80041b0642a48028080015d0156cc80060ff990001e0980c9d00000c80060800d2100985880200800ae7b04e78809c044090001e080611b000304804c080092b05c61c80ae08250970009c080a41502c8001003b05801be080085f0220b4807608195830025b08008082e0150000a080040ca5180008081c621000a5880585f17980248020078027c080008b036f10819e034eec001e4a6788006a01e83400081a47c4009a094500008407495800121db3ec001e08032090014b8806e0cf2e400a208000710975f8804698759400620802c9307c868801c08009893acb9080b6080a2f7001214801e904948001608012313700d4806c08070e500fa44802a0317d0003c8e4bc800560993105000014803a08543d700004880680807ebb005cc880c02cb13806720201c4000a08017c90837f0801a084456f00035c8016080023934e15080ba08003a10149dc803c,
  0x4c0088006601ab24003003cd64003005e5c40034776484000208133330007f080100800455015db0805006e0f00082080033b3921b480260810fa30001c080060804c4b03949c808a245c60002a08010c9022a54804c04a84405cc0802f4502d28481de70d5200006080065b1ded1c805a080def5004b608050080015d671200804208332d70000d4801c6af2cc007e0907e4b000018802c0800fd1008ef0801c06e5c800022c09b40012080169308e030801e09dc96300001480a8070a7400de03fd1800040800745009840806008005515a618080360801591041a248068080dfb70061dc802e080178d0020e8803c12189000740801163028f288070d54368003c080a83b0010b082240815c31000d4883ea08009a30c97648096022f480006080422303a1b4803c08044d7000c8c805217f340001e5d276c00080814053000754804608075890148c8803808004e10053c88036,
  0x433f8002c0801ecb004a5080400800b1500387080020859c2f00004c804226cde80064080001d1fd6a0800e080064d003154801208061ff000da0801c080003b0c8b68813a0871e4002233d7d00362089820300001c81bc02587c01c81fbd4c000a08001b1100830802c08005c9065f08803408000f1051db08032080065b005f14802209fc259000018801e081a4c50000fc801a0800137082ca880520800bb714a44480120801ea1194d308026080079d00ae2c80220800089080015b0bfbe1010403bca8005a4a81b4001040c44c0006080c3e9002268800e7894e4004812e56c001e080099b0c5d50801e043c4c001e080229d07f198807c037b60001e12fc6c008a1a08500012080032b01dfc4810201d4d8027c080146f31f77082e80800d03003120826c08012bf003ab8800408000bf08001f30f1d41006e080588d001c0480120800a99006a408028080008901df10809601e5dc002a320c700014,
  0xb4fb4019428376c05aaa167c000300a25a0012803281000220801a23074c6480140a17bc0046187ae80014080020b0464f0800a080074f03204c8006528ab0000c3f8ce80026080014b0e318c801811176c003c0800b575e40e480e20800293a2ae00800e03ce84007e2e3c780028078a080066080085f0d4ea4800e0800bb70043908040092efc900003080242f60880042277cd400120c54c000500802d0702faa0800a0c41c40006080049d58968080260800d3f05b6ac802a0800337052be08030347180004616f58405d209b2f001900802e0d000db0800853b060000a081581d000f3c808c01b6d4003028d39c000a08114dd000180805a080867d002de4800e0800cb35e5eb0801c08b1785000078800c080585d002fa08060282f60002a08031270184d4813e08238e50005d080020802c09005b04801201bd180010,
  0x80c95f006bf4801e0801231001098806c080555b00ef10800c05a4980002080154911b99c8006ce4c0800180800b2d01ce38807c081be690000c08024083fb5f00019882ee080025f4b8c0480ea0803b9f05569880480800059080015b11c269004a2ba524005808017b300134483a808000ad0723248036084c339000288801a31f7bc0042080c7bd000800804c97597800e40800d4f42a6e0801a08dc97500005c805a0800d03133298802e080089b0a84448012080386f003258801a42aa7400120804bbf001a60801208000c52dab0480040859c6900005480ce7a30c8001e08008dd00a58c80c6082483b00031080060812dc100011c804e08021f1017e28803008080ab00048881540806b5f0005a080f20804c57009d6480460809949000930803015d470000c0809073000b588002144e2400040800119013e3c80020904237000028800cb76070006c080383500cd28802a0801ec7001724800617e0e8001e13d584005402a214001c,
  0x835ce7000190802a0812d2d0001b48012080060715966880220cc8ac0060c6e184000e0800ed504e5a88028080973300973880440943c0002ab6242c0006980da00072164c8c00ee080069d2be72081fe61c374002a080e789002cd08014082782f000bd8806405aa2000180810999000150800e080bd8b00418480121a51300018080028d01084080580883500080114e50006648afac001c0e309400800800eb9003f9480480708dc001802c26c0046080110b0014408050083f10f0001608042080160f1e547480780816c87000bcc819209eaf803c00801ba70024f8818c0800d130176508016080103d082014806608000e3080017f0889390062080036d0070e4800410000178e356c8042045d08006e10921c0036080783d0002e080043ce7a8000c080064912f8408014080052f03ecd88030069e7800540211f00046022cbc000c17a95400e4,
  0x8001cf4a91b4802c375cac00ca08353dd0000f08002021074003c67bcac00060bf2b800cc747eb000109693f0004811a30000a433ba88003088bb18002e01ad54000c080d45f003f0c803208001cf1164808022081df770003b4800e08018d10129e08006080378d00175481180804a8900234c81f808046c900840c81aa080045543bea08186082decb0000548026040528002e0804255003c0c80980800e7500823c8066027df0000a1aeb6c00660a68f0006e09887ef00001c807631c69801a4bf190000f6069054007e074868002c08960a1000040801808007bb003490804c0800755020a488014080c1ff009190803cd11a18001e048c5c000c08136f100094c8018080267b0096a4804e08568870000888592080ded1005574802a050dc000080a8d30002e0803dbb0012b48018148a7c00061dfce80056080085d0044d4801e,
  0x8076b50017d4804010df04000e08022670d2fe8801e08001750241c4800c0bbcc4001e0800251019708801229810c000a39bfd000720800b6501ab8c8014d37f8c00c033ac1c024c404f2c015c0800c6104789c83fc08099910052e480040805fd500051c805408003df006c248090080038f0cc7ec800c0df224001405165c003008075fb00331c800c02217400220802e19000750800c0253c8000c10000133345c0806c08005a70be93880120804c1b02825480320801e8f009b6080100293400072325524004805094c002c97eed4009a081d4a3001140803208bfdc005215c31800fc9008400024080c6590022f880180800b3f158688806c32ca30001239093c007e3143d00014901328006c080692900449080161df334000e0803b59000998806a08049b500033c819808004690f2ed483868b05080196080050901656c8108,
  0x8010a3004338800e02f0b4000a0800e5d004ed880201031a8001c080017f0b7780802a08012b504278c803c08007eb038de4801a080008b5f75808028147210006c0a993800540806f8f00027081c41c09180588046438009008018df0233a8807c0803eef050100803608000e3080024b010bcd0014075b2c005a08013ff00126880700800905002fb880da03512c0016089cb8002c08a353d0000e0804ca6c3f80042151c740018b80674004a08004631b0ec080400800d6900bc4080020f65bc0022076c38003e45c284000405f4cc0042080049d09a6508014a74ba800040802ac50006c0810e085743d000144804208373b70001e08068080048100661082c2676fec01ca16ba88024a0ada2400600815d2b0031ec805006f0a400120808ce9000c208064081ad130000d8800c081e9a90003c08020080005306c100802e079aac0054030a2c0044,
  0x9491e0002a08070c30058fc814e2b4310002603200c0016042c18001a080006d08000977edaed007208dc237000020811e085229100021c80aa01bc1000d008005d195d9f080320801b9d0083e4807c03dbb40498c6801c0018080514700aee480207a714c0046267be8002c08005ad0038f0800608138c700013c80b40801feb154aa480060823bf7000410803c0806947006ec880ae19b9ec00040802309000ffc800e08b4be90000888046223494001a222f880010080a43b000fd880500801d7b0032988036849d6c0040277f740042080055d0105d880480803215000f788012080279b01c07480f6080031d01b85882760801471021fb483924a27d8020e0805c7500da94800e0803aeb0172c0802a0809ca300026c800c080655f00056c803008f3721000014801e0801517001018800a0800301028b54803c9c426c002c1fd83c00180835017000814801608003593efb9880540809e3b0008108054,
  0x800059080031d140dc10012080b32d00054c801a035a28000a0804d950014c48014080026504fd148060072ac4003608011fb01b400803c08003b90043788018cfe34800040801c1918fdb08050da74d000760801b310cb0ac80d4944f8401d4053584045a0351c000360800e8f0da7e4801e08009eb009af8809008001cd008088800659f10c0018456b1c005c08060110237ec805e08007d3008f28800e3c1364010c063bdc00982a9dcc000c350d3400460821e2d000540802c080c2bd000598805e027a8c00c80801bbf004b74802808001a5123d8c800c368b8c0012080013700e4908080ac2f1000780803ee70028a0804e0800d2b005b9c841a0816ee3000130805e080139300141c806617c508003608001b108001cd00e9650006080373f00117080140cc6b8002e08001bb00a2e48018204e9400123057d8006008e0ad1000018802c3b23a00006080810d0004ac805a,
  0x80015108002f50189990004031860003c023868004e04b024011a23503800540806bff00039080383d330000240807357001fb8805235301c00020802773010990803c0803ec9009298804e0805b3d000a4c8076080446500159081924f6464002008004630bec248022053fb8005a0a96f6300000c801a1c7380013208012710543bc804620f2b0013a69a4fc00420681c80070080399106559880143717500034080ecdd003cd8804a595e7c000a0800fbb00a68080e008231b50002c080d00800bdd550e60802c0391d8003608002f909c23cc0360805e0d00373081b6124a6c028c08010a517b38c813e0838cd70000f08162273a8c00260800acf0543e0800a14205c009c08039a10149f4800208750bb00005080fc02322800a218cea4001008203450006cc803c0800e3b06fedc802a0ce0e800200815b570020488088028fc80078080564d023e3880b4,
  0x8022db013164811a0800035080011545dea900e6898dbc006a39a6c801560a26fc01b608005bf0b41b083b608025bd027f14804208e19a9000020800a08007cf00a9bc8008080003d060b5480c6080101f017570804008003050800427005bb100060805ced000474800208021d7009da080521157ac002c0807c8b002e24804808017f5049a0c803ca034bc004608232090004b0802a08005b3014d24802408050ed00219c801a080089ba00700806c0809c67006cf880240800293025d208004115f9800121e936c0012080062b00c870803e025d1400720299b001027e8444000c08052610298b4807c0803dab035814803c0800f59419e2c807a083227300023082140805f5d0005e88146080555b00074c80a20841f950001b8837054c6a8001e08150350016bc80080825f810002b48046080035500480080380800679028790802212dee4001e08000b5028710802095f510002222515c00180c42b400060801faf0014d08074,
  0x2b1be0006808dad0010608033470793ec804808000a308005c902948502ea0945a000f04a2780012c538a98003c0800e2f0033b080460c8fc4002c8b6894005a0bcc68001c01fc20005002e540002808000530800269048b71003008000e91f767080c0080226704da30803e0a795c00ac1f9a7c00c673fe90007808a9b650000c080060800c5f0053c4802c190004004c03b6ac003602e72800560805fe7004ffc80ac06165c00c0081f6ff00081c83146d0bdc00040929ac0008156c64003c06c5a40010081b419001adc810a080030101d8e881480eccb80110080327700299880a80802a1d01b86880840800851588520816e080465d0008d480040800599034bcc800e080021d038f60804208001c900a11480221a89c8004808008210207d88062080058f1b1574800c0803dc901138c805e08003f50ce790806818d52000340800a97002238801e,
  0x4a836800262c5ebc000a08070330004c88042091e54003cac9f44001e0a3590000ec7a96c004e08025810aa61880a008000651126c881a63d030c001608022f70900c0802c206f68000c0800089104ff080b808003e5270c60802c080c301000178801e668d4c0004088895b00006c80d43ccb8c001274c518001c912e40002008000c70330808078080183b001ab0800a09dc4c700000c80561d0f50003c823ca8024a32f5ec01220800101080026901138101f00807d6300a6e081a4081d7bb000168810408011d709ac90801e7f27cc001203f3d0000413141800621881d40040080009704d604803606cc4800f008027350133c88014037ab0000408037f303fee880240cb220005008023e3002140801e1991bc004808000c593d1cc802a614320000c52b99802b0080132d030168803e082f1410000a4804203d0180004,
  0x3de330006c0800185068688801e08008cb002f648048080014b18acbc80621aea68001008000e9212ad8806e1adc4c002e080080530a77080b0080358d045650816206218c0046086b9b1000060811c080490d003298803602f564004e08013f3000fa080582f0c7000180800509086ac0802a0311ac00300800125500a8480241d0ff40002a3d2c000280803d3701bf30802c2273c800b808054910339d8803839461800cc03c22001d208002770376ec81e01a8eb40182083154d0000c8804e0b8d00700000480220486d8008c0800dd30218c0802a080044301209480580803cdd00638480a818c75c000c08007c952c74c80d40800b4702d40c8072086198d000058800608002410800295009915005802f5a4003008003df0b84ac80143d3394004e08016970070e88004080058121e0a080140857de700005880664e1124006a080076d00ade882e2080156b02d15c83c068643c0006,
  0x225c8c0094080c8db001fd4803e0801cf9001ad8804602e224003208cec87000038801c080001710098081ca07d35c005e08006d30026d081b802384002580343d0004c081873700016880260819b730000bc802208033d3004e78801a0806ccb004d7480de080024b06399880704a3478000cc714000092080d945000b2c80160800095d0e690804809a0e0000e08000470545cc81ce0800c0701916880d0080022d08005fb00aea9010e0802ddf077274805c031574000a3bfa6000120a54e7900000c800e0800d2100232080be6c0144001e981a680026083d3b7000064802a08008f50b08a8810645d23c00247f9e3c00e00803bf5008f2481ae1cc7e802b208014e30b1264809e72051800481000013d405d880d61c3d1c0002097421d000028802a04dbe4000a01bcf0001a01f304000c01e244001e0800779006b0880640801025029040802008008c301930081d8,
  0xc40e80076080038f108c5480181d5284001464cc94010e3e553800dc0470700230480550002803a80000801e590000462f1a2c006c087fca30000b480ea080043f011b38801a11cefc003413bf840044080334101331c808a080a2d700b990802a080125f0d3cac8004097872300000c808a0375600002db8cd400d008001af13c05c80e60800fa1001750822606fe94001e081bc910001388026029eb40052457b4800ba02688c0018080bfe300a73480320779f0000c1697a8001208013d50046ac810608016e11ee6b88450a6d568000c080004708003590359d1005a08055a901755c802a0721f8000c08000df49c4d0802c0a8c58001e080156509b594800c08002d76cef44802a0808dcb00dab0802a0800b7b01da8c80180884ac300001c81f60800529028e6081b844eb70001c089eb4b000018803eba2f840012080005902ac088006,
  0x49066800b0088101300002880fc0811b37002780803c0810da700125883181436c800ee14d5f4000c080794b0003cc801e558e28005008001bb73ef58800608a58f50000dc801c2dd794000e03c5f800880801e0b0660488056080033d080079f005675007c097f8c000c102804005404fa1c000e08053b90017d8801e02e864004608028f700def0802408093c70087a880ae3af7c4003c408e94001a08001190ff700804e3168c4008a081c4b300041082dc083272f000188802a08e51cf00001c804c36621c0566080491f0005e08016080010d08004cd01335d00120800265aa89b08014043678001c207c9000180801345016b0080320818235001ce4801e01e520001c39c2580002b3345c0006080268300c058800a080037709dddc802c0800df30084ec804008003b30903fc803c75c65400c806bbb400161d7e28008408026cb002430801236f81c0002,
  0x5708ac006808039eb004e148066019d90004e080040902d14c806c05f53c00b20808369002f88829a69750c0026081b09d000968808409211000420809c9700076c80de080085f1c1110803001abd0003c0801a3f007eb88064080353301d5b0806e5cc43401380801003039164803a080138b00393080fe0beb55500000480ea080ab19006ac080600813c15000800801e08023d500763c80a605d408000c0802e030037e08020081b10f000620800a10fa4c000608000250800151079e01001e080016f06426c800c0d6e3c0002b7b63800402e9e1800ae026d6c04ca08064db000478807008000f10a93f8804404a1d00016caaea4000c19e6e4002a080052776cf988050080051504f7788022080130d001a1c801e221868005a0800233008ff4800e080373f01c898801c4c671000147abef800180246880006123d4c00160804549000a80816802f8b001ec,
  0x800241007008834208002ef080038b00d10501da080a2af000d8080900f74a00032080881f0006d480480806bff00340c8004080078b1c3614804208007cd14eaa080ba080193100cf6c805033f7fc00b829cbd4015c080303b00590480980eebac0006080ef93000f28801c028fb00020426c1000540619d800420800a9300aba480460331f80044080327b08a550800a084816d000354803e08000ad01a0e080120319c400a208000e3040df8800a080040f014ab48008080051510e9148084169cfc0208080214f04c20c817408004fd01a01c81f208001a3101fd0809e080179f0062a4800a0581a000564e5654000a08005cf01afa0802c0802bfd00f998801e043aa4002e7848f0001a0b61d400301b59fc015008001eb12d9ac80880813f6100030c80120800647059e388014087806b000020807805269000185000002983a58c02e080062b01704c801e1f5138000608032c9008f948018,
  0x80202d058efc80366ef328006e14131c0064cebb9c01320801127001800812c023d18005c080457f00bd10802aa368ec0010080aac5000a2c800e0802fb3000620805822e57000780800dab1eb7c0800808000d39d8c5080340801181013d5880260801b83001e7480281eb2a4019a081bfb90018b88054025c30008253a93c02c6028240002e0800d1f00363c8324080e2fd0018e48020080cd3d00158c804c08033670496ec803c1fe1a400c0080e2c9002424800c071d9c0024085c8c002006cbb4001e080017f0a2590808a08358a50001cc804e0802e5b003c408042080138b16cc1c80283b37840014080309500052c8096080139100c9c88024123e50012c080020b4eaef88118083d90300052880261d6dec00240805d670027a48040080232909d95c801a08001cf00bf00803a0f3f5401346ce7ec001808000f101def480ba0800a7f011080802806eeb0003c,
  0x805e45003780803807141000641f4ec80050080f08f00029880060801a35000f8c8040079b540006080025700dc50804e1c24140024b90bec002608005930ecda080a8080cfc500023080d60a5054005408001b708002390114e503f801a944006408001df0af28480680827e17000374805208000c759c310802c083e40b0000e8804e0802bcd001f9c816e0803b2d002cc08036080079f00816481e00394dc00060800e5902c9188010092b66b000018802408009fd03fde0804e08000c108002a510106500601361640012d9626000120801b9101e5dc803008043e1002de4802c6b12cc008a0435d000220948ae100000c801809006c000c361f8c006227a5a0011e080d481004c5c804e2189e8015201df9c016c08127bb00078c808a0800035360ca8823c0800b8d124000812607de34005a080137b01fd0080040eaf48001a7a9104000a08043cf003870800608086c500831c8018,
  0x4e6fd0000408000950262f880120813e91000ce4802a0826711001050807e0801777152a6c800c08182390010a4800e081b3430010c080820801271002484800808017e1023e1c801029da5c007208000ef1666c8801a080151f00cb148052075b70004402cb58001608005b3061cec80260748f0010008001330104d080da3d1114001264935801a22828f402b80e2404012019c34402d2080033b060160801008000df08000ef018241002c0a1396d00000880360ca99c001e43354000480852d2f000050800a2d7e540032080098f09d508806608050b7001ebc800a08e8c81000018801e080081500a614800c0f8dfc0018080008b0201248114167784006c0800e75014124800808006790085ac83b8023ae400246810cc0002da3108004001db68007e080041b0106bc802008036af019504800608001f39733c080060808d370008748064080969d0029ac802c081638b0007ac800a,
  0x8003291dbeb4816e5599c80014080062f00344080186f3f7000180387a000469f67d40002024430007e08024c500088480181d7a1c0046080358d00b5c8801a08ab2db000064801c09c012100000c802a0801e01006798803008003fb01d748849408072ef000230822e08008ad086a14804604d35800900810dff0002288024080001f08002411ad001010a080d9f7000434803a869ec8002a080552b007aac8030689814000601f9380006080028373ca34800e08001e7010750803c081a8ff0015f880180807859000638806a0801073000f8480480800a995e3404801e0800c950044e8802a1d9424004404108c003007d8c40046080e61b000180803e04a3bc00ac080375d002afc80a808005993c1eb4800c0deb64001a0816b9500065080840812d870030e8837c0e63d000924cae1c0126080b087001be0806a080009712dddc802a36f3a800080800eb902b7a8803408000b547b8008008,
  0x82c1c70005ac8062088fdbb00009880282380c80026d5b81c003a509988000202038c000c0de344007008000c105edf48038bf3c54003c93685401c0080006104d3f48104080098f01501c802a0c48880198367958000a08687d9000024800e080b2d3000ef88070080018d02f17880ae3140f4004208005ada04568805608031db02b46c801e21a6100084078a180190080020900712880080330b80142081389500123c800208004cf0177d080ba08006cd024a548126081ebc90001f080241d6de8006689794c000a0715680030039cd8000c08244b7000990804408010af016148801808001e7047728804c0800623026ca08126082214d00015c80f80728a4016008003773403a48108080041b006d2c800e0817ffb000bf8800603b92c005e08017cb009990806e500b34004e2d336801549136b0012c1038a8004a025e140130,
  0x386914010c08019811b222c8036dc0c2000362a206400325f4eb0002a0811f8700024480040800b3f2fc97c8012080010d08008cb0100b1005c229418005808008e9008208804808491d10001988006080037705085c8176049ba000b224f6b402040809fdf00e16c807e0810f5b004cc8808004fdd8001c0800593021840808008089ff001640800606be3c006c39dafc02c808016f70018848114080305500ac44809608000e30108d8800e0f71e40042080061f021368803422a67000080f69a0004e080090700e4dc8018080063d013924801008000490800107045a8d00382aa6040018c0fa24007208005cb00317080580800df30387c0800c719748006c083d6d90002d080621673a4008208cef5100001881a00802d07041fa880940cd8600372026dfc008608000f1080011506a491000a08052610056348230475f2400160819fbb0000f080369807b4000e08010f1096fe8802e,
  0x244e0001a9a4bb4002e09c6f00006025ecc00120800125947a60803e0a0968700001481f608041cb02b06881320ff8dc00660815f530028c883de0800cf10843b480cc1385340026216ec800243f3460001015ed00003208017630b64c4804e0800c31018800804232180c002e080005308001cd35b861001405865800185912d800ba08010f3067ea4801c2d70ec000c081aed3000084801a08018370165d0803c091528004e03e174000608021b500f170802420000075bbf08805208002bd009e648080a8bd1c00ac080060700746480ec0a7cfc009082cff4002406bcbc005e0fe2b000200806b4100a7908064083ece100004880080260f80246081943b00241482b8084ebd100008c80d00aa4540060081d7f70001ec800608007610525308078063600007208016b5003bf48012670c08006e08002770067cc801208013070022d8802a,
  0x826c8f0000c0801408029d5011b78801001ffc80024614b50003802e7c0007c6d0878001454d5a000460800ab5055e6c804e0802b4b0005588074023210006a02ddbc0006080fe4d0011d080502ea630008a080142f06fdac8070437844001808016cf0a776c806c1d48c400260800047055d48801e08001cd3bc84c8052022758000c080007f9a6cb080420802c4106723c80540944e2d00000c819a0800a930efb10852805f8a00028056730001208e5b4004839c2940158080065b089efc807e080059f05a2b08076101a9c000831f3e40012100024101b61080046e86c800306660480012082e2c700057c8002080085f291440802808005511db05080a208007cf0039248024081c53b000084802a06b490000208000ef105064806a0b3b080018c4c9380026080268f00116c801c0805c89013794803e03252800720803f670194cc81a2,
  0xea34c000a0a76580006080016708001cd0193a50012082136b000228800c08621f5000090801e48684c004e148698003c0800b8d0016208008080009713b19080b808001335b15e0800e9aa2dc000a08685000fe08009358634dc81481983cc007a08003ad00937080fc081b6a300018883fc033980009a0dc9bc007206fd980002a9147c001008000e588ee4c804820964c010408006b99052fc8006080215b00152080700800829100a40800e080833f00054480220f07200020080157f0033e080960802881000d0c80040808e7f0019bc80320b18d800040b7180003e12af340018042e0c0004080d8fb000264803c080619d00036c80180803db5018ce480120800017080001d0af5010080080022d041200819e08000491e2a0481ea08004a30266d084e80808bfd002aa080c0080d979000be080161b4e2400080ee214001e0565b8000a08001fd037884800c17160c001e,
  0x55898001c01b960003cc211c8004a080044502017c801208000350a77b0807608ca5400240807c3100c9248056080035500f7d0804e08005ad1424bc80ac0801d890e667c80020801d0907b538800c95c140003008003c732c32080b40819421000098808e0b5a64047a0839280140080035b00d4f880340800c6d006d808008080138101243080540804159000db8800a0274a4000e0ca79800ac56acc000200802a01023300810c080033d0cedd880621ce61c00640804e5f00843c801406ecb4000411e9d4001e424e3000483535200014080051700bf7880061166ec00720805975001688803601d73400e28a55380272045d94036a0920a00012080061f5806bc80980eb1ec0096089360002e0802bcd0abedc80da075d90000c08001d304c2e8801208018a7000bec801e0881875000088809008001f308006bb008f6900820800773016bcc8074,
  0x8003cb03b430803008006830029108038080011b066c80800a08013df2bd0348020022c7c002801f7ac0014037fdc00cc08003370095bc821a0803ae1001b4880bc08010031c133081ce29805401ba080c8d5000420811c08281330009c88162080bc99000fa4806c0801acf083c848018254d8c001207a2a8004c095ee000360803e2300c09c800c053b5c008c11b6e40004080010f011c04800c082b4e70004ec802a08003d10484508002080076122f9cc80940aca8e700000c801408004a9004c2480103b3b1400020800a1f0038188076be8a8c001a080285b00a8088024180000d2f1e3080707eaa70057608006cd1f296c81b0087c0a9000054805638eaf8005203537c0098023b64008a080007f939ef08018080041b08004bd009d4100300812e39002d20801008037df006e40803e054ed4003601b308001808261a70003b8800a097043d00000c80180800e954eb82c800601b0480020,
  0x8000c7040320803c1841580030100004342aba8808c04ff1000122bc4d4001608000ef0800151016261004a080094d4aa2ec804208431b3000118800a080134504cbe4803006fbc4004a0800c9d0037c08046220c1400b012838c02c2080c775001a70802612211400109f137400240e5b84007208000b301e3a8803608068ef007104802417727c00861d8c28003c08aaf7700008080480640100040d13c7000680803c4f039be08024080028d08a5f883e808d9433000048807a080413b001dec805276b450007e0800d2b0011648018080223902c3f480080805ca700033480360801e950036f8801c08110690007b0805c12d8280010080554f00052880080e86a800d850b1680388080930b0090a8800e0802abb00082c803c19144c00460810213004758801e08021e50014f48006080032b091800802a0801541000b04800c080b79500aa7c804213c830001e080269f0938348042,
  0x1c9a8000408010a3003f00800e080134307238c80103bdbf4007208000fb015ba0803e080675b00058c814808001a3803f1c8126080e59300031881dc08010af002150849c280d88003608020e3007014803008016bd0b64cc8026080d4ab000980807008002f90054608032080006107a314803604ecb000281147800056080a0fd001c3480306318f400420806f1f000850801221e344003a08bb78004a080b1bf00045480100803b45004a4c8002080a41d00436080b2080808f0003fc803c08004932eaff4803e066818001c080204d031dd0801401a10800be0800905524874805418f1ec003cb1de54005a0808ef700037880120800359013134802008014a1001444806a0816b9b0005a0800c0faab802400ce41802f008001fd00b8d8835a08023ef02dde48054ab88c4001e026650005a0800cf71fc9348016136710004202934c0020041b4c0034083232700033c8012,
  0x800d030010f880482eb0a8003e081288900095c834608035090022b082f008019ed0094f0801c19237801b8081e94d0011a8801c1d307000020fd6c4000c080034700692c807e4825a80028081b7db00022880420ac7f400120809ce90035a0801227888c000c080bb5b004e54808408010c11141d48090080022317634c80060bc7300062081e84b000c4c804c080229d07068c802a019c800008a2a73000c408054130013f880ce092484d000014800a1b83e80116098e0c001008188c50001ec804a09fccc9000008801e08164c3000b9c80280802275004cd481d0083fafd0003a483a2af850800d803741800284c3848001804ed9800120815d49002904800208024c5005e30802808000e30d104080480800871007410804a0801e490932e4800604c930000408007370558a880364f944c00600801591006c54800608003b3150d50805408c6c31000018810a0820d59000c148006,
  0x80243d08415c80bc08010c902cd4c80048f625c002a080144d000e7080060800107045114805004188400280801337009f2480480e33ac006608001151e06d8804217c94c00020859ff90000d0800cb9496800041ee610005002b4f0001001c290009208030cb001d24803c0802ec300b504801c08005ad7953fc801e08005779b6e808020045c400004441a08006c0801139003f608024080069d004f68804208012730015248272a842b00214b940480236087d3dd00004c82325fd5e800b602084c000a080025f006bb880243b51d0002c0920a80058077088004ead883c0014082641f0003048018080db7300031c8030c2e3040072414490001208017cb00be9c801e081304500013080280a830000060819ecd00015c80200800a9704cf04800c08157d3001a8c80300800abd355d548030087fec018c6fb0b4001c080446f003eac8042,
  0x7e04c00f42e1fac003213737800be0944a8700000c80600e0ba400028018a8000c0815dd9000520806a08018d700a524801e0e7210009259316400a0080189b001ee480fe05fe9000dc15a788024e0800a9f67ecbc838e080002b05b20080480800acf10bb708014094e59b00002880282bcde8009e100008924a9cc802e08067ab01fce08026080f7790013cc80343d9b6c00260801f91002a20804e0832a5300008c800446df640008cacd840046377a60001e2e2c0c000c07205400380800c5f09f75480840801ddb02c2b48094223fbc00b6195d40004e080135d006b6c837e9dfc58003001b7180222081edd50000a4804608009ef00b2f8800e01fcf400e40800b5d01c8a480280802d9d0229d480a23ca68000f608001b70482ac805405c43c000608008cb006d2080140808a850001a880640800241010a7080484e3ae0001e,
  0xab3bc01f00812785003bdc81d40800f4f06b67c800608535e5000048802c0806695000670802e4b6d140014bd1dbc00040804eb501f584801a0800ceb02b370804808009e30b14408142080018d080033b01b1a5005c1554c4000a024210009e0800c0709bddc80a00800ac1024bf4809e024ec8007078e47800788afb58000208015910079e4811e080010f0108d882ac080013d017550805408036ad0283f880200803173000578803c080553d033c70803008294ef00083081600269d0000e389054005a08d8cfb000080801808016c3011bf0801e042ed4008e76aa48000c0803c3503a6e0804e080809500d1c480bc080326305992c801e080357702489080188df3a00070080001708000c585ff81013222707c033203812800400804db1000948807802a01801ca13c4b40054177824001e0486b000280830ae70001808008082d3dd000110803c0adcf8000a11a0cc00b0,
  0x801ca300105c8014080230900302c8096165d90002a1bc704001e087e3730000a0807c084b3850001f88012138294007e0800ad903f1688084043bc00032081f039000f8c800c39a8ac008208012291f794080240802a4f0040f8801409b88850000108040082830000202807c001808000e3014df480728954d80006b612d4000c08016e10415dc806c217624002a080210d01f3d882bc080032901833080203ab55000061a80e400240ed95c00720b1752500000880221a6d54001403429400a8080023b0800337008a35004008001a521b49c8014059ecc0076080281f0168a88056075214002a080247f0034a880221e0f0c008c0805cbd0022948010028dac004e080093572e670802a080045d003ffc826a0806fd30002e8802a0827b2100099c804808008e90a0bb48044080e74700017c800c02da84001e05c6a800e405816000ee0314040104,
  0x8011ef16288480060800ed10018988022262224000608015c1020ad8800630218401280f661c0046367d1000329c235400d00891c8d00006c80600d32e4006c08059170003e4819808047c30004ec82b218000050800067ae0fc10030080003d163020804a0b7554001e080059f002bf080a801e8c0031808e6423000010804810d50000360b1c940022080019101fad0807a080166f001594803c080127112eadc8042082904d000be08022080052f10a46c8006080277f055f5080e0071c9000040837e110000a8801a080467b0006648028080161320cc1c801408022b70061cc806a081ecb3000d9880548c8aa0000e0800c258f1d7c802e100003b4e6a088014080940900698080360229b4000608000830316488166080a0f1000e648008700954014e08064f9002970804e08000fb0a6794803e0c381802da0850641000144845e285448000a082b7210000e4807e08001a502a52880320372c40028,
  0x8000b5213d8080084dfbd000280802bcd0ac3e0814c08001510a3378800a02b7c4004e080008b080031301ebe9001e2ce47c00740bcd64b000004813604dfb8001e1300a4001a0844b5700006880d215d6cc004c080092545234c807a083b51b000448809605d65c003410df6400560802e9701b238813e0800a5702d4f4809a0984aef000018826a0800eb100a35c811c3632a40024080044902d62c81180828a090000b48068b92bc40028019c740012082746f000750806e235784007e0b633800460802e39001d648020080037100850c8016080124132b9e080f008000c508000d334944100800812e23001040821a080c317002e14802c277274002437668400600876ec013e0800de50862d0801e080091d0c3934819208006bb002f50821c05c33800466c6aa4000e08013af010eb0802869c660005a087e7d5000084802a08f2c80018080141b01fc6880ce09b4c6d000014800c,
  0x802ff503ff80801c3590e800c80570b80016449cdc00420bcb38000234043c000c0273140042080038b044728804008071ad002d48806e08024290043f4803a082413d0000a8804201f1ac0032623f3001900800a67005970853408085d30044e880ea0800d79010884802c4b9424003c1e473c002a5070d000ac0801ff3000a9880260943b5700001480d00836e030000548020027e5c001c0a1fe9f00000c8014080044f0753ec8004080027705925c803e0802b3102c0f880c408096650003c08018022a70002c0ab2780036087bae1000164801e0f44b000760801e0b02385c81ee0845d19000038800408000b3080051102fac1002a08032cf0113dc80780800dff001b6c80360801cf90026d08014080022d0800277044d290018080222b0049d880060800dab0623fc8018089c6b300001c804c0802cb300225c83ce08011d7001a78814e1044540062080543b000988800c499ed0008e0c2afc005a,
  0xd9892800040800fbb02b6e080062928840006295698002c62659000160800199b17254803c080213500c2c4804e0800c6d016590800e0803ffd008ecc800608007cd258bd8804009b0e8000808010f1512db88048372a28002808030e503ae488008cde8a800a008006a103f8b8846e082f04700006c8342052158002a08005031c03a48020554b1c002e03f288004a0316f400120800257080044f015e01003608007c30415c4801e080098f172af880180d72880010080134f002718800e0866fc0036c7e6800024080110b002a6880700800359008e08802c0373000030073ca0000cae58e800b808018130ba34880a23f4e54000831eb440010084ca71000354803608000717167d8864e0808dd900033c81a6081fff70008b080a80bb60000160802d430006e48044453074002e08003e501971080020801db301124c801e08015f7000eb0800a08008053209c4800e,
  0x800191098ee0800808001af120850809a080038b09ca5c8024080006b08000830fb725003c93e7e4003201fb38015608016cf03ffd48034080110b0955148042080290500f7e080140269d8057c0e38c000b408000e3029b78800cac09c0003c9e8048003ca426900022082742d0001448054080384b00d0a4804802f4840030080f2ff0060fc804e0804289001ba8802608e73fd00001c804c080881f0005c4809e138d18002e0800bc301ab8c8038080e61b000bb48046204f60001203b25c00301b4dc4005a2e1238004a08002c500cf5c80600837f8d000334800a07b0c00012bbb4d400727c56d802d2080045d01dcfc8472067d70006c080005908000831ed3690044080978700abd0802a08006f1070e2c804008393400181afa9c0042080abd3005c2880380801e4d0064788022080a135003654808c08000e5080015d298145007208024430022b880540f39100006080432500cd54801e,
  0x8002e30054d081260809f3700034480406a2834001e080158313c578802a080014b1ce8f48074080039796184c80340801ae300147c8056080011509326881780806901000d38822e0800b930249fc80f808000b304a5c48328080cd0900237c80020800175018808803408054a9002220808a08019b50067d48014080490303019c801e093e18002a0802329006c94803c08148e70006dc801cd32da4004e0802d8903808880ea08033c100078c803808b878900001c8034080c2a70083f4803e08024670032e0805208040a9001164802c08036610043cc801608002d701498880e008156910005388012080247d000de4801c229d04008401c74c006c080b249007bfc809e03a580005a08002e305760480e2319c6800800801d750015c8821c074a5001b40806661001218825401e2c0000637b02c00cc6898c40022080079d0075d8802a08000f108001a506b1fd000c080010d0168fc8014cc95cc00520800ad91e28208038080052f5c39b08028,
  0x9be37100001480b8080091d0037ec809c08000590800355032f65053c08001d301a3ec803c080010f08001330486d5001c2810dc001e794358000e1b4994001608032ed003270802603fe5c002a082063b0002908028162840000608092e70048e48062032950016c62ab5800fc080052f004b60809e080007108000c5ba5c2d0048080059909b774804208001c1096550801c0800ac10043c880b0081881b0002488012082b1a700013c803a08026650583e080de0803263010b2480120800061080018529bbc1009808047fb0003b080ba04151c000a0267d8005a080142f00117c8164081aaf10001b4813c5dcc6c024c09832ed00000c805608f3613000010802479a428005e080d2a30028bc802ca43504007240f090002a084173b00047c80541a03bc0048081f4ef00139c805408028ed011a648018024a3400a239cda8003c281630000408001071ca1a88006084260700003c80c00805a1100096c80562bd0b00060,
  0x8003978e2bd0807208002950cdf4480fc08584690000b4800808260530008248072129e200046080021d080052f0068ad0026081ade300075880a0080006d7f27688176080577701ebbc802e9ea480000c08002872808a880020aff8400400800fd9003fe48074036e9c001827b1140004374514000c0802a8b002dfc804a08163db002518800cb50400004608005813b847c81100802b4b000e5c80fc080b5af00022c82380800065080016702e5e50152078d480292a2f1440018080260f00072c8008c6cdfc007808001750e6f3c80467202b8003001c4b80014a11220002e08022bd04edbc80606bbfd4002602a0e8001617307c002a08000c108000d3021f79001a08098050099bc804608250a5000fd8802a08001b108001c106b72500c2080017b515f20801e0802c59000964806a03d77000080847f8900044080ca081e83300065480fc080003508000591b17c5007a09f7c001f2ca3b74000608074e70013308066,
  0x77acb8001601b09c00da080022301fec8800c4d0d4000780800517939350800607f34c014e0800071044a1880328d9134008408b14af00003481f0273594008a055c380014732fa00070083abcd0003c0803276a71400586c6c24002408006c500a9bc803c312b4c006058f23c02b408053f300054480d013167c0104080085dc324a480780800e4b421ae4805e08093e5007c50808a0830be900024c80260806ae10048d080220810aa500027c8032080349700b258803c08044c90233f0801e0805afb0009a4801808023c500380c804808005b3004c0480280596dc008a08000c71a27d081100b3e70025c0607080014080096bb3855080181ded20003408011a70219a880c003580804260a4501700000c805605c300003a4607c4004a08002930800511007089006462e6b00044080636700089880480800a610019b8800c080033d0130008006080075500454c8022,
  0x8016150b2070805808607eb000240806068ac00003008008e90478208066081f75d00027c800e0800e2f13bfe8802210784400483b094c008c08220c100025c82a60800cf74a8e808118084e977000270810a0bc8dc004601cb90003208098cf00191c807839b9d4005408152ff000a7c80701b9aec007408038d5001414800c2470b4001c4f3b0c0002081174f00086880700800fd3010a2880240806109022290801e01bbac005a0e5380004e080250710a18480cc036d74023c85324400d00a3ecc001a16880000040abe88009203020c00404ab1dc019208007f70035d080261a41940006085debd00008880c0289df80004080007f08001af048cf100c812a9c001a8655e3000f0030210004a080159101ed24817e0800c110957008014683c78004602cf64008c046b1400040801d870dd73c80740807a5f0020fc8006,
  0x226b00002083a28f000254802e06c9300018369120004e0ee1dc001e11fe08001201c85400620802033001060806a06737401160809c5f0086e080a0114de0000c083d6af0002b8806008001f304b438800e6af96c006490239400240e4ffc03de080003508000951fc02102a808013eb1c9df08036639cbc003a080089b389df0800208002ab3d8b9c800a01e82800d293735c002c08000e9042d94802a0ac9b8003c0859b430000508016327ce400240801c2b026cf48098080298f030994804803737c0006110ed000de0b230400160802bfd0056588050080013d1c4a98800c08037df03fb90804c772248006808599ab000098810c969ed0031e089742900003c802c0800061a7458481180812d5500251480560801d990323c080181af7b0007808005ad9cf560804c6826080002af04b4000c0f127c00060204e00078,
  0x800f7f0f98f8808e2160b4001208468470000788078080345503c7088002081f11d001714804c07bf240054080645d01aa0c801208255f10001e0800e08033a10005d48088080036d004efc804e04a328005430d05000260808b1300067c801208092f3004d00800a2e92fc00540803f4100a7c48084062ae400243102cc00c6080268100235880741c7d8000180802f050008b0806a080689f00e244805a0808a6d00109880300807f3300373880423bf9f400020800ceb5feba0803a08019330012cc800608003fb01b7e080420800a9f00657c802a082e5650003a88012080033d6162b4804808000f10364ec804808003370b54f480440ae944011e1e58800036080332f0023ac8122081ce47001390807885bbe004080812f79001670801c08a61800a20800af300233480743af64c0084038b9c00300902379000014801c071a3c002a080e3c500052880082f837800520808cf300bd9c802a,
  0x8020fb0033bc80522d0780000203702400062f3950003427ac6800660a6974900000c80140806d4f00443c802408040b1000464803628fba000e808bcb00024080043f005d48802a08033cb000d8c80da080009502044081f608005570074648318352ecc010839b0c40014080253d00bddc802e0801e1702c8b08012080010f09bdb4802a0805e850002e8801801cff80048080194500769880b6080d98100031480160350400024080160f013c688014080180704f1f0801e08d2161000064807c04db14000e0820bcd00010080540814ad3000c28806408021e90364b08002080194001c080072700318c80023b1110004e08003e508005090087350084080f6ad00078480cc0807f5b00198480f00801085040c9480784e22b4019e0800e21020b7880ca080589700bbec8032a6c030005e0807207002de4803c0818ded0002f4806008004a3cd45d4806e08008c3020a4082f461a6480040081727f0000d880b0,
  0x8ced8f0000248030080080f00294c80568ef3100052080d177001cd480260805dc1010460800a143b8c00200800089044944807c0805bb1010fec804208000c108002b310fef1001e08007c300a0148018b5257c007267fec000540804a45020da88014082016d000110813c02b8480308080c8a1003aa88054094040000435e33800800816fff00048880ae087529300007480c401b3b4013e08056800c208002576b84b480a60822a9300028880b008013f90953c880b20836f6d000054800c08ec44001e080156703ad10804a0801f4900d834801651eeb0002c08002e3084a88800a0805273009f84800e0802983000598803404ca4000b606fea402e2500f5002580800905444620800a080024101d4fc803e02d97000820858fd3000174804e0a1310002a08003fd00d2fc802a08000fb053628809c0805da30098d080540f4638008613a3fc000a38f208000e0812c49003a648024,
  0x80080500621c801e0803199001a58802608086b3002ddc8012080014b080035b00f18900521faa540044081c50d00146c803608028670121c080340800347088698809608013d518bbec801808003130f93cc801a081a9c9000638805e0a6cec0006080021d080023301e901006032c94000d2086498700003c846a080094d00d04880a0141978013408005a708007c900346100a60802ec10008c4800e08067ab0019b880720836b3900046480580809085000b04805419b6cc00aa0af0ef3000008805a0802eb70259fc805810001f3016e84801a140210000408025bd00109880487738f800060800b650059c48018080046901209c8038080544100233c8082a5679800120820c630000fc800cbd4a34002c080c18b000364803c2de744003a6f124800241e1080016801e5d000020977fc7000014804e03ca70022208066b900ebac81142bc30c00a208002a50f6e6084020800853037bbc807e082d0c50000e0807e06bd640004,
  0x159390006008250db000090801a02e2d4000c8bfeec0048080b65f000914802e080bef3001f68802a08148a30001d480240804f910044c480728194c800200800a93027e38805a080a7b10001ac804c0800ffb016c748096080010704a6a0812c080024108be48823040a2b8002a0801ff300b00c80dc08130e10000fc80c6080044500a050802008025270040f081003a4cd002ae074d7c00060468e8004641eac4000e08026c9006d4080540804021000e48800408024850a62f0800c09cdf80018d25748003602f2bc0006080121d0165f0803e08002f938e7bc8012080052700e930802e8e940400720812ed10012f080de08003550273e481fe05f6b8015208025cf00070c80280e622c00ce080267b00d5f8806a0801c4b007e54805002a63400160802dc502c658800c0800d3d039b1080380814765000c80804008099e5000c008134027028029a0800ed502f8ac804201b2e000ee,
  0x269e8006c06ed0000020961fc000a0817ba3000378803c08006d9316b30804238f25c00541d65bc001208007090157e08006a21f4400240800f53002eec801a1da6c8008205706c001208037a9011c70800c0802fab0007088078023b68003208008bd02d3ac800a083d9490002d0808a080024b0069fc802a080008ba375c8802a0cb2bc00300805053001194804a171ac0000a080258101d94c803684e4c0002a78317400bc7e565400640805fd500c8f480cc0e7c3c00120800bb907305080a20a14c7300000c80061c87e0002a36494400141d48cc004041e35c004a1effd0002808002930222c0802a030f84006608001b10121208042080e0530002dc82120800c83066fc88106c3dd0400980801e9500130480280d589400c8632e1c000a0802e37007f68801213905c007a08009f5036b30800a08000e301041c8006,
  0x26a784002a03b29000820345e4003e0478900078080023b070f008448107e5002d609c7dd300000c82660800ffb018158801001e6a800680812f010003088024080060d355f40801e11b774004c081767d0003fc802a2e2e28001a081672f0002ec80180801795045c64801e9abd78001208007370156bc8034021b0400020800c410b2d48800a08036b900acec80141bdd6c0022471f18001e08006d303912c803e0805827004b50801806b500001cc824580012080be09000ce4801208001333dd58080740800f2900876880ae1bfc4400160289b0004ab0beec003a9710e8000617223c00ec08008bf0d3d8c810211e06000fc08002cf032e78814420456003e419e2c8007e08cd12d0000148138333e24004e083c3d3000190801c0705d8000c080009508000a701f681000811cc30000a08093c70060fc800c08002812f2d948036,
  0x82a45500035c80402b5dec0078080125f0b2adc80780812f31000a74808a0800665002910800c080cfc5003738801a946394001e081358003c6c8950005a084497d000244801c0800cb93aff14802007117400120873a770000808180083a6b700008081fc0ea0d801b61a1cb4003e030ca0001c080481d00c6188098080150b0354f8801c08b5000020030ac0000a08062e9012e1c80260800679075a608006087a8970000bc804608002f503bb68801e4b3aa400147f147400420808e690019a0803609668eb00001c8004080103900b49c80ea50acd8025814ce0800840452a002ee08001c108001eb07a8bd01d40dc94400c60804717008f7080082a55c0000408013c3003b28801a0815cb900022c80240802f6f04dd9480120800e5d0013e8800c10eb00005a082c11f0000bc80965f8760000a080269b000fcc80320802683003a18805408008f53cca0080160801f5101926c8008,
  0x80041b2ded74813810c03c020833a9d400561a57c00018175ab000460803307068304801e08efc9b000018804404ffc000820800761047ae480068f0f10003e0800653008d2c80360dcb08001e0808c890004948076087808500006080420807879008de480920800377026cf880f0080064d00b638826808000470800053cf3e89004421fdc004d80805fcf000c908006082d16f0001748006080bf5d00016880ae082a1090003e4801e080fa0003c7af868000e080823300057480600802807060f448006c8ca8000360800f670eb55c801e64d1e8008208001390458c480240810c810038f480360800be10aede08026ad4a24003c071ecc001eb747e000a6080083300420c801e0801d690645a880a40818fdf000d9080349023b800420804e85017a0c803208005c9029900814e080015d44013c81b85af56c003608001e7447c88801eb83b14001008163330002ac8018073a04005c,
  0x9454d70000188036080163900e184802a0800cc7021528802403c5a000181000013860fd08044080d5350006e880a20856fa700010c80c669e888005a0802597002dac80160483a8003c08016db11a90080140308380064080dc990001b080c611b704002a080015d4ea1d08018080026911400083ba08008594ed67480ba905ec8002a080014b58e7ec806e07f7d80012d03ea40072198620034008002dd137b2080600800d8d0277e080088de470003608008e12a0fec80120801d75003700801210319c005a062f3800180875815000058808213dc6400440800191074edc803408091f1000d14802a087658f0000308024080051102f508805a083b621000294807232f01000141b31a8006c080788b0004d0807e0826c4000608b387f00005880600804a5d011648807808011d70b07988030080062f01ca3881600808687004308818eb9f60c00a614439000120800c5b0309548140,
  0x45218003c080091d018b50800a080001d080010107fbfd000801ceac00420802beb0054c8804208000b308001a3032a8d001e080059500d1d8800c080738d01cf90804e08db0d9000014800a080024116ad00800842ff5001ea0803325031fa4818008007eb00c08482e21b9a68003c0801b4f006ea080501366400052080164f0761ac80604a2f14005666a9f0006c08005ab015d7880480801f49005138804e0801c3d0012948012080855100282880be09009c005c0800a61091f6c8006b083b80042080637f00716c801c0386ac004401a75c0030080b875003ac4802a0831b61000050805e0811129000ccc806c080a35100018c82d208006470098d883420804e1900836c801e01e1e8000c1c28c000720800727002c1480a00821e0b0001448006c35af0003605c91c00420800fd1256b60805a019f8c001408c4fc9000014801c9bc664000c01bef400540800c7700c74480127715880060,
  0x8000957a38208044036838001e71221400840800509002d14800c08288c1000c348058d0319401b8080033b277e8c83720800e090047a880f608016f90a000c8018a747cc002a0803e1d000cc88040a32b5800cc2503b0001e095f6400302304240054019b6c001e080004f080033b02d331008a080208900234c801405e5a40010080a373000c3c800c081f3b100111c805408000a70c072c801a0800577021020807c3bcc58001e08204970000cc803c0801b4100f84c804a0800aab2dcce0c024080e417001c2880600456c8001e08cbf33000064802805aa8c0026080010f016d80807c081bd45001638822803a99800c22278b40280085c335000144812e080a463001658801eb88cc4001c0815bb9000264800e3e7de80012080160f090934804608012531ea938801e08024dd040ca480c60804a8100093080180800a97005520804201fdac002008011c525770480540a0a0c0006,
  0x800bcf04ff0c80d005dccc00c6028aa000141257c800520204fc01c2087972900003082d80e0ce000281b3c30003e0227e4003c0199f400e409b38400460801fd300f438805408000b508003470706e100e41a51b8002008008bd00b3f8800a08008ad07067480140809f91003dac805408424450001ac800c08000f1080015d00f6f5006409f204001402bf84007c73bef4005a0800d69326100801a0bd1dc00460804ecd001a4080443d33d8005408011270010d0803008003595b8fb08036034d540004080ace1005c7c821208060530009f8824a0809bdd000354828e086be9300004881620800757437034804e0a3638000208047a50003c480168a6c780030080023302bd2880022aab64007e08019150095d8800cb9b5a00012080a2290058ac8096080185500aa50800c2d24e800a0042b8800262eaaa4003608001390dae0080040677b8000c,
  0x8b7340072286c6800060812b990021e4800e33a24000300631a0003613f9f4009a08004ff0234c0804a0801bf701d8648046074a600002038684006c080249b11645c80300b2994002a2acf700172058464026c0800869009d9c801c0802881021534803e080009d035d20804e45dea4000c08f28400240801777002a7c80240800c8900223c800a0800aed135558801473166000183d4c9000840388d801de4f908c01400e6c84007e1a023000ee8881bc014c2632e400420800649ba6d78800408000e503c75080061335e4004a4d2f30004c0da0e8000204c01c005a3cddc00034155118003c2b50600026045be40030080b855008bc48064080056505814c80180802f090016ec818e0801fa501cf60802e080052f4b3744803208090fd011560802a08295f100008c81360800017099a20804a,
  0x910cd8008408001f7245ef0802a0800d814a93b480b2081de1300007880d20825c6d0000b4800c117a5c004e0800025d430a0815e05e2f4058e080202715fa88824608b0ac000408524210001d48014021c9400640803455020394801e02b008000608079ab007f5c8056080011b4affb080340f5e9800140803a6d000a40800a01f86c012808005fb0025f4802e080a17d001b0080560806817000adc807c08000e5384e1c805a24da28004204a5ec00500800493b1646c808a080f2ff0046708004091eee3000018800c0800a9300837080122b5aa4004408000e31d4e6c80180805b1900ea648030d94dbc004e0802f4b0453f88052080078d002b748354019704040e055bf000480800a1f001f80800e13d54c000608026cb053f088082080a53500c2f4802681e0a80012160954004e1341b8001e0800c6106be4c803c05fbe40054038bc400063cd5e0000a,
  0x2066ac00420cfd6800060828657000084802c080071f1ebeac800a08034ff01d9d0802c080783d0016d88016080028721a1dc807e0802821002c10808012fa90003c08080e1001be88036025a8c000c38779c000408232a500011480b40805c1d001014802a08013ff00d89080300802329005f70800c080008901f7e8808408005170a1730805c08030fd0063e880280801c2d00514880600803f6702fc88803c0800e87094c5082162d5d9c00860857fe5000038803c083c9c100044082da08087b30004bc80cc0b453403800889a2300001c80060802029000c3880280a7568005416fc500050080026b00e69080068358bc00420800fa10175c0800a08045e3006fcc80325b9ca80034035e20004208005f315392480360801fe10039908008081842b000fa080165f91840006a32768000c5a02d0005c084cc7b000278802a4388740042084697f000280802203ae5400a80993e4001a,
  0xcff81c002c051b5c0018080051505ba448088352d4c002a081b601001c2080180813fff000330806e3c06dc013e080635f0123088016080365300a2548654081f25f00024c800e0938d99000038801e14e7240034082dac004a1f6c700010033f9000500800b11001c70807c0800a85013ea8803c08008211b2940801e54726c0032027b20001c0808f3f0012a880300987d8002c0802ce1033110801c100002b707e0880841ab6b0001202814c001e08001f708006b900a4d1000801978000a00e4fc0008408108af0006a8800803cde800de49c08400102b9fd4002a080023900f258801808112b7000dc8801208026dd046f44803208024af0137c0803a080064701ac3480120801693003eb8800208cb9dd00001483f608014b720bdf8845030d5280006082970500095c803ab1aba80002032c740004080092b00591c802a01c638003c08001df06aa40802a,
  0x2b46a0000c08000534277e880380804735001fb880520b70540290080009d0d1764836c0c95bcf000004800a01b5b8006c368010002001ab7000281abb00003805b4f0002808001cf9135c080140804a390030e8800a0acb84002a08072b3000570800608000e5023b1480fe0804ea10107388006230c9c00100817d0b00063c80a47e722c002a530b60008e0ab54ed00000c81500800be958d28c801a0f265000880804dc9001860800c04e1080044080004715dc40800a0808f230006cc80620800a631d168880546c8240004827757005940803091000658817208026c300333c8014081ac5d00037c807e08001f7019300800c0800119080016700ed090022193014001e2a4a5800060806ae700945c803208003370048f88064d743300036080051707a4b480060800e5d0070f88072080900d0037d4801e3cb208001a080478701043c801206304001240801cc90a72388036,
  0x800abd00948080ba08b84f900003c800e08060d90011908088080c2030001e08002039f2c001c080146b016ddc800e0921d2d0000388012b121d4001e0804f490082e8806a0802501006bf48014516e84000c080010d01be54801601efa8009c270810005601f4740040080026530efac80020f3980005276a9dc001e0817acd00012080084b86b0002208002d701e264800801d06c008208008bd775098802a080440b01695c80c835926c014806285c00f62fc928021804acd800d80802fe70011a8813e2373340024828a1c00ee080013304681880960e99c400140876cd90000348034080f827001a34808631f210007e48668c009a0800d3d009de0803e04c9b400280800c4106f7d4809008001af00a074805a08006539bcdc0805016d7e000469dd93400241e7b0c003001b5c40042a86fa8005608002f5008fd4808e,
  0x850c2700003c80da082bee30003c880a2b2208c0220080634100cf54839805e6c4006c3be3e4000c08777c002e0800fa30039a8804e0852a41000084800e07beb00028080017b011a00803c08002f50800463005359401226b8e4002605bc7800366bcffc0028080004f08000b3052465012e0800883054a00803a081bcb300045c80a808001c924aaf48008080397d0007fc8060d8053c00be0832957000330804431e6f8004e05db9c005808003c701a544802a0802573000ca8829c08017a50013d080640801087443e08801a0801c2700dacc8240080015b1b7b8c80700801f4b0017f481220430f000826687b400020800ce3004798801008000e5035778805a08002a100a4c48008032e7c009c18aa1400060d7b40005808000b50e931080668453640032080038b0222e080ee8bdf4c000c080325d01889480fc39b85c0020080b3e300048480040800fb509927c8086080060d122c608610,
  0x800a75790e50811a01c6dc001c08012790d7b2c802c0807aed00098c8022d0c098002a080928d0041dc8090080585d0015fc801e080660700028880b0030fe80046227d9c004a080e83d002a3881de0802f570260f480560802ce90024d0800a080025901fb9c801497972c00820628b00002100001d08000610f409d000408004a900a8cc8024,
]

theorem S0 : RSFrame.seg 52065037000000 52065037997564 0x410400000110500114000114100000414410014410104104000000110004010004104010514005045414514551414554055554514511555555555551514454551555545555155555551145551555505555550551455515555451451551455455555511455414555555555451554555555515555555451515555555555555555551555555555555455544515555555555455455555555555545455454555555555551555555515555555551555555555555551555551555555555555551555555551555555555555555555555555555555555555555515555455555555555555555555555555555555555551555555554555555555551555555555555551555555555555555555555555515555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065036991808 0x0 D0 8055 = true := by decide +kernel

theorem F : RSFrame.finOK 52065037000000 52065038000000 52065037997564 0x410400000110500114000114100000414410014410104104000000110004010004104010514005045414514551414554055554514511555555555551514454551555545555155555551145551555505555550551455515555451451551455455555511455414555555555451554555555515555555451515555555555555555551555555555555455544515555555555455455555555555545455454555555555551555555515555555551555555555555551555551555555555555551555555551555555555555555555555555555555555555555515555455555555555555555555555555555555555551555555554555555555551555555555555551555555555555555555555555515555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065037 * 1000000 ≤ n → n < 52065038 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065037000000 52065036991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065037 <= b) (hhi : b < 52065038) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065037 52065038 RSData.cov b hb hlo hhi
