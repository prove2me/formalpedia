-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065316
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:17.883037+00:00
-- url     : https://prove2.me/submissions/2e0aecfe-e176-4772-adbf-ed531393003b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065316. Every even n in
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
  0x83f05f0000a0804e080003b12c02c802e08000c10800185039d09005008089810001e8800a0803659004c14805408028510013a480aa08116b30007188010080049d51fb288038080acab00020880700802c93006828841a0dae2c012c0800dc9034ca4831808002bd06f2048038046ce4005a0805623003548800408010f3001b608042080047f6376bc80140804bf700c47c8030081f36900172c80780802cad001c4c80461fb10800140932067000010804808002650134208004032388005008082f900abe880360800139023164801e206210001e6ff91c0004559e3c002a11656800620ae01c003a08010790021c0804a9fb74c0046a5eca000320900e4d00004c801e4000002d0b0d0c04c217398002a0824a190001d48032080684b001fd08028040c20001a081148900272c8024c8d58c001e080103919062880069de34c000c0e4724000a0800329078ed0803e15bdec00ae08013370037e894d0,
  0x80a22f00087c804408029ed0218a4800a0800083046b90802a0800a49007884802408060e9007d0480060801f3906d06880120800685003a2c80300801c81007ddc80960807be9004f38810404d71002b601a994003c080e1bb005724801a08000350593f880521cfbe4003c0800da30090fc803e024a6000300b548000600798400028149430001e3815c4002c0ff9d4004208011f50073a8804c12d4400024752bc8004a06521c0054080848300218c81127b7908003e0800bc308b03480a6080006b02553081b00882a6f00003083fe081f769000314821a02bbc00024037128001e08665bd00024c801e08000a701d7008050357020004c0800dd500d0f8800e397dec00360801229000f40806cdbb488003c0800ac1797b108016080e41700183c8050052394001221430000043a3578001a080032b0402a4808a07b01000160804bbb0023648032,
  0x20dc3001200790b002160802db509d1c481b6b8936802a6080064d0157ec803e088e799000050801256119c000c080003d08000d3268aa500160800679005bf8800c0801faf00fbd080680d9f60000c0801693000c08801e080445900080c80280811a9100227480620800c110130b8807e060e9c00180d50bc002a08004fd006ce8805e0802fed0359c480327461f8004c08016ed056040802608057ef00037c802408005b30bcf2c801806eccc003608008710a2010804ea968ac009a5109c002948f8578001a0806b2700286480721986800022056bd4007483f2c4009c0801c131b11ec80288883e401383997a40188080275f000e8c8054a38cdc0006a76648001208010250125ec80c608170db00101880280281b8000e0835b07000494800a0800acf008238806808059ed002348802217fd9c00260800061080006d17f6d900640801e2f004740806e042004046c,
  0x2299c002e08062dd001ec0804e932c1c0002080a3e50002208094080047f1554a8801a08001df008b54803c03125c009a080c301004ea8811608098c300060480d007d034001e08003f10178b0800611a9b400ae85387800063cdbcc000e0801d89018a0080480fd750000408014d5000a9880680828d050001288018081459d000ba880b4080094904c700807023052000b008100f10001408124163cc800d20821e0b000f24809c0dc20c01560c2b50020c08001e705a53880c4082ed030000f080500801c2d02d73080fc5b8428003c080006b07c1c080d0080011b18a92080202e77e0004e225c04007208022e1004520809c080045d0066f8805eb5cfa4002c080026b007d748052080230b01fd10801208044bd01812c8018183e4c00bc02263c001845a2ec001cbbfbcc004208059db00cb28803c1dc1c0007a8f95e400720801e89000e98804c,
  0x80052f02ea288014100004f6f5240813204b1840010080024158af348032037708006405235000660801c55013c8c800802029c003a080399b00bc408140056bc0008e0530ac00c80800829055f3c80ae0800241280358816e080018d0b44c4803a0905c01000018803c0801421047550804208002e708003a100a04500180804d05000f9c804808001d30800209009895005412a0a402a212d9c0008808002a540503081260800f47005a24816e0800a49008298807408017f51064e0801e0802e0d0300ac8018080156b01f85c804608014e719369880180c5e9800c20375c40048080049314726c800405c34c00ea23fa1800123d2cb4003208001e701c480801e34761400161db878000c0801b550f360080800800b6f012b00802a0ca9abf00000480580800923001ca480080800517002cec802a25c4a8006c08002f520a44080043a060800ec080009708001150669e10606080033d5fe03c80340828a5700063c8068,
  0xc48b4c005ad0e630004408023c5000ce8800c07d77000120802ccf00523480486f1034004ebc054000f0023b60007e183824005e33f5e8018201c1b40106512598005a0804067016b0c803208116e700118081180800b571f257082ca0801f9d005e2c828e3fae6000180800641003630800c070b18005008032e9004558802e08001bb0e883c801409bbcc0030089bafb00007c80460803c85003618804a080067f014abc8012080a075000910806c31b838000c02792000220802c570007d48056053b10002a02d164002e027f00004abf867c004202f488009c6d3db0020e16c77c03b0080dc7b00272c805e0a07e8001a0e82f40006b2e3c800d008017bf29b18880ba0800a2115501c80260808d5f00ed888042080384b007144808208011a504dcd0807808002dd0070208006080521b03066c801a08001b1434860801c,
  0x149a74005871ac24007e08005e704c90880500800c5f0abae88036095b3a100001c80040802a1300054c80420803581001f80801e6788ac001a3776300010080b7d1001950800c01b1c8003c0851b3300012080b41c657800a21614fc00240802b3301aacc801422522c00040803e6300174c80300c8fac00a808001072351f480140800bcb003fd480460800685008ef880800800b9b002258808e080faab002094808019b32c0036081a6ab0003b080103a0fb00018080040778c000803008000b50c08a080c00800139175260804408001af071228807608150610000e48032155ac800fa0ae35401a4081283900032481aa02b8a80114080009501833080368d8db4006e0802f4b001e58802e08001256f390c800204a548001208168c03e85b082400200800ddb00e03c8034080284900ca2c801a1e88180004080614b0003f0801e08002ab009f3c8056080e6f30021988022,
  0x8972fd00003c801407295c00ca023d78003008027c100769880620803299041bfc801608bdffd00007880360803275001fbc802c0226cc000c081b4f10001cc801c56fd3c01b208050b700043082d6073774001e0f810800d23110a4002a076390001203b71c006a6a6998001808008c30055988018080577d002268800c15588000080800125010330803a08002230a97f4801208001cf021b28801ea09884005c0800d8d0283ac80c608a6c8017808013572610a88060080187100a1b88152080034709a0fc80060800067080007109df29006c0893e00012080871d004ed480280800d851b8154800c081250500084c801a0814d85000ee0802e089c073000024804e0818041001398801208001af72fe3480120800ddb00336080360800a9331302c800c027ffc007e0800c2f1b22e0808c09d7d803000809d270009688306328ba4008e0803a3100792080361797e40078081ae9900033c8020,
  0x6851800720485d4000c080032b043684808e08046270293d08024080bf0b005268803e080764009a080122b198eb884ac0801349161980800a08001f7d421dc803c0800d0300dd04800808018e50ff98c80700805b1f008a84802c0f81f40006080051b1d7c20805a085d54001608000ad080035b072e410002080883d0035ec803a057d980050080046302b5c880287ef07800661fdc34009e0398b002c411307800160804bb500222c802412273c00ea08000890229808002080a76500b9a480040818613000ffc801a08007cfc742c08064080206900178880440802593082f308138d244800168074d7000180807a9b00698080a2080e36300116c800a408918006e0878f65000104808e08111eb00015080660cac5c007e01e7f800720bc85c01b608073c90002b882000628d800424ee4a4001e04d37800160316d40006068220005608006831d831c8010,
  0x8cba400320800ddb03ed28806627497c0006255b6000160802333001644800c08099ad0004148026080029301b0d08022aa010c001408497a70000f480820801a8700516080420802d43000a8c800e79e68000060803cf105bff48012082a52d0000b0807e080902300d8dc8040080148d0213e48038080210d0e4ff48010080028103276c800208002d701c04080480800133039370800a0201e40026ce19d000a202873c00828caeb800080c1078000c1cb460001c919b48002608007c90a1b1c804608010510e1c30809e38fc3c004014631c0308080ec29001e0480107e1b54000845a28c001e0806d3f013c8880e22118fc00865f02b8000a08009a300291c8006091c04b0000188002080107b0085fc80b20800c95003b4080380800e9b095d708004adcbc803a81eed7800060808baf000c6c802caf1d7c003c0800287080037101825d00180abc640042,
  0x80738d0013c48012296d70000c05d45800901d06180004080a7ed000c90803e080083f0064b480120661f0000a15c6b4000c080538100047480a409cdac00060800b117ace70811aad3024018410b684001e08000d308000e5065bf90002080019104e04c807608149db000bb88036d2b7b400442fe3e4017409544c04320800dd500488880960396bc002e08016d9004aa08090031d400048080023b0200d0800808001750301a08022080025102fe14803e0804111001c60804e080465d002234801c085f8e10000b480120800c910049688024080085f010ce0804e08867400260804681000c088036191b4c009a080673f007b78801e2d186c000ed48cc0004808c630002e08002bd04b30c8050080017b06b56c804e0805f09000478806a08009fd00345c80ea08022310018f0804207f0ec00a80805b3d028644803c080095500579c809c080014b093bdc86c608003351b58e08102,
  0x4f05c4001c08077810018cc803601ced800d2080dcd5002ed480de3bd978003808001df1b9ab88058080125f0045488056083b4c015a42880802fc18c5b0004e071dc4002a064c0000100299a000140800125080025104e9f9002204ae14022a0800c4102dce082081232100036080005393ad34803208014e3107740806a09079c90000548090d1f94c0048080071f00638480140800e09052afc804e12e8a80118080c3d3000a08802603af34002a08002dd03d1d88012082a57500026c800408015250b937c803208008bf77bb5880400820a4f000108800e492d3c0006080059583e9f0800c0822c150002a8803a019a04002c0812671000b6c80e4080009d08000b301d95d009a08020b10024f083d4080a18d0024c882c208012790eca5480cc081daeb00036c800608001370800185033cc1008a08007510038c4804a0800805624db8801608016b500dfa48060af9d1c00720981bf7000018800ed3b41c000c,
  0x818ead0006b0807808013ff042bc0858605d30c004e0802f450019c8801412115000644040e8003c01ac70001808006f1443580802c73f6e80010080a993000318801a080356f0326cc8016080063d1aca1880420a7c5b700000c802408005a7a5e58c80140803a6d00286c805e080038b47fb6880240803ff100f6308102085f1a300006c80020800c0b01e4a8808acdfd3c0052060e10005601bcc4000a020fd000b4019758000806f2c800347f6e3000180898cf90000608012080991f000444800c0b73e4002c06a63400220808105002e08800c08001850800409012ab1003610000299f276c802008bec2700001480d6080024108a9d880800801ab90029f8800c5285c0007808003a10057b080ea2a6794033a898728004208004a9be3d04831808005cf071e8c8038174964002203e22000202e0b2000300802a5f03938080520801c73000c0c8026080f94f0046708012,
  0x829c7b0008bc8034083e44d00057c80180b22cc001e081962b0000d88068042688002a01d4dc000a58a6d00018038ac0001e0800167080017f0df92d001a080651100d5d080040322c8003e04b24402281898bc001c021b4c0048086b507000024802608012bf09e8b8801c080010d0f3030800256f39c00a8086dee50000f480700808c27000474807a0800779ccba8880100800b2da4a6a8819408008db3bcec082ce0802615003444806808128cf000844817a029320001002c94000320cc571f00000480040800dd3084444804208052190006f080d80a69e0007409d50800820802c69001d4c8018080166d11739c809608000e90218e8809c78546000e00802b8d0009a0803003fb000058083f4ed0000f0802a08079a3000c3c80260a88900012080015b2bde34802408039230020a48028080044f004eb480122b3890008a026fac00180801fe704bd14801402933c01da,
  0x800755159af08066080152502027c801c0d6524003c081a7e5001dc48066080049d07a928803c02fd300002021574001e0801c33002ef080421639240090140c5c01c201f73804aa03efcc00660801a03012868807008000ef055c388038115c580028080085f0060d8804808005934d9bf880f0080163303c4388026080154107225c801008006b901317c801e08007271c9e30804408010210013e880300809d15000988801c08017ff0f47d080320beda40052080065507f968807813c3380054ce9fd0004e082483b00024c8020031a8c000a0800a810078c0801e08547f10000cc809008838490000848066080008bce9208803e08004b109a33c816802db14002e08045bb03c5d080380801d8703ec00801cb62d88003c0800665003f90808494138800720801c3d008784808c65db54038e08063e90003f0825a080131904a9d4802279e048006c0814321003360802a02e62c0008,
  0x84b049000084801404bfbc003c0800e9500127c808a08e33b1000050801c08132eb00022880780801d5d0b69588018771a38003804718800100825d1100010880240763e0004808057e5001650801a080082100283481500800641015eec81c008053e901bb04801e3e0400001e083fe6b0002c48024072bf4005408033b900248480060802acd0065e8803c080028d2ae7f0802025bf70003a09d4c400062f4570001e35061c004a080008318b240801e08002a50aafec80b8080064912a92c80660d3818013a08064f7000e0c8202086657500021081c80800175010bc080020f355c0018037534002e08008e1024bd080624b48f4000409c18c00500b46740012081456f000aa0803c08001af03a6d8805a080051b041474804e08005d5002bd8809035f648015ab219dc021e08043c70295188040080090500b9b8806c0801147283b90805a08013eb004b54801e080052700f6008008,
  0x5306c00100ea1bc00480800f1700218480a208020ed000b288048d77c480060daad680012081d1c5000a44804208012bf00e9a0800e77e1a4000409868dd00000c80420800dd300202881e60805189002c1c844a08024fb04b738801a02e6fc00040806367002cdc801408003f5080057700397d005a295340003c69bd58002a081fd270007cc805e080beb7008e988360027b5800020e660c002208036af0049b08006085cb210000cc800e080146b0059988006080591b01481c800a080035f311688801421ddc0003c08085ff0020c8807e0800ffb129a1c80160800985093420801a08009352e8f04803602290000481205b001180267c000120803c97000cb480140816d2f0001fc801c080f079000564806e080245f00e92080661d0b340088020fac022a0802e6f00223082320886f9b000084804a2de6a80042266dd402700806ac90037ac816208167cf000d308034148d280012,
  0x8001a5010f2c804e08000b5073b488048080028703b35880a208004c701634480120802ba5027c9080140800949002a08802a05c024006a08072a30007e0801a07378c001c0806f85000a44801208001fd54a650808a273ce40006080043f043bf0800808138650000e0803a0814d7900279c80d417ae2403720810c67000160806c046b28008e0511a4001e080b5ab001cb0808a0387e4006c0800a85001dc4808408002dd0050948002086a3a3000058800408019b50009f0800608149ef000e94801a082d8d5000af0805864998000320803b590007dc802801c65c0014d266d4029a080020901def0802e080089b7b7014808c08081af0002bc833c28750400c00806c310005b4801608184e7000468802a0d3524003c0804eb500077480a8109d6400500805a950031948006080055d002ff0802209f1bc00481481640032080006508001750b1e99001202d72400240805e570003ec8052024888003e,
  0x80112d00340480280801e490016148018069984005a0802a8909a9b080b008000b30154d0811ac1244c004608009070098d0808c0801505042dd8800a08059e300b784843a04a2d000b2080aea700a104800c9e53d400fc08009593dbf9c80a40808f6900408480400845e9f000054804473411400ca08008e9bae6e8815e79fe4c0034080b4e300063c802c08007572f2f8480be08300f50000608014080024b0b32d88004027d50000820cba0006c0800a490038c8800432ebc00056d6411c000a080111516cc80801e6454a4003e4880c800660800b570d3c7c802e0800c6d10b9608020956d200046080259d0012fc8014080085d06e1f4806c371d0400460800481006fa8800c03b01000800801633002d70825e0881a2d0000f4856a0affa0003ccfde38007208079f700120480280800eb700b0dc801406038c00040ba384003e0532780064080074500bb80801e,
  0x1abd400080802813001cdc8028080076d00f4a480262a45b8000c04d7a000340800dbd778cc8806208085e100059c800c0841fdb0000ec805a080718300059882101ed94800600800c95032eb884a8080035903df688018250c6801a408000a76db9c080f609ab3c004a08018df04034080040c16f8001a6e627c00120805e07001d208006019ffc002a0801b7f016580801219c43c0040080215f000f248020080096b0076e480280ebac40036031aa00078040050001401fe08002a08006d30de7c480641800005080008963dfbd410419efc40076085db3500028881aa0825961000d2c80320800409038c00801002b7a0002c631298004009b47803ec08010910257f081f608009a3001d1c8056c82378003c1468600004080107b2d08588006085182f00003c80080806aa300091480285842bc0024471ec4004a4a55d0004201c1840054,
  0x23514005c0802e970025fc80a80804c55000334801e08001671a54f081800800cfb002cf08558080016108001cf027d010010080044f0134a0802a10001eb00756c80360800e1700b520804a3b3c3c01141d34c4000409cd8e100000c801808073210006e4800c083f38f0000e4802c0528ec00883c858c00120445f80056227dac000a0800305457cc88020080676f002e18800412f780002408004d51af47880d2241cec003008158690003b4800c2df12c000e76f000001c08374350005b8800c7faf70006cd022880038189c68000c0354d0005ea9cb9c0074080011b080025103c85d005a08003a903d5b8847e05bf2c04500315fc00ba045b28001401edc000124ef63400040804a39024594803c0825cf70000848002082d5a7000068801e3b94ac00280807c1900117c800e092d06700001080780800ad9051580802475ef38000408008bd00ac508006,
  0x8000671d4fd08078080096b006ce08066080110b0182a480044620fc001a02b5e80036080032bb130c480182143cc00c0081222700053c80400872325000054801a08020330bb73880047bfcc0001a035494001c08182c50000fc802008006c505012c802204df70000808054eb0023c0808e080006d08002dd0b622d001a08006fb087730803014f4d000ca08001372ad9ec808008046390024c481c202345801b02a80c8004e080039731e56c8016569550012c02b728000c46c6e0001254b424002a08004690800641005b390156080d5c700291c8252114dc8009c080107304d9a080140819df9000458803c0775c0004e080184d001ba48030037ec40018260eac000a905b800018080040f01f530802a08026ad016b0c810e08001f7051720802c080957500224880420808a41012034802a08002f90713b0801003657000360803cb503c6fc80ce20ddb800a24802740028,
  0x8156a700255c80d23bd8400024080373f029b68800e0803e230185b4801008006c50a938c801a08cf8ad00003880589f43f8000c0800281781740806008096c1009d80809e08407f300007480b40ca1b4011a08015c5008bd88076081aeab00041480021e7eb801600891d80164080032b00c8b0833008018f506169080100825a9b000c30802001aa70002ab9bfac00280286bc002608000a3080015d2b2b810066080047f1577fc80466e602800740808a6d001f40806cb5cd08006058d8e80004080503f01dca0806e1629640088080e2c00060800ceb001f68801e08000e301fbe4801803d2cc002c640db40024080c655003fdc803a0800a39009fa880120c54cc0096090b280030081267d001f98800e080ae4f00217c8076021b1002a60880ba900008482640807211014604832a080163d032d488030090318001a08006df01292c8006080013d026cc880540800a1f0149c08018,
  0x8a23e8002a083c4870004a4801a1e26300052081f5d900021c80180c43a40008566f2c002408006a302e1848004118a4c005001fc7c002e080010f0db180800c08003a14a28d8805c0800607005e90802e08545ad00005480c04d2e84049e0ba1c80020032ff8028847c7f800e80803a13000978805408001df52fd1080b6100004fc66f4c800a080ef93000690804431f108006a08183cd000e94801207b2d0003831d020002a05b3240016057d20003208168ad00059c802e6457e000746f48f8014a232fcc00ae0800f5300ea2880963316dc01c20cf9c800882ee0d800060801543267744803603d230008a20610c01ca367568019e080d04f000d9480be0805323002610801a0683bc001c056214000c080049d018984800e08008410803b08004080240b07d388810808016d305317880747a393000d6,
  0x2b6c8003c048fc000e008001a3582680800408076c30003d8805a01f9ec001408078530004cc800c0820bab0000bc8040080158f0071c4803c2128ec023408000adbb2c8481ca084125700023082ce324c0c003608007eb7578188002080116f14036c8088080188f009bdc8020080a98500077c803408003f1292efc80f80800b2300551c802a04f6e80024080026500d340805a08000e5044ad4801802cffc002801aa840008080bf4d001274803a08174c500034880809874780010047d4800540803173002340800c0806fbf018b288050041de800220800f1707302c80081d96cc005a0800ceb00610080101aa8a00032021a0400366cf55000a20439e4068e081a4c5000f9081e825ac60000c080098f009db8802a6c0db400041c21d4000e047e700028080001f3069008032023c8400061b5ef000520805a0100120c800e077930004c,
  0x814ab30036e080060a4d74003005a31402be0a2b6801cc03b220003208008ad010d54801008024fb014eec802a07f488005a021a2c001a0805deb003e60800a080136900fbdc8054b3c274005608033f1000ab8807e2b425400062bb7900052080089f04920c808a05c5f801f408043e7005410806608564bf00014c80940800d87005d0c80020c9958001008000d302572880b6149984000408024bb00801c80260801d5d0064d8802803df08003c09ed3000320836233000344806a0800e2f00f5e8808c0804be9000da0804008031ed003420803c41f6880282084d7eb00039c82240a6f6c00a20804ac3001a98802454af1000b40961b8007202cd8c00360806c19008e28804808002ef6b591880be0800e9b00b4b480d40800a93001714802a08002f50b2330803c085cc3b000068806006d5880058080007108001330e16a9000e0804043000e5c80a62acf000024,
  0x8d34db000024811c04675c0022080119b002478819808050030081d882060801b3100523480341303bc00260801345006cf8800a080006b1257fc800e083f2e30003f8801c16a1c0002607603c000c080008b120fd4801214e868006444f0d00054080024b16c8d880240802fe7001f808218080230b000670814a08bf840046080e58500129080300661b0018e0c4f7c00c0080df130002ec827cbd023c0016080056500a050805a08bb3c00300bccac00140803c97001b5c802a08000e3098f80802a0558dc0016080004905b8008006aba464004808229630002ac800c0800cfb01602c802648b900001c0800f250fbb08806c08069b500c09080363e415c0038069914000a0b490000065ff934001e02fc28001e08050ef0259d4818608007bb00e430831e59b29c000604d4a800060805fc50002c4801a0801e4d0625e880b40f89800030,
  0xc16ff0007008005e704c590804404d16800c008004fd0039f88052080045d05c2d480e608003370059a8831e081d10700017c801e08022250880408004030a0800720800ce50011ac8060108d74008c094414000a080254300265880900833dff000138807808001f3013fc8805002d6e800100ab648002402913000500809b930016d08076083bfdb0000e481b20801297034820811a0800aab14f1ac801809868c002226d2b8006023bb78005008005d1020b18804008018ad000df8801e08813400240806b9f001d3480660b0ec80008081d64d0000e8807c0800cb5002100803c0806601001ed8807e0804e7902aec480060800083080033702cb81004a8e2aac001058aeec0072361cc8000206782c00401d9a24000e08269390000f880220800935002f348062066bc0002808030e500069080540800061080028d02b309003801fa6800042c93d0001801d5e00006,
  0x3fb0401d408d8a6700008481be1c401800a6bd1efc0012bd8ef8007809f9180030140e38003c022290000e073de400360738880048040c18004011467800a40800463004610801e556f2400480800d3f00132480520802719001d4080140808e8d0007e8808a09bc44017407a3ec009c08307f100019c806a0bba100008038a80004c0bf7780036203e2c0024080013703146480540fb1fc0078080002f123b34856408004270053048042027930000608000e940fcd48008038494001608024790051a8801a081567700010480400801d7d01e72c80320648100046080a32b00069c8032387800000408003cb008d7880900800259083778802085286800544119700034248268000c080082346b390807a080aa1700269c808a0463a80024b44ae000d2080014006a606258020c,
  0x8001192060508006b698c4001608003fb00772880c6080092f0160bc812c08083a7000ce481b207ca50007c12f37801be02a2d400900800c310014fc8022107448001e50fa9c00c60f89d0003c0800abd0206e88012601524009c02f49c000e080089bdaa04080a20803d750009ec8034836a3c00260c2038001c0807f19002c708066039c240158080065b01b4dc80c40823a0b00056480080622340042267f5800d0459d38001a0bf42c02440801ab1022c74800208004e1020648800c080009720ae00806a3d443c0042080042718b95880060800223010f2c81ee2ad240001809d6d000045251f800120800c410a215c808c08052b100033480900810c810004f480c6080ff85002fe081c2080c7fd000214808221cc78006c4c2fc000260808ad700ac9c801e23b3a8001049594800120800a9788a6ac801a55bec0006a,
  0x80036d4dc7f08002059ec4001844d754002a11eec80070055728012c777f3000b40800dd3002658822e08001a30232bc826a08004bd00c258808613591400160800599938160800e14ec0c000c08037df00062c8012080028d0f0b48802208583c006e020608002e2bb21c00741e44240022080cdbb0019e080aac2483c007c0896dc015ea5f7780006052ebc001008089ff0001d4803601adc0004a08565d300002c80f60f82c000ae01cc0401ae081b557000df8818806cc0802da03d2b40060082997b0007bc805408025270375fc8060080063d08532c800c0a07dc001a080aa57000670804216f76c000a08016af00c618800802693800c6c4025c00048b262400261cf478001008689c90001f8801e080729b00b40c800e08033350067908024080024b18362880160409d4006802f384001e,
  0xa005e4002408000f1276ad4805457fccc001e09b160001e0800a6f05cb2c800e0a1ac8004cd440f0003e0808a5b00175c805208011810507908014081a21900180883b4ba824000706ec820010a06995c01441a05dc00300803e570005b481980497840028080327b00170480563b9d280064084f6450001508006080042d00efc4800e080e327000628800a0803085012324803c21216c001808088210035048018030e340002044128001c44136000500800107080035b026d8100160801a110049bc8054080e16100123c80065c15a0001208002b31068fc80061dd1b0005a6cd04400548b01c4010ed68bb802040800ffb0e83b081be082317f0001b480f40390b4007e0916b0002608004ff0066ec801c080041b3e2bb4809e02d670007008003d134c0b080260800dcd2eb4c480420668e0003002e3400012080b0870002448016,
  0x801223148024801c34a27400300805999012b648036abcd08003002c718005a19ebdc0012080016100d1a0815008000a708000d301bc0100420800ac112555c81760800683066f10817a01d06c01c00a9fec003e080037102032082ec0803bf5008fe8800e68f6bc00ae01de90001e081fd3f000094806008032ad00048480180803b1b016d84800c080043f035da4801c08005d51ad39c8032165650004c09303090000188018080499703b38880420800eb10012cc8042080128f00a6e08030080011b0141c0803208003471c487c804008000f17af6dc803c080259f00c3248110134a44024008007ed005b7c805e08007f7390258807408011c30316a080c0080050b00dba0807e1b836c0010359664000e0b35a3d0000088004080071315b460807e0802659000b648050b59f9c0048088324016031c7040044025f6c00b80800ddb010f44808c01e2b400f60800fd30297e8805e0802c81017ff48018,
  0x80050902d4f4802401e05c0090093b89900001c855e08008e90fdb08808808004c70686e881500801345055f68804e04d7e400500855051000034806a050a4800180389880092ae1c3c0016636bb800bc08002330f74b0800c0994a8003408000470333908044022df8001e085804000aa2f46800260801da500deec800609c34000100256200014a400380064b3b9b0001208000c508000e98fa27d006808036bb000f4c800a080090502380880084063e80022021f9c000e0800373005f38800a1a010c00a21469a000963502140030080017b043554807801eeac009008043af0004d480080adb24004e08d7a8008408006bb04ebb080a808044d701904081ce080f2b90029cc80340800139080016701356d00620800c6d00a988805202b8b400623103300040080889300033080500803edb01ddb0801804c2400048082d65b000230802a,
  0x80f50300039481f83fb85401140807e55010454801268e36000285c77500024091728001e280000372ec04803e106850003008024cd027eb080460809ef500498c805437bce400080906640082039dc800c60849c3f0003248054080058f0515348024080015d08001fd028705000e08001a502bb50800a069024006e080a7b9008ce0802a08000c7077dac802208028210188b8802a6513b400360800fa70010088006080856f00099c80120801051063a08802a0800c773c918c808c0e135c0136081dd610003c081b008005cf059be083c80336d000b8210ba0007e082f86300012c80140e97dc00640803eff00111c81041f8a4c001208024dd0008788042073e1c002e10000bf43bc78802c080013d00c6b08040a20750000608560e90000e4800e080c29f00108880220a647c0038d667ec002851b40c003c08100b5000954801420a17c002a2a77900012,
  0x6c2914006c4c1e5400e415e65c001608001c1215340801e026afc00360806cb3004248803808003f5017db880221256dc000e080074b18ad6880dc08023830063308036080055d095c4c8050053e84006602d9f8003c08001197e9ec0802417c2a8007002080800da0ca1d401b60704d80088081a6a1001f38807e080026921d46480f8084a59900005c837c0802a6b0022ec81880bd73c003c0820add00020c80107fb684007a2e3fd8002267617c000808004bd07cf0c80104073340024020ebc005a0801273009138802c062960000a8c835c00c008001b70993cc8014080026b03d34c804e080f79f00017880900805345030938808aa42144008208011f5002670802023233000d801bfa0004c08001fd0107b88072081c53b0001748090082df250000cc803c0d4eec00662328c0035604dc0c00420801f0f006970805a,
  0x8477f1000064800a08a41d100007880302764c8002418ce100044b0d3680016080a55300aecc800603ea3000184781400050080044537eb208018080f04700011080520227f40080037d9c01960f71a00006044124007838a2ac004a080032980dd9085be08001f742ab5c80600800101080062b0119a5002206a0b0000608215f300021c800c0802d9d0025ec809e08044db028e10814808014e705e0e080060800f0d025df48006080024b008a4880488b9ba80008080005914115880300a100800220adde400440f2f6c001608052b100fcf0808c02e8c8003a01df4c004a08008f5004a5080100811d3500285081525629fc014e08812c9000030806e0835f770007ac850208000fb022c50804e0ffdec004e075738003208008bf42ddbc800408372d10000cc803635c5e0000209e1a47000014802a080739f00b648800a0801bbf1129ec8006080107b40a1a8800e,
  0x8071c900c934801019e42c00f2080398b0010b8827a08003b384c57c85f427470400600800161024e7c804a21e7580052080493d00030c801e080009544e4b880122aea84002a843a5000140802b6d012bd88016206fc40032035e780048565178003608088d3001754801029010c00143eef6c00180b26f400366ceee8006008021a10050f8800c07fee00070080055710cf808038080f4a900481080f008006c51e92b08060042350004001e81000020910d0b00001480d2080410b03e4b8869c477790004608007090f1d64805a01d4f00012151ddc000c0801147004cec807402485c00460800a993fee20800c4edd8800300800dcd21850880180804c93000828803c080062b021f0080060802e5b00ed548002080026508002bd040f1100580803ec9000cc08002081596b0012d480040823a9d00033c80ae07f1880056080064d0c78f480360802e79036bc0802a,
  0x800a3d2dc18c80f0080387d02a7bc863633b310002408000ad08001bb041d49000e86fcb40058837e4c001401e994002a0800827c882808018153d9000a0186930019e5a677400380818151000a0480220a7ca00008314cf0000a0e1834000208010af02e468800c080864d0002e0804239a15c00282197ec002c3c682c0024080652f0029cc80700435cc000858384c008e08026ef0824a080da08008db1a82f48472087144d0000a880f0a42d5800900801ddb000d088014080092b029de080120387340046c879900050085c357000050801e080a3490047a4802a083b6650001c0802808007b502c6d0800c8a76380032080bc6f000454803008919400122bfb1000b20800347006d2c80140813c970001fc800c080016100a49c801862300c001c095f5470000248026d7af280040080947b0033d8801201bd74002a6f9de00062,
  0x80010111f08c83cc0259dc018455caf4000210c678000a0800de500a50c80060800175011aa8805c03ad80002a08021c10f249480580817d190002dc80f010206c0044080023b08002a1016ea5002289a6300068327700000c081c8f5000118805207fcbc000c08003375558c480740492dc005a080076d010bd08016080159104410c80d4080040f00c43c800a02b0c800140803df30078808028080064d081a5080720802e0101290c801808000ef09fe64801e083877d000060865603aa8c022c0240cc004e0830367000240800e08021fb0006d480060de3e800100397f800120800e1d200bec800c0c8cac004a201268000a0800295047b74806802f36c0046080086904f15880260800a67008764805e080188517805080c810ece000040559c8002008033eb000758803c04876000b803f630004a0803865000ddc801608065ad0006908026973bac00c4,
  0xbeec9c003603db7800061122fc000e049ae0000a080be5b000aec80140826c1b000194801009e491900000c80aec632b800b0038f780016080d82300155482ca08023951004e88038080316d004088801e02d2e40018c3ea64002408004b1046dd48082206ca0004a0244e4003608016250032608016802e9c003e4aa4b80010080283f007038802a09b8d40012080aceb0062a0801a01ed940096081ca470000808094771a6800240e1030005a082ea710002048054055fbc0062080033b0ccb50823441d008017229f64c001809cb8cf00000c803c7c80cc00fe08005cb002c0080760800d2b035f3480260a7f57500000880180f0478006a08060bb010b9c800293f440003a09585c000608006b9178ec0800866eb900012080632f0256ac80642862fc0044a20e24026e58872000300813f2b00018080c2,
  0x1e34400641b6a7400381e09340082080169f000be8804e08009eb68a1a480661d6f10003c0c0e88006c080d5b9005940803c7b2fb8000c0805e2700b610804210b42c00201c9ebc005208059e300088880ba080434f00f99c801e08810ef000078803e12007c002a21c128018a0801a3f0058ec805a3bb9800042080e2f300620480c608050fb00201082c4082634b0000788188347a9800600800bf50015c8811414ea50002e023154002a086cb4d0000c0802a0ccc240056029a400144080027700c518800a08001b7080086900b365001e08000a7080017b2e6729006808007c30044a8801808022910062a8800a0800713002d5480081ab954002208000e50d9200800e1076e4000a080c1db000450803e080024b007e2c8076028ae8001848652800f887e8a80054092567b000020802e237c24005a080217d000a5085d23f6ac4000c080d28b00799c8010,
  0x931d00036662f4400280779c4002a080038f0401a0804e24789c001e045eb800480416b8003c08000253e5440802a080050b5d66e480aa080080f001d4881aa080107b00712482a4080010116e45c81fa08feda100002881240803067095340816a958cdc002e08638510000f0800828a8000022175f7400060801709001230804a0801bd9006a6c80a00980ed500000c804e0803fd3032dc08050102b600004072798000e04cb1400665e2770001e4a194c00a018ebec001e080004f08000670e08f9002c081052f000c20800a08000ef03fd148038084996f000154803a0f0a380014bf58800016080b10500af8c80aa080083f403d0087aa08013670039d48006033ce0002a08018fd000a3c8064ba48fc000c0800aabc773f4802a0deee8002408006c5060090804408008690dbea8802a08016a9001054807027cb7c006601bb2800249f8d000026,
  0x804423005fa0804408070570046a882f408001670d3d50804608001cd03b5448014080224f0008b480820461580074080005308000b5069f5100340800dc70bcda882ccd8845000b808000950643e080140249e8000a67293c007e0800935005418802a080013913ead4801e470b08007a080085f00406c801208047cb01234080342bf0c8003c9ba66000980e3ff00010080078b03471080080801c3300728080a6086656300006c803c0803a1f04cc2c80560232d0001c0222d800de0800059042c0c808a182c88002018c928001202dd4c0084021a3402380800e356fb42483ce0815a91000310809c080a7d1004ac8807204a41c001c083c3cb0000b480c208324d10001788040030dc80086080044f00419c808e086d8070000308014054ec8001c08017b30083d0802a032f4c002c185ce400ac08016f70024cc801e081c90003c02c44800263369d4007e,
  0x80040704424081cc08011a7014e68802013f448001c080425504695080781cadc00024080025f00850880062713d40014089a07b000064805e13b468002c033530000c080723b00c5a88012339a54002e41eae80054080187102181081382dd20000c619f86c01043e4de4007808024af0468a480ac080040700459c80140802fdb000f6481ec6218cc004c321d8c005c0569b4005a08046d500d520800a08003050556a480200802ed3002ad4808a17c57800825c3604000e034da800880273a800128e857c0024cfb79c0092034be80190084db49000348830022d2680092081285d003904804002f7cc00240802eeb0144fc800867c324001c0284c4002039c85c00340800a9f0499a4801a18000057d7f58804618b8d400441ee924000608287470004b8804008c25bb000018801411d1000070,
  0x82a1130007e880100806dcf000768814401caa000422289840032395bd8000620ba0c00280802867061b84803021e784003c03dbb400420801c8b067ec0804e0805f33002d9c802a0801a051a6b5080144ee58800a0135e88000808380ed0000f8813c0809d3d001260804a0c0f51d000004803a08000df05b24880ae086438b00008480241c337401b20804969002690846822ac00001c13b9d80048080a17d004068800c0809ff50070e0801e080085d9569ac804e080099b00487880080800859037f7880ea2d3cf400222ee2a0000622d73c00140800abd2df4dc80060804261010d60804e083844f00073c805e117d98001208a5ac0018080113900708c82724dc6f0003a08037070037a4803e026a200028023eb0000c0816ae30005e88066067194002c06ad5c003c08000d308003d10420dd003408005090033cc8036083398b0001c88056080142f00f94c804e,
  0x803d0d00075c8012086679f00007880180441480008047378004608001f704b33c802a3885a800ea02454c002408023dd00081c8018080a3ff00a46480063094b000080813c7f0000e08070080008b1302c08036080016f080025f01611d0098020b0c00123fcb00001ec9bedc004808070ed0014148108b0a67c028805659c00a606bf2800680802cb30012588034754110001804bde0000c0803e1d00dbd8803c08001990f375080f808002f50be5e080521e22ec005c0806b23004dcc81840804ccd014c9480480800e59032a6c801a02379800b864e348018e81658c0004080029300752480180bf634003803011c001e080586f0054b88012080425b03112c8010746c34001e080051700cb28805a080028300df8c81946999c4040e574f90001e080064756737c80040d3e24000e0803983000530804c0adaa80026c75a540042,
  0x8795d7000108801e080173300de0c80d24cd83800080806661019478812c080030503c6d080d8080038f0045e0800c08020c3001b088090068af800220800b6505808c800c082f4eb00021c804e080016743f4d0801e43dd3c0054089ccc700005480f2536af8022e0805cc90003f48288080044f01bf44806c08bcbc10000348010080707500b46c802408000970176c4800cd06cd4002a1fc530014a080016f01b23480240800aab150e6480140a03ac003a08a15f7000018801808025d905bcf880980809539001228801c3596400048028770004201e654003c081b7d90012fc80fe7c628800c608004bd061b7480b2080068307d118801e08035c30033cc801e08001cf65b71080140851d800b4819d40001c08437a50000d8803c08009050018f0801e08062fb00096c801aa9d7a0003a0822c850000e480200404b4002e08113ab002fd080e608002dd0e1ab485d6c2027800b40291b000b2,
  0x80678100d9c8801408a147700002080a209ba44001e08b25df00002080a0080033505016080fe404e2401180801583023f3480ba08030ef003600812008006fd269c4080c603dd4c010e0801ab909148882be022fd40014080015d080016702215d00061039a80060080075500f338801c080646700f51080601591b0001a080067f01630c80780c14d3300000480120b38ad7000008803c0a1230003008196b1001090800c0807f3d00155880c65259040004080137b008f7c80b009a844005a33527002be2c84d400480800edb0bd16c8018081a8e100145c806406a0d4001a2bb9c8007806b0680028083e1a10002b880241f2cf0001808052450019e08006081ade3000474803cb6a4a4001e080011b33fae0802a451af40110092e7c007608048a102214081e83f881000dc08009892cca18803cb17ec000e6795a7c000c0b854a700000480a20811c710009c880a0,
  0x28060001e864d24003408000431042a4801a41b4c8003c0804c9300b77081de082bd7d00027c820008087b3007d3c805a9d3d20017208000f101386c80080837fa3000274807e095e4b300001080180826fd50005808010031da00008368870002808000c501bf00803e0801051001484801008002a5006fcc80961d84b802d82b41c8000a080c665000864801e745e48000c08001e7080062b009f61002c03cf98003a08001610ca8e4801ec01de8000c02a000001a0805ad301357480828ede3802064068ec03de0cf5000046080179500114c8060080010702795480300805527000f0c801e08001fd09e1a88002bc65f4004e0842241000038800a13371c00660802969069498804208017b307cd9480327b02f000181c5080001ed6951c000a03d4d0004a080636d00423480be08009e373f9e080064e2db400329247f0007608000590f97bc801e,
  0x83e2490004088054080001f080002fd2918101e203041c001e08008c310f18080041a4558003808003df01e2f8807816c3a800720801e2f0179548072c531d00004080009d08000bf24f9d90030080568300d72880300842c770002b8800e080003519c7d4801208032d10006688058da5f68001e0806cf5009654800c080268f01541480205187440046079c6800125132f4003008ee24023608016450022a880ee04062c00480f3a2c001808043b50012b48038081f3b10005cc804208093d70030e880dc08000c10783c0800e3f15ac0352080474d018780819408009ef011a6880640801147007590806e0816d29000134804c08000ad01c0448030091179d0000248044083916d000064802a080d535007d6080be080738d0043d4807a0803841000cb0801c080002560e058800637d94c003e36ae7000a80318200006083b36500005c80222a5bb00002142e2c00d030846c0024109a1c0062,
  0x3162c001a0c4780010813dc30000c081248b000fe8805802f2f8005c369f50003003ca10001cc8ec68000c4d2bc0001a29ac7400105665ec00a408006494069ac8006590af8004008023bf0307f88068074488008a08001eb0cc39482dc7e335c004e2242a0041402624801c60802fed002fc4800e08161d700047080160800709002f34804e080056507d238802a0800bc30b8eb4800608c66350000788018023e08002408005039bcc10802c6701c8001c01cc20003008034e101e78080b6087376b0000348016373fc8006e6712ac00c4080e323005514809608016190170e881ac080046300a100810822721001de08001f3030804808c18496c000c08078d9003b44804608031610005b8804e08000ef01728c8068080594000608000e50800305017c01005e08003a1021d14809c0800c9500e04c8012051ee8002492b3e0003c,
  0x19a7fc001a08000e9050aa0829208000ef080033d02efbd000e0809301000ee080060805461001db480ae57c69800060800dfd12346c8016080037708a840802c0816897001bc8806c08006f1005b10802429ee68004c0830acd0003908176c43b7c02d602eb280132080202d00076c802a08006d30fb560801c022998000c0824d3f000150800651213c000c085948300012c80264744a0000c080012508171880040801c9904d88080b408208c90000a880260a6cc400160800d1300552080261e6544002808065c50028ec803c0486b400960803481026fa0800c02f538000656f61c0098c7d3e400ee1bdd7000ea0a2204900000c80620818ee90003f8801296a1cc0202941af0038a080294700f654803202564800720d27ac00040818c9b001dac80ba0807bef0032b8801808092bf002d1880740803d0d006f80808808002a1d4d4b0804442804800340800115080047f03e5810066,
  0x1079e4003005a3940028080588d000f6c809808006650806ec8036080d757000418809408020b900381080c0080103f01179082881ea26000140805d3d0005d8803c0803e65002840803008003b9008de080180800a752c1130801e030b3c0024d9a74c001c080132d057e94800c08007730122dc802c22aeb400060de2d8005a0800fad03dfcc80460ac5a80086bc00ec00600800095080032903f0350154080247f034ecc804428e8a4005e0fd5000074080ec4d0001a880cc080031d080099b004b81024c060158004e25840c002a08001b708001bb0a9fd90016021a74009801cd5c001e0800d1f3fa3a082c2080ff2b00030c80140801e4f00314c80762645e8006010ad480012621ad4002408018d108be24804a08018e500b768807008023291336f8804208089ef00f474802a080326b02c61080f001d370000c6becc8003c173be000500820d2500134080829634d400b4,
  0x804207034df0806c0855def000088800a08033070018fc800208000f108001fd061581001e2af4f400a2080028324ca0080580447f000c0245df000201de6f0000a0801079183aa480144130e4007e040808003408ee30003808001510dca80802e080079f0139bc8026034a1800d2087a2a500002c80947bfe94005c080020b00a18c81e002208401c808078e5007d2c806a28a250006208099d7004c94804c08037a3008fc4803c13836c005c080cb3b0006f48072bdf2c000f6b829dc017e0800527061ab8802415e2b0005c080007f0800095024bf9003001f70800542c089000340800593759d68801a033694016c08071ad00edfc800e0802e3300cf40802e083a5e9000174803c0245340006ad886000bc0264e8006040e62800a602f79c007a022e28012a08001bb331bfc81c20800b1b00ad708054080031d012768817a080243d00225c8008,
  0x13fb5001300f72900026080011b044824805852c1640072158f7000080800067031280805858d310002008001bb007ff08028080a229000240804207f59c00ae019da000440809a80046080023901cc8c80120801c2d005ec88020080357b002e188094088440003803595000600800a210b04508018027260001c443d1800020806f3d00067480a061d27404880826fc300085482ac705c44001e01994000720801d75006bd4804c85f344002a0804bdf0022b080200802f51005990804661b6cc001a0801c8b0788f0804808003978ceba0804608102170005648012082f4e30009f08020314890003a02cb2c0024080281b008664809654c9d8005403efa0002a0809af30043bc80200820c9500040480700853e610000e481340807b370018ac8190080060d059a3c83a208128d7000ba0824c1f82b8004e0800eb105bb0c80380d5c7c0006,
  0xfed8c002a080127302f8a0801801feb0004005439000360809f2300023480240ab1a400480805e13001554800c03f7bc0048080042d006d44807e0800ffd3b06288044102680002208003dfb22b1c800832f654004807ec94001e092781900002080640583380048080f0bf0038e8801868d1080024080020b01bc30804a02c2ac00ac026d54073a0257b0000c06fe4800243aba900004080080f3424688098080337f00050880fa0839e0f00051c80141800bc000a0800517308cb880124a445c0060490824005c0808fd5002404800a1778e8000c97c320001a080069d01039480161217400020132b000034080273704816880cc08002f508003fb019b01000eb9d334001e02c4b8000c0801915000df080280f4a40000e08390bf000074810e0800ef900144882b8955618027409dbf0003008017d50167108140,
  0x64e3c008c024f1c000c0800139080020900bf5500044294d4004a02a9880096086f62900004480ac2be3b402dc080438b01134c823a0830af30000d880f60800e95499a0481760b07a0001e06a8a4001e0803d97040dc880340803e3304e6c08006080833500972c8036080ad4500175880ce080154100b84c810824b02c0028080fde5000114802608000a7a47100803066bf2000840818f6b000238806a04008c001a03a270001c11ae58016408ee789000010801008014e701c29080420808bfd0001a4806e08008dd03b290801cb2c998002c0800095046a80804c080016108003c701b0d9003c0801e4906a2f08006080055d3a641c80e0783b5c0132418240010e07fcdc056a09d4900022080ea7100018c801215d54800b60802db5048c14801c228564002a2800007d567b0801a0812505000104800408006a10042b4801e0800acf034ea8806c250c20000c081dee5000558804a,
  0x1d21c00100805d3101e45c810408037df021d948030080047f018eb482d608021af02b64880161b08dc0048080151100278480920a81ebb000008827c08033ad00c970801c0800d5534e288804208a924002a550e60002609296c002e08039eb00073880541eacb000421f5e1c000607d640002cbda9b80054083dae1000040805e0caa34017c02e9fc025008012730032ac801208c45f10000188012080074b0f4c2c802c07a7340042080029505d5988028848e3800187deb4800360804465015534800c08000a3080023b01b4a500c2080102b09f5c0800408011831cdc288002080cd3f001054805408020ff10d5e480ba26d9c80064276a5001fe080085104fc2c823008105730008d4800a04f920006e6dcedc001608006d3028a88801467d690002a08101ab002bf48036241190001009aad00056080139f014f3c8012037480001020eda00036,
  0x280b100052080002f0aa0dc8012080827b0036a881460656b400300800aab2458cc8016588cf000240819f15000348801ecae054002c08078350041d480060cd528003a080404501527c80847df7e4001e0b53b0000808022f700070080287d5770001e36eb2c00181d015400d808000ef011754804a083f9af000200823818000073b367080543baf78001408006f100cd40805e0e7a4402ae7a05280004080715d000de0802401cc08003608002e30725dc8002ba97580030080a8290008c880dc08b3b002e80812a01001200804e0800fb505ca6c800808286af0000a4803408006cd00bacc80440296b4002a03f4d0003608002d708003cb01432d0036bcdb3800660800071080008912db450226080467f0010e080088eaa70001008008e90124b0800601b6fc00e611faf8005208006df005ea480300800e8f10edd480e0083488b0001848028080889100039c80a4,
  0x98dac8002a0805f57003e4c8056689008002e0d1f7c00140824fbb000e2c8036098438009c038300001008000a308000c704b96100260cb28400b403f8fc0016080009d08000add02f0140960800167051fcc80120809949002d30804a0800c110069048010951e04013803cf3c00fe04a1d0028601a7fc01b808002f50053fc80ac0800c0b0c4e6c8008080011505ad3480120805dd30003b88004080006102a4808056080043f01d48c801808dd92f00002c8016080035902abb88050036bf800360800751009b9c805a080094d08fdc8800a43938c00746fbcd4005808004fd00786c801a2403f800f00802f8301da0880880800683005d78802410a5e0000808012df1a46b080400e2e30005c06854800603a545801a808000b30800161032ce90320296b28001e0626bc001c08160c007e89b8480038080d2a700464880a6080341b01b51c801408011ef012b748012,
  0x3dda90003808050ed0024e0805a871f0400f408001df6792b482b2037ce000a86854d0000c080020b03a998806c08016cf13d22080020807e9d00083c801e0807bfd000da080720810ad700023c80ca083c2c90000788032cc93040246080fe5f00486880b408004c120d89081b003ad50010e08005119d33548010080630d001af4801e0d6218003e08007eb12881c80640f90b4008a08000831bf8a08032036d6c00ae080260f086620823a0800713024fec80780c007400280805d3d01e81c801a080d4f9000208800a0e559c002a0832605000270803c0823080026080119b0011bc8040080007102a2f480300800dcd00744c808a09ab78009602187c009802d9d400ac08006230da34c83aa5dcd90008e080058100adf48018826674002008036bb0615bc805a3601f0018a09c084000608230530000f08002080c8db00065c807e0801003001ed080c40801f0f014e988060,
  0x317400366080109d001d4c808008c8aef00001c80226922500038240c40003408003290107e8805008006d32c84188036083c1750003ec801806be4c00040800647002f4c80500800a4902f3ec8082080570b01227080840956e33000018811408007e1003840802c080071f05d1e88058036be80002080b435007ff48132d9bd90001833ede00042086d1c00660248f0000608277c10000948004177b1c000808003d700fa64802a08005d52eb428802808f571300001880240d01400014023d08004208b39fb00002c80580800115019bfc802a01acd000960349ec008c0819f750006d480105f67fc001204f2a8000208d1ad10000148030547dbc001e0800dc71f8b98836a08028510009cc800801a6bc007005979c0020080384b015484801c08008db00794480242e29cc004ac33d7000f69abbe400060ae66b500000880360801aab00349c802e,
  0x84e775000040818c0b2326d00000880b80801ca50014b8804808006b9017c28802608025ab092114801e080d03d0001608010080002b1a82008008b50fd0005a0af084013e0811bf10010408058081d00f00009080ec0800607002cc881363d1de40102080489b00d5d880b608001e70b328480d819f474011ad466c8004608001eb10e234804e080069d29cf7080d208004d5003cb480b62f09c000280800425bacc308012049d0400c003b01c0014072f64001c13f4340044a6fbec00044ecb1c00ba0800d3f15d3c8810418e36000ea08002b300e28480ee080d50d003b10802c08014cb0024e8821c081b14b000220804e0805701000dc48076080026500688880a86e6bc80014bc5760003609c1fad00001c801c796cec00120329e8006e7c59bc00be080089f00b880802403277800360410c40050080029508002cf00f1b500660801cc90078a080520801d2107ae74813e,
  0x802af10036cc800e0818f550000e080420802ae3093c2c8006083330500037080580800b1b00882080206292600076029394002a7472a0002608185e90000f4808e87bfb8009608000ef1264d4806c01a6dc0192080018519e8d081ee0808e8d00559c80e4080085f00be1c801c08001c900c15c801421839c00b208004d500b6888036555cfc003c08008ef135714806e3e06f80030080485b000c58803610fccc00c4080161b00281481bc0801d4b12fbf480da18c2f8000c0800f3100c95080600800c6d38bdf08052be019400200803fbf017c5480760800ce30519c080c62a7a4c000208008150786508274035c28008408036b900b1c08042080094d0023c4804214ef08001803634800680804c2d015ae8807e080d78300019c807808005c901d93c82c80800eef013434814a3044b8003c08000a30800209017d91000228d83c000c0be35400280800377624ce4803826e3dc008a,
  0x82dd0d0003008018080002b080066505fd3100180f52e000480804bb50003f0803608037490005c4803208000e3010ac0800402eea8002a08053ef00ae6c801e09ec8800060805abb0031748030084c021000144803c080018589732480482bec9c03ce080e84f000e68801c08017e90bfbe08042d7f99400ba08062ff0003a882c008031db02c4f880f0080917b000608811401a7e0004c89668800540801d7d00102080060cb99400080c002c001604ff38003c5362e0002008037a902bc6080060800b2d0021bc801608022a301f1588008388928000608000c5080023b04481d000a066c1800080801393003028803c0800a390044b0805a04f12c008207bf78001e1ff94400aa22647802d66e12bc027a080048b03e20880320801a4d0015bc81d208118a3000fc081a008077350171808006095ad57000014800408750400121b748800564712d4000c0800be90950748004,
  0x801a350424148012304920001a14d3dc001e08d6a0f000070805a0b72bc0028081d64d001224815e2ffb100184080179501da788026080033507768c808e080005919f20080e60804e670009ac8006b648980042080356f05d6f4804601fff800742080f001f8080025f00a7c0802e08000b5d5dd4c80260808735003e48805a57adcc000408012972ad7c4808419db2c00fe080077902786880284a8908001e0840e8f00005481dc037b14007e08051f701aba8816c5eaf4000360800b0300165c8078079c740006080808f008aa880060ae4d400960800161c170a0801e0800bfb010554800e08000fbce3818802808005d501b9a8800e080234500442480900df93c04f8679fc4001808072a3009e74809c08003d1005f0c8006080018530d5b880120888bc00166042a80014d587200040a3e2a0007808000350c6d50801e06eb8c0056080c6650003988004,
  0xd65584006a5435a000620816739000df480460801471036f3080a808001fd1110c08008080146b005150803647c3ec00345c007c00a8080004303cd8c83e606eb4000ca0797c4007a2176a8002e080a423000384820c04c624003608006fb0024888010080156b0112c8801a08001c901807480480ac30400246129ec005403968c002e0802d4d0a55588020080207d031678802808011a544f598801202ec2c0060080004317a06c8026080538f00209880d260b284002e08e79b300001880f00801ad509b4a882f417aba0010408050470013e88046080006b08001eb142d05000e082f447000070800a0805a85002214802c234e44001c0801039070bfc8036081843100162080082584d0002803ac8000080800685031790805a08021af000ab4802a08049df001088808e0802abb00360c81be081a0b90014f0833408002957891c8c05008531a30001b8807691dbbc000680d4b00006,
  0x725ac00785a34d4003e080048102e2a0804ea6f90c0088080025900eb4480fe0d3d0800fc0658c000280801d950018f0801201be6400a22755c802f40484e000720aac4c00120800035080021d0738d9000c112e0000c8033f7000ae1bf73c0006b1c1b8003007d7c800060bf6dc7000004803c082368d000a8480160f57a800960808285010dc48210488cf401fe08095270015f0806008004550141f0800e0808eab00088c807808010c14f46e4801e66ad98005e08016a90b1fb48026080155f12cfa080041ced08003208018b306cacc801e33cad800100809e5100520880985b2b48008a1ca5ac018a08153e3002b80802c0836fe9000508809c0b81300220080f40d003db0807e0806cc700429c81940804ce70054f480280802fa501eb648006085c231000270808c85bcf8001205ac5c004608001df011208800ca62e70000e,
  0x800a81001be48090081edd500008480aa0804253004ec8814a1e5eb400d008003b9074a3c8134080fd19000ab480d6080153d00af80809c080014b0473888008052768006a09f054007408005cf008ee4800a080b37d001ab8806e1ebaa4000a08003a91dac1880180811b81000288802608045d90008e480060818aff0007f0808e0800679002f948072a05d5000ea0800df3231d8c81d005375c026a082a76d000938800427fc600006080023b4c60bc800c0800e9b00126c80120801fe700a7588018856458000623aa8c000808036e900307c80243c25fc00ae080075100b738826e08004690aa24480980800925002d2c825e0800a311e6a60800a522534002c0805afd0114bc80100ee77c0002080003d0800089087231002808089fb0003c080360df1940038084d3210003ac80540a015c001c08000a708002230158ad009e8c016800161abc5c00ce021d000022080065301c95c80248bd1540054,
  0x85f60f000038803c48b0b0000a08008db02df54800e5c3860007008003051b60c080980807f39001150803a0873fc0014cdea24000a0b9be0009008003b9007ec080622e5e5400520802b4f03d0088062081189d0020a480340800b9901524c80443b321c012c08291050008148186080353b0004c080480806607000bb0801002d0f0001808012370208e0804a295564001608000ef0ed120805a380acc003c0800493023eec812e2d824803360618ac00c4080022d09f09c80120bc28000720895a41000084801a080031d059758807808174e5000328807e0d28540022833748000608030c700195c80060800199747a20800e54ac4c000408006230036fc800c08059170017ac805003e1ac01de0800af100454881dc56de50000408078790082f8806e080006742d49c804808070ab01ca8480120802173006fe8805a089bb0f0000d4805208000891aeaa0803c085079b0000788096,
  0x8194a7000a30802e06f8ac00148d4d8c0006080035b00794080300c28a00006af4a34004e448fe8004608037d5000a74800219db78002403aca0006c08008ad0034d8836605ad04001608016f7059f108036021ccc000e0806971000628801633cf84002c080b309007a9c8022b192400036081d387000114804208008bf07c71080c0080032b081e70803008cb1ef000030806e080064d0e732c827c3e9b6400420800ae7007af880460803b89042144800c14a5c40048504144002408ec30500003c80aea7c1c0002408007790671888096080285b06309c807a080010102d418802e0801efd0a6d048020080335b0060a480469f3b7000e00f10d000788d4d00006a08a868b00003c82664bd72000b8037c50000208006530099ac8106080023ba35ea080061d139c002c13c2f400a00813409000264836e08007f77eda6080760337740056,
  0x803d970493f48018085256d00002c802e100000769e5b0c03c08007db007b488050080003b0800059120d19000c0840e850005808058080002f08001672a189100cc047a48010a080132725c40c80cc09b96c046e0808861000fb0800c0801d69041398803608f788300001c801808314630007cc802a08ca5a100002880c610f0b4001608024fb072e70806e0306740016082f27b0001388078081b71300019880b015c9e8002803a42800660800dff00308480323663e8001208009d9003c7c8010080032b080050300cda5001a080099b0731e08028081b37f0000f0803010311000140770080010080042d0fcd38801e071d6c032008e7cc001070be940036025c200042080e87900030c800c0a5804004e656aa80168080127300796882960b905c01ea465108007a0801a2f00d75c801e5e7a28001e08022e500095c807208031f7001318800c08a17d3000050800c0800191033d788016096144000e,
  0x144740000a080176303053480f0080006d080009718aefd40321519b8007c060ab000b0056590002803444002c6080002f09a4fc832e08001df0f32e880620ab5b4002a08000fb176d40800a0f5c7c004e0800061355590804408005db003cc880040800269080040900a68100060813dc500012c80080826bc70000bc802408061b500866c80300281bc006a08085cd00c97880de0800977001c5c801408848c008405a8ec004608b045b0000908042027f54008602d5600048083f9c70001f0801208027ef003c1c80120800305115198805408028bb007960802e08011691c44cc808407e4bc00de080013d0840c083b60418e4001e133048006a285bf4003674c088012008002e301be8880980242180082080052901314c8024080826f0004ec809e135be000340810655002418802029ea38002a0a3784005a09b17000a001dbb0001808246a70002408002,
  0x19ea000760576fc0002091096b000010806408aac80012080036d009ccc805a056a900048d590c000200800305159580801c3ee3f800500823d1f000548800c0800257d5e6f0827a080c29300078c806e0800f2500cdc0815408000b3080010f18d5490098080156b076318803408001372d7980808c18d298019208028f70015ec80900bcdc400106bcf340006080008b080017f03955900c008000c5cf634880a80807a7d00b478800e0800b150089b480040800ed501a94c801a08175eb0000b080880cc240007808002c5140cd0806208003f510690c8006081b14900010080d611fab4002a4f470000b608006b9002dc483d008001f3313e2480e6080621700029880be88fc4400ae8f745000241bd998002a08015f70145148080416314001e08074b7007808801e08050030005bc80220800a932a0978805008000ad0800125060a79004e0457cc008208003cb10498880fecedcd400060212500078,
  0x199680002079454011e08001d3080058101141900122dad94000c080006d80f994810808019b1022c748150034a94000237de180088db0e58003c08003cb021240807a080004308002231d791500167d3e2000420a5a4400180806e770096fc808c08725810000a482800803d030024fc83841605cc000208001bb6aafc880060dcb04001809432400ae08032170028d08006080421f00d814802e0895c9300007880d2069dd400200807e7100037c81020810651000aa080a008217810005a0800c537468008ca6c3f00010084f2f5000030805033385000a0025c50003c08010c1011c58801e0327b4006603b1f0005001c75000be0edabc005c55af0c002a0ac08800420800ce5003fac836a08001d3058350805407789800967655dc003eba5c20003486db5800120803d3703ce4c803e080046303eb2880f608003f10613848126,
  0x828b0b0003dc802a32f8b8006408008514e7800808618ff3400901438c400600805d3d011b3c800aae7500002a08007d301c764800c081ce8b0007a4805c0c08440042043328006404af10002009523f3000010806608012d107821480120811b6f000620802a08001611d472480221450680014080215b045be0803c08143290039c8800408aba0001408073bd000478802408060d900f850805a020f0c0078730da4009a08047e104411880fc0852687000060803208020690fe6d4802203d818005c08029bf02cd80800c0814a1d00132880240948177000020829a09fd8403ba09f39800360800449006724802e0811695002f70801e08549650001d480140845b8100007480463998400048080a5c1006270802c080366b003698800a0801df900c03c80123e36a000ba2410d4007442c824002e082b60f000348803e080040703fadc803021ed64006408077e10149c48066,
  0x8083d7001380801a0802ba9000b2c802a077528008a83255c003c084b49f000154800420ba1c0012080c3ef000540807e0807e610062c4807a044a7000ae7d82bc009a2265c000a213afc4001420f40400ac0801639002f048024085843b000054801403722c000a5c7be800020805e310006a480a210def000c68371c4015c08120b30001b481ec08000d301142c83ae3bf9a80048080a88004e08003e50298ac8006082644d000080804c426318003c030c900012080037100d17c80242b5a2c00360496f800120800da302a4a4800e5b6d6800580aafb8000c08aa23d00003080500c67d0005e08001b700b634800602a9a800240806e93001fe0804e22722c0056030c9800240821f5300023080340cc9d800d4080003b08002a1117f41003008044290006a081ba27d89c01b608004695ef50083c6080b8f900a434802c,
  0x80210d0413b8829cc988c0002808004fd188250803807d380005a0b75619000004802a1a1f58002a088984006a094bf0000608010af0a953c8086074968001617e47c005c3cdf540028114e7c001203a3e0009008002572787c08030080009708000e502f2e102d0333b40022e03c99c00260801615000c38805a0805d05001d44806a02f6d0004202637c000c08001151211f48008203b540048080002f0c44ec8060116744003c0804c330025fc80040828a470002dc80a83cdb24004a1249d0001208265b5000134803001facc00660916fa5000020807608023bf004434804437400c0090b6393c016e080259d000a30812608001c90da17c83520800209007c808290080037700a720802808d0b1700003080241e6e88001403e860002201eb4c0024080863900095480601dca54001413798c009403a86c0042,
  0x800049066b00800a081967b00024c80f0027f3c0044a75cb4007e7dd088004c0800c9101b5708030080018d32e3508038080059f008d208024075608002809a6ee100001880300a2b28013e08005e781ce6481261e91e0001408001df6ff0c8868a4a669c0028082438f00066c80321572d00066080004f081ed480040f0a5c004e035d0000481c17f0001a080051b004574802a08023dd072338803407bd80005008082850007608004b4e9b8002008000c7080020b0167d900644c5bd000780800a99234420802c08010e7008bb8801c0809a4f007590801a08004eb01841c80060bb8100012030de4000a3863e8003208008ef207f4480840800905001f1c801e7c1ef000f0100eb000943a91580050030e980070d96cf800e4080006102cca080b67921ac00e208013670069f080c21d0e7c029863b1b400200801c0900cea48022,
  0x250a400367bc9780038021e78021cc82d800082080e1f70016a481dc080004322271cc01858e004003415d614003c0810e53001fa48014080538101bddc802a0800347124408802408000e9012550825c08002cf00cb58833008043eb000a9880360800c1101b8ac802602e9a00022081397b000624807808023590063b4804a0802b13001df880041d421000480489c00026af25fc006c01a2fc006608013bb059cb080a802b4800064080009d0679f8814a08032c905e7f4807263a5c0004a08004930043fc801017195400260808da7007240800a33459c0044080067907a06c80120801ba71a0480803603d7cc000c08002d70073ac802408038e303c794807809bbf4018a8eda300152225e5403c65126800078081400900017080243aa528003a0801b550015248006080014b080089b00c1390092bae764002204ed20002401d7a8008c,
  0x800a97951894811602262801c0080051100ece880ae0831fcd0001d4801408550f100004480ee08030550631c88030081b5e1000288800c0803a2b053e8080323fb77c001e1e8de0004608007618600c480c808001fd0087dc803a08003b90800871003b71000c0800db7005028804a0800d3f03806c80e4215b9400a003da4c00b6080f01d0001f0802e08a09e500003c80b40801cb7000b04803208078970022d880a208049e504637c80840344ec000401bbc4000c11736c00141d4cdc002a080006108001673c4661005884fb7001a60804a7d00424483a0081f1dd000294800e08203450002388064080018da04700802c080020b00b648805a0800fd90028fc805a03a940000a08fc7c00060800293088ce0801a0804409000514801608001cf2a00c080da15136401300802ac5057b0482722448e800720216bc005e08015c520e938802a080346300828c80904330a40054080cc8900024c801a08004431e0a488022,
  0x80d09f0008f4806c08000a7a0a8d480720804c210003a8809c080046351ca2080303099c0008c08006230beb288004080019908005ab00ca21001208006a3079cd4806e0800a1f009560801c08099910036488032085fd9700029c80660802527000c08805e080503f01404c806c0801087086c94810a0543b000ac0824dc3000168811c0800503009a0080120bf024006004ed2401a408012cd00163c80720800d13006b90817408018d9002b78802e080025100a3d4803608000470752408018080002b069510805408172490003a8815e06c59c0010029de4001e08006170307b0803802de20004c080033d012228808a51579c0014080b9b70019f4804208000a70293a880281abba80042080031d056a54807a0800265afb1c0807037f7a002ae08001390800593012765004e0fdd08007c080003d08000590684f100500886f000ca43ea14002c0458b4005208069c1006cc0805a0204540008080044323b1d480164b59100066,
  0x6d35b4008a0800e75017cb88062080444b003bec8040080139f004914804a8f0d10001e080100f05efdc80160800599443ce8801e08001bb02a24c8026058d200022080087105f094802a0800a3900193880ec023f50012a765504009601bf90043215bdcc002008004ff00946c801e0aa4d00054080ff7f002c9880660800277177974802a0803c1702f4988012082a1c90001cc809a080074502a8708072080f413001d6480560814e7b001b208042425fa4000a0800185069e88802034b208005808000472e213880fc1e2820002004bfe000100800067080006b0bce81003c100002911f05880120800151014874800208023330092e080b80800d87002c708042080002511a7ec808c0802831044aac80300efb0c00d8083ccc01360484f8001a08001e77a06fc802a08393130000b080a8080085f04a380823e34a34c015e5121680012080fa99000b9c804e081f4990001b881685dc2f80052,
  0x34a394004208002877aeb60803608005090814bc8096081081700013880665013e401505cf90400aa3bdc38009a082ef5b00015c806827631c007005a30c0036080094d00e2c88026081cbf70002d4801015f90c00b66be360013e13d0a402b808034550005d480cc01adf4000a3000a80104080028345af408036082cdc000a08006df3b28c0807409d978000a080282100de548072da17200038026950001008007db00f9f0808048b47000340512b800120db33c001e08deae700004880300800b1500fac8807208019cf0578c4801e0800a9325f30880622759740058081444f001cd480e0483394023805db340084572dfc0206053cb00046439f5c007e0882f030000d8805c080298f0b56d0803c08075fb01b2d8806c0801efd002140802808a61b9000030802c3093b800663ff84401980d93e40070,
  0x8008bf025c0081320810123003434804e080a0b5000d008150080357d018b6080360800f2500823480460877e8d000198800c49fa1000560c7bdc013608044a101e618818e02ccb4006a08005f30230588026080015d0121f480460e085000060b219400846158dc013402bbbc01d2077490006e0800a970521ec801e0800eb700a088813009c1b990000188036080a86d00588c8020cb6dec00060801543083ea0800a08fc6400b60806a070086e0802e086f913000024806608006173bcec88012080264b001b3c809002058c008a2cbe600002081359b0002cc806a04c8180048664518004a3f059c0108080a9d9000e2c825e0ac438019e08003b30481cc8006080771d00bff0802e0802f8100657c803c0818ee90004ec806c082da2500018c80180272ac0008096b2c00220800c953073e0802408006d30286688084afe5d000303304500014418b880052,
  0x81556f0015a0801805f21000ac039a98001e080920300110482180ff6040526080002b162960808c08542b10000888022080891100507c8062bf06800048142ab0002808001370787e0806e080114500410c800a8f8050002473c1580066080008901a004801470f24c000a08002ef0104a0806608f3c40048160f1400260803dc1042218801208016db00c364803608001c9080052700a8690018050b880028078cd8006825e938014a301a8400120811c77001ea08028080003d21b790801e080048b1a9064801e06fa68030008000f1080069d0111a900c00800751015108804e080005328d8bc800c08009eb04df1c803c15714c0044b03b0c0052080031d00528080440bacc800b80800d8b15ab78813ea0d4e4008c0800b230394cc802284edf0006015c930000e08029f3006e0c8036968dc8004cb6f6d0001a08cc8dd000064803002ff54001e,
  0xd103bc000c08004d510fc7c82940b5454028c911bd40038080201d007274815408017f316bc3c803227edb8004e066b9c00360317c00064094a5800440800a570b9b90807608138470002048056080922f000ec88042081ca7d0006048028080062b0314ac80ae080014b0800175060a090024080017b011ee0801e080013d0814d4802608c7609000088808e0495fc001e0800017080003d106801001e29ccdc000c02a6e4011667a480000c01ff8800341a07000026080b07d000224808e0800eb1044508800809ab880154081000f004fe0816e080040f00939c82580807d8d0013a4837202715000de080052f01e3548044080115902b30480160240000020080016f08001c1070dc1001e0803b39001744803004d84c000c08f771b000044802475ad8c00403e89a4006c0802e3703783c800c1c6bcc001a0cf760006608016a9008554801206d6f0009408005291ab8a88014,
  0x80564d0059b8800208cf9af000014805e089704b000018803c08001854d9bb080240805f5d000348803002d9a80074080020909e68080120800eb100c41c80a0229104038a0808675000ee8802408001eb080021d019bc1008c03b8b800061f0cfc00040814e9d00255c800812b4c4007e08010f3031c78803c42a1f0000608bb94007e08010fd33e758805a080cd31002224802808168ef0008348378080008b1d406c805a0805abb0137a08074461218005e0eccf40002034d78004808002f9009008801208017b3002f6c800a08004a90152708036082d2e1000054801e08069650003a8801808288850002b8800208002090f229c807c08004cf00f06c80380901fcf000014800cba35b4007808000ad080013354bffd00880297cc004858b45c001824503400680801795002ffc80480256fc005e86ecf8003808046df0005c8800c027bb0003a9949a4003230572800040db990001a,
  0x800d010245e88014080025182138080d8080042d0800985003d11004214a3d40028080876b00146480120305b8002008009ef00741880364b9dfc004e08063b3000a308048080001f2b7c00801e08006470024dc802e0e2e78009841c398000a097e24300000c804402669c004e08002d752cf00800c0382e8003c08db1c100005080040804ab100e6b8801e0802eb7018a44802c081e4c10000c4801808002a1010ae480703a3104005419f07400a408094a500bbc4806608000c167a7f8804c5462d000f80678800048029270000c082faef0000e880780b31b3d00000883d20801ac901381c83e8094c14001815f81c004208030fb01a040800e1b27d4006a06f6300014080963b005488800a08000bf76ac64802008066b900142c80160800dbd098178800803fc9800465f8a4c0096080091d07c8608048080119b002130806e572c8c0018080098f01f334805a091c700064,
  0x801b3100351c80320817a130004a8804608401dd00009c8032080387d00083880700800f59009888800603d19400140b0fa40034080eae500098480061eb3d000240802c930183d8800e0b59c4002a080c6a900471880120802f51001e5c804208215c9000310800a08047dd000354802c076bac002a0a537000a00710700036080122315ed54804a0a6eb002dc080094384acd8801c083022700072080484a079000440dd70800040ba6000026080bf6b00024480401c133400540800175039f3c801e08002692aef1080600800611032fd08024080296903a54880120ffd4401580800f1766c0648006081c3df00012880340800013080002f4bf001004402a09800c411f1900092238d2c008a31130800340800623005af0813e080015108001d30bb2e500920a3810004c080e3770008e8802a080018505e104800807e554007808365890001f48070080038f62b62c845c02dda401c2,
  0x800ec300db108018080385301b6808004085ed8002c04016000162d29940054168594009219c8680010080b28100c198803e01fec4007008037f100141c806e083030025201e6ec011e08010fd02bb30817c09c903900000881a21a19e40024113a9c0054080136d078114802408027d100a6ec800ed098e0005a0368fc0006080078b064720805e805254010a05fcf0009c080c92f0009688028080357b000ee8800e162ba40016273300000c31066800300800a310061f8802a0800883001e24801e091592b000018802a06540c00800800d690b464c8034080060760e64c8024080004908001335d2a3d00020835100028080063d04b2a08030080067fa797c0807a080006b08006b9042165001c020904003c080045506516c805c7b07c4003008003d75b6b5c81ce08076df019cd88160080009d024078801403b00004b008007370062e080d008314d1000300805a,
  0x80024b080027701773100381333a0007801ad10002808007db006ae0802a080d1d70068dc807e08007734d7c30803c080258d08d0d880420637ec00180a8f26100000c8092080abb900ac4080120b5c1c005808003a13dc50c801201e198002008004c1026368801c0800d3d38bd70802c0dc37800820804333001b0c80a208009a9340dd0805605021c0096d55908001608a918d000024803c1b5c94007e11aee800020800d7903baec803609cf18f000008801c092910003c08009550220088056a84564022208018d100d198801c080007f08000e5032bb1002408000b308005fb017da9005a24b934000c080016706462c813a733b5801d2080cb9f000654842e02d8980028d91d180002080076103001c8016080019908002410b33e90012088b6010000fc803e6a0a0800060800fa100f7e480360800e71009670800a07c9bc001a0801d390e8238800a54342c009009c6540042094e300050,
  0xa7ab48001609c2c1100000c807a89caf800647a44e0000e0476fc01081befec00300801eef06726480542f61d4002e080015b08e71080180656a000081b07f0001c0801ae31be74880480804ea100ea188048080100f00316880d20800f9500446481ac080c64100014c81fc083fb3900003c814a0809d9f0031b082dc08016550541f88060030ca8003e08007eb003d54801c08250810001ec801e0802f57087fa88014080374505ada0803608057b500f37480641000013080004f883855002a080017b02de28802c14dec0000408005ad00ce28800c0804973005ee0802c08001150aaf3880360804c01000704800c080fcc50001348030080ec6f0003c4800c0800581c0247c8006080074f01fcc08012174b7406e4080010108001af07453d008e08011e716966880321c76ec00060800e0908360880960813f1900035c80640802629001f2c80ae080078b0151c8806808835c1000058803c584050000408186590001c88008080a0010021e88004,
  0x8011a1007240820808008e9002c7080d8080a98b009900813a08051b90023ec804607ec00002c089adc30000988048080a41d001ca880044a6fd000480804d9b00ca80805c983c4800e4080128f002800808406b04800460802fd100197480a808004c100dc8c803c08007c9504b64805414b77c01460801d210034d080726b37dc003009661400d0106224009e080191b0b1b508142082dd15000b7c800c8ed8bc00805439a400340764dc005008007cd0058048256080065503840080b40800397006c48804a0f7574002807323c00aa0f7ea00022092690b00000c802c01fd3c000608001f70151b8800c66dfa0003608006f70032a4804608002390de978804a081ee350003c4806001b6f4009c08000c1141c3480400800c9d93b9c48074080026525d88481060800cbb605f28843a08008051210fc8054081736b00031c802808013d50034d4802c21c5ec001e303bd80030,
  0x2f8f802180800fa10021288178425478000c0800ce50093c0802a0800c91013104805608003c70ebb40800a0823c0500012c82421342d8017e18702c0086636860001e0805bc9000914800a0b7c9000a474820800040800be1016e0080320800e7116dd4c804e08034c900050080040841725000048803608010c9002e44805408009d90023c4801a0800a8104d2d0802e7a4dd4003c0860da5000264805a04ebb800440800f0d005ae08136083e4790003cc831208003a101cf5080980802f110006e0801c0820dd100037882d22fec340028080b713000a8c802608001a30805d8804803c3e8002a0800c2500447480a208001014d9d40800a35ba640036080016fbe65c0804806ddd000b60809fe50006c4805a0802be7048230804e080337f01c264800a08031d50010e0802c080082316f9488036080028103317c80b4080033722bafc800a0bdc60000e0800277cf442c8064032a0c00780818ebf00033c8146,
  0x8016a906fe88806e2c36a4003a080090500c738804408002e3080030100caf100180800151017d80801208006790a1aa480a80802e57019ccc802208002874f16e8842098f838001a5c4ecc0036c8ff180090083a8bb00012880d2024574001c08001af034bfc8002073478001c8a3810002601cc2400100809ded00045c80180801ab1047ab48002734bf0004608013450d2834801e058278002c081619b0003d0804611d8f4010808003ad03e2a482401ed7f400a4113e0c006608003cb13de4080b20801edd018e048018080023304ff8c80d40c0a71f000004801e08002ef008ca8804608000831bb1cc8068081799b0000bc800c08025f700184c80360804bcb012f5880100219a800860bad3c001008014cb002c4c80020800cf1007748801c19c260004a06ff8c004608037a300f2408114095ad8002c2309c0001008001b1105720804e1174bc00a40d0aa400e2,
  0x805f09000ce4806c08128e3002a3c82a0086625700003c83c802f7a4001e084dba900004080a00800af1014880800601b71400420726f0000c08008f5023cb8815208098e30024a4804608001cd55d688803e0a109c00160800029080004f095a010044086dc8005a0800943c94dec800a47ab700002b2eff400100801ca300326480360801a6b000ba0810a06818c0064080079d00e84480500800fd9489f048180020dbc023aac60d002740866a930001f8809c1d1630000c0800c9d00b478802c080db910011e080580853341000210801408005276db8a8803ca48550009408003a10bec08805a08029d5003714804e080025f056f2880ba08003fb03eb14800e7b474800fa8850e4000e22310800160818b53000234800e0800cf7731b708004024a380032635e9c003a0801091037d7080540207a80024080a29b005be0808c034fa801c0080037306838881767ef094000a,
  0x1f251c0050019dbc00ca1423500012080bc030077ac8024020ab400120801367002400804e0800cb301e294801206da4000740802c57000ef88018080ed59000e988036d98a24003c080d187000c8c801e01e278000c01b29000107d82f0000868bf400018c65470004e306d9400d011a9fc00c0082ba410000b480080ee97c04f20812eb10003e082520babedd0000048022483048004e080c95f001fa4801808239ef00063c801e0803599020610802c0801f9900b3f880364f770400160edc0000740800dfd00e498804608008c315aaf48020085154000c08013df003194819802c11c000a039ab0000cb64078003c06ff60004e08004ff02e1dc80480801a2d116b14800802189c000c08d7e45000044803aabfee8000824ddf8000c0801a4d119d70801c0800e2704c60880a2081516100084c800602cc8800a2,
  0x800aab003038800a6dba5c001a088250010e6bd16400640808e1500d9a481da08b51f500004880fc080616f00534080500800b5100c6a080181180d0004c04bbe8002415a1d000662abea4008035319400c0081741d00163c83f008012c104d9cc800403099c001214dac80014a171d0002e087bdf7000084801a0800e2f00ab80801c0807169000c7880380993f800ae0805c2900434c80820801d2100e2088020080178d0096b8801e080c731000a0c80cc129d8400160224e8000c0d73a0003c09d416700001881040806ca100a3a08006086067f00005c80420959b15000010802e08019970008ac807808001154d763c8018080993100314480d20a5d500006080022300c60c804a080760f000c5080400800e8f09a4d0801e0806da500fc9c801e04216805d841a8d8014e08000b58a6a8c80e011acbc003408008a50020f4801e08033d301093880304fce180042,
  0x81152500018880460809c4d0069fc81b81e05fc026808034a501011c80ea098153500001880800800161080026500af8903464c2a5c00b403bfc400800800dcd00c104802e080076d0092e880080801da50579f8802a02d544003c31b19400181c946c0004080007f1e651c805a08008c301311080140816d7b001598800a080175d089d2480204eafcc000a0607e0000608021970088a4800e0bd2f800640800cbb02c31080260805f35005624800c04fa5400a0056f64032604114000ea66fa0400f097b6040136025e60001e83efec000e08069c1017de880100800067035b68806e08067270014d4803a08045f70010c880382b2998001e0c7b0400b40883c8700010c80b462a44c006a0840d47000198800e0803a310458fc801008006f772e1e4800e08093a700161080042ede68001a1868b40004380934005608026dd07844080280802f83047eb0802c,
  0x84954f000198802a0914dc006808001f700924480040800e95190e8480120a2be8004802fda8003c080335b00f15080240231a8001804e768007a08137cf0021ec80100806faf0007bc804808004a904946480a80800eef0c9144801808001b70191ac8074080b4dd0003d4800a229ae800782f5f08003215640400c60805f330099c880460800b6f054b7c803e080214f00073080be08001d301dd6c803c0801b3b013f7480085838a4004c08043af00192c800608916ab000078801e02900401040800d8b00eac481fe08e3baf00002881fc04929000c8080206902ccc08016080057700af8c80540800683035964803608001b7109800800208008e10047a4801c04ff5c0072080007121ebe0800c189b58006259305c004c0803acd0320ac8006cd12e0009e0a399c000a06d170001a0bfb0c00347fc3bc000e080007102337880240dbb50000c0c18280048,
  0x29517400420c3d70001e080035900f014801c0800dc76d0014801a0d9408009c080b34500253080ac08015c11ebc2881b0080121f21bdd880320804e950076c4803c21d31c00420802f7d007af8800a0808f15010be480781b105c005a080115f3336008008324350011a42dd6c001e02008000dc080191509c798802c6ca0300004093620700001880200e3e1800a2071a1400e8025dac0146081235b003bd882ac0800acf0082d080100829b0001e0800269408a4480720805461000630800e0829d23000164800a08001a30d464080d40800b5d06312882c4083a6c100017080221cf5cc001e080299b00201080120a6f2c003002b974002408011ef0042fc800e0800e6b12b5288016086768700003c800e08001850367a0804008011e700cde0800c08001c132458880260801d21000fbc80780805bf100055c800c087ff2700015484a421e00c00f008041f9001ad4800408684ef000084801e,
  0x9565c002446fdfc008214a2d00198a5b280000c08046d50009d8800c0360300008065a4000286ea0f001bc08001b708001c1017bf9000e4ed19c003c79d4a40048061ea400ac03e994005c02354c010805768c00ac043cec01da05e3980032160d5c036435a3fc003208006850800823002249000c6e8580001008000c10800397014fa100a806eb500020202ab000045c56c80018081d1e3000108800229110c0120080024105df1480240c57f4004208012730093f8802208001370456848060080023b00b9648014080890b0012d4805408030290a18fc80a011febc015e08082cf0002c8834c01f320001e0827deb00072c80540803ba700a23c8396080098501ac70808008267bb000850803c08004090050388010082b871000558800e080a9b1002b548022c26478001401b7f000a25ed19400040c90840038,
  0x652bc8003c080011500d220809c080134510eb6880944b9cc0002c0802b99000c988034027000001e0800a5703108c8060080329f000ce4805427576c000e08368ab000440801008091c10002a0801a0800a9f19ec2c80a876cf8400281dcf64002008011a526df7c800a0b60580026c5581c00905c7f64001608000efa9f26080500803e2f03bd4080c65493bc00b40803cdf001d6c812a080082914f988802608001a50445dc800c0863e4b000064803c0821ca3000104804070fe24002682945002f4080224f1369a8807e0803aeb00d6e48076020700003017d360003e0801de116d98c807e69deb802fa04e124004008210850001bc801e2626380012204d5c008c0b10dc00420daa38001eca25cc00281ab05c000c080035f06b79c80144a7914005208010872b8d08800608006df0353948078080034701302c806608006fb83298080c2,
  0x83295d0002d8817e62ca84008a111fd800e40812dbb00078080200b2240010608001018e124480140cd9540064080102b04353c806c0d8dd4003c01eb34005608089d1001628801008e162f0000188092036c2c003c0818d0900071c800a080146b003b888068081c9010005d8807e08024d700af64804e080121f0018708106100004f066954805cc6f2cc0142080287500328881b80800107010c7882ac080247f00100080c4074778007e0c4cd4009828ddec0186046540003a0800305080037100c15d003c679134004a0802b2700fac0801801dcf00004080039707c7888048057078002408003136e019080080f236000100800f7f00eb80805008829490001608012080a2bb0030f48034b5323c0012080060704d79080242a16c8005c080026b00d070801c65a6d800c0080184d0009d883d23926ac02d011ec8c006e08011fb016f78803c080033502ca208024,
  0x8013810615f0804206bd0c002a0801025548c8880ea08014cb00b724804208054a9001c20802608002395ea804802815258c009c08001a333d194814604a24000460801db705a924804e23cc5800500549c800340801619001590800c0801dd70b0a788006043d94000c08003732c9a84806c0804c0d00e9f4803e0800a21004d80800a08000710241bc808a080664d01f9f88056032954007808002bd00e3cc80423fb218050201a79c000208006fb08ea5080100800bb92ea4f0801e08007bb003d2c8018645bac002c08001c918d27c8006080013902da40800a0801c13002b4480144ce9d400040800e5d213ccc8020080c11900080c80360d6c3000180868d730000e0807e27078400066c22a8032408002e7032b10810008002a54899f0802c08010fd004ce8803a041d6c002608084af00b97880340ac290002404e078005c08007db003250801202a7dc00401b6b7c00aa,
  0x81066d002b98800808006530487188034383100008008000ad02c80080480800eef49223080400cfbd0002c08818a5000038806017e1080004c247b0001a05c014005a0c5d08001c08001250800371033a51006e1dc33c029a03e320049608003b902633481208fb77c00a4080acf7002824803c0801c81005c0c805a3a8c400010160da0002a0800b9b0044c4800c12cf0c0102080c18b007b30800808024b50019a08022080007f08002e703cf0d001826ffc4000c86da44000808e72e700002c8018081ec0700016c801208015370938f0801c0c9b880042080024b009744809606acc8002408001af039300800e0687ec003608174230000f880661646bc00ea7030a805283b9c1801620800ac1002174802e0ba40800d808000df01cae8802a79b8ac00086296d4002208011d7036db08044037f48004e06958c00300806b410172cc805e,
  0x19639800180ebcc800060801e4f0028ec80065799f0006808009a9c83800807cc0e598002c0a2eecf000010803a080050b08005cf0037150090078b4c013e0801c27049920806208001df020b34807808062530233d482da080006102d7088176138fec01cc01bcb40072080fc290010b080321a9464000a08018b9003be8801a100000bc911148006c6de28001208002a1033a8480241dae44000a08007c91cd628806e12c964003c0805441005d748040082b1bd0000e4800e0800a7b0027e880e808000bf01d3288096080085d37ab74801a08012bf00f5c8801c0ce34000600801b3b001980800808067310013f080be0801645002ab4808408175e1000b1c843808005b30043a481a0022574000c02cc84003008004d500a1cc800a08003d100e970801eb57bec002a0828ec50001208014082b1930000588010091a68b000048800c76ee40006838a2b000d0080002b08001751249b10030080124702a210803c,
  0x71fa70002a080148d012af48076029a90040808058c70002a081aa08286a5000d14800e01f43000600805213000590802836162000660adfac00440801f3901bca480600247cc01360800b2d0043e0808a08027550f5d248008161bc400300807bf100025c80180803b2d0157e4800608fc301000020801008152050000c0800808004c1008810808e036384000e549968002a082db030000648004c57a14000808011474cc6cc8030080bbf700116c809608030e501ec80800a913aac002c08000a308000f10201f5001801e0f40016080f637001ba8800e04c40c004e080061700b000801c0c76c80012551d6c00c008028ed002a6c806e0800cf105039881200801fa500b34880a20804d6b006914811a0279100474033818000c0800a5706bf90807c0808843003b28807e01a1540050080b0e100082c80060810ec1000410805e080298f07178480720263d0007808010fd000de08024,
  0x1b870000e01b4c4003a42c0c00050080052f0b9d2080940864ff3000198801a08006c500af24809cc4749400160802a2f00132080140800d0f212f1886fa0ebfd40002045740000a0554c4002c46978c00300856cd500019480dc3d31040002082774b0003c880120811b67002bb4800608017b9010b2880d815c1b80028080024b08005930062b900188ddc08001a0805d6d000b84802e080031d080065b00a0c900020222d4000a037290006048c2700018041c40003094fb60002c27e06800040805cbd00288080560803299000fac804e080022d0302388010080062f201dc8800c080009d0800101041a01003c08023630a60688096080250705d69c800e1aaac000c408000e5567a98804a2e946c00360806f11008cd880960805449002af480100bb2cc0026080265310786080820807057000f6c807a054668000408000c508001c1078ea1000e080448f0104a4804802a5740042,
  0x80001708008ef0ad4a900201282a800f00800ab500203880d008010f3150b5880e0080011b33a20885e008010a3193e48803c080007f32d030806008bc4a100003080b0081ab8d000550801c25c75800500569d800100800ef9410b9880680802dc5000bf8802a080166d01b2ec8030080c07d002414800c68a6dc000a080be090007f88002065ddc0078081ba3d000c048016080009702ac7880120811f8d0007ec802a134970006002ab70003215a4140004080055d4672bc809e09fa2800d808354af00009880700d3ba8021e15dc3c001c08028bb05274c80c0b463cc014c08018850029ec809c08004c70715fc80d00819ad50013d483900800935009204800e080368b00225880281ca8080086a34a7c000403c42c00380800305004e8c80043d9f4400126e6fb8006e85a494006c3ab56c001608000e3147648807813b34800660800be1013e24808c227c74006a,
  0x80947b000c6081500a4e8001c2080eb39002c7c805608012730066b0800a080349700479480421333c80048082dde50008888026cb1664002a0803fbf0482a880301303a80054080013300cb80801244d9a4000c08006a100ad8c805a083bea900043080580802d430046e0803c08c6509000018802419aca0000e191f6c004e82a1b8005404da40002402b8b8003c0800049b4a0008018080457d006890804211f6fc00ac080071318f78c80bc08dde3f00001481ae08025f700b220805c1338b8026e08082bd00b9c481dc197b3400b406daec00a8026f8c002a0801279023578801c080043f007770801a081c71b0003dc8004080017f08002f50334ed00480803605000474808a08006fd003210805008045f70426108060080033b0cd4f0801c09784800480800c2f0071b880143c266000d20907fc0022080189b02d048801809564730000188030080016701c09880980801ae30008a88058,
  0x37bc80012080138b2a685c804c02f61c0108096f5400800803979000bcc808e09b4f00050280db00034080161305a0d8803c03d9b000140800b5d00c368808808000c739820880120b0ea40086080864100fd8880babfd6d400a60800e7500c4088024100000d3a7dc0800208043a500802480760800287302eb081b208018c7003c5c843208010f1010178800409468000d80801ead019a70800604c50c003c080029503f32480080997a4100001c806c081ec3d000d84800a08014a11be31080bc06044800520340bc006609055800260b550400341ee7b400440805e85000ab4801c19be7c000e070df8003a0be62c006c171324001e0808bd900075080324bb1c4004804cf0400582eb5f40036325d40004e2d675c00264fd24801f6080035b00821480620808717000f3880ca03bb14003c3b14ec02be,
  0x8018f513c140800203c4e4004608000fb08001190369f10018080022d218e80803610ee34009e080003b03f45880f0080121f0df86880040764100056883dbc00160753d80044081aaf700055081840bf6b800e00ed4d802a637d8040246080055d069d90809601e48401205cf60c008a08959b7000110805208007510dfd7c80121a026800181db158009c2e32c0002408000e9024468805a08002cf09c5ac80420515400008080006b16081080282ef020004808001df0f915080500216b0003608001fd04807c803a08008adaa4b1080440805a7701b8c8801237b74c014a09c4d0002802424000060800c8900383480420800c0722713080664fec6c00a27ba320002408007c30f5f28806e645e9c01ea08170bd00070883a4023f6001f008003a1696000801808013070ca4d080140802c41046d18800c705d700024080159100eb788018,
  0x8000d3372fc080601beb800008be2a900004080119b05e728805c16c4900042080098918a9ac8034080060d00345c80240801bf7002a3c80840801c2700e5ec801e08011d70043f884fa35b3cc020408056ad0258dc8034045e1c0012080008304a5b0802c080753b00573880300b1478000608006df2e730c803c080059f00ae048028081381d0001d480fc080187f004f748020383ad40016081fb65000240806808ed88f0000108010080f1070017d080600802737001ef0803608006790082ec805669af280028080033d0800649007ff9004808002a5005da8803808005d1196ad8803408002e3373d40805462fb6801da155214000606d60806020800d8b00605c80aca100ac008c06e24c0010080098f768324803201dce0001e080cce90001f48004080831b0013a4809e0822b8f000760801e0269d400100802b970bdad4801a080241902e550803c0802a65002678807208011f522d50c805e081dae90000a8803c,
  0x9a33b0005055a11000581e6180000e0801a7d000c14800a0803b1b0010b0801808006c501e2a0802a0836bfb0006cc800208006fb114de88012080062f122adc8022246ba00008080015100b870803008000c70241d080040802867009108801e08037a900a59c80569f1a0000b208551110000fc82b208002930e3628800e080267b0008448016b8a9d00014456008007e1b8c6c000c067e5c007028988400a40b9134021c01df8400520822cc9000e10808a080235900090c807e08006d3005ca0802408004631e5e3880185a3018008a02177400260800ef900eb288072693514007829a68c00460fc13800ae080857b0003b4802001dbdc01c608003c7699b40810a6161240094095dacf00000c80920801bef001120809008006a3035cc080cc080030514bd688156080d2110017ec805e04cec00032512cbc00a60280b00134080003d05e7a88034,
  0x1e928001005143800a808001510196088012080e4eb00012c8018d70994005608000c1077b28803c08005dba6b080800a08012d10177b48012080386f031008805408057c5000c60805a08002651d043c805a0800eb93b26c8802a0801231003924805656eca8007c08001a500894080a8170a900576027114017a0803e8704e81080964daa5c002408043370010ec806208018d100261880640800b890017d0806008b04cb00003080060f3ccc005008089c3000afc8024080010f03828480280804a0f001644802c08004451d28f48004a5129c003867c36c00180800d01425aec80181194ec006c0805bd500535c8012175120002a0806ebf0101bc801885ac740030080077900265480120804c55003fe880780b2fe8003431068003680802ecd002f9080822a5064001a313a08007c08012fd07ed8080141bd318004e082d27d0008ec8460080906d0039fc802457780c0072,
  0xa3e7a700000c82e4080a70f0001e480180803dcf0084ac803a08000a704cd88801e2b74240050080021d0103c4802219a3b800141d9500005408007bb00cde88084081c0fd000370803a09270bb00000c803e1b3e60001c080152907acb8801a08608c004e08011ef004fa88030080008308000950d6ad90004173850000609c48c0012171540004a0844d010000c4804c08002c5040ecc800e30438800580811a3d00025880800802f29007d3886122bc5f4011a2d575000185605c00034087363f00016880c8080082900edf88004ceb2c0002c0803ea100e2588060039928007665019c004e080004751fae080180800d131a5050802c7e43b800240803dc101255080122598a40012080031303e698805875a9c8005c0242200022081b4ff00081c806c17eb24005a080102b00bf70800602d264001e0680e80036038c6400089f158c0012,
  0x198ba00060080065b08009710025e1001e03af74003202c1400006081417d000f7c800608004cf00cf0880580d23a8009c08054df0018c08030086f93d000060804e08553730000b4800e08659170001d88006219fbc0034080061100582c808c07ad4c00060800fd300fa1080240c9da80012081494b000184805a26ec900058080032b01b6c08098552d900084ca922800c4db2400000808209b70002b082a008005ab4bb95082ac080263f009848810808013911c050880ca08123bf002634800e78f74800421a7d04001608016cf014f88801208024fb0735b4804408049e500bd3480040330e400c0082cd1d0003e48012086da45000030800c080002b080006511bc99000608001bb080028d015e65003e082827d000110804e5c10d40058097acd900000c812c0f7284002a1c450800020800e171fbd34804c0800b9b0036e480500801ab1000bfc8022080015b04cf988078113fb8005a080150b00ba6c8510,
  0x8000434c84848018cce24c00060804285002350801208087f700023c801852e6ac003c0877ac000a08044a10007b0809608003710052d480060800e1d00db78802a0803f400ea080202702091081980888d570000c08620080b885002a808072c23f840036049e1000100801a23000f9080189db720000208003d7732f448028080e8eb001f2c805008187210001cc8016897cc00024030d08000208000fb0ad76480840807a150019fc80940808ac100155480301ff974000c08993fd0000b480080800241006d34802a0800a637aedd88048034138003c0811ca50003a0804614fcdc007eb4b178002a07902c0008070034001e0801229006238803c56fb40008e08002d7006f5482460805e57002178801e080586d014bd480025801180024080078d253ff080901a8930003aa4967c051c0803833000564802c07a54c0024080025113c8c4804e1061a800f4,
  0x801db3001ebc80ae07f208001c02dd200096080c3c7000654804e25d478002408000bf08003290256b10008698d80001e1f3744002e0856b63000048801e080021d01d214805c026b9c00040801f0d052fa48006082efaf0001e08026a778d40016080091d4dbcc880122bb69c00180216840006350f2800180802f81061518804e08002dd341dcc806c0bac240018080030103af148048083472f0000e4804208006230162608062578bb4005e08000df080013315282100b6080bb5b0004ac851a0800fa7020d00824e080d463003e6c800a370f500036b4c8040012080004308000a30ad9410002080058111a05c801217f1080082080388f001104804204053000180800599069ae0801a07e6ac003608004fd00acc0804608261400562c7a28002208011f50028ec800c01aab4006e0806f850038508010080134532e47080500e2450000409dda8100001880a8080556f001d588026,
  0x802653064170803008056ad000d5080b407540802c4080005316da008062080db11000584808e08623830001e080c80b60300102080c86b003ba4800a08006cd008f88802c50306000e2080067f01b204800e08a65bf00004080600802bfd06b68080d235b48c0022078d08006c080009d08001671b4a4102160804451003a448060080817d01593c8002095390008e081b205000894800608dde07000078802c08008ef72101080360800f4f33508c80f60804b65000598824436e010003653274c023433c2ac00a808048cd00e0c4804a61931800300413c800640bfaf00006102204005c082aef300006480722a7a4800062d850c01f802264c00c408000e908001c10221650030080269b02fb44803608018a70050e8800808016d9022ad8800c0858b0006c0800097394748803caee66002be08004eb2ec3c48016080121d0571088036071094001e52b45000325e1b24021c,
  0x800e8f00158080969ab2cc0036080247f0d6be880120800dab312694800a0800257010d108050cba9d000fc08000b32229f8802e081e60b000a2c80b6080c065000af0806403dab8006c08014bd00e130801e078084002c08010910426c480fc0bb74400ba08106c900127080400573300030080060d87b3708030b91810001e0800107080018d03bc7d009608025d9001c98815808660cd00008880a6052a9400260ed340002a0800199080020b0b458d0084084bb050000ec80ca918270018208038e1001b4481660807b1900060080b60807e7900530c8016080bdb30021a8803209aa32b00001c806408037c9010f4482b8082e41b00048c80ba01db980044080023900e930800a0802ed3002e14803ec8e7c0004008025730681c08002080357b0047cc804849b54400600803ae500e02c80726cdac8001c080023b08006f70096f1002a97fd6400380801387009274800c08007d32ad49c800406402c001a1000035526b8880f4,
  0x8006070411b4802a08000a302ac60800e202564000408001a300d3748002093361f000028804829b2c801860801e8f001844802e475500002c17b978000a080055700695480208f396c003a0856cbd00012080300802ddf043080803c1afce8008a8e463400c002b9bc00e0082afb300029c862a021260004608312eb00009c80620ceb30001608804790000fc809e081468d001978800a08021dd001f2c805408052150106d4804a2999a8002208006cd10086c8092061550005212f69c00025c35e8001c082cf2f0000f0801808000d3080064701ff21002c0802bf30b6888802a08001cd026854803a75984001ec08000bf08000e33152b9015608005fb19dd0c805a0801a5101ebe8804401c700003008049030096e080849ca838006602005400700833877000084814402b7c401a00cb71c0130092fb7500000c80d4637c34004008000df0ca284800687c5d00008,
  0x1bebbc0078080039700e40c800e080397d00ba28803a0a9ee4001e08174d100268880da027d9402ce081680d00079881b25eae4c00ac2c6c6402b27c74d800740800cb5020ad0805208092cb005afc8002d5d588000a5d6594001e30fbe8000e02d1ac002405353c002e038388003c0800295013b0080363537e400243df89c005c080063d00d0cc809c027ba4003c2bc8c4000a02cc700002098b19d00001480400c315c00ba080109d00403880180849d510000d88086080044367a63c802a8c8b380018080056508069880121674c400760ca2d8002c070150007e13c66c0090bc9764000a0800053080010710f08101028a28bc004e080035510a9a0807a088e06100004c809c08031ff02880486dc080a2f70020dc800e0804d0f003220800a08008050990cc8020080f8f90001cc809608000e305d3e08036c94fac0040,
  0x813dc5001274811e080004f04e2a0806c0854f41000138815008068ef00343880120db8340048b84c0400087e1f3400460802e93032358807812c318020608003f10b1d6481bc15321401446e9b0c003c73c5a400c021affc00520801ce1000c00806608026ef002a54801a08002e7031100818008000ef340000808a169e74000a083fff500004880920879fcd00004c8016080dcf9004c68805a16d334001e080078d0025f8800c0801d3900228080780b799000020754fc006413c65c003208014d51c0120805e06fd2c003608001151acc888006055e6c00540917e17000024810a08001b106d030848cb89f28000c080035b05a440801007ab20003607ca7c00120c6990001413911800820807741005d6c803c0816b9500039c802a16534800180800d3d4d88788024036ae000a408000b501692880840803341006ef08004140ec80042,
  0x392c0c04d4ba43cc00c0080006b028fdc80223e1c9000723dcc740020ce999c00720804ed700060880d808003a10132b880340965d0001408002b348c3b880160abcb4004208001a322d50880180abbe800240800049196e00800c0808e790013f880b0080097116ea78800408004270d3c80804e08039dd0521ac80267bbac80046784104000c080041909c0cc803c01b24c002601bd10009a0936f09000024800805bc0c000a08005ad003408804a080052f0285c4806a080005308000e9046231015c080335b01450884260800b0308a714802608032cf0004a08004089f45100001880aa07c0e400600812973000c7c81121b996000f802acb000046eb3680014080a6930002c08030c531a00028080178d1a1c908014080010714bc78800c13ce70004608030df010f7480ce080022300e49880d601fecc00e689c2f0002e080016100b61c80620800095d634b080ba,
  0x8002410140f480a4080017b123d84823e027e10008c71c408005208028d508bc4480500b22f400040801b23000dbc800201e93800d00800167080061700a2d9002c08039fb0100f0800c471d18001208016cf007e8c801e083990b000358801001a0e800d421773000840937e800940f72600020080045d0046608048079ff000126992b400646da36402c4080585d02ebe4800808030a3000a4c800408001390352448110083b7bf00004480be080007105b75881801d275800741b320000220800e9b002f34805408002810273cc801e1a27b800b606d964001e02d850005808001bb01db808098080477d0256d080300283f0000a08037ab05529c801a2e986800188e1eb8002e0804255008ed4803e0843a0001c080dbeb0069d88024249ae000c608006df0081e480500800dc900364480be0f4db8004208005b30150b4804a080262904522081c2,
  0x800595115eb481981734e4007e080f73100013880785ca498000260868c001801fa44018a0801093440010802a084c56100021c80c8080359906827c805208014d50013088014080878f00152080e408036bb007288801808024a108a878805808003df0800509007f39004e9e59440068bc15cc01300800ddb2ca1748068092fb4029408006d30e16dc8204cfcd0401fe7c417000700800359113550806208036530016ac8048080296502e8c4803c0822bc00220805a77000d808060150540000c081824d0013688030d97628003008037f30075188038080014b08003b300c929002e0335f4001408001bb0172dc801208520190000b0800a10932c00060804799009f30806008383d50000f08030080010108001af0d6b31001808007cf2fc9a0800c022a58007202058c00240801b7310da5480b00801e4f0210d4811813f68c00e608140330010408040080063d082ec0804241d44400ae3447600276,
  0x8007f709ee5880403b7f7800183986e8002a10f02c008408063ef0031bc80b6080a9a30004c0818c04265803fa13e6b4004208ebd5f000030802c08028d9025168801808001df1c6f5880120801a210284ec80400806ae700570c80060670980072129bc40086332c4800c0080056517d8d880460dd0f400aacc7d38006423a1e0002011a56000a0080100300f7e0808008001191ff5e0801c08013ff001c688048080007f6e6568800e0806ff100f74c80066ed2f0004006b370001eb1138c00500810f69000fec80b40801d7b00976c807607c8c0002608499070000648190081f5e90005dc821006ab54037a0863f610000408016080004309b94c80180804bbf0010bc808a98ca30003e02ef0c00220801ab100183080140a1458000c0810d2d000f508036089efe70000ac80240801cb7001054805208136c70021a8800208030a9000a1c80546a807c022c,
  0x24782c00160800b230075c082ea080f5b10021f483d00800de702676c80383b27fc003a080059f689268803e08077f3006e8c801208021850601188034add3600008c38f9000064cafec0004080036d007a7c800204a678001c0c1e00004a0800223b5dad4806a05e1e8008608bbc401960801bd70053a08018080064117a3f080600800503003f30800c0807f4b0055c8804a0800923012f1480040a4f69700000c801405389400060800b291f65c8813e0800bcb1908dc80d008029d70011948096183e40005008010fd0220608082080006b079af480b608001b700a9d0837008018670f7e3080a20800fe91a4f84803805b9dc0030351a6c002a08017ff01af688076040764007e8d990000b0081090d0003208016047fac001a0809a4f00044080dc020358003612ad4c001a080016108001a50108c900b8080bb6d004e78818808040b700204880420801159220844800c080144d002714808a,
  0x80724301bcdc802858701c001a08237890002d880460844c2f000054805a044b080006080035b00825c818e049c10004c0817d710005888014080281f002db080480801b5500122080180804409034090802808069b50013208024080016703121880080698f80022080b44900402c8092080021d008ae0804c0828ccf00037880c6d25124004e080010f01b120821e080068301cd8c8076052d28030c0800d3d311be08048098550006e0804a8900650c808e08000b508003ad0334f9001402f41000760afac4005c0802ab900d9cc809608001854fade0804616872c000803448400a833d844001e080c8930098f88048080281b00b7f8804608085e10015fc806608035bd000ab08032081c1d100014c8012164638000c0fa6300046080285b00b76c80140815b1d0008e4805808017b300123c80740800935165604805272ab0000cc01d59800d8080db31000bb88014185650008a01c1840048,
  0x801337000bdc803608002e701818080ce08008050e3cb48454cca98c006601dc10003008004812beab080066024b4000c02bb9c0012414168002008003730150b8805408001eb01a120806439d038002c08001510182c0805408005e7542f788028080177b0128888002080975d0017bc80188aafc4001e07cf78005a08000e308002ef01234d020e0810a03000468824008003a1376f688332080035b00b86c8028035a240002080b2150018b080b4019a7800180805fbd001df8803c080010f021ec08064080119b0ca09880548f3430002003c9b00004047a7800180800d8507b0a8805a0816abd0007d4800c080071f7ab50c801e080049d5192d08080850910002408091030052888082080026504358480081bef3c002ab78de000040800727011ad8800e080021d055d6c800a08005c905347880380801d9500cef8807208180c058e086b3ef00006880582d6bb800da9ab10400fc,
  0x818151001330804c203358002408089db0017d08008023d400006049b7c005e02d198002408039250028b0803c08001cf05563881a64310d4025008010a500b15480ba5790d8019406ed1001320802b13003fdc80a06a1f0400ea3956880002081110b00055c802808744bb000144800608018371fe258801416da5000ee0442bc00240802267006c54807e0c16b0000c0801237176868802008032150056c88018086661700017880b45ca86000660801b05002864802a1000017aadd00806c081218010e1a8d6c03880392ac00ba0b038800480b16180014080febd000430800a0804c79000d44801a047578002408044f9000440808a080385300bfec812a1bbfe800800800e9b0301e8807e05faf4007c080011908004a90113f5001a32f7500010080006708000a31c7af100c2432814003608013932240e080700847a370003c0802c080329f0164a880be,
  0x26e30007874cc0002dc080068530cdb8807e0801ca300433c808e026610000c080004308003470c751940200800823063a788018080092500dc58809a4b1f44002403480c000e080637d0002b0800a0806b2301380c80620800049072c68809a2723f4003c0ee3bc006c080002b080016f0665ad000608012b3031c988006019b9c001208683db0000488020084df510000f880a09ec8f800120801ab90037a4801e36ac9800249ad610002c43e5a801322ab35c03c0d239640402126e9000100800f0b21a110807808000fb00ff00800c2533c80002080f3c1000f2c800a158fd0004e0800977072ffc801e040b48001442d73000524857fc001a080026b00ed588034081c80b0000908012080018522bdd48012b057280038080009d290008802208000e3015f24801e08043b50010f8800c080025700dd40800208037a90088fc801c08023c50023dc815e080038f008048800c,
  0x8010bb01029880520800047035964802a0ea72000600212a0003067a940000c0f8d18000c08005f30028b08006080105100587480320801da7003fe080ae0809bcb00037c81d4488e24033c09698bb00001c801008023dd093804801205cca0004e08066b5001be48036416778001e0800443004b24802c085024000408008bd00a7c480063d70d0000c08003d100fbb8807202319c000e08003b3ac994880cc080026b006700800a080018d03054c800c08002930097ec804208000e903183080960801df9117dbc80da40d650009a080f1d500039c8006915090005c0818041001298809602739400120800c736c984880100602b80012047ba40026080a42300485880340827f2b0000908006021dec002a0813381000ff0801e08000c1a8f0fc800831cb8c005a3bdb50002208006b93067ec80c6c40e000386081167d0001fc80de1670c8001c08050710003008008,
  0x806b2d001fa48008160e140046080705700351080380809de7006c40806c040d48009409f24001da07727403c0081505f0003e4804abb61c800547541b0001237ae4c0012083b70d000088801821f328000c08042c50442c0804c061e18000c17c130007a1269dc003a080025f37885880b410fd4000d83b09d000e609ad9c0070082521d0000b4805c0800aed008ac4800a350fb8009208034d300446c8016080becf0009d880e608108b300010480940800de500c3e480560801357002b78805808002cf63c85880c808002a5039cc88190154d2802f00a6438000a0a4008500000c80a40326d4006a08021490032888068083b2330001d8817449f700005408009f70dda9880600805f27003868802808067c101993880020801d7d00a72c80245df26c004c084327300015c80240803c0d0004748008080078d08009490020b50048080a5a9006a7c805e08003cb013d408074,
  0x99e26c002a080169703a700803c080483d000c58801c082405f000210803c080002b1042c8800e2c4a54002a2b6d7800240805675032e608028080083f20b8908044088782100003881243e760000c60801c8b1a2a04803e08015970101f8803c081920100028080488a7e7001b608120f500058c801e0433780016080830b00291c80241d451c00920fab1000760802ba508841c80fc08000c703e4e4802c080051b1921f480f418137403840800115018714802a7e549000621a5e2c006008001a3055cc4802e0820f750005d080147db16800420800a31428d1c80305b7a7400e8080011b07fbfc803208019490018108028d8f540008c08007cf037ca88004080052f007f2080080809f770032908066081321f00016c80e208000132c880080900801ec501ab20801a3149bc005a08062fb000668808439aff000460800a3992b08c8032081cbaf00040080ca0802d1f041724801e3f15f00132,
  0x80bb4b0050988046c3122400060813e37000960802c0802ba30117e880cc025db0010e02d29c0016d452d8001e0806f2f002cc480a80e8f1400780806dc1016e84809c0c37a4002c080219700db2c802a669428004008092c5003dc88038a2ef1801b60826db500005c8070366b04003c4c962c0156080356500f0a8801e616d1c018e245ef002b209f3b07000014801808025ab0006d4806c0802fed00103c804e09a588009a04af7c0018080010d08001fd149cad0084080157d00111c80549305dc00f0b591dc000eaf7348000a080223100beec809c0800ad9062f648014080059500b22480060800fb30020a880820800dfd6aaf7c801e08002dd006018806608000a3bbb744803815bbf4004c08029d50088bc801480de54001c080d5350040bc804e0821d55000078801e0802ce90aa514811c22960c0130058c74003612ea480294080003508000d31014010056,
  0x8000a7080028d084fc9031c0413a0000608003fd00462c8024080881b00021c801e080002bcbecb0804a1ca20c000608010930172f0808202edc4001e08000bf01e0f0800c0802f5700f8b880483d6f98000e1f7464005408008c3001e34807e08002590093b8807008000c7011e68800204b89c00704d9c04001408156d700331c803c09bf9c0022080004908000c50d2ba101400811fed00052080643f5d7801bc36546001820250540048080e72f00080c808a0800d2b0114088088cb9718001a02a22400be080c51b0019c880a20800be101bffc8020080a9df00937c835a080012502d2c080580807a2d0002d080020bd72400340f4c8c0008080397d030f64804c0d937400020844c170004d88054080008b25e550800642fe1400ae091778001c188f10002408048cd0004c8804a162b5c00c40801517003a14801e0805fd500ff90807416ef9800f608043f900373c8162,
  0x801df5001c84803001d1c40088080116300399c803801ce44001c08002ab02012480380ed37c001e083a3670004d0803a08009c70043a4806208052db00aac880120849eaf0000d4800a0803b590022e0802a0926b4700003c8026080018d0e6d408006080174103fb548028085695300006c80740e9fd4004e0563e0014e08026d50011ac807e06b9e8005a080871f0003b4852e080033b0187c8822208001eb6015e480720805e390142b08038080026b1a6da0801e081d40100134c801e0c05a8000c080a387002890800602738c0054464bc400120800be10bbc88805408062510005b0808a08001d30732ac802a082fbd5000568800408023bf01dd60805008000ef471b008064080c07f000888800c08302110001e08078080385f01a310803c080014b00ddb880a2069dbc0056082c7e3000608801820436800962b462400a808020650169f480d0082d33100051c805c01f70c006c08b0b5b00001c80ba0805aa30012088210,
  0x8000fb080025f0fd345028e0815fcb001da080f608d51c051c080017f0294fc802609067e100005080040800fef00b448805a02ba7c0024cda7e4000e02f1100058080f20f0004e08002ad7f44002e500a0000807ed700005a02a8540018080069d00394c804e080017b7bef80805a0b3024008a0327b800180801c090098788076107f340044c32734008e22c24800200709880088080285b008bf8803608000a323673c802a065f8800380802c9f0006b8803007d648000a086425b00009c84261abd280258080055d017ef8804e03324c00020801343002288802a0801cb500280c804602434800240802881000e4080380800989001ed080060800823002a94803c36fefc00a209ca0c3000008800a1de794001a9c64c000402b65c000120800281032334800208005cb009cc8805a08003ad05182c804e080051500ab68803601bfdc0024,
  0x3eab800fa03885c001e0800aed002da880320442e4002e09c5b8010e6863ac0140040b64002808001f301728c8050ae40fc0012302c18005401a20000f008013190ad6e08046080475102a2ac802a08005b308006bb005ac100680845c0b00013080040800ac1cde7f8806c080006103f39080080800f43070b80800a0c34bc000e081bb59000770831648270c01e0080055d1e633c803e0802add005dc8804676179c017a08054d1002658822208000b50305f4802a0800fe945c6308002080097701ef2c801617172000609ff420000e14170400247aa56c004898f53401060e2320001a0800469014adc800409677cd00000c8032045940006a0806c19000a148026b1826000180801ca3002c508048080010d0105a080e40802d07000928802408016e1001b108010080420702db1080d80801ddb04e48080860214fc00760787c8003e0b4c5c0028,
  0x80013d1781bc804e62924000f40800fd100de18803e0809b9300022c82800802773049f8c81f8080069d00473480b4080035bab71dc80201a979400900804ce100079c8022b5236000383d52900006aa6a0400304dc44400e208001910597c080380cb390006408004b12b83d8807a06b4d4003008002e7080065b0081c50018080018d009914809413dd0c00600805fa1004fd480480808fb30031748108080009708001a5205585001a0800c83004ee8803c284dd000166516e401ce080015d1e7248818c0804efb0008708078a61580000e08016b5004444804c080396b0005dc807a0800115080041b017649001c0800d214471e080bc0800e1d2d93c88028080050326665880326d4a2c010eba6b68000c3974c000720807a93011ca480ee0eb380006e0e246c00a60857857000048800c08002c51ed5c0800e6d936c001e03ea98004c0802c87011fd0804408013af0082e8800c0801bef086ab08234,
  0xf5e6c0010080246b11196c807258ca8800e451a53004b006c870002a08062d5009dd480360943969000030801a3895ac0030227e6c0042080074b01a468803c080179f0025c0805e04d1e4003e236c6800f608015bb0eceb4801e3cc9e0000a08011592f54f48012702648002002c998004019cb18001a081995500080c802208696bb000030804201fcd4001409cf7c000a0d4df000020801b9d002d7c8078082e895000aac810e1c77e001aa0883cbd00010c853e08005cf0883b0803e02914c000608070cf010508800a0804e3502805c80067d64d800240826ffb0001e0809008033ad08b440802c5b9888002808096e500ba48800c113a00003c03cac800089355b8004c07ec60004e0802da100b3ac804e0801b4f000ac8809009efa01000018800e0aaabc002208002830f580880080611480018978d280006,
  0x1848a802a008002f501cff880140800241009e5080460800b5d004c448008147a3c00300800a1f4dd5148004081708700273c80060d52a0003608056b10038c4800e080181300aec8809640c8f4001e92a470001e8b6f840018080135d00c0f4801008005db39e334801402fa64000a080570500088880360626f400082ce0fc00280800fef4d94b480180648cc01fa04bed8003c36484000e4083d56100005882d00fdb98023a173944004c758d3c001a083befd0004d880409f8838004e02418c005003496c000c080031d00991c8004081737500267c80a20800a75864138804e08045610005ac801a0a7cc8002808029ed020088810e022f14002c080260b0ce674808208029870deae080180273f0019a03cf2c005868b974005a0b0ec8013e08151c00740996dc0004082890d0001ec80142a9df40024,
  0x4b33a00060186d60007c08026ad0012d880080a4858001833c08800040800083063c60804a08608b30001dc804c0a74fc001a025fc0008a0809f95000574800c080446f0163cc806406c48c002c1259b4000a589560002c080b0cb004dc8800c0807621000d90803c0801877009688804e080079f07bcd4811e08004930038a0812e080040f17bb6485020ec340001a71d3140046080003d080006503cd8100060801bbf0101c480789b9e8c004e084ea7b0000488008087085b0000288004034ef000080800cbb261dc080c4080413f0075d88006081e83b0000cc802630802000342afd68001a646694000c15f8fc002408142250000ec8054081280b0026bc800608013870067908016080089b038acc8078080033b1b44dc803e0ab9b1f0000088006551f7400a208004cd015c98803603493c01180802507020d6c811608cb02900008081540808699006cd8830e0f905c00b2,
  0x6d31b4005262ca0000080fc8b0000601ecc4000a080c95f000150800e645f5c002808098e300cad4803e08023590085e8802a05d2cc00a60bdf4800500800d4f0291688132080b3930071bc838a080010112133084e48317c800060800f950066cc80320a67e0500000880280ac998000e1bc94c001602b1a0005408ae1bd00001880245c4150003008007f711e8308006080090701f68c800e08048e502e1388016081832500108c8014080650b002b64801208002dd01b6d0801008c670003608004ff07269c8014084ac5300020c807eaab3c0002a08050d500076c807072c8ac0030082a8e700021c801e0654f0002616172c00069cbe7800940a845000f8081cfa3000280816c0802c350609d88120080074b003bb884f80fc94800ba5e2a2c0012a4e6e0001a0800517007c548064092a3c004a0722f000160a97040002,
  0x817a370000d880020bc42d7000004805e0800067035b08804a0539840006040918006a0800cb30e520c80380800d2181c4dc802a44c36002e209a0c4050a08003a900624880040800665007500801236a1940026adbab00004080937300c4f88008156dd800102e3458000c08005fb007440800801d9b000b4026fc8004208003ad15f65c802203ae00000c95170800120858acb0000fc801ad90f10009c0f83680064080260b041cd0803c08311b300016880081161280010109ea8007e081ab13000474802a14fc88003c0802113070fe08038277b70000c0800ddb10b9b8800a0ed60c00dea5a1580354026be002a204d26400220803cd1017988801e2cc7e4006e5f8a8000521a1cfc00182f855400380802b7b00a91c802208003730049688014180000d74b45080160800067064e2480500802a9700143c8030,
  0x88e15d000088803a080026900ea9c801809ff66300000c80320802867002f00803a05298c00142861ec005811c84400320861bc100005080120813f8700254c803403d284006608026c30015a8808a297084002a0802681001dd0802a107e14000e28aae0000408009f704b55880086602d800040801763017a008012af04f400140a84ac00300806965007cc48036798208000406e9a0003e080002f08003a10638bd001201ebc000880434100152b8aa1c00a62175c004ac05c1f80060065a68001c0878b4700015080b608000ef080011508b7cd00041251cc001a0806e9f00a7f8801208006d3006bd4802a0800859007670807032ac9000620801aa70066948022080040f02c59880244d8aa0004e0801a870058448036052428000c0802bbd008b80804a049d5c000a0772f800f20d09940028080015b00f4ec803e0800ce50018f88028,
  0x80474d000854802e08006b904bdc880325285a40018093d040012080135d01aae08048045130001603653400061dbcf8000808000d3011608800c0f72b00016050a54000c70d8140096080002b05dd80801408023b107ee1880a002c1d8011c1d036000105b764000620805dad014134801e09304210000408016dc059c01ca037600011e26d4a4025e0803b5f003cd8806008001f309bd4881b012be68001a2aba4400180c3d8f90000048010b4da7c004a15ba10008a080ae4900094c801c080039702e14c800208007f7545380801e4a557400184636cc003c0fe56c008808003d10a7a6c80a838eb0c0092080275f00bc18807c0803871041ee0805408000c704d77880240800815005bb0804a416d2c001c030f84002c086a15900003480183b3cbc0004080d577000354803e8533e802102e3ca80618,
  0x80056504dcac8014080413f008074803408021c1068b44803605c9a0007e024384007e080040900cbe8803e035dac00a808003dfa5f5b48040080a4d5002694814408029d70008c4801a0800e6b01372080820441b4001e2281e000720803775000a44807a6d8f0800280800185074fb8844c08004c102dfa080120999640022b3ba880012080003d080009d099265007a080028101d120800a08001b702bf74800608522c10000c0804208027a700270c81da024ac80024a236c000362459ac00fe023a3800466d1cac0006080079f008940801408011810b3288800a08005a701023c800e02151801ea0804735005ed4804408001b15543bc802805d714003008b5cc001a05a23801840805deb0062a08030080267b01fa40802604014400069b71a80040080038f025998806e05087c01421d8c3806bc0800527028450801c287bf8001e0902640014,
  0x8023f301419480160807d9f0089288042080366b005f64810e946998018e0802089014e6c82221320e8002852810800540803c9700a6508014205f2800040800cf701a160801ecc4e0c012e0c3248001e3b0f2c00782c5714005e08016cf018ae0803c08002a100b7d8801a0966c400280803745046d4c80860d91d8005a01ae34001002253c006c0894385000054809c0c59ac00b608035170012e880184b9bd805140800713112ef08018a7e140006601a784002006940c00064ae448007e0d0f9c002e080006b0825f0801e08008bf1c8e64801ea8b7180054080079d5bfb90802c0800b8d005f38802e0814c1d00345c8042aa34a800021d9e24002a08006c516d9e0803008418c700004081b60d064c024c2746f40006081a34b000590808a080550701519c80160800755005a30802c08003e55145f880464c113c0018,
  0x2c9e6001f80802f75001910808e08013450057cc8032080173300afd080282f2260002c0809c23001ad8804c0800f4701a1f0804e080233500abe480de0282d800500a920800041d7510003c080188f000b28809808019330059388102c41aec000a08054910003f0800c0804cfd0008e8804e080877f001a4c805410db74002a080166d0cedc080262322a4002808000a708000ef0233650026080008333f56880ac432f00006e12a6f400a272dea0049251cb84002e0800191010fe0802a08003b9008604805a080045d014ef8803c080005908000671df8e1006c0806f0d002c8880120bd834000c0800277008a8480080802eeb03156481bc080064d12a2bc807808012b90082048016af73e8001a096b5400283cd32c001e0f09d8004e083537b0000e4801e10f7d000240800ddb0de7f8804e080628d00044480b627034001621b4d6c00a2080cab50002a8802810fc98007a,
  0x80001d142a1080022f48e4003c08002e300546480120280d0003008342770003708018080064d038da080220ed3fc0078080179f00e82c804a0801bf71411b8806c0806ae10010408082080080f0033cc804e31266000202522e000520800af1b31e0480241d72c4000eaf3b680012080011528a924803c115ea4008a057158000c078550001e26c4ec0030230f84002a4d8fa0005a9075a40120080079f002b1c813c08112a9002bec812804bb54006c089a75d00002c817e080ce2100069080500808159000370808e03aefc001a5801e001a808011832623b080060801e07118d1c800c080064d10ef3c800214a8a8006c08b5afb00005080400808ac1000ed0809e0800ec30a9084808808009d9031b9c804808a991500003c800caa14d4009208007eb008dc880040259b000201cbe30005a3d158401f2089ad6f000068823203fc0c004a,
  0x812cdf00171c803c04d484007a3c56e0000408169d30003a880380803f410005c880460800727004b3c801408000c708001192c540d000a0810339001860806e029fcc006c080061700b1d4804c08009c7015e04801e080043f007ea88014080abaf00025080600800a670084d08096069c94003608007795d75e880d25c7a7c0300080098f3d406c804c0806191006204852410bde400360b2fa8000c0fe5100016c6a92c004e0800d03699a388012367104000c08500930000b48066080010f2becc080840e07d80008028af800280627180050080005908000c70937a9001c080002507cb00804a08001bb008464801e100ed0000a08017b301d8ec804e08019cf019f80804e08037ab01359c8014080365902065c80540800de5059d5c804208008a50437b0814aa76b2400a08468040018020d24004208003c708005ad0062e90156080107b05ec7483540a76f3d00000c837e08004a308a198800c0800e571e2b208048,
  0x820ce30000ec805208ca06d000060813e08007db001df481e070d10c0368080df4b001e4c80040806faf011dfc81640c46540042100000d684ac08040080003b080031303d5c1002c7caf980036048ba400100803ff10017648086080059500ee1080580389a0000c7b48d80006137a6c007a028ac8005a08001011e8a34805a080399500ece080ca0800ddb110ed481281975f4002a08038d700fb6880e4080959b011320824659af4c008e4c621800300f5c58001e305a84004803a35c008a080873500a0c881220804c4b000c1c8012080042d075a9080040800185033bb8801408002c504dae08064aa6da80002a1c48c00303caebc00240804a3900da6c8010080046301a124800e02513000467d838c02543924ec02022fe7b80096080c59f001ecc80966659a0007ecab21c006208000c108000e39e5f6100120801ac9005f3c804e0800527006160800a,
  0x8e1280029008005cf0607a083ac08534bb0000d8817408010af0f6ea0801408f96d3000028800c05966000640653b8000c0801aad000c00800682a9c4000e0aa5bff00000880460f420c001402314c005812a3bc00200a0f9c00180804f91002c0c802e08005170458b8803c08007270102908026898174005808000e36dac048068862bc4003008008dbcfcafc8082080002508000ad72de0100080804fa5000eb0800408009230087d8803815ec08001c080022d019ec083d41a6338038a01e3f400182133ac002229a0f000120802a8909513c806e08002838daa9080480804dfb006380803c0fae98002a080206900149c80c4198e1c0044081cf9900069480100b8b840090050574003c080ae4d003f54800608001a32896e080ce55abf4000a0802c17021b1080200779f0003c082763b0007e88028029028000c08010211dc970800e08016330012bc8018,
  0x80010d04ecf08008080058f00ce80802208012af0053f4803e0800b290029c0801e08022e50109e4810c08002810d2edc807a05aab8009c0800017c22cc0801e095dbc00542a1bd40078068a5c003c0929d0300001c801089af6c0012080c8810005d0800625659c0024089544004e119340012808000e5a4ea3083b20827cf500030c8018228dd400740800af33429d480460802d490050288096080e75300029480304df1b40056320290001c080531d00478880c6080017f01cb9c808c08004070fcb8480b8080115f204ef4804e08002ef6ac8d880a81e0258002008793370000e88042579a3c000c4e2e9c00a83be9b4003c0802881017c84800617ca5800cc9872500028af9620006608070bb0013ec8008231b2c00040800269009c8480aa081a5df0011d8800c02de9000280898ebb0000c0804e08091bd0050c4808423b314000e08009250641008040,
  0x80035b22cd7080d2037cec0032086558500005881900690480030080028d00b0b8814a4dccf400da08000bf3e0a408028080bd9d0027f0807405a3f800ae080763d00d24c8052080074f01114880020800cb5001bd48106082537b0001088086086234d00027481440358dc002a10c310007c09e658003e08292c300035c801808001b728e5bc80f408012730a64ac81286c53bc000431a9c4009c0a1db9b00000c80905d6e64003208223c300043080b808398570001808056080124104cd0c8130082218f000084803ccc0a8c000c21d9d4001208009f5375fc0804808011a7001c5080080975325000020801c0801bd10ae5888066080899b0039cc810ea4d9000122148a24000c08070ed00052480280805e270035dc807e202128002c0805df100070080821b98f4002615e930008a08000f1341f0c81de08000ad4346a08002080e5570069dc80180819ff7000d94804006d97401ce,
  0x8001391fc5c080081124f000be080ca8d009144800e02af2800dc0b2aa0001249e42c00500801a6b04e19c818651e05002b00b09d005060834ed70001c48010a4d9cc000e19a408001202e82c0006080018d025d3880220802a550017dc800c07a154001e08011f500f660800e07d24c00640d7904003e08001991b544080180803983000bf0804620609400320802bcd0999e080284e29d0008a170d3c001e08001af04e900802008056ff023840802e08000fb08004cd032e75003c080629f00fdd480020ae27a3000008801c0800e2f02d0f082e808006850446a08042140dfc00260803079030410803408fa48006e08098150085fc80dc0800e6b0068c480628f779000840806901000a2880fc0634f001604f4130002cd9220800360fa36401022b0c7800a0080013700f3488036b5095c006e1045c0001c01f668003c,
  0x62c6f4049402516c0082cb36e800200809ded003b688010083ce80032080d8e9004aec80b20816103002be0801e4e270c00ae082161d00022880bc0253f0001608006df0ef5a48014214c040012084a03500011880180ecd2800120f66dc01360801541064f98805c080c0f1001e208006080158f000d0c804008007cf002f04801806ea0c00365cc3e80014033ad0003433aae800080315e8008e0800d550034ec805608005cb012890808a0802d4d0015dc802803282c00fe0800935003a90810e08008691ebdac8228080279500077c84c008038210033cc80020805197000800802e02df0c0002085f3090000a0800a0f387c000e213890001c080230b0238f88030bb8618003c080030504b960801e08001b10113dc8002020c2000284ecab0003e34253c01180804ccd01b4ec805406af7400b40804fdb03c18c801e0800761013d28800c,
  0x81d9b7000204804208000890f3d808006086268700009c801e11e8a800360801b59035b148002031bc8000a08001334f8c24800e08006490e2918810e1ac3bc00a867b4540006080045d0cc4a080104bcc0000800800503112900803a080038f0c0684801e0801a51013dd080180802e03000660807e583464001ecca8a800080801079016dd880220822d690000e480ce0308c800ea340474010608000d3080010d101449037e0750fc000c08001cd049a34802cb63dec001008206e100102c80980925fc001012fa14006608001d31941f0804a0263bc001c694c740186080374900ed48819a085ec8700023c8010080014b08002b30113c5001408001a31359bc802e0318c0009c080006518751880508be458004e08016cf0317d4806008109db0004e48024080048100fbcc8046080064d031e48809e083108b000094802a5414d80054080274d000f808012080b5df00429480060827109000110808e,
  0x72ba84007e0a3758001a19e3a40012cd6ab0000a081b52900089480020fe0f80018080069d00ccf88010d4ae880044080279b002920801c04c7e800125c616c005c03c8fc005808077ad00b82c80320810aff000bc880180800779001f78804e040a240096080bc5d005f00802a10707400d8100d44003c1c8d3c020a0801ba700aeb084e69a625c00940b32ec000608001c9080025107ffb1002a08008690148d4800c,
]

theorem S0 : RSFrame.seg 52065316000000 52065316997302 0x410400000110500114000114100000414410014514514515505145554555155555555554545555515555555555555555555155555155155555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555155545555555555555555545555555555555555155555555555555555555555555555555545555555555155555555555555555555555555555555555555555555555555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555545555555555555555555555545555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065315991808 0x0 D0 8062 = true := by decide +kernel

theorem F : RSFrame.finOK 52065316000000 52065317000000 52065316997302 0x410400000110500114000114100000414410014514514515505145554555155555555554545555515555555555555555555155555155155555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555155545555555555555555545555555555555555155555555555555555555555555555555545555555555155555555555555555555555555555555555555555555555555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555545555555555555555555555545555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065316 * 1000000 ≤ n → n < 52065317 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065316000000 52065315991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065316 <= b) (hhi : b < 52065317) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065316 52065317 RSData.cov b hb hlo hhi
