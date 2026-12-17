-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065417
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:02.07556+00:00
-- url     : https://prove2.me/submissions/c573f1de-2be7-4dfd-b8fa-d7949a7c4a61

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065417. Every even n in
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
  0x324de8006c0802353010be0800a085434000c083c62b0000e4802c2016dc00ba0800641014a68805808013bb04a838800c08cff5500006080320803923005404801008004a3c89934800c0806d0d015aec803c0508ec00b408016bd11c184809608003f502a31880200800d87009568800a08012711a4684800608017d508f9588054294b1000500856d0002e080110b06e85c804808016a90054cc842e08001cd819e1883be08014450118148066080002b3df080809808036e3006610805a0ca90c0018a29214005a08072b30019d8802208072a30002ac801e151e480012022e8400620816d0000a0806b9f010e84800c0812c0100074480140b8c7c008e0800119030420c08a080007f03d6448026080071328a980800c0801993031d08800a03fe1c004a080183525cfc0801808001610800347035051004c0cee9800362c085c000608005fb37f98080689495b0001e0810a40042080b92f000770963c,
  0x5f4e8001008976c90000188038c42548002a0d2d1c0064080f4a3001fbc80f0084ea790002ac8008107e6c002a0800c2f43eed88012080139f2dd9e48028080b3c5003e94805c06b81c001608000b508002f9096ea100060800f7f01f734802c26a69400061c2f50007807c88004000c2e8002f408024f501f60880800800665012f388054080e035007b10801c081c2890002588002084db5d0000ec804c0ae84c005cb1f29c0048c9d504004ebf9fc8006c080032901f1608048080006d038ef0807004c470006021b6d000920554cc001e0809a57007bb080303369b0000a132564007a132de800880804c0f031a8880a8080206902d1088084122a000026080122b000f34800a080038f0112e0803c8c32f80014080de77000100802a0a0eec02d408004bd01d28c83800dbfc402ce080011b0de3d8800e0818365000094802408916430000c48006,
  0x100001319e678827e0800b150543648462080349d0011a8802a233e84005825b0fc001208002d7b0a3f0801e08003293ad1cc802a080229d000b40808a082aa2d0000cc803e021bb000b4080122300fed88004085ecff0000c080140b36980088080172700c378803008007bb002e0880720d1bbc005623a9c8008e0341ac000e01cc6000360b9f84001805c6bc001c5c493c0048080a5d3000a2c805a080094f065a4880240cd680008c179ee8000a01cd94000602b78800360800dfd023214804803bcf4001e089f3370000f08030364b30007e441564000608017c902e15880480812f490005b8823a08071c9000594836608049df0010f8835a0880a9100003c800c234294003e080062b013db0801008011c511eef0803e0903fa900003480c60b0c48001205f944006aa6749000082b12a0000608001e7039f8c8006083108b0007288090,
  0x8018670403c88080131cd80132026aec01e60800a1f0d6be882580802359014728833c080094d02ab60812c787df8001676ebc4001831edbc0014082a0b5000094801808004ff1427bc8006084146d000058803408002ab164d608018080592100cff0802c0820f690006288046033864001e080021d145bf0802c080018518bc38802e61caac000c086c53f0000b480483a107c0014025784002816628400428133d800ea0c348c00b002d454034e12a67803580816547000e88801e080006d08000d319689d00189cbba4001a08008ad32048880840429d001f0a7dcf00014250438001808000b3080015b017489001201a6440028080041b00ad34800c9d4dcc00440800175009934801e08002d7037b68807c080727f01623080301df7f0009c080091d034d8880240a8bd000c202f9e40054d11ac400ac26cd3c007834a8440042,
  0x8025d901872c804402b544005acb1f58000a10707c001865f1fc007e131178001a242e34001e17e0b8002408021f1034df0803a09a554000e0677c000305d4120005408000970500188022082cd130000e480020a541000160806f3d000b1c809247c420006a080e6e9001adc840a024d58019202fbfc03600ad7ec00106ab33c004a0802485007fa0802e080a69100a1f480500801ca303fb248054082d2400280801231008244801805e8b400240e2d1c0006080007f080016101f9c90014080001f088900800434e2b80024846750001408056150060b8808a04328c006402fbbc0038080080f022034800a172c98009c080096b00c5d0800e033d7c009c08008e90062d48016080017f60f21080660806a870003b48108080138711184c8048080023312573c80d202b3e00048059e50000808014a102e7c08004,
  0x800c0b0028f08036080594b00e2e4801201fc6000580b4c300212046424018402670c0132080044f007e60803008000c76017408008042ef001023f8d2c010e04d1d00156021dcc0012096c40000c083dbcd00011880120801fa5001684801608352df000528802a0800e35060abc805cba0574003c08007511536c4801e0806bbd0072e880b4147970002401b2d8002808001a30e3c888008080135d002588806a16c20c00320807577018190801008003c71495b080180801c550303008008029d70000a09e76c004208001bb08002bd0575e9002c080f653000400801002f160003c08024af0a43288056024b5c002206fca8000e0802a6d000b9c80fc0a829c03b208020fb008700800c139c38001e0803c5301d25c803e082f6090001308022080041b055b9c807809e2a9700000c807403f454026808017b9001a04812004a2740072023760004e,
  0x801d69028894800c0803c970032cc8006c77338003c080000d111700802a098aac040265f758005208000c508000f10212dd002a08011e72686b080323adb5400120800d0f004da8800c080028d040af08070db9e70003803aac000480d8c10004c09b20e300001880323c1cf400040528cc002608067bd0053208028080c9af001d10805408127c9000978804a080008b2c2cf48048036e8400960822553000578805801ffc8006e080078d1370b4802a08024cb003ef8804e2758c401a808038d700c5dc84441353240114310fec001401b0bc003c12677c003008026ad001e1c801006438c00620935e0f0000388012080227300af3c80520801f0d003d508050080179b004570802a08004e100a50480300813f870003bc80a6034dd002220800c5b02b88480120886cc900004880085c96a800300f92d80004080029301c7d080240812211000408800612aa640056,
  0x8e6834000c08022ed0027bc819e085b0b500009881c67692fc005046de240336a96e40025e080019175f92c800a06bc1000129ff8f400540801d9f1286648012080009d080046903750100020800d3f3325e480160a32900072019af4003601ae80001e081d81f000a448012048c60006808020ef000c108060080110b009650801e0800e7d03f73c80de01da58012a082c7b90001a4823c0e5724000c3c5e34006a080038b079fe0806808001df096e3080f60806c35000e9c80761318f8028e0808717001e0c807408007b5058054805a145d8000040803e33002ef8808a08010fd4e8d9c8072091f80006c08013ff2e83d8801a08010c9202f54808809ca5c005a01d1300008a1b9a00034080146f01e2b8802608012230088dc801e080563f01cb7080160808891000d448030b750640024c1a10c00482578bc01982b277402ac13e4d40014,
  0x238104001401a4bc00420805c510122f080ee15621c007e080531d00de78823a08003df56919c83f6080016f080042500aea900b4344f70003e0816dc000a080011900d020807a08003f5170234801c296274000208020c5012910801208000e51de804800c080146f002aec8012080bb3d00131080122f800c00d21c314800048cc400007405ad1802bc0806fcb000f6082cc08047cb022fb880120ba992100000480061280a8002e21ec940024080028100bff480266fe13800ac08001010168f083c2083675500016480b208007135688a8800808017e9052b38800c42b080001e0800d4f04453480520800acf4ccce0801e0827dc002a3738f0001883fee0003c04195800060558cc00441a6914000a0825165000540800c082be730001c8802c080014b053f90806012779000b403a118003026b078003c6de850004605e674008c,
  0x1093fc03e80265d4022408057c500b18c832a080008902bf40800a080541300906c801a0802fe70011788040209e980014231d7000640807a65000468801a080b5e700065c80424d693000040803eb900970880120804b43000ad48012080226705fa00808008819d10001008066080006113676c80340e2314007a08007eb0074f880ba081ee8900139c80360809ba10002c88042077ccc007008003b9022adc807e0800b990d0ba88114080c9cb000990850033ab7000180802a2f00394080160fc42c0030080303704eaec8038084464b0000f4801c0881a4f00002480600809829000e04806807d984017e08001c9061380802612da3c001013989c0050086cc0d0000c4800a3aa6a00024a41e5800920803c43041b048016086b18f0001088060080014b080022d071ad900c008105050008e880080249e8004c1eed60000808076210017f0801208005e7010acc806602e8a0003c8389880016,
  0x8000c708001eb0fc5d1001e072b6400300806965000c848084081912d00012c802c08045ad00052c803a08004eb288d80800c6cb86800060800b2d006a2c8014080592100148c80d2825410007c080074f016308800608024c5005ab480a808008f5002994803603de3000420b23bc001e080e23d006690800c2b351800444e041000522ffbd40200080892d0033c481240802e1900351c829408001b105c85c8072080058f1490e880380802ea5027208805a092074002494541c002a03390800c40802f41018d5083440803f3d017a8880900a5f58002809abdb100001880060800eb1001ee4800608008ad01e960801808130b7003030801447fe18002208078dd00032480061db9980008080dd89001678801e084f66f00005c8030075314006c01984c000a083d457000120800e0837ddd000044807e08032e9001fe880340565e001020802fcf0036b4801e0809c9d0002a080140629780066,
  0x8003cb02728880022ad334008a05d58000063d939c003a28590000320b40d4000c0806449001844801e0808dcb0079d8800a0800b470a70f480060224e8000c080ca9f0067b0809837afe0002e08630b300012c80cc8a768c007208000658b31888014084ecf70002e0803408000bf016c38836e1975f4035808016750097148024080d2fd0033cc800c080109d00d314800c085ae350001ec801802c76c00380fb13400941bba24009608002a5023e80801a080415900f2b4802a0807c49000c0880280816e9b0007f8802001ee08003a0807f3d000b04815c0800199042354810e0800949002520800e08022a3032df4800c4e7cdc00220800ffb001d588032574b5c0052082368d0001e0802a080103d01fa1c80387d4d4c04da080022305700882ca0dba0c001e08a2767000038806008003fb02c7b8801c080036d57f420802a0800347021ad4800804f16c0070080025f00fb7c8096,
  0xf1098015215ddfc002e449ef8003202ce54000605be98001801a938003608019490047ec83700809da900da64800819693c00a0080003b06c08480080807d45003bcc807e0802923011d1080f00800347006a7081da38fa14000a0adb08000608007d30021b480365493f0001e054ffc000eaded38001c08001851f6800819408001cd1e5eb8807e383efc007208002650079e8823408000b50163708016226e9c001e080011508001f701b199001e080c101002c4c80260804121000da08004080009508000c12e5079000601f95c002a15a8d8007802dbb80036d590cc001a08005a7004cb8808e080141b000d14800c2772540018080a58b001a4c8098303b44001608008f900dc988060080020b015eb880a4080031302032080ca01e09c00da080286702c848808a050bf401ea084cacb0000f081020802b4f000684835611960001744ff2580040,
  0x5609a00008701a50007249a6d4001003819c001a08006d31084a8808801eac80002081c61300188c804808208210001dc80582b65cc027e080a187003ef8811a02110c03cc08086a700038c801803964c0070087027100003c808c0331e401bc08058ab007bf4801e08404770000e08004534318005a080005319f0bc806608026290f9948800c036840008a270f240008080434f00375480280802c090009e480020d4af80016082410f000144801a08001df043298802a030994008e100001dc8ed2880020800fd324e894802808001e703ee7480cc18be5c00240808a0b00e9f4803008030ef00114c800cb3ba9400500802b7b00541c8028080006b14598c833c110c6401b60801b83021c788084080169f015c308074080092b0171e880de167704003a0803f3700b328809263a2bc0024080b17f00238c80701cf89c00aa08002232b3ee8802e94a8bc0132,
  0x80d4e700263480300823ec10007748230081a02d0020748246085ac00234050f48006008004c70039f880de0801af30073048006080026b08002ab00a271001e08575b900023c800a2a4f80003c0228d8000604a36400303ea414000c080146b0123848026080036d08004eb009de9006a08004c105dc5480600804205003bac80180876d29000054800e355d9800a609a576900000c80248a34a400360800107080023901b109003608009f7005d6c80320824715000c68801c08000fb080014b02e9510048080042500fe408014517b68003409a4d0000608003cb08006d300558d00300818199000144802c099633100001c80100801549005bbc800c3ee37402c014dbd4054a080022d03ed608020082c09b0000a081907a724000fc0686b80012099084000208bfa00078085c3e70001d080461602fc001e021ac8001a13efdc001e0dc6e80028bf9418005c08008dd02a0d0800408002f51635488024,
  0xa3592000420814ce700019c803008039e50024c4826808031f70047c4806608002ef391f20800e08000e50321dc804e08001bb044c18802e12bb7400ec100002f275f44816608003a10091f8815e14b04c000a29f5380020085c861000128805a08032ed005f24801804b5540010b7309c0006cfcb280018080badd000138808609a66c00340365c4006c66564c00380417dc00240810279002c9c804e0d7648038a79a4ec018c080684d0076fc81360801df5005fa081d6037f3c00520c7890000608b4f7100006c8024080060d00504c8044083087100031c80be080080f0034c8801404fa30000602e99400c0021d54001208003a17e3260800a08b933300006c805403c66c009208003b9111b80800c021e08001638226c00240800199009f84805aa0df40002a200000593c7a4801e0846ec10000f0803e1c2b0c008847157c000c,
  0x807a57006594801a08005ad29c170804c7b52c80078080167513b9d880540b37c0004408016330cd538804c08004d55707e08050080015b075b0080220851e390002ac80120803ba503d428800e6b45ec0072176018001008018770015a880360804c0d01c46481380802b990013ec8020081d3cf00011c80120800313005528801808023ad000aa880040818013000c0080780800757004b9080fc594f48021c080075105a1e0850ac3a9ec005008009ad003cdc80120431d80118080bee50001f8800e08d8d6100001c800608022ed123f508024170e88001202ac34002408024a100271c80a208005571be9c8800a0801d990016bc800e0801fe700b9a880580800161011a788032080089f00851c80100a6cec002c0841d0500049480100803fcd00237c804a08005bf0043b8800a080009d87813c801408012972fb78480c60815fc5001180801c9b80c8010e0a5888f00000c8002080175d003f98806608015cd0021a481ea029d780074,
  0x17ab48001009bbf8001a01cba4004e1b8dc80016080089b01c1f48036080044f1498b0809c08000ef080013301d32900ce08029ed003a848604080071f4aec8c802a0801db3005160803082f50000ea0328bc003808003b3062e9480580831ff7000534807435ebdc0058080986b001b3c805a08bbc000122d873c00500803199014cbc800c08152c900275c80241a1fdc003c080fe4b000b3c801e5030080010046338006202826401243815ac00b00bafa400480800b930b965c801c0800ddb001f2c806c080586f000abc81c2099751b00001880480e9fe80188027248014270997401b608018c1007d88803208002931931448028080854f0042e4802a19dd600008081205f000170802a08391c100023c801008032cf075ef4800e0811e5d000100807e08424670001048030080a0b700acf480100c06cc000e080071301c9d8805a1739e400de0801e4f000a2884ea,
  0x2e3f8003e08026810008d480040800e350040a480620802b27000d9080065f1ebc009a0800e57001290801a080006d080010f0455b5002a0643e80126042bcc02f22a45a8007a080161b000f1480587da0e40222080742d0065d080740800337180448817208010930134ac800c0813c010000cc8002030ed80006080b9f9000d0c800c7ebb9c002e02473800a2080044900a5b4808a07bdb0001408070c3009578801008281e1000318804a336fd40010080c040008080bab500013c80961b26a8008e05cde400f0081d1070018e4805001f9ac004e08008210041e0848608057d102e43c803607a6a80210059ac800c0308ac8001c0c5d9000300800377250170801807adc00006b17b3c00bc1f7324006608002e3045dd0801e081abe100044c801c081406f000c0c807808072f5000fe4801e08009eb0070b0801e08790eb000054800c13106400f2,
  0x812f5b0008f4800208002953109c0802801ae50003e087fec015ca2a10c04f8d12d5400285c5014000208007bb005b588010080b729008688803609c06c00e4080032b009a14806c0cee8c00303dd0640014080034701297c800a07b99000de08022bd001fa4802a080042d008d60806e3391940046072a6800800ce978007c41c340002c08001c900fb9881329b17cc004249ca00003a318a5c00020320c80028080be930009d88018046368002608011ef00133c81a40801b2f0099c484200803cc7000a84823202e5900068871c00007c080024100a968801e4f79c4003808199a500212c80040c7fbc005a24c1e0003808011d7001210804e080421900da2c803419824c003608001150753c0800c0800de505fa78800c0fac50003c2830c8007e16a82c0072128538004e08002950a044c8012,
  0xa27d8c001e077dc8004c08002f541ae4080140801e71055658802e08038cf005ba480480660540174080025f009684838008005ad0028dc80a2080d8d700080080e808002812240d0843225860c004a086b4d700003880060902d370000348004b6c1e400141f249c006c0a076c001e01b698000408016d904a22080140809cfd002a88801208224f50001348030080059f03ee04800a080057701662080901dd600003609a63b100000c808cd04164000a2081e80066030e1c000e065380004601e9fc00440224740060080178d14bf2485e0080082703dcbc807ac669580010081436f0005288030137328002c0804d0f000520817a04261c004e08065fb0002b0801870e260001221c71c000a0a98a800120805c3300096c808c19aecc00340800fad001284801838bfd4007e10000c7095ad880680801511266ae880106677b80012,
  0x80480700303480820800ab5b38620800c083fdc90000d88024086233f000240800609993c002616e878003c63e5f0019206175c008a0813ad7000c6883047fd1f00038a0f3c000900803749002fe081ae08dde51000054801a0858163000050801205c794001008000c72c2ca4806808841a900004c80880802519005db480186f6a7400eab6d2b8000c080625f001f508012080014b022ecc80ba094b07300001880020802a9d002bfc800c080ada10012a4800a01bee80044080026b007d0080b813b3f0015c080e25700118881e20800fb300845c81c0080772d0014f480267db798005409b260004208096c019801c154006608005d105aaa08292b6202c00320803c970018c8807008001e70304f88014019e1000122f6d14000a7d2338003650568c001e080015d01a73080120800d870097a480540811ec9000114804a029c900016080a7bf00030c8008,
  0x8029f300cc9080541248a800020801c4b023b7c8004c43dc4002608008716783d0822202b0f4005e601770058850b6e0000608007bb1fd2ec8018080048100510c8056077b58002e05076c000e080e0710025408054126c5800ca08174b50018248062aa534000240803a15002f48800a3d1cdc008a080028d01d730809c0243a801280ced68000a08608710000fc806e14b5c8000408024f70014108020053e30002a28e78400340acc5c004a158d400090091520007008281150000c0802c04a578003c080f281001b708042d131f4002e0813ddd0000f08018189ae0010e08034c9003ce4838a08a05fb0000f080c2080028301004c818079b2140016080076d097680802008000a3080061f0365c1010e0803c6b006d9480a60892a37000108801808050350012d8812e08d9a40042080477d0016a8806c04aef000041231980062,
  0x2504a000120818e8f0004bc800c462ce4001e06e958002401b12000725818d4007408002ef01ef6480940800fb31a7b6481b812a784005a0b25c8b00000880d2085e54300014c809a0801e6d01869080560800a3117478480100800509004d048096248d1800122c8704000ca82c4c000e0bba20007e135e14001c08009a320082c80600800161534c3c80021211780004081b9730004e080060400ec00cc0865d0d0000248116081a98f00013080be9a650c0084505c5c01b6110160031408059b100cb98800a08000970800355050fdd00260803c4300c488805202da1400e6080463d016c888076081d2ff0003cc814008014b70abeec80ea21a8f800160805e5700285c8026080017f030490801e1ffc0400481f346c000408028bb00d4c48042082248003c147de000060610bc00080ede740010196794003208009ad0995808028,
  0x432cf001dc083d6d900035880d60804f0900ffcc804e080020b080071300cb7100020800985018e14802408060ad0014bc80220800223105f00801a08008f50fc5cc80e2849e58001a0801741003a848018080893900429480e2198a2003fc100002fa2b2c88002cdb1c4004658fde8001a0864f5700005c800a0224d0001a08003b30800607007c55004e0304c000160822ac30006b4805a07296000da1a40d400963f5d80013c438198003e03ee5400280800f17007134801208002a109dcc8803606249c0074973ef4024408025f704c5248014507d34000c0d9c4c005826f4840014080078d017e24801008001f3007c5c80120800d873a84208026301024000c0825a29000904835a7b716803069d406c00240586c400460800b2d0165a8803c08014bd066d5080080801f0f00512080100815d63000540801e6ffd5c006c0800b1b0d1b2c80443adb1c0022,
  0x2c100000c08d7cfb00004880140800c078c584081720377f400566a05d000c008333df00023081020c12940022cff438009c080006508000891c317100980800335373700806601f834006619c618000a35040c0018a6d064001e028128002c08010b1003b90803a08a90cf0000b4807207bd0800060833773000474802a080b1f5002ef88030080050b06a7e882a20801d9903b17c80600802b4b006554809a0a02c0002608002871f12f48010080858700813c802408009fd7e536480fe01e770003602306c007e0cb7b8007002a828003c055b90003c0801357177618801e0df854003e0b91a000d058890001347d16e8025c82c0e00008080139d004010804008003f5009c308042420d740072080013904f758801230bff400024447c0009c10d2b80022080094d013c8c80cc080abf1000b94803e0879abf0000508250,
  0x2d960003612e5d40008089fa3900005c8100032acc00020988a00016220b9c0008090ab630000148064087482500003c81880492bc0058c5d654006c08008530081fc801834971c01a6082557900006882e00818b9f000708816a8537bc017eda41c8001a53dc3400406d8d7400146b8b6400281c2e1c001e175d7000cc0913495000018803e083092900017c80120818ffd000538807e089abb500002c80120e0de8006c08037f7027920800c0299a8001e08004072798b4801c08304390000b4814a0ebc8000900802c57009ae080260805db900191c802e08277370005e8802008001b1154bb8803610ae24004e1685b000340b7258022e0800515004d7c80500801565000bb4800608000e579eb008054047218004202459c00be08281ab000918818208097a50010c48148080037100ea3c806608009230724f880ce0503d401ae,
  0x80075101abd0800c14d698003071b8f800722904ac00060855d290000c8801c080316700435080020800f5b013bdc80400868c9b00005480ba082b7e7000078851e0272a4005a080038f18cce8801659c2a401aa080065b003ca881e608077b300098480120801cf30026288024080207d000ed0803221213400600278ec00180804253007e8c801ea17920005208000979d2c54800c16d6ac000208520f90000e08006174bfc00b24c0b90000c0800af31350d8801208017b9003684800e0805383003028803008026150006b8802205b4f40036080019103da5880027d8cb4004e05532800040801a7b0070e0801a90e9740240870cac00ba080990d0003e8818039dc780270459b48029a1d8c5400f40800641006eac80504e64e400043321b40024080240b00924c809c13788c0030080187d038d6c80240801271000ccc801e080179504b1508048,
  0x802a5f000a2c802a08002817c71a88018080080512fdf883ce0846c4037c0867a470001a480260800ec31a2148802a08006fb03c154803a023100001a080edf70066a4801021915c002a08079af002dd8803808888fd0000e8802a0810567002abc802a0d1bc0002a020b5402760800aabc3d400802e080241905f49c800203b9e0001e0803445005b24802a08013ed010f10803008464270003b0800c09fd88001c0800a57022e6080120800c910132cc80143a9c4c001642c6a8001a0804fff00529c80be080043f048ca880600802fa503a998810a08a5c7f00006480a0019f8c001e080305900061880026d3a0c0028080107900c084850a080006d080010104e181018c080322900edd880185d99a80020468c980010088bdff0000788012083dea70001bc809605128801aa04a43c00240ed0e4007a07d768000c0339200012cc2c24004e0819b97000fa080300857e650000408048,
  0x714200010051cc00062080401b000afc81d208004a919a7d882d80a8d28020408077d500fe2080ea179b4c002832a57c00203d4df4003ca644ac003c04232c000a080051790055880d8080260f008b3881807b7428009219094c0058080031d0338948002080063d059510805208528c70002f48030ac8ce4003c0804133009e34800e08002bd668558801e08010b105b3f480ae08014e32e9580801e080138b00d99c8024080035900c2cc804c1c221c000ebc8f88005e06627c0056080811d0048e083e80800d2b0071d081520f8be401ec915a9400043f1a1c001e0800d0f00513080240259c800140802b130246a0800a098b14002c969454000c08001fd0784c480640490d400c66913f800780823fd10000a8806e08001eb017bfc80d6081bbb70016b080429cd20c009293d798001872aa480018050f68002e,
  0xa6218002602f744003c01ab0c00240800aa9003f74807e080274d0008f0801c080815f008f2880aad9a8ac001c99f00c003e08016af075bf08030080067f057fd08046d5000c005c36fd84008e08000d308002410536d103482fb380006808000b3108bb080460c381c0054078c0c0020084047d0001c480420800b650cba9880a808911690000b880061f247c003c027d3c002e0b3358003c0800e2f012930803e0735bc002a019840029a027c7c017a446f6800640ad7300074080307900f6e8802e08001bb080022305634d00cc08039a700303c81c201cef0027e080051500da448010080055103f81c80240800a3d001e24800608001af00bb80800202ad04001e08d9531000040801c08005a70034088012019c2c002a1970d0006602cd5400240804511023f4c801e08131e3001140801408098150001e880480800ffd00192880480294e8000c,
  0x1544d0002408009eb03ff18801808d66d3000048804801cbd8004a08834f700014c802804763400541625040108080188507259480560800f4300e2a080a008008ef001da0806802c590005268db1c00560c1c00006410ba080122080082102d2bc83a608001eb0095e884c808004c100565880029ddb5400128b38b0001616d9c400020836b470001c08028c866700044c83db8001c080013900e2b080140924f8005408010850011e0801008019fd000e408072080001308001f71292f500260800065080018d035cf1004805440000280644700060063ff0000e08080db00f5fc8030ac1da40058088fcb100002484bc06a824001e1a6c10002a08011a5001a1c80080807e290054c4800c091121d000044807ea7ada8005a080c07d006a0c804096051c008464524c006206c578006c080029300a640805a08003f59cbe0481ae02c3d000cc,
  0x8017230291188006022eb4008609a69b7000010806008010251ea03083660828c7f0000ec81f20800ae700c340804606b7cc001a0841ab3000100801808225ad0005b0801c6adbc800360800cc703b55c801209199800200803e23011bd88028111b58001e0338f40012048f48001208327310001a480368a7188003005a738001e08017e90d3cec8030067a34001e080108729dc9080020801a2101fa8c801c08004bd05373c807a097b63f000020805244d90c0062086bc0500006883b4cd22b00408080d60f000940802a080f38b003b0c8024622604008488145c000a08003f1031728800c441db00006a358f40018066e1c00a80e7c54001470832c0034080025f080057700f5c5003c12b274004e6e91c0005a0273fc000608001c108003fd009a8100380804dd70006d08040d92b7000320800b5d2e83648052911658001809ec880054,
  0x395eec004214f6b8003208006f72c905c802a7d68a00088942f9000140800e3b0026c88018080d98b003b78808408059e9009d70801c080013308002810504a9007836766800600801b4f030a6880240815b1d0009c081580884d0700013081080abc8000e4080a5df00057882883f8638007808026ef03902881da0803929015c44816e096cb800049fbb20002a25b9cc0060080001773116c803c46c47c006c080041916785c801e080031d0268808020080006508df40800c02a778004ea7f7ec006408013910bed3480480800dab001fbc80420a3170003e02d974003607e3280094022fe0006620601c007e08002b3cff648808c0800d031372c0802808006cd032550817c2fdb18023a08001cf010054808208000c510d10080265d5d74005408002b3084e848064481fbc002a080197900b250803008000590570f0800c1bc0480012080ba55008d848006,
  0x4f864c004c01a34c001887ce94001e06a128000e5fd0a40016080006b081240808a51c99c01581e5b1c00b403034c035a08002510c7a6081180802363000c30800808027190009a080460800095ba012c800208b30d1000050800408155e30003788036029cdc00786409a400326adf9800040800107080033b01f14100a80809df10011d080bc3cef080118023388002c08016d3035b90804c0858f3100004880ba94e54c0030084d43500006c801408260530003c480300b505400222cc8c80006080025707ef54801e0800d811eda7080180804735002f40807208054b3025e248086080031d009af085380deae0010402b558009a061be4002037b1cc000a10911000068df41400260a9fd8b000008804808003a1038888805e043e9c00720808f5900046880027496cc00b20827bbf000060818208011c30058c4804c0800a97032eec8054,
  0x8000df28d6d08020082062700041080120275fc002a97f978003c080055d0035c080300801a110016a0809c033ff80030080f4db0066688016379734001e0ffba000b00ee700002a08176710001dc808e0800d2d3f0090806c08000b52ba388805c51940000900cda200196039174007499f5d4002a0800419080049d00e1f90028081a0cb0001c8800234e67c0054080ca6900040c80b808004451890248152080015d1b4978800a0800de50c21b4800c08162d900132c8062080024118de68801207d4ac005206063000fe1249c4005e058ff800f21a692c02080e62bc00a42b9f4c00429c18c8032e3c17dc005a0800bb900f1c8801e0f492c00140806ef300bd5c802e14d228006655b7ec003008338170007bc8044083ce170001c480341b858c001408022390127648016296268016a08003d10f863c80420803457004a6082ca,
  0xa0763c003a0196e0003e080037102971c800ca182740006081ed3100154080840228b8001e05324c004e0800d790083e08148080046901d190801808002c5c657608020189d6000be0b5d1c020c3da7c404380800c910477ec8040033f2400c008006fb9c4af4806c0801eef00075c804440cff4005e08073f3000540803008002a56d25a0803208001eb08002ef02a1dd00520800a9700760880082001c800122635040064c18edc000e0801db30f0ec080b408004930056f8804008044530050e880180800053080009709e5c900120dc7940002224780005208003df07014c808a0fc6180002080020b00b23c806a080031d00fc308020c9ec90003c08035810033388016080ff1d00194480c60f888002d6080312d0829d48060666e040032080322903407080762468f4005a0800577007410804233026404b201ad8800040fd1a00008c007f00010,
  0x4c572804000e803800025d4bac002207ce900008080006708001cf0349c1004c049d28005030101800720801a2300451c815a1e8550016a080215b039b0c800c080fae70000ec801617f988000872ec48004808013571467f8802e08004eba44e94800203ab9800821e399c00bc68b7bc00120806b570005a8803c1c31c000ac2f8398007203da4c006c08002e7011fac8024084155b00032480600800cf700e63480261c39880046027edc005a08013f30073088744080006708000d3027e1100b0080232f0021d0800c0671d8000a080366b00774c8012a547a000209d12a00004080010f020e08802c08020ab019fc0802802907000f0080159100243080604f527000864cc1cc005a03979000180867a0003a0800c9d0054248048080392301d67c803e08261110003a0800608003df0fe614804e057ce80024083567d000830804e,
  0x80fa51000e5081084d5900004e0800223050014801608010b100c7f880129fb064000c080025101896c80920801a21006328807c08078dd01836080440284d8007c08001a5080047f00ca2100a8080059f07395080f808020ef01b62081c20802d490005b481b007ca44000608004a3003b50808256abf4000c08085f90048e4800c08003d759268c80b4ca49ac0030413ebc003e0807439007df8807608000d301f55480020ecc08005804d148020c088424100010081da0800683002f248114080229d07c74481e60800fd9024658801608006fd0102e4803029c55c000c08009f707419c804808001390189b480680b855c001024b1e400180803085000f84802c4b8fb400640801319257d54806608005270256388008080085d003a1880600fa29800100800ec300fc18808a0573e4000202ee70001017b650001201c11c00a431a77401a2080007103264080f00800283029d6080a4,
  0x8027350030b0809a080079f007f8c80ba080a11100a278816208000b3162ce483c208002a12ddc408180080010700e0c080280800a7f01fbf08056056f74002e01d8f8002a4e0d5c0006170f2800380a5fb80024042a9000280800b65045d8080a49e3be800a008dee750000188054b61b70011c072cf800240805723001bb080a20801d9909fa4c80640800a8b2b3a04803013cf5c002408013c3001e848038074edc00eaac8a4801fc08043e7006ba0808a08000c7080017f0bb135024c1cbe94000606ecb8006008037a3021f48802c085659700025080d8190be000720750340006080443f0005f08078080095500c580801e44c9ec006402a60c005c089e03300004c806a080bf3900231081a00805c0b00b4b0801807b6800054081a5790001a88064083bd89000090801e2e7d6c010e08019ab000d6880140832d001ec08001f3a014f88028277cc8002c,
  0x800e71056920803a080095f00be5c809808039cd000674804c08038e30017ac82ee08000616f2a4880c8230f78003a08002a500f6fc803626faa800140808fb9000830806608017a50098cc800a1a2b300012411dbc0044027a9c005408073bd01308480901711fc002a080074f01c6d8800408083e7002dc0808a08009adb0a9e480140802ff5004a14803c0839c8900016c8066080019906b2c0804e0800503018e6c8028089d30900002480300800841104424807a0808bf7000d00803008003470800443008661001c0386e8002c34b650003c080080f0ad9c8843608d262b00003c80e6080013d1ba7608294080ec29001388820269cdbc003c14b4c40018876eac005414415c00061449d800360921ed300002480ce08008271440d08022080074f07ed8c80741d398c0006080017509bc98802e080429d037014800850c8f4002a0caaf800c0040748006c115580005a080595d002ef4804e,
  0x8017230009d4805e080191b00625880066f3b34006008002a50089f4801e08171770000c0805a080ecf3000e64814a01e2e802e8bccfb801d608172330014e482441c179c005c0800ce5005c6c80b20803cdf05c1a8802a08001b1080032903ba25002c08059e3000cd4803c0800fb5001b5c8010080efe9001d4c80de081f9a30004c88062080972500242c804607b9a80050080433300093880048d8460001804d370004a09d07c00600a354c003602063000060803571001ccc80060a18e80022080b1a9000d44802c082dc290001b480c6080148d028a508130087f75900003080f81447a000ac080042d004f08809c0627f0011a019c5c03a80854d7900023481bc08666590000fc8050081a6a1000194801c080090700a1048002125d38001c080023b033cc0806817329000241391d8000c080082904a3508048729a0000280803b710693308026cc7f6c0060757c4c0042,
  0xb441f004b008031ed057a3080840fee180016089cac000618c6300026117d3c0034080cd9700783c80b6cac6100052080357d002c1c801808526e100033c8098080636701642c80340803cf1000e1c801e080166f114198810e0c974400060800649126cc080240800265080035f01f6390006080059f24defc803e0a4255b00001080b22a4734002c129d1c00720800617559fd0800a28f14c01380804c01000ce481e2081f5af000148803c0813ddb001030801c2e9de800180815bd100010880060802615000a8c806e08007c3003d40807c081c1ef000558810e048ad40042056fb804dc080036d0da6f0807808003fd33f200804c084c43300007880300c64680098044d68007c021720002c473d68001e0809fa3004d5c80242367c4004208003e5007580802a0893fc002e01bff0005408012af00541880300811147000d98800c0972f0002a08045ef00d2fc802c,
  0xda96c0066113a88004261012c009a0801fff0118b0807e08005ad00a22481040804831000664843008008bf1738ec800202dd58000a0802f4100108c802a239d00001a3dee74012c057db4001c080444b00036c80060809d9f00129080060800b4701910480980f0614002a09783fd000020805816659000b00800101012910817808071cb007920803c08002931455a8804408022250f60a0800a08241c001408077350148dc806c080004708000d307619d004e080be09000fb080280a11600018080004725377082cc0ad258700000882f87f37880110088985700002880520800761014e8c801208000f1276000806608018eb001434802a03126000149cad7800248240b0003430a848008a59df6c003c08010f1021b4c80449dd0d400720db05000120807a27000d8480d011dc54002a08071ef000ca8808614488c010e17873000e41a5168015c,
  0x80170f1d13d4802a18105800b40801fe103c610806a03de84000e0806fe3006aa0805201d544004e08000f1080013704dbe10038b0fe1000a00800761203a90810a09b91400cc08002511d2d14814a0805e27002750802a08003a948b1c48034080521f0016a4807e1c5ac803e00682b80046086ee370000b4800c04c3bc00aa100004951fb00817e080136d09645c80960800a7f379f9880120802203001884805c0822c5b00025c8006080016123a910808208000ef080015d074d25003e01ee300012b36d5c003cb2bd1c001208015c1005c9080ae0802a130085f4813c0802eb70141248104080160f0a97ec802a128180005e07529401860801f01025cf881461f0fcc00c008830e3000164800c0800a7b02f9448004bddadc000608000670ba780806c3520680026080042503aa84803c0c7a9c001c100016f02313c804877dbac004e08bf80003c08047b1044aa8809c080555b00c81081be,
  0x1e8d0000814396000d2074bcc000a0801fb5002e088006080021d01c65c80c2080006508000a76debc900582d322800c642c4a402d6081b6a3000cf080384f0240000a0808951000b7c800e08003a11be71080ea08013d5153c8c81e408014b10042b4809c7d85cc006ebdffa000180800869002290805a05870c0024075f7c00429942d001200800fe9003e5080a20803085005bac8060395cec00040808f1d00024c801208026ad0149408056038404005406481c00dc03b30400ba080940001808007cf52e8d0800208012410f313c800605258000180800ab5005810809408008bd0ec9e880bc080122300235080ea0631c400be01f26000240809f230004388432cae3e4003808008db28558c823e050448004215fd74002a0800aa9007bf080200d95b00010037f5000a4a272e8002408000170df7008016080006102dcb48044,
  0x17e410011a72a2cc00500801f0100373c801808642c003008012b900ecec80120802273005528807808169df002878802a38adcc0060080a72d005d0480064aef780010082fa5b000078800c08099c70008408006080bfe3000234800205d1100070080017f6f3390800c51ee980008a3f948000a028bfc0006099168002a962a6c005408008ef0a1a3c806e0291b0039c52cf58017408030e5045fb0804008001a51eddd0800603645c003608000c70d489880383ad978000a0803af30006cc80c005df540008bee8bc00401b3ad400420800ae71baf80806208003130425448082080103906d3c8801e6b4384002a0800a970556688050653038000c0801ac9011b1080c408005090122b8802c2c81300016081e2090001bc803008bcf4100006c80600350dc000680aca800120803fcd001c2c812808029f304a05c80400b2974002a,
  0x80013d504dd4800203184000420801c550f364c8028080020905d4bc8068080086903a094804c08003a9ab94ec8086098c4800300840d45000148806601a95c001c0800265007a6480ba77c8e0005c08000e50193e88120bf8b58011852768801bc080014b03180080080801f67046e1080224fca6400360800377048840803c080d82f0004f8805c8a1f10005a08000d319eac4805e1be6a001aa080010101046480b408019b5002b5c8050080a079009ac480a07319dc00b408009590a8cb48102080df5b0001088032080115901562c80420809e6f009df0803008004a3009670803c2a426800061893ac000c080026b013ed480840805d17000814809629488000420800fad12852483300800329008bfc8072290468006a0804409001efc805a08002237023f0801e0800bf538a98480e608007eb0314c8819edbf53c00160819ab7001a4080360801c2d005a8480540811ca70014f4802a19048800e4,
  0x1377b400cc080283f0c897c80d43c96dc01860804859045b0083c00800aa91c8680801e0834a15000064800a0267f000180804739003900802403a368007848a2d8000e08027770046fc807e3d76b00046080076d00cd14801e0f1e78000e080378d002254800408088c002a080018500c3f0801291fa0400420ba648001408155b90009208024080071f00d688804008003d766c078808c0805db90016c0809a1c64f4000c0212dc003c08003010623f4801208006d3002388801a774c940010080006108007b5038f05010e08519fd000078826c8a7cd000540295480012083760300031c801c0c65ac0014080010d109c6c8054029cec00b20801f4900a00880440336d002800800313176790816a11773c0006093287d0000108366aac144000a086ecbf00003080240809041003168805a080233500087c80120316b0003e549cec00460df8a80012,
  0x5ca7000fa21ddac0008066364003c08087bb000dac8082d687b0006e08d431100001480040851940006037aa0006e08148d50001cc801208015bb0a0ba08010080059500cb40801a05ae2400fc08078d300047c801208006d321d2708022080c27b000144803c16ed2c001808023a7004cbc80f00800e573c05f480060801a17002658801e0802185090ec480604d1354004808050a1000e94801a08069c100111880240800f0b0148f0804e080bd35002024805808001d308001eb012da50048080220f08f01c80243b1c3c002a08000c501e61880fc3523e004bc080003d08002cf166069004a04bcc400e2080114502793080089848c002d0080143b000ca080280800989019fb08026080121f14d14c80340800233008064807e08132d9000120802011a760001c080db5500718880681df6f8005823e308000e0819819000964800a194c28005008002d700adf8801c080027708005a7005e21001a3db32c0010,
  0x41b800018c345f0008c0bfea80016080c1cd0006e4804a2a94a8006a12d50c0036080a27d004f08805c0dc7800072022694002e080006b08000951890c10002bf143400300f4f9c000a5759b8006202228c01320b9ba0044a74e36c0046080121f009a80812e080ae130003ec8010080009d04ea5c8066057348005605618c002e08072e3001ad080ba0808ce90077c482660b8870003608284b700045480400a9b0b100000c80322479a000e208006490117e480020823add000208804052ce7800240cc8d0000208000c708002e30a4cbd001c08003fb6c5dcc801202127000140808bdb009a5880d60805461002a9c80200469cc00ee08001b1080024100dec100780d749000f8035de000fa01a87405ae2f4c1000307be930006029efd000520d12a4000c083482500008480241122fc000c08004933909cc8002,
  0x80085d29f93c800c1add4c006406bd0c00b6080071f0dacc080ba4e549402560f7f20000e0800f4d018bbc801e082b64f000b98802e080006b25337480fc0800c250052bc801408000b306dfc4802208013af0308288008080146b014588807804ffa800160ddeec002c2b5524011a0e8c10018408005a7003ca881740801d6301a22080f24556e4002e080bd950002a080a4a6940800342c0730000603a2b4002c988ea4005408058f10005cc80888e5ffc006808003fb00e824805233efa0024c0c625800b408002090800623006de1002c086012d000038808408b280000a0800d55005a54800806a6ac004e07d140001e024a54001c092064002a044d18003e0b403400a0080457f01c4c4805a0843f390002e88074b5fba001780804d8300039083b650a88c010017f64c014008007e156e1cc8166115758003c,
  0x704958002a1eabcc003221a25001c009ff9002d60800293005e5c80ea66a9b0006e038f4401900808c8100a4948048080045d4ccb9c800e081a9510002d880b20800d0300158481b6381378003c0800295046140802608003fd310e8c800601a4e800427ad58c000c930c94003c080021d17c7dc804603f0180044080002f08000b3339dc100520812aaf0012b48066080277f009ff081b20800be90012a48072087fa77000128800c0800dbd0308f0807ca399f8002a0801517003d2c842c096c5403060801c4b000cc08002024a64003a352f3800b40800761005ee0800808484390000508036080041901b394801c191de4000c9ef6f4004a4faf80006608078bf0118dc80480833e710001fc8016080321501cc98806c080178d25482080020ad8dc00460800449009f90801a080224b005d5c801e1a6260000c389fd8006a0801e3d0f63e4801e0807e2f000eb880b6,
  0x6e640000e4418f68064e140a0c00300811999000bf4801e08001cf134700805008015670013608030023c0000340667380008080158301cbb8800c0223d0001603212400120800233199920803c045678009e0809ba700e7dc800a2635f8001a08006f7717a6c800608031c3000de8808e0b2d6400020800bb9002e28810e16645c001808005fb006ecc80ca08001fd08003350488290032080b885007594802a080363b0023e080a60818d9d0000cc800e01efb8001216f60c000a080103d16ecc0803e08569cb00025482d6791338052c08042e30045c08032810814002a08048cd00aa48801e02869c001208001610f78588058080b5ff002418801402c330004684a65c000c04839c0006082c06b0008a080780801541055b30803208000f10800107014cb5004808010c102b084805246bac80066153d740026029f00002a080073700364480042e581c001e,
  0xd1693801ec080833f005420802a08031ed004d2c801c0800aab06324c8024038754005406d14c027201f30002d0887ae001bc08b3e80012081345d00015480040800853002a24807e08054b30003c0800e0854c0700016480420804645000820800402d0a8004209f36c0054c111fc000e081052f0017f080340a1298000c0800b89391d1080260e43a4002208001a504b840804e4b01bc002408038c5001404801e08004a9005220802c8aabc80028d99848008a45872400ae0805387000e588006020f9400840808ba300321c80b4b1c0e4000801e884000a08009ef00d09880180879bb300004880360803eb90247bc800e0801d350f8870803008004630800679007a31004008020ed06c8708060080016f0388b080aa0817e5b000fdc80ee0815e470007e0801408024b50df6b880360807ed30056fc801e680e90000a462e34000c269e14001805973c011a,
  0x506fc04a408007ed156cc4808e0273f000300199b000800806b5f0006b0802808003dfaf04a080140ee448004608035c306d05c80a201c278002c0801d69031630803c0852eaf0001a880460550740024062994002a37c7d0001e0805827002dcc803e080db31001c88801c0ce580000c089eb7300004880e4038460004414f618004e08007db16c48c80fa08008adc28fc880c217476c042408071f5000b4c809808172d500221c810008001b700f12c8026082513f0005c080ac081e835000348800e02fb1c002208092c30110e8803209c42f900001c804608001a300d698825202cd0c000801f57c004608003cb0923888036186e7c00441622e4001c88a1e40008080151104e3d480e808a680d0000b4804403c524003c32906c0010121104001e044eb00038080003d62638080960808e1f00c224801e080060d0a84a8800a770c7c00e6,
  0xbe6dc4005c080083f003e74803a08d0a65000078804ec7b35400380828adb00052c80645523cc0054a6ee1c001408092ab00025c800608038470087e88064080050b006f60801e08000c701c91480360ca6c8002a0803199000924801e4ceac8013a065f74015003b9d4037c08108c70008f48048421e2400bc080041b041ecc8030080179b00229c801c5df18c001a08007bb0055888010080c5c3000618803c1dc6d0002a080069d01623c815e085a3fb00026080760800071080065b03aaad00900a497c01621984b0005c0c9dd8001227d5ec0078080cc4100099480ae08310550008a880100801c3d1d79a8813208003973ec70c80d252b600034403d978001c223a40000c0e5f380008236738002408032b7000d90803c09464800060d9ea40066b71b8000060805fcf00230c80040801a691d8eb4803c0800611008acc800c1ec2340134,
  0xfb7900002037294005a080004708d47880ae095051100002c808a080cb9f001688817e88850400325e4768004e41741c00160800089035280801e65cd84009e01e0e8013c09f39003d408027af0036088006080055d040dec80060800eb70156d0802a088d17f0000d480664de3900024080060700a028801801a9f80076080358105df6c8024080007f024d148018546444002a0818f6b00018080b40801e4d02e39881463f45440030081d1850000ac8016080006d02670080721bde0c015c0801edd00113480fc09f072300000c8006486a2000080273b00016080d9d300029480360273d8003275f2fc00ae0800a21002c98813c0800b6f013980830811a350004e92b81c007008004b101eb7c803e0800377018ab8805a08045a3002a64800c0800c950039a480101b6b4c005c08005b30420d4801008000c5038f1c80320821ab700065082700862f7d0000708076,
  0x8001910322cc80100800c7300129c800c0dcd3400020800175291c4080700cca2000380929f000ca198ef400080a963c01600650ac023cc37c1c006a39d8c0012e05081c00de045aa8002e08003b31a19cc808c080959b00e2cc8046080283f05ee48803c0800013225510806605b9a4006202cba0021c0291f8001865b52800b81ff458000208032c907cc7c800c04435c001c05dffc003c08016cf03c92480c008000e901afdc80120805dd700d72880361bce4c001a0899e7700002880520805a1f001a9480843eb22400ba08031450026e8807a0809f230003dc82ce08001cf0083b8820a080010d08002bd01038d0006547ed8005008002b3010c888024084bc2900010080c6091a40d000034804608211c1001098805c0801c090791908030080b0cb005a7080640800f4d10cf08801e0800e9b0781148012080007108000b57d80990026089e91d0000d480100e95740036,
  0x80008b06b1fc8012095d2a70000188014098590009c08a222300003880d60802fdd00054c81fa08011fb0060f880060801e4d05ab54807002975400300815163002bd480fc080f1ed0001ec813e080804b0079688426091e0c001a215fa800480861fe50000c880a2080004f6cd04c800a01ec90002a0800eed002064806008001e724eeec80840805b1f000bc48066080258d069df88068080f89f0023f8800c080202d00e7e0806608047cb0016f4800a16998000500ad060002a9c914c004201bf080090026d3800180801ee3000d288018080003d0f969880120a0e271000014803608536c50001d8803029b8580012805d2c0028080586f01827c803c01ece401bc08002cf6078e481800800ed10017c4838a03306002f60808d010015bc80240800b9b145d7480220807cf7004878801a08013370070c48132d2adf000400ae9900014acd978000c0800e1701fc70801802fb600012,
  0x800cf7061f58800a08009c70d104c8002100003d3a84d0803c08010794bd3d8807e05c534001808bea57000044800c0808405005aec80402678dc00b625988800ae03454c01f00814d41000d5c8284080015b080026502a20d00cc0aea0400160e5ce0000c080078d057b2880a8044868015c08001cd11448080140801b6b01977880fa08002bd02334c80d80802d6504eb64802608081430009f8805a85bb0c000c080135706ae9480903b251c003c0801093015404805a08051df000d10802a4b0adc004608064f10057308048080017b3e51a0803c96a4e8009606618c00f244e3180018b8d79801e408002f509af2081860800edb005c6482ae10488800160812037000474801e080037390f6f080c8080f35b0019008280080003b080013d37c801004a08057d30037f4801e080017b0105b080040806fcd001cc880aa080375d0004ac802a08000490800097031d81005a26d5cc001608001eb0800925007c2100020846f6700016c8010,
  0x3a4e7c001208097a500b1708018080015d08002f9013221005a08093f70004fc805a080179b0102b88006080328d00064c802a080020b5c19588094019e9000d408023dd00ec6880be7eaaf4009808021b50053cc8058259f2c012204715800ae080035571cbdc82d43cffcc00180800d3d003474807a02a9800012080aee900100c8088061074002a08008ef0b8f38804e080151f011e7480c20801b410bb5e8801c373b60000e0802eeb04d2948028080016708001d300f6250008028124004e5ed96800820803bd7061fbc801e08021a1000f7880cc0803fcd002070811c1c93e800822750040174080002f4a3b5c813e0800e9b005130804a02084c008a082122f0002a880280801169022c6881ec08002bd0096c080080870500028080230901f86080785730f001040806e9500138880d008c339500001880ea28aa6c0188080029301682c8036031298000408016150047d08042080025700a7348002,
  0x91928000608000bf13df848004452afc0024086226700005480aa8bb368028e0800ed5006cf480100c2064069e080008302fcc0800a64a88c001408003df1394b4802e0d24c800422671d4001208505e7000180804ed511dc002a08030d7002370804808008bfa61400801a083ade700008c8004080023305e6d4805608048470033b880180801bbf02a4a8801c0800167015b7080e40800b6f0028c8800808015cd0024f8802e0801369005004801e0805bf100c0c080600800683285780804408070ed0013a8800a08006f72261c4805c08005db07aef480be080015d1374f0802c1712a8000408045a3000330807408002d701d4b8811e05e86c00261074a000520803c53011a6c802a08005a715faf88012859044001208004fd004fe0807208096cb004d4c80423e635801bc0800f9500d8c080d80807d4500141080ea080582d00098480fc080020b3c3aec813e0838cfb0001988156080cb530003b480560800fa300aa50801e,
  0x84606f000268804c081b21100012080680964db300001080165907cc00146bb78c001e57d7800058080025702acf0809608003b3025b6c800c0800b2d8588c480140337ac003a086b8cf0001b0801807aac0006c084da0b000078803e08001eb01c7e4800a08001510b2218806e0800c6d001a8c801c0e9d54000208016bd00134080583c8bb001020803c11001a648006080005909378080121115c4002a080091d02914880249abb40000e097f8400060800823003bd8812a15e6c4032408006a100282c8314080094d00661c828c08011f500c48c80ba9f3ac80018380a480002542404000a1bf600005408002ab0bef6880020800ad99fb08c80120800eb922eb308006080034708003ad006f1d001801b30400240800655019b9480b4080fd5100333480ba0872a55000050803c026228002a080096b04627c806a0805c6f00c8d0806608001750152ac80143dbf1c000a08008dd010ab88020,
  0xd751400f00812fe5002c4c80188ec9bc003c08000593dcf2c803c0802b69004cec803808013d50243c4805a9697b8000a03daf4001402fecc00220800fb30073f880960cfc3c0018080025f28e474801e080092f39d1a080140495680118085b4801a60801999036b3c800a220998000e0df604000a912318002468d7b00014b83cd80082080564d014e7481162d41380072080072701805c807027a194052201c23000980803a130073a080ac080375d03b4788042080045501032c801e0803ee1004f68801407e820002a081bc37000ba48028080ba5f0008ac80360800dff00c1508008080006108000ad05c141007e46b2bc00160800925baed48802ccf8540002e08148e70000b48066051fd8010a02aefc00547b95ec00b408006d302ebd4801208038c9004e70803a0800bf5055c7480a408002a104fa54809c3d4e6c06607c1adc0012,
  0x809d27003f38800a0b678400320700a000a00800f5b0ebb60805401a2f800120800a1f87e22c801e01c368005cc077200006456bbc000412270c00144e0a9400ca080c349004890800608005111d8b0c805c05be34009602de20001e9f86cc0042080008910c6a08066080fbb70001548058080263b00a23c8014080116f00203c812631b790061e11be64000a0800a210319e0814c93186800340800d3f562e6080a2083647900014480cc08005d502ca5480064ce8b800243ec790000e08ef24000409c09c003602a360001e0800935b83cbc8030081627d0000b4801408006476f8efc80040803dc10324fc804a0800611d4660080640804d9b00229880020800e710048bc801208121250001d080460803e1102fe4480148267bc0004bfc07c0038025664004c05e8840042636258002c3fb770003a085e19900018c8030,
  0x80090508eac4801413e53c0024088f5400121c1db8003408004eb17afc080300802fcf000de0803c080098f00e898802064151803362b1d2c0076080048100519080180800167179be0807e08043f90255e4800c0800c61007cbc803008018370ae8948050a93d8c00160813c250025e0803c080125f23d0d8825a02b3340244052914002cc2953c002401c544001018b154008a0987a80006081cc4f00048c80d8080032b00614480620a0a05f00000880160800bfb0017ac808c0803bff02a83c802a0800653004640801c02acd8000e0330bc009a04f45800b00612f8002e0cf24c00c049b39c001a0276080010080019108001bb0134b9004a080445900f23c803cda41cc00ae0801d9f0130c0803ad4c66400362429a001820801acf191b9480220800e0900b89882f408000c508001195a8bb100aa0800529009ac481da0823a800a005c8380248,
  0x8001d3363388802a01ca2c001208000650f5180801c0800101023988800808059ff02cfa8807008317fb0000788342080050394431c82de0800c8900bf78811205a0fc02648e2cb400364089c00018071fd0000604d61c001a90995000587ccaa0002675e46400181a8f6c0004024084003e08368d100032080940c4ea800200800d1301bb98801e203e9c000c0801e4f000b9c8024028fac00220433f8000c5b6ec00026112724005274e5300008b64c4000600801ca50f83808072bbd5cc044a08028d9000b18800408000290c8d00806c182118009e08000c101a374840e0806d0f000e30802e19b174001a028dc0001808006fb006eb0801208036d1001a74808a08016b5042bf88028080035503ef5880020803e65009adc80160800053197cb880240804357004650800c021ee80012123cfc002a08016af000d8080a2,
  0x800dfd001254807a0800d79073438822080cb080302082d62500054481cc0384fc006e0801c2705de60805e080055dabe0c480cc3ac1dc002a08000e508003df03ddb9000893786800300800edb009128805a0801ad7000ba4803c082020700008c803a0801b250157088032033034001608007f7190a2880842ed370002411890800143b40e0005a08034ff0082cc8046058aa0002a080106901557c802a080608500d78880442041d000520800283005d3c813822bf0c009ec88ea000300801fd3136280808412e128048a6a18440216ad836800320800bcf39134c800603a6a80012080af2b009cd4806a0806b7501215080486c87c000860801fe100086c80042db10c0072305cb8001403bde0001008000490bbb00802a080012505f76c80260c4fa0000638a31c003c08002a1118aa48012082093f0012b8804e0800df32fe1448072082aea50002988120,
  0x800059080009541705102882b2020000a08001cd08001f30127a500380800f6730b584800a03313800060819bb9000234807208234b3000b8880600bcd4800c6081223500011480aa0853beb0001e8808802368800429aec9c001a0802e0103fc50801e09a9d67000014803c0806cfd00f3d4800a08015cd001518800c13eb700020080269f001030800a04d04c004e625c200102093c36700003c806cb7075c0020081930300058c817a080a3310001d080fc13d69803d6080050931f0a4802a0d2df800540800bfb0cf090805608001c91fe83c801e0607a80082080085f1d59ec8008080158309952c801e0b6b88003408011d100ae3080c808026d5000ac0812604dfd4000a052020003e080017f0d63e4804808024cd000c04805803c12c003008087cb005d248056080bd8f002de880060ac42c000408004cd359934801208006d9003060811a01c35c0032080071f008068804c4b9ab00012,
  0xddfc80012221bcc003a56c5b0008601f6b40012060680004e0837b1f00005c804c0801f1b001584801877b614002a527e98002016b8f80078090548000cca598000e2081846700012c8036080016f00e25080c20471d400100800455004044801808003a9006bc4803c12cc3c006664ca58000e031f0c0042080008b0800107105249008a080051700e28481140327dc0360030dac03ea080023941cf08801210b13c00880801af3116c3480060800313085638805a0800ac111c13c803209547000361cdd6400400836b1b0007d48054084930100009c800c08001c100da1c8014091cc4002808718af000054806c0800427037fd4801208204a1000690801408006d90fdb38802205df9c00905d2d9c001e08073210032e8809809090f100002880520800eef02f6f48012080095f00fa50801e1c695c00660800f0d001788824e3abb2c02be,
  0x800191bcdaec8050080021d0372ec806a08003b350e30880962f74d400200f31dc000623171000220245dc00080800cbb00a8ac805803e5d400f002d804000208f39a1000028814408008ef003f4080240804b6d005ac8808405a3b00184ae562800fe45dad400ea14db0801da080022300b9cc811a1df5d001509bccb000b808260ef000120801208000c5030dbc80260800397031330800a29b3140020045a3c000c1e4cc40022080060d2ff400807804a670002a08082f90004ec801808000830320ac80420800d3d001518800c021210006c08035ef052a58802a080064900381c8012062ca0005c0801bf7003dd880a2056b84003c08007cf10927c800608003ad026de08028080058f816e10802008011450770f0800a0862ddf000054801e0800fe9099b40864832037001680803325001fe0800207837c001e080015b52312080c6021a0c0066,
  0x9917ac01d615734800d665f094013407060c003a0801e0b0cf69080240800e21206118802608008f90018f4802a080ad05001be8816e080017f0882ac80a008021af004c2c8054067bcc0014081307f00064c801e0805e210012a0806408005bf7a34188012316a4c00260802a89081448802a089435700001c80663f4bc800400800827002c2884f83072a800200258e8003c7d0c2000a20dcb5c002e08021f503ed00801201e9b40018915d8c0048080ce470091a4812208b750500003881980802da9000518811808f77c30000488002087396100002c807208063710002908028032040001482970800420bb0de300000480060b7db800120809c9d00f07480280800de70108cc80060804483007de8806008419d5000078802c0811be70000d0807e1cb84400700593f4001a0db5e000a2097b4402380800277008c0481502fb644003808030230050148040,
  0x80072703fad4806c0cdf44005c0a238c001e08009ad0084f8803c0831427000370810c0802fab04c7b8803604ad2400269af2e000581845f000142078780054080043f0141a080b201ed5c026cd0f804001c8ef1f4057c20f34c00120800c2f00b8b0800e021c04001007f1340062d378f00004080132728ec48802a08003970105e4802c084a10b000044800c08013f9001c84800a080035f1747b08002080005308002bd091995000a0801cb50edf7880aa0255640048033d6400648dcc6c00241b8d8400020809cbf00d7e0802a0802e930092b4801c72f714001aaba2a0005a0305240060c28ce4002e0800049089a30800c5fdcd80098388228003c0800e6b2be9d080243c69c8017a084f4410000748220081eafd0000e4805c08007f7084afc8112083a1ff000048802a080c29300704480541c9f8c001e0818bd500054080ae,
  0x64aae0001e0800db77ebad4802208007cd031260802a080109d00b8d480320801b55035cd880580357480030525af8006e5f846c0018080801500fca4807808000bf055b4c809c080006b03bdbc80160800b5d062658800c633420001408017b304eec8804202722c00ae080a585008a58802811a2e8008a080028300d56c813e9f1fc800542800003d7aa10851808307f10000e080100801a3f001c80819408012470017d8800408005fb00cc3080d408019b500180880240800779a704e080720800b3f00d30c80100808b9100ea24802c7eb23c0030243ebc004c08001c908001fd06d9ed005408002691a154c80b049715c004819d78c00a05bae140032a2355000721a6524005808005ad00444c803c0801c2d01dd248006019e7800242adad0001e0c5964001242b970004e08006c50cf0e48014080023b05012c801e08042f1001db080700aa8500026080a00d0002bc8118,
  0xb61800112080035500b27480380800c6d003f94804808009a3001a54803657a2500144a2d0480040882468001208d1f9b00003c8020a648dc002a080037300ebd08076916c2c0024219924005a79fa88002a080021d5a9114802a3e38e0006c0802f6f0117d882f6087c78900007c82080805ad301095c8060b21334000e092201b00001080d80800a9300af408030080029300ce20801c0803cb5015a688012081cc13001524804202520000189f4350001e09729c00b60fb7e800a008001df3b84b8801208032f30666b48018088cbc00321033f000de086965b0000bc80582090c401c237d4c000080804f6d0144b0801e3e6264001c4a2d94007408021f50061cc809a1850a000f60801faf13926c803602cc880020080122901772880dc0800a6100429084b008003d1017f70812227301c004e080de290013d080102ba3100068,
  0xd67ac00080891a5900011c800a08005ab0a74608012080008308000e303f80500082395f40034080685700030c802a08002e3450450803e0faf940274061a3400500801f0103751c817e0ab3300026080010d0702d480160800e1d007e48801808016972e8b8880900536b80038052e38002a08005c90039bc806c18c76c012c0801ec7000a6c831c0384cc0006080008b03db3080680800a1f5bade0802e08010c901352480440832ec10002b4800a08001c908002dd0414190038026528003a080753d0007748062080005908000d303d1810028080da1500069080aa56244405760653300006080099b0016f480ba080059300f91080220835d6100023480081dbde4008e0800aa987c00080140800ffd002b78800a0806c35001b3c809c0800c770042cc80366a87200090080002b11d300805a08032d1009f54803c42c504001802ccac000815c8cc000a080038f086880800c09ad811000018800609beba900000c806e,
  0x8062a50115d8800408009070186308024080443b01c428801417eea0003602449c00a60800905001f98809c08017bf016cb0814c0801b23151df8805ab6896400fc080434f03aabc81ae0801afb004b30801a5a1874004808009e30c46c48028080002f092e5c812812e3d400fac362b8005a021e4c000e08007eb003878815a02160c02220801181039c30801208004b10785048008051cac001208005951060188064082b555000090802a69f294000e0801aa70a1960800601cda400a854c604007208000df13b9a080ee0800191620214805a0c14d00014080336b0004888172080078d0ab84c80aa093a3000cc6969380046080341900063c801803e64c0066080071f01f95080300800ed100525080fc04ee58036008005cb0563e8803202a694001802d86c0054080059f00a64c80d8080d535001904805a025a98002408000e9080018501fc31002e08e93c900003c8018,
  0x8002950a90f8815e1306f4004209a508000a0bbb6c0024080025f02f88c802c08002f5236aec802e0800a3901b73880bc100eb000f6d64a140030080204d075bec806c29d2cc001e0800301d903f080280448e0002a1c5d8c008408033f108628c800608432730001688020cddfa800460800853067f44804208b0c8000208241a900044c80940811fe3003e34816a0744c8007c080238f06bf108122080027700690480be03765000c25c7bec054a080006d080023309ac09001404f810002e08000e30800653016e9d00420800c250079b080065d1f74000c0971bb700000c808c228284002a92278000040e53c8001e029b74002c0800cbb002c0c805202e740003208196b700011c803a080100f006b888008049f480030080007f03abc880a60801025008c7c815e0801bd914f710807e08014a1007774800408850c0026080013903cfe08016046be4006e,
  0x1c77c00567eea6800700800af300151880260a0414002e080540d005f4080ce0805aa3012b24800c030c4400160f3360001a7e2624003621fc400004c2e9c80036d4fd54003295232800820e9db4004811be84006c08001af0171cc8042044d48003c08001f308005cb007381009c020568001a08004c113d6d4833c03a38402c80802f7500f4748036080007102d060805a0284f402a868179c00f00805d3100052480060830900034023058001e5fcf3400380837e050000ac801008320750005f4801808018eb00383480a408053f500b7f48052080095f0332a080540806c6700031880068b8e4c00082eb37c00a808017632470ac80780d75b4009a08e356d0000188014080040f14db0080c626455c003a080004705550080c611e7c401ee081cac30003f880760803aeb0148d4802a0292f8000823ae380418,
  0x2c23d8001c7a0340005008029bf0de82080360801079114e248064046614000803f50c00be044160012c01b28800320800185009cf48034080135d094eb480060800623006030806608000952a3dd48012080341300a5c080500801669009820811e6e879401500826ffb000f3c808001dbe401060807cd500e1788422082bb5500010c800602cd3800240514a000d20808353003c8c80220800abd020e3880080838507000068806c080028797b7108022080953900797480081a861c00640839f4002408083ff000b9480d8022aac001201fea800080b95280018081003f002a2880400816f69001b18801e0803ebf016df480f2080022d2a230882bc08009858163c0806c080351d02803880b4080202d024f00807e76008c00140800b6f2656dc803c080033500b264803608091db00350880a20d000c042403b8bc004a08018a70065f8804608001eb0800977008065003c250f5c0030,
  0x9e33400720800595568260801a0814f45000824803a080037311557880122227d4000e0f0da80072403474001e08169570007e88078080102b001ca880ac08003df0285f0800c08000a70800281028f090024086e26d00009080b633d45c005a0806929000d70800c1dbf5801549f58500014080065300a31880c008017bf015c2881fe08011fb00271c801c08035c30009e4801e080e1830001f8800c01bd2000300228c000480616500026066e0c010e189ba800de08f9540186080127108d0808064071ad800424eb484001e190938003c080357d0007808084080089f009558807e09ffcc0054080e5a3000354800c08108170004bc8006080007f03309080320808c990065a48156042be001500800191a00300800c0825bdd00011880d00803eef0583f88072080b99900024c802a4826d00072080db6700093c814001b98c0054b3422400a6ae1f980020,
  0x8002935236d080360802b6f00093480280d103400420ccbd0003008055a9023250804808000b50518a080420e2cd400b60801a3f01ff10805a02a53c003a0d58b8000c22c230000808004eb01afe0802a474fbc002a0807591008438800a3e22b4001808004c10293f480ba0c21c0018208006ad01dc54803670f07001081e3940029a02f1bc02520804ed7009dd880101613e8000808040a3005d28806a05873400180803a03000f9c80b022c36400180804e9500086c804602b308000217abe400640346bc003629d660002a14fdfc00260823f1b000a408052080058100300c81220802e0d007cd880e80800b891526b8804408144c100140081600804ecd000fc080480801b2305ead0806c080010d0823c88060541b780096202bcc001a08008bd1488f88030d3f3b8006c0800d2d03908083fa08011a5012c6c800208054e900c9b88022,
  0x800be9005510801cc62fe800200b888800e2080014b046f8c80900800a6f006ef48050168164004608063c10009a8800e02b11400d20802b330c8d2881360801367078084809008d3567000024800808003470080fc804e08000e924565080e8025bc0038c080096b003b78804c08006df009390804e08005ab00b60481b808001a5020bb4801e029678000c0800755004ff0801008000611ef69080320a1284005a080084102f968803c0800a9f48508080b2080285d0037bc8200033b6c00faadea580008c2ac380034080043f01437080120804c1b0174cc80360f74a0000808000c5020d508016080010d0b4cb4803e0801f1b031ac8803c03c25001cc0800287012168804408037df032a10804c080042706a548805c08003591b2d80804022f800001a23349402aa049b4801b80c548802740c4c200186080009d0220ec803208018771f0c70803c080179f107cc8802a0a2fd4002a,
  0x80227f001a0c803632cd58003c0801813017320804e084f87700006480580800529080069d005afd007a08002f994886080225a1e9c01580448fc034c6a503c02000247cc005abd7de00060180000708000498d54a10046a24cd4005a2ef860002078a5e00168045a90004e0800655009ac4803401d184002407aa3c000c076b24005461bb64003808007f713c234803a225a2001be08004cd055f6c80280800fa701d19c800e100001dd92fe880901115c80016080119b00b6f4801a08124130020088034080027706a530804e224e44005a0800287433500810e06ce1c028ebdd84802d8082ed1d0000b8803008191cb0002f8801e8a0dcc000401b45c0030022a64003822e914007e0833aeb0002c88012080036d01abfc8046bdef880062afebb4000c08013d500700480640801afb08658c803e0800829002578806c0314000138,
  0x802b7b0bd2d880280800493679638803801bc28002e25ab74009e138f1000c40304c80042d9334400180802b69000ef4805a08020ed02a3c0805408001910222788038080f01d003c88804808009eb2262f8800408b8f000aa709d44019808e2d7500001c80d00800ae700d7dc815208000a7078c38802e31c77c003208359d70000988028c01b780042028a6400320802eb708ac50804808000df01a6c08042080247900106480040801549004224809802902400a0086245f000024815e04b8f802c2100374005a0d9ad0013e08032cb008d6c806808047890086b480820827deb000180805a026e14000808000c70412948040032b5c00360897aab000030806e080099b04d4ec8006089348016608000bf31b26480b609005001180800191080093500b2810026a685b4004e080a1ad002468800acdf4c4001e04d9b80036038c940012080094d02be48801a,
  0x8084e30007f4801e0813fb7000308804e04723400220800dd50133988314080042576c01080de45030401a43e8874024008280010006a4806c0800b9b00e51c8150080214f0025cc80280800e3500daf48032b1a3c0004008072770048c080240e6bc8003801d3a8000a0f882c0048027474002451876c00842d9f24000e0801e6d003148804008003015cc688800c080109d0023a0801805e3b0000e26f74c00060804c1500e8488094080034702ee608024080005908001c1027be90066080a9c1005ba4803608c2e004860801ec502e80c829a080062b0463e0800c7b4ff800020805f3b004e6480b402e72c003a08007db00c0a880e47d59200176054544000c0a543c00a6071430000e080008b08000a308f525003608003fd12ce08805a072e24000c0337840030080020b07b554806a2f1d980056038e3c010e0802d6500064082bc080008308003ad0674590020,
  0x8e66ff00005480380801ca50128148012080009d08cd10800a0803d9d025b6c80120800fb5024a6880b40812d6f002490804808019a90029a0806e08a6df9000034809c080229d08ffa483f608002510f09a0802e0801a1100e9f4800208006fd0361008058073a70009607b48c00242e67dc000e6a4fc0004208007373cc884800a11fe08000e057ac400404000bc000608003adba3a80801805bdd0001e08001910a92b4805a08b6c9f00006080140800cf1002f98803005a5c8001808000ef03627880b2083e3ef00009c85e801bc5401620800551006cf0801ac268540022080009d44cec88024037ad0005407c878009008094e10099a8801214588400e608012b900cb4880702a2c880024440190001445153800541ff9c0001e0887e40012080038f20a3a080ae0800c9547d0a480041000025173fdc805012af04000a3400c8001a0800107012d6c8030,
  0x8071cb0004b4807229b5e802d608035dd000fa482100ca64c00100841b9100036c8038080101f002cb48024080524b00184c8016664e4800020800fd3014714800a08001fd098370804e08011150023948006087e7270001388060897a6800060801d870793ec80187b9744000e18421000480803d7903aca0808a0e42bc00280800095190ee48068080128f01a30c810c080cac300012c802a080064706a74084081fef9000381f6940002208134ff0001148008080f6070028cc802e08006c529a69080fc080112d00e6288168093dc800c6325fd4012614397001a6026edc00060812dd3001838802208208c70002dc802608b868002408017ff000a408006173e6c001008005cf05af3c802c02fdc4009008146c5001834802408000d3080024b01594d0006187838007c08001f749293080325e49fc020808004190a5edc8248080281f0048a480227a2d28012808062ff0009b8800a,
  0x846b6b00003c80263de890000c0801f0d016f588022081cfe50003e48018080ce5100048c80060429a800180801efd03a5d8801808005c9005e68805c0929c0001c08077e90005b8802661bafc002a1b9e3800460806fe301062c808a08006a34c6968800c080017faf42b081fe080024b2d8e14801a08007b50bb4008042080007190f4b48012025b88008a0ed97c004e1abc1801180800fa3253998844408b830014a18aac4003c08001512a59048080081177f001124800c17000c002a19a9a800100802681000b588020080061f304148800408050e30105308038080065b272720800c08010fd0d8418804e28a88400700800517002cac800c08e4c4001a114a40000c08084770047f8801208f43150000148030033134008402ee140118080a5fb0009248062020ac8016c080011901695080660802f41003204800808092710020b4800c0803fad0200ec809c0217640054,
  0x134ebc001e021048001e03e88c003608003ad007a1080b40be63802360802e190086ec81e402b47c00ec0fe9fc00221e3be8002c080078b0084a080100800301005ac0801a080427d005f1480160d7760003e3d867400b401f2c4003678afd0001e08003fd039c2c8004039c6c000c08280ab0009e48068081de8100196c8244080391d00048c811c08025f7000a4c80be75679801be080926b000c4c8016817e000062080370107c06c80f48515d40170080b5ab0001cc800408001e71061f480a808068c501cdc4804e0803661009d80805a1eb16c001208000b5080018d06cd390056622d54004e24a7e00078080f38b0005b081184ba740008404ac8800500825d3f000cc8803cb499a000a62da8fc00da080017f31d2a081440800377489bd8800c080062b1a1880802202889c009608001cf08002bd03441103e00efbf003be06bbec000c,
  0x8062db0055c0809628d24c000411f7fc0044073eec00b8054b7c00f00956f4009e080da5f0030b8831608026ad00b85c800c18143400620803ed7000a308070268c5001f408001df30ae38804c0805da3029310805a0804c0f01db1481760800e5700769080360800c2f20ec7c800414c2d4002a08004b1bbd83880247a436000180fec7000320aeadc014813659c006208002dd008c78800a0800209015234801e080007103b8f8800e1c366400360802f4b05506080040922f6500001880080800e9b01010880b809040f9000018804408004270cc490803c69e9f800de0514c401c03653c4001a08220f70002d883ae080004704c57c807218581801140850887000140800c0800509080050b005f99005801c728001808000290800463064c69000611252400120807721000a088032080aa95008dbc81ae08025930673c8823408025270e85f08002169484000610f3600046,
  0x72e0ac00480826f2100027c80f03015cc002405796c008408005ad010d4c80123e3d60000604fd7c001e080050b00a908801a080075701d074800a08000e908005ab01a8b1004a08005cb09e54c8024080082301183c8016046a88000c08129d9001cb08024080032bb2ced880c0589038009e0800a9704fde48112080444b000588805008010a301fe5880c6d3a984002e0255c00018081be65000090800808000b316d0008070084edc100006080200801b3b025ae0801c5bfc3800063240fc00326dae88007c080004706bdc080440802d490211d88168105608005e01cd1c006045179400361b1800007e0800d4f037a64808602e0a803a640b7a4015e01c370000c08001d33945b88034038f1000140337a80010068118003209965c004c080856300027c8006023820001e08001bb06363c8002080005304a8a080640292c800ec,
  0x3b6fa4000c081b685000094804008012b501121480c00801cb500468c80020771680016080cd3100018c800eac0040001e0cfadc00461bbda8002008312c500048880340805383007590802009966730000108046082425d00011480a411556400160801541000e1080140814dbf0001b8804808000efc85c4880b4036950000c2a2288000a0803c65046df480900800ed502e5fc80780800d3f007b9c84b0081c3730019448042051150001e0e8884008c96c39400460630f00006080909501101c80620800905714fa0800c080267b004e98801208000e3809e9c80ba08005652ea890838a0800bdd12e7ec80a00800071080037103fcb5000c0824f290004d48008080064943e0048034083417100024c80020284680018028aa8004c0861c0001a081a3b900044c8004080e0b9000c84807488eba4005e08000c5487da082c06591a00162515ecc00c67779500028080020b3258c0801e,
  0x52d40000208010c9003b5c8018240ca4002e21e6d000144565f800463491f400e402f13c00120c0030004e069a2c0038022094002279aac0005030ffe000a614abac0030080e12500011480245ef5cc007201d988010408013eb016ac085820820c530002748114025f34000c045e5c003c050adc001c0dd40c0036080052f06c960801e086eab500006c80020802bf300a2a080240800cb303b67880042bfd10002c080f95f0012c8800a08001df0092dc8060100f1400063b17080018080648501fe48804216551c0014082379b00017c802208033fd00067880420839640012b8dd30000610ed140038ae856c0004080514900eae481947d935400be04732805d80805ca7001d688010080269b009df8800c0a8e40005a080443b0004a4800808055b7032e2480160879f001d6,
  0x803be300e13c801236d3e0000202105c000a1b2808000e08002330703c4804c0808231013254801e0818ee9000438802a0801021001b5480c008a6fc02a80801cb700329c8006090ee39000028801c812430000c05b428000e86f26c002e041fa0000eb6947c0022080f4ed000600822266c8f40240080039700ae2482ee08078250001e0804e10e3b4000c0800101080026b0174e50002035e8800060803437000ca4802a02f4b800b40800a671b9fe0804e0810f3f0022fc800c082574100017c802203b658004408000bf2b8020801008010a300684080ea27c42c0002080909d009b188036576784000613b67000782a5c00001e08009f5011f8c801e08086c3000ae880d008012310069a8809c0931b0024008007f700705083080800175102ca08340080025f00a4a0803208032e9045eec803c0801a21003c7c80064b9aa800240639d00042080047f08005090043950016,
  0x80413300ad90801e070cfc007808409f900025480104f7ff4002c02557c0060080bfad00060485e0080b5ff0009e480240800347b2d8ec80020d432000280809a0f00ae90801e308a8400020a1ee39000010801e04b494004c09a704002c041c84003a0800bb90e82308042080982f00081c805408041f301347c800805b78401f20805c4700adb080041ea878008008015d703b6c88018db77a8003c0ab6a00042218b1c006697e6d00016777594003808006170027ec800a5cd1e00030029640004208000293b157c8054565fd4001e08021f1050448816e099367b00000c84ca059948000408002cf066de0800e6822bc00460802353001ed8801e3ccd7400c201d06800ac0800eb91df5e080fe082a79100046c80d20800dcd00db808070080041b07d0a08008080062b1aa890800c0803923037ca88028085fc93000168803c2318100096,
  0x800025093308807e7eadd4007606b9a0001401a0f80016080047f1abbe4805a099a080018080074b0049f8800c0800337a0cad0800c02ec0800120800a7b084bac8030083b58500006c8056080b06900bbe880d80804945045b788040080010f0800445042e590036080008308000b30ba81d00600f0c9c00c63830a000a80800a1300de3081dac24144003208092a10045f880a03313980558081638b001b4880b40824a0000203b8840006061850000c031e58000606a354002a081ac5d0002a8801c0c6960003219057c006a01a3e800080806a87000248801c12a7a0002c148af800061fe58c0030080160f09db14804c0801d4b0007a4802408003d701a4b4802013420c0096024970004c0b6b08021208024290011fc801e18f388000c81e98000047a5ba8011408001cf0af050803c0800b1542c318803c08002a500ae608068,
  0xad35b90000088004080047f01c8c0800c29a01800480801fbb0a126881100802897000e08818c68312002b20823f77000a648034080014b0cff54803c0800f0b01cefc803008006414b16bc80200935a40016080157f010230808acec1e400780802c810011ac80020801069120ad881620a2674001e09c968007c02f07000a2080904f004764801e08008cb0268b08014083168d000158805e0800d8700d83c800c08005fb72f18c800208001d3015d9080824521fc00064362c000a202fc4c004893618c0078291174007e133c80009210268c00a6080017f009ab080840800c83009bb88404031600000a081cfdf00021c80aa1a7368000c234f80001c0800593020d78800c08022250099f0806608001911e06fc816402b55c02820d21a800880800943119a78801e304fec0038242e4c001e5a16a000222091b400728f6c280038,
  0x800101080023904fc8d004e29a5280006080017b0102548024080277f036d5c801a08001af09c9a0804e1bcdac000c0a4d1c0040051d5c00180816a9f0000cc803c08067450018fc800608470e1000048801e64e6e400420812ee7001068808c0807fcd00046080de080c6b900019c820a085792900017082da08002330cca2c80060374100030084338b0001b0803c0846633000408805a49acac006ea51198009c57a7500112080015d6f1dac822a0c4498004608274150000fc801208000c1080018d0abd39003208013c3077b3c80288fe9a4002a082ebd70000c0801235082c001e11562000204179a0004c18fe2800b4081857b00012080860827d4b0001e48030080306700b98c804e0800ec3001328804603d344002a0318a80140080359900e94881e00801a7b0010b8816c12fba0004208001f70703148002085e280048080013d08006a100d14900040800e7506fd80819a080097102fb548042,
  0x3eb3c000602ac3800405efa28005407590000c00800b7b07968080180c43500018080033714b56080141fcbc800060800f950c2494803008228bb00121480829a32180114d023600644080630d01f318809608001eb080050301e8cd00280800c913e0694802a08002e704d1d8807e08001af00b34c80083183d4007e066700002408089c3001298801e04a63c002a0800a970017a88046230124009c080099b013e3c805008001df08004b100ead50004081eeb10000848008080480b03fc8c804e0e2b70000408bc3dd00001880800802f510158d88046080020b010cd4800803cd240004087a8390000e4801e080006d0800595048e5900080800305410bb8804e05c89c00040804e1900ac8c817a080002911238080840492a801b60456b4010232de28025aa3564c03f00be75c000608001fd037c88801e08002e36b3b0c80300807b4f000e6c802a1d172800be2b21bc003c,
  0x804ea1000324801e456e58000e0812e410004ac804c080016703f15c8032080098f040270805811fb800048a94d3003da080378d00b3248318083d8c006a08034690006a8801a0bcda69000004805e0c4188002a0800a49009bdc803c080008b080030509089500320807f39000848803a19094400b4088e87900002480320800d0300770880600873d6f00009880e2053f3400cc0800fd301b414801a53c938001e08000ad0800287021cdd00280805a1f021d2c802c080047f006e2480100610440002a04f80004684243c0060082398f00018c800205e6f000160801c99003324803c08018a700ac2c802008044090050cc804c1b65340036035e38002c08044ab007130806408004a3004638805a0af83c03bc1280e403e20886387000048805c05ca80001e08000a7060f2c801610000290ef92880142e25900052714204005408173f30015b4800e0a8448001608002c50174248014,
  0x1206b8003c0a65af9000010806a3e643c0006080020b2076f0804815eb80000c080010f0800359010969001a08028ed001cfc802a088f26d0000e0807013860000302a9c60000c080067900bf88808c082278f000d1080cc019f18002e080a49b001efc803cd81e3c00080800d0100c5a480ca3b4420001834f290001a0800b11007a9c800408000fb01104c802a8797e0002c0ccf08005e0800a63218ebc80202e32f401b00dcf94005211824800ea080006d18750c85160800bb90f7ff880f008001670216d8800227d5f4005208020e7097ec0801a0800d8509f0ec812608021af0046c08010080006d02ec208018053a90009e0806c5900ce9c80060803a4b00c6f88004316fe000020816f370028e48046080253100699080120828caf0000cc810a15f3680108080157f00e738822c080007f028bf08038081ac95001a00805480b1380004aafd3000441cf4080022,
  0x80521f00051080c0080571f002c108048831c0000029b4d3c004013be1c00360569d0005c08003f57e4798800a0852c93000144801a1800007435710c0043df848002c08003b95af6b080de02524c001e024dd8001208bc7fb0000348022a9bed0007410000357e2d3880280801f01005e98801a0801147001f0c8240080064115afcc81ae107ef802ca025c1400a80aee940066142068001408045610004708078059540001808004c103743080ac080021d08002a500ddb900ea51b064001e080044948b71880121441d4002039730c0004080061700f324801a0801b4f001178802258f56c00d20c0060002c0579e8003c022450004e0800f4f0018ec801c0800ddb00716481640801d3f02bf4c804e6fea88060a24003c002a70dcd0002604172c00420800083142d6080180825a45000fd0802e535b5400e4080c7570028448092,
  0x80786d0003f8800a0e733c003e080013d24c4e8809a080d711000bdc80140804e8500839c80c40800ce304c17c806cb37834008a080c623000f7882e808002a10140888054087f46500009080740800b5702db08801008004cd005c5880e0ae1f4800540800eef01f600829a080077901c5dc806a0aa0280030afb378003608c3f40002080580f0019b8800a0800a1f10335c806207cf900024bd6dd800729e143c00240a088c0006081d11100053080600d7ff000588761e0000c08003c726b1288048080391d000f1880028fc9540060026ee400c64c044800b470af00000a08091f100d7c480c00804e5f00182480c808005ab0881e481600ae03c02e4089a9850000ac81b408152630001ec806e931af0003c080ae59000508800608005cf0c593c8018088314d0000ec80160800b2d0aec90803286144c002a080a8d70002988028080033b03d0c88026021c640166,
  0x8a9b5800800802e03082dc880b408018710062f0801c073578008a0800355658fa480180d521c005c08000b301f60c80a802fc0c007608001fd0f636081e21c59ac005208003cb008bc8806e35d76403940823251000384825a093980004202e7a40022089a78004208008698b2a8c801a077e0000a80800935d18cf0800a08f3b030000248024177a74003e10da88013e08005294089ec80342ef554002c08011593a3e04802208d7603000018807253e25400380802b6d0222bc806a22e9f0008608008330366bc80060800fbb00731881f0cb40a80282261b34001e097283b000018800209c09d900001c800a08168cb000a2080140802ec1005ff880425cd15400460800c61428628804e08851210000248090080594b0004a4803c08011830162b4806e08541b100036883e4080079f0a9570802a10f8ec00340800d8701db2c806608001af00a218802c080110b0026508054,
  0xec008008408003011de9d0802a0d537400160801ba7041d90802601b04c008a0800ab5005050803a0823b2d00006c810a080283100f508857616d684028608008510033f0816a0807f3100887c80160800bcf002af080020804d290014e48010080348101ae8c80320884547000028800a08003d10d1ed480182e4cf4001a1c1ab0000408075d100c018805008007092d01588046080092f01ad84807e0804193029040800e080136d00430c80100800fbb3758ac804802d9b4000608006fd08d9188050084e0ef0000688004080122b001440808008005950067c080820314ac01b008009f5c9cbac8128085ea890000d4801e1cda100016080227501e6cc8030093149100000c80420800257006e40806e026c5c06340808d0d0090e4803e0800cf101100080220800bcb011fac808c03d39400240803635000a0c8010558444004e55b420005a3007a4000e080007f0ee5508024080cd49002d08801691dafc0072,
  0x80a765000774803e0800a7f06d8f8801208004a9003bd485820804061019180843c0800d0103a608801208009c701458c800e08534c700017880040807225001d4080201bf5800012022d840052279b88007a4d0ac400100800a7b017eec8018147eac00020310d0002416d578005a080076d04df448028080007f024b9480540e3de4006c08016751927bc8020084c0400224d44e0007a080093501f70c802208000f10909a8801a080b647001c348040040e24009e04dc08016008001bb011fb884fe01d03402a008036cd001e0c803008000a705307c800808080ad00058c80120803b71012538802424f32000360800aa902ad54804208009f50cb5d08010bb4310004808033a300af8080120632f40014c0e1440064080a83b0001a4800e06e63000ba0840f270001048052619db8005c082a523000080801004a6a0000e85daec002e07f1e80008,
  0x8296bd0001a8818a1c94c40032080035b088640804201ce14004c080023308004fd0080ad000201a56000280812a6300027080320859f9300002c802e0d31100068080056506fd40814a03e1740184080267b02ae7c82ca034d70001808009a3004e60805a319be4001a0801d9f000c888010080008b23a168808008002411384e880ca06410400fc064a04000820000072ac9348048080105101986480240584b4002a080023b0090b080480800e3b00bc8081a244b34400f00800c310a9614806614c550002a0801a23001e9c801e0800607007500801a08396e9000104803608002093de8e080180800b9303ac10803408005d520aeb8805008060f50002a8809608064c9000244802282e2e8000e060bd4002a080032903180880488c6ea800a2281a4400286bcacc003807f24c000c0803c85025cfc80760f9150003608006fd006f3c803002a4bc0014d6c394004c,
  0x810189000890809408005510080e8805a0801b31000e4c805066d834006c08086d101476480a00b0e740344078614005a0832a07000160805a080276b0f3b848010043a1c0008082060f0001c480160800493166e30802a03300c0080118064019233c398021c08164e70017e080300debc0001e0ba96400220800503116c40803891e650000a48bafc000c991adc0060080026500b88c801e184b4800ae635f6400260800089199d8080700e32e0002408100790014888090080004f047bc8826cd14a60000606544c0172d2f45001a00ae25000281042200078353370004208000d362e134801408066d100dad4809408002832a564c8066080006509e610807a08003b304b8b4802a063ed80012081d3c30003f480e203e8e0001808002b30ea630804408000df010e288046080100308a87c8096983cd0008c0800a570063388270,
  0x2084fc0016088f27b0000308018080006d080011902244100600800053095a008164080047f2c8328809a0802add000e04813a019b50000604f5a4005e080003508000491f1269004208044db004cec8024080139f00e31c803e083d0bb000080802e080015b02730c80180f1d7c00060d9e7800201b2218001803ada8000a08025ab01ebac80900584340038080009509072480ea08125d7000100806a3210840060263874006c0805a7f00039c81220a510ff000010805408004cd00b9f8810602e26c00183e93f40018080047f00e97c80080801ce100355c80ea5ae6180468082b96900009881f22815cc003a0806ef90006f080180b0a00000208066c5012064801c095d49500000c801e080109d0050e8802008165430003688006154ba4004603a6b0011c0805b1f026ab8811408000ad05ce908106080cdd900014480a819a6f40036081cbfd00019880b0080019104161880eec49b0c000e,
  0x2612400d40a448c004c03642c00241a3b5c001247e0e0005c025f28006c180000d8a3410820a0929ec00180800a7500356c805e0808a0b004170803c08011a100e6b880263abc040124080089f066edc809e1be0180354cbef60029208004bd014ba4808002f0cc001e080404304960080520804897001b6c80080af32400220b9f88000c08032f300051080360800cf73334ec802a080c173002df080a8081ecb30002a0804a02c8dc00768080e0003e080d50d001214806a02b0b0007a0809c9700024480d204931800e813ae08002608016eb001aa4803a2af948000c08000838ab97080300f3c9000741e09c8019e0bfcbc03e8110e7400f208297b90002a8804e080069d00d2ac8024190034002e0800b47001ab8808a080045d066e34804208005d50156c080240361c800b43d2b1000441354580036,
  0x36e4c0014080010f08007eb012e9d40220807a9300a770800c0e3508002a0805597000c9c804e08005ad023988800e080043f00c9c480dc0800107153c2480600803d79000dd480980800f31070a5c829a081a24500035084d408000bf030cb881140800fbb4c91e080f40801faf008658800e08060e9001e44801008d30550000248042080138100106880020a7d740046d94b38004808d474f0000188042b43174003608016190477188074019f0000122906ec0022080dcbd000fa8800608076b500141c800208002390a5b18800408028d900a380804208006070c9d74803608083d700051080c609155f50000248030038874003e68ea18024408d12000142747080016599cac01ee0804451019210819608027e30c9f0c8128083b66f00026c8028080008903465c801208058b5011880806808010bb0aca5080887a3a6000b40ef1a800240800c6d0023d08032080006b02cce4808ac554a8004208a009700001c8034,
  0x6867c003c080159104260c816a08017a5011b708058080006506558083c608004bd00b85c806e08037f300252880960800cc700533c803033d184000a0e87e8004279d72400140a5d64000c019a3c000a080018500f5a08008083e3470000b0800a080017b19656c800c1800005080013771d9b5406208001bb00dba080422f6a2c0042080a6ff001f188046019b54004e080059f00777080482e1b20009e1086c40070082ffd100099c80a408016c3000ae4803a091a61d000018802a0801c09003e4c8042080003d03f93080f20800061089d7c84080804e0b00541c82ca0804c1b001538811a0802e3300448480160804e950145688006172be4007e288540005443b0a80060308e080026080024b00b7ec805808662270001a4802a0aabf800a86cdba80026080082100a26480160802e390012c080140800d2d00165880040800a810129f080060800f430fd41c8026b7ffc8000ccf85a00022,
  0x80881f0008e8801808112b700418880120800de507f104803006543c0036080013373f03880180e06b800201c03b80018270058009a080011908001850d4c9500feb6240800100cf408064208007c9047cac8050b34d04002a0800bf504d2c0801e08002770359a4803a1e02d000300800347854d308002080018d0686b4809604a380004e1a8afc000a083dd59000150801e0815b41000f54802a080006b08000e90936c100200ceb00003408375830000d880420825b37000e4c804e08003d7003b58805c08243f50008c0801808211190000b0803c08004cf00401880102d43f8001e0800a8527dfbc803e2584c0001201d5c4000408000950526ec805a025c2000320802aeb012404809a08001df017448803e08a1c4016608009e3556c8080508e0de0000a0812961001764807a080492b000488800a0801b2f069294844c03cc1c001c0800fa700924c80140463540024081188d00023c8004,
  0x8019a302bf5c805401d25c05360803ec30009d081ae0800aab0077dc80200833a750001f480ae2e48b8001008002650086888090bb2d38001e03cdbc009008058bd00252c80380802e3f02f1a48030080015d08002870210bd000c5be6ac00220800f53043ef080741ac24800100809d27000f788008080496d0149f880a24aff2400de080040f109718810c02d1e0000e0800a7f02cb6c8006b2da68003c08021350bbd0080160f7d0400020805197004070800a02cd5400ba1800005080003b682159010208002cf11516482280736a402060d6dd8003476bd80056608000ad017794800a1ac9a00008064c30003a1d0994000e0800fd30143008010074460001a03cbb400182ede640024083bd8900004480060800d2b0247e8802808000a72ed448810415257000ae1a6a5c00400800251032274803208046c70012508028030b4000d2089de4002a,
  0x3bf1fc003c0aa274000202e5b800120a3edc003c08022250017a4812602b990007e276cdc005a0800cc747674080160801a6b000ce4801415c8a400540802b97000b74800408aa2c01080280440048080006b039edc803808009d901aa2c80700800529060864801411ea440010080020b010c14804208001076bf280800608000e3019e9c806c0801229005a0c80f20801169000de881c00815a4b00010885de15dccc002808001af08d2acc0860805aa9014a2080b406c178003a0800185031fbc800608227800146522100004c4987800626eff140004db22740008294a9c006a0800eef0b23f8800e08004690253ac80425216c80016ac1c64003045cbf40050080d537000b8c806ac96df8004e0802089003d5c8030080089b1bbdcc809008008710e5c8c803c0d836c00d208001f710b180800e13bfa4003c2d5ccc0124,
  0x228c80184705840051e085857300002c802a671ff000ae0800a67016d5c802a64dc000030080124700aee0802e064f7400360800649005fb8803808011ef042aa8801018f3a800a80801ab9001488803e124bac0022058218002671c6e4002a0802eeb00398880186faf7801140800c070115c0802ea7790c0002080014b03cca08024080102504b83880ac084148b0003c0809603ba24006203e69000fa0a2895500000c810806ab54000c02837404d61dcbd8001c08012b3138030805008006110800851002cb100521f49dc00060805f0900420080a2080006508004cf04778500500b811400126aa048002a0800503d9eb44807c08000b501bb1c801e4525b0008c0a82680058080425300ce58800804c0b800160802fc30502ec800831bab4001e08004c7012160800a059a2400782be51c00320f3b38001c08003590631808096,
  0x8025190014d080020427e40006080063d07b340800c023af8001c080b393000c30800c080963b0042d8800c2c7b40006208009770035448042080091d1885b8800402a690000202c4c4003c047e24006c080089f848fbc80640817d4900015c805612e51800540803bc3015500800a081a7590002c4806e050170003c0801039005ee880e2080260506dbe48036080341b00d2d8807808022630056e88008080139f00200882dc08000f108001390bd05106420800d2b005a3480588c280c001a080059f00a8c880280805f99008178801a08ea54000408013f3012aa480240a6b9c00121375b0001e08007eb387aa48006a9fa5800023287b40028087934b00012c800221aaf0003a098e2c00fc020ab40066080079f182028808608009230025cc8006c8cae0003a35144400260555a000340801d39017f28803808007ed660f2881ba080667d004c2c803c0b5d4c004a,
  0x6f653c00280513e4001208005b304387880d2b63eec006c080344503402c801a08006411ef08880b80800b990029e88006175be40056080006b32f8c081540878b4700016880e4344250005008001f300781080e850f82002d258e02c011e4c6e00003e156b5c003008016ed0031e4800c08bfc5d00008c801e816af0029e023c94015c08053fb0004a4801408019db0cdb64804023ba34000c2579f4004a0be0d80066bd27d40036760eb0001e096a54001c1685ac002660db50008a43d59c000c08129b500044c801e16f14800780802d1d01ca988034080159110bdb08002af921c0042020e18000408021e5118d40800e08070630002d4801e06cf5800c4097b600102084f2710000e4805c084a2df0001ac800a911f1000860806703007b048046080017b2e1ec885e20b95d401da08077710010808018,
  0x1fadf000b45077c8003008036bb022068801a080127d065f0c80420802fdb011ed0801239440c00c00814a0100022c83ee08003290159f0809e0801f9d0101cc8018080215f04c624801e08000f10136b88046021864005608090df000850802e08005170036b4803609b958002c080103d001c90801e080042d09b00c800c0804fb700097c807e100001716c600801c084889900013880180803cf7004a2880d2325efc001403a7e401ae081e2bd000f908098080045503cec08310081d0810002a0805a05cd84002003a96c0004081034f004c74801e080170f08cf58801a8ab5240028080fa130002948014090fb8b000014808e0801c09014ca0803208002835637c480ee0947a00090080248500084080180804c4b0307b0802a019f14001208095cf005ce8800e0c59bc02c42f248401f20800c6d78ae70805a01c2a400ae021b80001008000fb32c5e08110034940003a080115f1722fc80e0,
  0x80b64700015080300804bf700a710808a2990dc0072072d6800540b5230000c01a83800140800815d2cdf080a00802287087ff080120627e400a208002330316c880020e1034002e08297670000d880381c2e78005808000ef52a3e8805a100e0c007408023dd0052dc837c0800101b999ac80960836ea10002588054029a000032080211300304480306a4d2c0354081001500052c81443de47c002205bdb8005c046450003a0800125080c4c800608279ef00021080060802fd10004bc804e2ee408006ca8c870000e0800d8524ce8481140804a8902aa94801208351410000b8808808ad25b000018805a08023530047ac81340800dbd0095b480940815c950000b4805a2ebc600036080214100a5cc80546b0d84011c08006c53556f480120801a510016d0800a0fa014000c1ec6240096080279b02b6f880380808c3b008998805208210401ac0801a6b00dedc820e,
  0x801ac9024580800448cc78003c0800065065100818c01a3b803cc080d783001b3081fe080259d021d2c8192080035b02dab08002081e75100016c80061d5a60001808f722500001080540824be10010e8800c08001d30315b0801e0869a670001048054080042d00a8ec8072080038f007298800a0cb6ac00500800f170012c480ba08044a10040c0800608000a75dc10480121070f0006608019ab02420c801c0ea8c4000229b5080004277b00005408005fb1a14f8800c030fc00032080017f00e27c804008000e9080036d03bba500240f4254009e084644d000058801838fa08006c08000670569508016080909b008694805068a97c002808007ed00b6dc8032080059906acf08228080058f37570083a20801c810202e482e20f24e8006008001a5080075100ef9900480803d9d014078805a03d2ac0028841aac002a08069a30219f08006bfe4ac006608000e3080013d0cd4890048093febf0000188008d962c80004,
  0x808fef0004a880400800fef0011e8802408006cd0084f0800808002ab02018080ba239c8c00220804c99012648807e0fb754001e08019511bb4908294db6a38008408cfa0001e08008ad0c4c5c8002341260006c2f30c800120816bf100023c805408149ef000b14806c08cfab500001480300801e0717e78480060803b7b006e98803a08003a107512c801218b4600026080edd9000224803652bf68001c080010726e5308050080fd5100109080163724ec02b80800a6fc83a2482fa080001d080015bd5a981040a04e6dc00365621000004080445104bf18800c08006ad095760804208002e701e474805409635400060809535003f48806e18e6ec00120800c7351e0f8804008136210001088008080a2290003e8806c08008e1003ec08066abb1d40004277a4c00322af958001808013eb033e98806008363010001d8806008005030066f8803c0801ebb0087a0801208024fb0301548016058a700008,
  0x43b800222080019902731c801608058d502d990803208535f30000a480460b8c20000c0840faf0003d8801e2548a4002403e2ec002a08017cb0046b08030080a53b000870802608075bb001c5480360803c530157b8802e0203c400360da1f0000c0e04a800801edbb801383186b8045a0801b9d031f44800c0800b47002a6c801208028970e0658806eba7f54000418da7c000c08012732fc43c806c0800377505164806c0801aad0483b48020080217d0013b4802a02ceb8001c077760000205110c00400800ae503c41480320800a75667e68818602e3e400fa067a8801a6556f7c0030084f57f000044801028acdc00320800d01004d388030081039f0037e8806a04d8a4000c080089f01269c800e081e26b0006a0803c0ed098006a0800083080036d0ad03502840808eff00151481e0080128f00200c81c0080be79002afc803807541c00040800cf70191ac803e,
  0x80303b089c10820008009f5008690806a02aad40230443804013683697001bc054fa800626125ec003005bb2c002a0801f75002f80801c109ff8001a08022f7000c7c801008007bb002ae480d203c6900158080da05006be080a6080b713001b6c801208038330003f08090080005903d7d08098081e41b000520805408e74800100806157005778806e29d0bc033c08008bd026c2480fa2cad50002a0c6abc00ec9c09640046a7203800d403d6f000820999f3700000c804208001a329aaf8800256192c002a06f670000a080049d026154801208026dd03d6f880bc080102100c5608006080019100abbc80820803f91026b508060080031d080038b00d6b1002a09ceb7700000c81a6080e98f000130813c080c59500034880d2ceca0c006208007cf01037080100801d4110b870819a18299c0288080041b16b3c4803c080be8d00119c80961a630800160807a9b000ffc806e,
  0x34067000400806da5009d5080f002859000560807217000a64803c07f7ec003001a35c000abe0038002a19134c00260effa800a6088ec9f0000548204661fd4003e081eac90001a8801ea6178c005a0801229004c28800605f284000c080035909d51c809a0330c0003608070190002f4802a08006113e5800802c07d218001e037a2c0144d3ea4c028c0804e1700882c81d40803f0b03bdfc80cc08000a335a30c809e0800d1f062e3080300800335013cf0805a080120d0017b48046080799100033080a203599401b80805c1d000c1c80160b5b90011a55290c003c08ec2c00180802a2f016524806e04bad8006a080040928dae480060264a800020800b47b95f0c801208001c11791708018080031d0090e0804e3947a4002a1585900030080ca25004af080661baf0c00180f54f400360800b11241f1880c404c3e00048,
  0x801e01140504801c090054008401ef840032080027704caf0800a101c1c00320801543003a1880040800061216c3080846805380044080540007c0800b6f26ddc881c408001c1013b4081a217847c02cc0645d4029a08006d300379080280802dd3049ce080060801039000f3c8050ad050c007608115b10002b880060986499000024803c4d213400560812cbf0000c8800a9a923c00480806d0f0005ac80481a325c00aa08000e52760d08006080a6e70033a4802208024af004bc08060080e933000780805c020498000a08088ed00087c803e0801f0f008de880301208d800c405a8d000240807957009c788038081a5ed00075880640800a8b02139080900802b6f000630806cbc97a801c2238224015204a510000a0800107b4d584802a043f68033208fb2e5000014802208002a50de1e0809e080018d0797bc802a0bc3b000282be84000ba08001fd03492c806e,
  0x80962f0062b88278032578018408003fb080052700c36102220801b550065ac81ac785d2c001e750308004c0804ec10045f0802a0801b7f0134ac800cafc20c006e0804783006628800608003a98d2eb48016080047f7a7510801e0815c7d0017348002081670001c0802051063a3880680805dfd01ed58802e081370f0004ec800208007551b036880c60ad9e4008408011a7139eac805a08007d30c1180800a0801d63000e7c801e112110003808006a31501c080fa09d1b1100000c80aa8664580250080143325ee2882ba02b6f400480251fc001c06200400240801f75006924803008003d10213fc801401fc1c00100630b4001a05d7d80010080028d0a4e98813a080022d0bcb1c80d8080f65b000154819801e7f400700808341000564807208010c903e040801208020271735d4805a08057c5008ce8802401aee0000c03b71800020814b7b00014c800c081040b0014cc801c0801105002f648020,
  0x8229eb0004f8805a080051b00fd2c8134d5c10c011808030ef00cccc80aa080008308000a3658439001605eee4000e080246701c3f0809a59391c00147a66b4001c0810b8b000bf4800c092bed500000c801e81d608002409282000060800565006654804403c16400060800617047b008004085d7510001f88044511b700094081aef3001638808c08ee53b000010822c080b9a1003dc883d408000c1097ed0809009034e9000010804c1bf9d80024080bbb1000c30803c106a5800023b505400160fedd8000e4d896400c05d929c00480db58c01c208000ef0800283012f29004c30a440004a0bee640016080124700318080743c9218001808002a500cfb8818c0800be92a49f0800c06707800162d978c0006080000d384000801404445800340ae7b000060cf39c004a905ff00058021a2000b6041354001208003a100e0b0801c,
  0x80010f0800373023c8900080f5ed8003408012d1013890801208015c5023154800806c5bc0006080022d63a25080180806d4f000a40804c0804e5300ad888108080686b019188800e02a424000a080ded10002888008c68ba800a808001cd222d5881a42a214003e2080011547288480b635daf0004c080cde50002588026272d2c002a085b235000028800a080061f043a948008085114300034c82042b4ffc01da08019a3040318802a08000bf037f64802a0800337005f9080120802dc501000480820985080030019ab8002a4d423400021acc3000100830a0d000090802429719800180229f8002408000fb04ec3080240507a800660808e630019bc80121b59b800e00802b3d012a7883fc03f32001c80801639001270801608369050000cc80240808cdd006fe4803c08001df0db594805a08003b3016bf0801808004190036c0803c0800c25065f28800808001cf08004690098f900287404780018,
  0x8001390c11ac8018a7f8a404d005424400100bfcac001808247910000fc801408047ed0008bc800632ffc8000408072670037e0801808016af007fb0801a081720300013c80b808003b900be5c802c02440400100800d2100161480242a32f40032083cd630000688040080017f080026b0190090204544620030227a96c000a06ca08005a0805aef001aac8024067f5c002608372dd000040800c0830c3b0007a8801c206af000f20800745002b0c800c0811731004a6c800a65bc200030763680000c062928004e08022f700756c80d2080011b0cdcf8801203ba84000208004a3123e00801208904cd00002c802a08ed05f0000288004430c80007406e668003604688c015042412c00ca0802fe7000fa882640563700402024aa40002057458013c080018d3a8390809250ec1c006008f913f00001480280800bdd10584c80180480cc0012,
  0x4991001480800095077a00804801e6300120080b13100015081be055bd4002208003fb004f5080240800fb524bf8880d402cd80009a08003f1080051500d83d025208061c9000918803c30e91000200ae0b0005a01c124005a08002dd84b7c8800c0299900024146278000a08024d7032784800608030d7004068803c0800eb10043b08008080025f029a80801e508f9c00526385e00006080281f000f3c801208001e7080023b04011100840800d010019c880440806845001f6080be11e494032005711c00de08000c708003d105ccd900d2080c22f0011bc801c0800d8d00ecac8054082190b000c0c8006080392300ca3880420493bc010208008050266d080120800223362d24811003e14401ea084dd790002b8809cb49000000e080585d021974802a0801307018e30801e3c172c0030080010708002f5094a7500520801369003e708018080074502ffa0807a08007bb0790cc802a08001fd01dc78801c20a1200012,
  0x12c510003c4667580006080648d000bc4801408002e70bd634801e0803217001af8806008003df0058e880162cd66c009616a130009e08a82c01d4082038100007c800408004eb0352a4801202a300004a08a844003028b0dc001206731800342b3c8000b408009073ebfc880240801b230c71d0800604865400f6047bf800aa02f224011a0800209012ef080640801c19046cc880300803b4500340880660807a7d005304802a9856f80036379ddc009c7cbd74001a1e0730003c08024af0013888070304ea800480800185016db8802608008ad58d63c81cc080210d0070d483900800751a21c4480d80800065156e7c803216f5d000580874ab900018080020802f4d0207ec80a8086955900011c806a08035990048d8806208001191a32fc8006c9504800f4082f6db000060800208042c500112c803c080b165005e0c80060800ceb03a7c880580800bc300646880ec,
  0x828b9700045482880404d400160800a7f0f6e5880080804fd90010b8801c1e786000240803f410006a88008037cb8004608001f300bc048014080c29300106c8034080013d05775c814069fe14009a08012b9303f4882760bb2cc02c604bec00004081ba19000dc8803c0800115049ec0801e08105cd0002648074080cd09000c4c80164a21d0000826252000066c2524000610a108002a06904c003a08002bd00bb80805a644b8c00541fe32400247d274c002c06af9c005e57430802be084e49300012c80080ec1a4005a08160f10000b8802e781b0c0012084c13900010880a808017bf04d9b8800808022f702a8f880546c4100001c08016130802c8806e095ea2b0000148082080060701df8880e00804bf70005f8848402c6a000f8082e8cb00079080360804771010b648064080b3450051fc808a201a98002606079c00420805b190060988004,
  0x57f0300102080032b080037100c74501b2118a0802881385080016112014000c08009c7008e2c801208004551d2350802008743001620804adb0073cc806608001eb080032b042fe1000c080545f00425880280800469003fd8802408011ab09b2508072081c4bd0000cc805cb2108c00f0744544002e1a9028006208033ad00cd5482b208002411ad410801854cd00007608001df5a0654802a078240008005c6c000700801c990229e0801208004b103582c8048080d06f00417c801208000430f0ac8804e18519c00060801cf9003120803c080d721000888805a36b3f4000608009ad00d728802a10006cd004f44803e55e0f801e405e05003da4fa7d4001808002870092e48010080462500e73c80120818589001b18807a0801c4500be2480283b2164005610000353037e8801208004bd14dba48070080006b03a14c801208000c5080042d02b29100200814473000af08070026790002a33d46400bc,
  0x8222910012f080f6466f2c00260800b5701e338811a0800209094f0c80340800d4f1419e4802408004490e442c8014100006b45d8448052070878022a082c4fd0002fc80420806efb00023080d2080006108002510310c500368e4aa0003a0825505000ccc8006085cef100006080600c73e0000e08017270769dc801005615400620820bc1000fe0804c08003fd00cd088060080065b55954880680802f570068088034022fb00138080003508003ad05d12102784bbd50013c080036d165cd8808a02e05c00ce08018e501bde8801c081306900021080749574180088080052700316881b2080009501df0c807c08001df009e64814064dd34001208291830003e8803008015050063b88028080b37d005958805c0e3210007808000710e4200806408017cb197148802c0a382000180803e87020d1080780800223010dc08082083347500009c80861151f000340850ca50000a88122080045520e1a482e00804e8b0005648048080cf5f00240c8012,
  0x8002a517505c8138080148d007b9c80200800233080035f00a625005a08002b3015e18802445e39000520d9f8c0014019c54001e026998004e9a2b6c001e1f37900012080100f39ada4810642252000483da0d0001a080015b236ee480480800e590059ec802a27f2780052226e3c001e05c11800080800dbd37515880069465ac005a03ab6800d2188b9400ac04329c000e0800101080042d022a51000440a2f8000c088b8550000f0802c81a2980136b73dd401ee0802da9001ed0809c1dcf78012c2e55600022081e199000084800208000e5080015b0101f90012080010f058de480700800c3150841c806609cd6b1000018808408000950541808152080bfd5006d7c81020674f801240806f3d0016b080020980b401f211f818001c09de90003008011d10c77d08174080095f1a434880c808006f1027268804e080177b00172c801e08069d30047c08088,
  0xabae400660804ac3000af0801c080017f05f9b88006080030508003b90174550008a7320c008e0800223bdc480802605a5fc003a0800409004ec0804808676070001b0817a094d7c002608000bf038830802e080625f025aac8008022b04000a0803be30070b080200a6c10000408003df00a8a8801e0ac489b00000c810e0800209034b9081260613d401400800b1b0018ac819896afb403fa08008710094e080b002b5800030080427d008f60802a03d8dc000a039a3800080350a80006080d7cb003a7c801608003710186f0803c06d7b80002080093558f844804607120800203d7018002404dc600016080146f088ddc806c280000780f994803608003f5006c308044082fa8300063881b4209580000c544db800200a8ff8005808181f7000ac8800c0806cf5001b60805c02fd88004c1a1990001e05efec01b0088cca500009c804ec95b0803de,
  0x8002e3021f60818008274c9000060803808030e5001e1080120800287080034702d135001c08131a10017348002142870006a080460103ac5c803e0b2ac0002a13a5f4002808176ad000774804208006fd00bf58803e023a8c003a050ad8003e053da400d20801b7f02cb2880340c4260001e08638bd00018c825a0807d1b00593081f008003a97e11708026081a7f10000ec8004090e04021806fadc006608082f100550080faa25814014c06bec40012037e100018080015108003df00c0a1001c0804e1d000d38803c08008a5019bf0800c616e180018080b915001b1880420c6ccc00180675cc0096111438000c081435d0000f0811c072fe80006080030100c274812c184e9404500806641001ffc80f668daa8004e281bfc001008010a302ad74803637d220002a0856d4300030c80c6080622700150080600800517092640807e081a32d0000b4800c0b00640038,
  0x83953b000258811c08684eb000040818a72d974015e03f950000c080284903d1a8802206ee44001e092898001e04488c002604f7b0001c04b258000c0805cf9000a80800c08030b9000648806263904c005a2feed000521ec47401344a834c005208008e9474e4081be0848bb300015480300803daf008384800a08033c101fbf0810e08019a300b4fc806e08004070156b880045909d0055812f2a0002a0800e1d00b994806e02a77000a6080030506faec801a080004705e93080122d55ac0012369ea8003004e838002a332b2400040800175019b24801808012370259bc8014080082981dcf480185ddc4c002802b3d4009e08001f7172b68800a0803b7103c564809e0ba1d800520809e0b00056482ba08024290124f08084204928005801f038003e0801297004a74810208961c300009881aa0800e27188354801c08015430022148066,
  0x16d6700008089d4230000a0801c2d8328000608000a7758f348006676a10003609582610000248038080fcfb0002448046080c0d3000438807a08193fd000fac801008bf1430000548056738518000a0801a2d043a64804408005ab00a98481720800ffd011bf8822208e53c023c5c81540036080283f07f540801008001c922182080901f3500004e3dab2c01a6500af8006c01c64001542499480026080090705b25c8016080055d038fa0801a080106928fda4801020b88400a408026c30526f480d6386088011a59cde4003ca9c8b4004a083f07100026880101ec4980050080094f040c8880a0442b48013403e650007608000b308000c70151bd026c05837c000a3f6678000e080892d007ba48030078a4c006008008f9017824800a0803b110019088002081231900042480ac01ac94005605ad0001cc080006b1853b8810a1a69d4002e,
  0x6e36ac00ce58e5680046080f21b00557481046dc8a4005208021dd03b1f0800c0800971085de8801e07368c00060943209000030804a080006d29833480484fb14c001e0807a57000bf0802405c55800400812ec9001e4881640808e73001cc080b808005ad018870805608001a502adb48016080521f0002b885d00800b51030318802c081593b0001008036080f1e70007548004065424005a059868009c0801a21000f60803c34a4a800f02fbf080086d13e24002409d3e4000c08668cf0000dc8046080007f076110803204ae0c0076081ba15000300800608048a10024fc80062638380008081e680024109c90016808001fd00a9c081440827c83000c3882a00800593141838839c02444000faa6ffbc000e0818ed70004d0804219831400040801a6b0008dc80360800773029148809ec82db40064d4475c00841c7e2c00120800061080006721e6e9000c,
  0x3dc98c012e3685a000280802051012330804a0850f400520800151080035901e529000cbc3ac0002602f6fc00460801e4d01d628804a0800bdd001604800a0804cfd03ec4080360801a69006d5c8020080033501ecbc805209d830000c08096a90003788056bbf42c027a594eb8048c080002f06d0e080960803e0f00c92480fe049808000c2a19600010080000d2ad8c080b605f74c00fa080004308003cb0542a1003e0800cb900211c807c7d66f4001a0882ed900012880400da9b8001855f908001a059284002208012b90014d0803ed8d1cc001e0800977054ba880a00800167208308802c01ea40000c08019ed0871b880180416980046c1307400080802a89002f5c80a60523b0002c0d65c8006c0802485079720803c068a8801b6025304034e908360020e0800fe9002d3c803608c4b3700001880428c6e1401081f11cc0030,
  0x180e04000e03f7e800240dd8a000220801ee3006f8480682f55040046080061700fa80806e04a44c05108a24f4007058677c00021e1520003008000b5080025101f7c1003c080329900a618800406b7c00024033e2800361cba2c003008037f303c48c802408001a501608c83200806d730065d48028080043f295d0480fc0801f0f06c8f4803c08005e701020c804a0800c41980ef08004080783d00721880200849cc1000118805e3a3ac4007208977690000188024afde2000ea0814bf3000c9c80c0377c4c00140801a210018ec802a07dd100030090232b0000508004080003d044f2880540767400006080083f006ec4804a08001cf08a0e0801e01b914002835fc94004ac1280002100806e810028a0851c0f2d980052081598f002f94807260012000860f51bc00240f8bfc00100800905b17e0c806808009f76482748078080197902de0c8058,
  0x80074b003588803225d624000c0800ed100115481d20236b802c00834b23000458802453c410000a080199900099c8030207d74003206c748000a083f48d00009c80180f14940128080269b0835b4800c0c08b4001225205800a0081286b0000d880d81b42a80032080dd9b000314804c2166b400085c4ab40006651340004c1f53d80102080f99d00186c8162080006d08e1a080de6d26fc0008081806b000a1c80120808927000370800a0803551000a14807208027af000b28803808001b711e38881180806571012a98802ccde680006c0734f8004c080018d8c3fd0801a03e6bc027408071d10115ec823c0807d530008148004080510d0003b480ea08017bf003d2080120293c400c608000ef6312f0800e59cb84001e37e7e80060138518004008005511e2358802a0d158c0090080122b006ef4803c0b66c400740806d270112cc8280,
  0x801ebb1162c8803e04670c001608001c115f8d0806008002bd08003d1008431007a3d7234006408b80c008c6f5aec00dc3f6504020a080151f0344d0816e01a4b403c20802807016c7081c008010390013b0801804b900002c08007f701cac8802a13946c00120800ae73cb65080400800fe90191d080081abb20003063e7400004211f680026080067f0069dc802a0dc95801000848a750000a880de0800035080010709c235000208031b100fe68801c080042d0041a0800c09ca98001a0800c8300815c80a2501ef003be096b9400022d0d70007c0800a390866b880da0814a2b00077c80300592f4005e08030c70037f88042614cac002a08324a9000630800229be4c00f47c1cc40032052ca0000c02ef18003408001190a3c208044080595d00ec6880160800fd300b2748032704908042a0804f85005994800c0826581000b04804a0890780058,
  0x101850004a1081240006083c6290000508012080041b02706480180801ddb04e344800c2f0d5c00040d824c000e08adbc1000020806011fa200034080007f08001fd17cb69006e080142f00d2dc8238cf77c403263731e0022e08009e307f0b4801008006fd02240480f2080033d167600803c29e3e8005e08039bf0043a480182a76ec00060801cc90b19f080380800b8d187ea0802a0d782400062186c000040801159002bf8800c07e8a0004a080028d04741c80d20800dc7041ba8802e0803feb02eddc8006080008372150080f21015f4002e080b8a5000240804227b9340018080699700045c812c16a13c01fa08001753818c081120800ad90082ec80ae0800c6d005f40826c0200380102080015d039b0c80b40803173001cfc80460a2030003602e3bc006021d0a400080801b5903086c800608065570051888064180000d3e75a080080800eb90f1c10800c08016d91012488010,
  0x8076f10054ac806606c598000408065fb000f9080f8080022d073e208034da2ba800500b1a28007c080002508006830d8d2100b6080118300152c80300c75dc00660803e0904afd88118080003d04657880800801a7b05e298802409c87bd000010806a0804513007bfc83e009fafc02920801aa7004998800c08038c5001f80800c0a1a7800120800a399b00f480560872e8d0000f8804008a98050000d880ba08057c5000f8480180a59f3f00000c8056080082305a77880840804bd9006f40807634c65c01d00800137080038f01ef950030037c6c000a0803aeb0012c0801206ee14000e02bb80000601b64c00062324a80040080856d0002e88002267d0c003c0d800400280814731001464803208031c700255880460804aed035304822803cc8404941aa42400be080059f04f4b880ba08009430d61dc801e0802d1f0017e880480812ce50001f880060801cb501b2948098afcd8c00be0abcc00078,
  0x80017f0860ac800608006490a95608050080044f078c808046053214004e081c6210005e8804808001072688d881ca08219a1001124825e029e88002808236f3000f18806c08000e301041080d808103bb000420801e080127d00138c8036080017512c0a8801208027e301f98c802058d50c001c080380502c5ec80540ce8d4004208055d9000ff080a81fb06000420800b99047d84805603a0700106080030101cdac802608586fd00002880846a4390003a080741b000ce4800804d654001e039c70002e082d493000b34807808003e50071c4805a2c61f00050277f1000ae080214f0164148054536c2401c00802e3309351c81b2085b283000218803001cc48004c080c9bf0095d080f60407dc008a0476700032022acc0118080f2bf000d8c825811e61400ba0843d8003e08072d90074cc8064080051525029c8054080006d0217d4801a04b4d800720800d2b65a62c8018,
  0x6a1e4003c0802cef02c18c801201a0d8002a081ba39000104800a0800853015ae080e008020fb13e320800636031c0028027a740008081debd0008448036089a07f00008880520803c3504d604804a18511000223089f4005c08085ff00100c813203ccd003100b115002429f342403000804eb5008d04801c0938bc900000c802a0800059080008b15ea0100aa080150511356480160806857000a80800201f04c001e483940002206f08400180a2471100000c8006a4d840006e0800f5900190480240bafac00363aa510005e01d3dc00920801c4b055210816044f9d0005a0e5d1c033805200c003c3e70d4001c08005ab13f0a480660802ab9002250803008006b9007e30802a07395c038008003c70a7d648090025744012c2b013c000a42a0b0000e080080520f8c4800a08007615bdb8080c80811629000b30802a700a4400b8,
  0x88d30700007080600800e95223c1080820822e7d0007bc801ed4535000a20807a4b00108c80140871b3900004480646145d4002408005ad044ae480485effec002c15f60400106bcd6c008608003b30ccf80803c0804859001eb880540800aed0576a0800605a38c003a061c20004e33cad40012080008b0bdea0801e34949400242b0bb40026080028d0206f0801c1ee448000c1d490001140803e8004292b0a40060292a3400180805f95003eac80505bc30c004c0dde8c00ea081dc35000108855e0452c40006080fa9d00171080140805ba3003c58806a0800047080008b109a65007808000290563c4803c0800dbd02efa4802c08026650006d48004080097736534c8050da7464002a081b97d0000c880222ab04c00560889c8f00011880460805c3300a26c800e0800239ad95c0800402b0c80092080b1e50047d4809608025130012f880300812ccb0001288012,
  0x9df2c00980811183001da48060022a740046080cf89003048804408027e30e43a080a208001c104bd34804603ac500044081370f0005d8803c0b0ad0003679bd04003a080134f2b1b50804e0802e03006564802c0a2604016608004930199b080020a60e40100024e1c0158080e219006904824001edb40040163b6c012e1412e000ee0803bcb000c2480600801bbf003414803e4e68a800220997a95000024800e038f4800be211f2c01dc0579d4004c28ce5400140805a0100035c801619e6480048080224b002928810e080090500471c80240800be90339b4801e02203800020af8a4002e08008cb0523088002082c6c500017c802208001bb080033700e911003255b0dc0042080092b008a9880b208009d90cdd94800208000c5016b20801e084fff300006480700ad1e400ce0800cb900128882223110d4026a080033b3a20b082940c4f58000c,
  0x6fdf800380a008d300000880420800df3089aac805e080009d080017b02b4890002080002f08003ad18f75500220803a2b01c2c0804402c3d8003a021ffc00686b93bc00b8baea24002a0800281031a1080b61800011788a4c803a0800355035430803c08002c500d8188062111ddc00d802036c01aab82e50003a207774007e0433e0005008010e7006e808046082f2df00006c80900b514c0162087660300003083a48cd1e8003a030e64001a080249b00202080248fc3180030066ae8004e087d34000408011150d23b4801a069460000457b2380026080f19300047c804c491b74000607f158005405d900002a0812fc1003e1c803c080020b041f64805c334ed400120800ad904eae8834c080025f0d4340807224288c003e38f360001208045f50015ec801008002c501dbec80241fe5dc0020b64394003a08001914691a080de,
  0x2122003f601eca400168ef0680024080085f003480801202966400020f651800be0803e6303c99c800e0800c0b118fc0804608061b500063c80360800de700e0e8800208090b9000604808256cac000681320b000100800d8d00b4f0805411abb80024080005304182080200800ce31ee960804601ad0c0014080b71300020c808208f37570000188024080220902f16080fc07c7b800a80800fb3023a488006080017b02aeac807e95f97000e60267640064080008308000bf79e30d00620809a6100018880360431cc00702e380c00f6652d4001ee0c6dfc01a808051250029ac80200800617003494808e,
]

theorem S0 : RSFrame.seg 52065417000000 52065417997556 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410510041154414055555455515151551514555555555545551455455455551514515151514555555554554555451514555455455555555455555555555555555445455555555555555555555555555555555455555551555555555555555555554555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065416991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52065417000000 52065418000000 52065417997556 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410510041154414055555455515151551514555555555545551455455455551514515151514555555554554555451514555455455555555455555555555555555445455555555555555555555555555555555455555551555555555555555555554555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065417 * 1000000 ≤ n → n < 52065418 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065417000000 52065416991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065417 <= b) (hhi : b < 52065418) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065417 52065418 RSData.cov b hb hlo hhi
