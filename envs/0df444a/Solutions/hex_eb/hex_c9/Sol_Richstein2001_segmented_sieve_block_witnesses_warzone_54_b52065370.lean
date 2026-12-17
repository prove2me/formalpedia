-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065370
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:55.094431+00:00
-- url     : https://prove2.me/submissions/3d1a080a-1e2e-4554-94c5-5410e2ca4722

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065370. Every even n in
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
  0x93d308000202821c008e0be99800120688bc001802b6a4000eaf52780064080028d8743508086032254003a0800b114904d0808408002873308b88006106adc0018080e37700027c801439d684001c0800239011454805c0801aff00671c802408001c13eb3fc802a080031d008458803691226c00060800923088220801e191aa4002a02bc9001fc080346300043885523715d402ae08031db0023a88028b40dc800140851b590001a0800a08114df00024c8048a468d40018156ccc006221eba800069e28040010080077901e51c8092cfc218002a14872c00303355040022035580000e08011a702f9b480240800ffb290b0c807c5a858c001e080004f054018800c080481d004fb080260817a0100168480360806c830146c8800a08036d100224480300803aa5001fa480441af4bc001608003a9035f7080500800443072fb0962c,
  0x80048b008688808c080a9130008c0809604b4240106080028d0102a880320801e4911fd04827608015651957e880d007d208003cc83160002c080696b01331881022dd85c000a0801253004950802a0800d8700cfcc805408025130dd0648036080025f012978801ab2dad4000a0800fb300b700804808000e9013470801407e9c8009608001910200e480120800049820358806040ee6801e4080742d0007508606ce403c002c0a5d04000a478698000e3b3ee400700804789000e4c8014080357d002bac800c3cc034000a304308001a08032f300173c80401670f40050119e8400820996f00048a0ca4000320800d3f0068e480902145f401800dccac00061696f00016080668b01352480140800dbd05adac8028080017f0c24fc811cd338c400765fda3806603c2e38009c08000b306ced0803c0813873002c88804a06b23c005e,
  0x8005e70047408444024e58000c080191514b920807e131ab4002608000d308000ef019f49001608045f703c294804e08003b9003c90801e1bae84000666de78004aabcb6c002a0810f0d003b6080541574180004080025f1273b08014089cf790000b88088343ab800aa01da3400b40801d390009048012082d9eb000058807808008051a5618815410d580002608004cf01bb848198031a84016e58049800d208046c701f84482ca869d1001242000005670bd8805008057130002a88066080002b05462c800a86bc68000c3c7c500042059c7c00683206b40028080044f11e5b4805a0800abd004728802609e6d400163e73c0000e08c3bc5000074800c08001b700adfc80460800257084a8080140d15d8001608000c5231ce4805a19a92800bc142300044481ad18004608a62e900002480420807721003a08800c0800e5d1c51b08012118134002a,
  0x97164002063031c00488924bc001e083e6e100035081026f539c0046080eccf0003c08008116db0002808010b10044a0800c02adc8001e081f1dd0003fc802c080038b12c8a480360a26c80036080007108000e546039d000a4d9c28005c0800a574c4d5080940801c8b004bd8828a0d5a9c003a08003730140a080b60460ac00d8080016f00b254802e080e76b000d68857c080006b02c070803611a36c0002668980001808009c756b5b0801008004eb07dd3080f8aeecc000823bd354002404362c00020800355009fb0805e229e3c00b0080013308001af01951500a008016c3008a8480320841ac5000050804e08015cd00a22c80600809985000ebc80580c3c9c000c29567400f012e394007e08000116c903080020801d35004bbc802e56c6d0000635060400240802027027f9c80320800ae701128880a80804337010fe880ca08003130800653004bb500b6b55ed80184,
  0xc52b80007005aae000f6080556700a5b4808031fcdc000408001c101c8248014045ddc005a08177a70002f0802adb856400a631fbf000021d6054006c0838c6500008c80ee080360500a9f8860008005d14dd6d881c225e1ec001403121c0028064d7c0054080032962bd7c801a0f3da0006c08001f30a6fa8800603f52c001808407f3000094801e1bbc300028080055703a8008092497b9400fc08012b30059ec801608f99eb0000188038080017b0b0db88004022140003c03fca80032080269b002194801e01cac800660801cf30051c480060803e7700041080a8037100001e08039bb01984c80465c01780002105f2c001608016bd00b898805a081c7330000e480f0081154f00239482fa080052f015d80853a5d9534001a080161b0054988010032fe800381ad8f8000c08030cb000d30804208039a7004604802407a3fc0004,
  0x4797100028080059f00306080260800e71009f2c80280800a756d1634803e080ec4d006cc8803008408470000b880100826d050002e8800608073f3018a448054081060700384c807a082dd3f0006e0801208485c00420800a7b6a43c8812c0430a0024c080145900503882be08001c90149fc805808027a7000f9c803e080eac70032208022557d24000c0470f4008a080090503747080e008003010e1470808a098027d00001481260373900040085383d0002108018a3de200012080024108002ef01593d000c1314b400209d02bc007608016d9016608805c0808e8d0015808012081562500088c80242c447c000c246b0c001c874c74001a05f8300010043e9000a20803af301cf8c8012080e7910072d88030080009703235880420802353046ac4837a081eb510000d084780474c0005066f32000244bd7d80010023d4800080800985001a388028031c3800060436ec0026,
  0x8003a1013f7c8118080094f001ddc814030bd0400123f926000463b829c002007fe7400820802b4f00d53081c40a7d9800300804e4f009f288070081ed73001128817608549e900022c8028080264b00342c802a04d50800500800f0b00110881ea7e6abc000208002950bb7c0804e080244d032b7c8016088a7430000a8803e0802479048104805a081dd37000dd8804608025f904bd7480080809cf1003e848076080044363ccc080cc080187d006b88800e0801d6305716c800c08009fd3e9f2c803a080008b08000e37d94010098137590004808156d70005c080881000025349890805c080c1db000848803408002870076b0830c4575a8013e080cf37007c7483c00733d4000e23752000180816c99000710801008007510223b0800e080883d008c2c8006080025708002ab00b28940940faec00006256fbc00c8080099b00499c800c084d19b00017c80a2065e48008a0803fad00067c8136088784100007881bc08026f50009f08050,
  0xc54b0012c080675b000d8880420801b4101db24801208002b3007f90801008001375cb5308048706200001204b1d4002a08001af11956881740c6f60006282bacc00541757bc0072080032b0a2f1080100800a7f09e970801e0801b8300333c8014194384001208f918000608218a7000074800a035418001e1b62ac00aa0896ddf00005882d4468210004ec36324004e040a5803c00dbbe8000c08006fd292980801208012c10093fc803e0800f4f02ab208066088c9d70000a48042080637702095080420283cc004e0800e3b00f2b080a22a4e74006c08301c700055c8028ac494c0102080036d25f800800e0c2a88900000480421a78e00012052d9c02c2080065b08009770025c900500245480054080b14d000170802e2e7f940012134af00002082c959000704804204175800be0808e69001af4800e0821cc1000830802410004490067e8802a,
  0x1f969800020807ca30026d4801c211494000c28e02400c8084b7e700010480580414e40302081d90037c08009f703b26882121a7854001e08027a700282880040802cb700381080080871cab0000e0800c0ac87b7000008806408000076e40008044116cd8001208043a9044da4803ad92c6000382759f0001008054550002d080867e171400460802f75010b18803609a20c0072080018d014f58800c6001b0008a47517c00381f92140040080289f077e14806c080013d00f7bc81261347a80170084ee4d0000b880fa022b6c0050080a5110003ec805208006850036f0804a080121d0423f480b403830c0004080074b00204c8038080ed65001b5c839c02ffcc029a080236b0024d0802289db1c001e04c7d0005608001df0a2c14800401de74000608009e30093f0806008001910114f080380701c00022c01254005420f04c0212,
  0x80057700a68c8362520b10029408031a900879883000801d9503e7e8802e09858c002c0cbed6b000004802a080c09b000d60803008dbf6d00004080160306cc003c0619bc0054080006b1e087c802a1168e0002a28c59c0012080cec90009d8801808881800183f9f18014608962bf00004c802408006b9320f3c800a08001d308001f300df21002a462354004476b7f4000c703ef400580800e093b59d4801499e1340130080020908002ef007d4d05a0080048b155844803608034a500e928805408113bd000f6080080803581023ff0805e080694300267c80360800e1d03e4d8805a0800bfb0255b4806e080125f14436880706472380026080463903c8bc800c23f56400ac024f0c001a080ae4d000d588096109cfc001e08002a1d6c460800c034be80016083b1f1000084800871c9ec00660801343001e40801e08064f7000a6c80ee04e9a8003602f96400d220d1c80018,
  0x5ebdc400881cb54c00184add44007208000e90800313030f01001a081f84100019c801213ea180096080b00500ac64801e080127300df408192080021d20c44c8012020ca800d20a0d24003a0893a001700a7b0000660800b93009664800a080008311a120806c08001f7032238803613938c00060527700264025ff801f408006411b832080ea082626d000fc4803a08000830506e8800c0a28400030178f200026088d02500008c809a32e3e0002c08016cf000f08800a080258100e1cc804a02f1a0013e0801f0f14c9cc81240817fb300011481ca83aba8008a242f8c001e086390d0000888040688938004208002930345cc801e056ef8003205315c00782c4cc4000c0800eb1003214801c082ab8f0001d480cc0802065000d4480200c93f91000004801003b484001e080098f02d1e0801e080f2f900030c801e70d5c800180b27580072,
  0x21a74005608001670132108016080061f0308f4804a06e1d000900809d0100247081720801139001ac481ee09bab0029221d824026008035b7006b8c800a0822b890000d880ce50c1440064087516f0000fc801208001f71154708042080089f1edcec800601b7e00008131c90005808003df41bc2080020d26ec008a080024196bba8807c255e700038757a600004b67d380060080283d0c7038806c080ca69009300800c081c835000d9880680800a1f027908801808001a33b56a8807e337574003c073f94005e0860eb70001f880980b70e8004e48149c039a0801a6b05854881bc084284100054080e40800071080010135965900b60be236d0000048028230d54001a080077902eb0880d608180af00057c80a4876a4c00ca080010d1fef008014330568000c9cecc0004c080203303ffd880740807db70013c080220fe4cc000608196f700009080364c76dc00b0,
  0x805aa3001b3c80560801777004490802808001eb8831408020080050902ff80804608085cd01449c814019247c041809383403380805585005e6c804c089d8400184d0c940056248960004808001f300e29080c00816efd00085080520747e400300807faf004644801e25b990000636b43c000c08013f303a50c8068046e34002466789400300804135000a1c801e080090503d6b880060825ac90000bc801e292030002e08000e3072b648018080637f0023948008615cf400ac0800115080025700e82d00740e2a5402b21a7c5005e6122244002a1a4270000808001b708001fd0a0781001c1853b80084080092500ce408054a4d67800420b106c0032080078d04f010805202b4dc000c0944a0900000c801808022b7000a44801408024fb000a54802208001250f80b880065198f4000c080037140284c807a080127903de408066080ada50001dc801837cfcc0004,
  0x80072716e60080b008030d7050060801c061038001e03cb640030080263b0180248020080a37b0001c480c0ce215400c60802605006580824c080002b2f4428816c4f1d3000ba0824bf500021c844c32fb04004617db58001212ac44003c08005b35b33a4804a0803dab035588803c0800151040c70800c06a02800100800071581e988014080032b00997080700800c950e8290801ac036ac0010080269f039624806081f54c001808000bf9907d48036680460000e5dfddc00840a646c007e3cadc001e40b4e2801320e62bc014c01db34015408003e5187e9c80ce053f08011e7c1304015e0802627000940800408d73800565af574008a080299b05f0d88010081e8b9000108804208000291a853c800e20577800607e663800d008006f7061ba88030344dd80002080896300c9bc8088080393d00fef4804a0805a5b001e10800a,
  0xfa9cc041e384ee80044335540003c08039790023c8801c59f850002a082122900021c800c0b14ec00300fa26c0018080038b05664c801a080be8d0024e0801e082ac190001f4803006ba740090a1562400120809a61002a8080900ebb20000408016330eb0f880de08033070015cc808a08025ab0009a8823604ddd4006069fc1c0028080139f1174d4803608059e30004e08024080eec1000e8880023154cc000a0c69c0001a0ec80c002a0f7648012c07f760067e07b26c001608025010021d8802c08008dd09b3e080160800745033054800e0a3e90f00000880040800833bffb5080060802fe702267480720800df30013e0804808003e5080052900c031000c0572e8000c6a1460002c080023900e72880160197940080083480b00021480420806449005138800a080580d0002ac8054054e64003c01dfac00780411b40006080005908000970280f90054,
  0x1df8400240801c45001c6c80580c336c00300801b7f0033cc804e0ab2880096080026b0705fc81740810d1b0031ec80cc08000a3017d6c8024080224b07362c80320806511001ea08028025e90003e0825f6d000734809c0207f400ba10dd68009c080006512ba10816008416890003f082cc080207d15a9a8800c0800e57121d80801e0844759000104800c42b81c002808062fb019404809c1ce05400ae156ac8000699eb7400060811171001dd08062080dbf700014c80300915637000014800a08d5bd50000788348080370301cae88032082a1e500008c807208004810035e0800421f3d8000c164400007808000df0548d0802c080166d000ff880120804d2f00d43c80648e673400ce085dbe1000110803607517c000608002f59a6fe88130027108000224400c028e08161fb0003b881da141e540046080f835001e48800804d46800be2bacdc00ea08008710c0b88804a,
  0x8012af349690800a08002dd0d0d4c802003dbac002203c288001e08007eb2849948006371f100044080157f00404880520d6bcc0090b257440290498fac002eda923800141329a0000c08001510187a88076080385f00b1e4802c34f29400240803b2d00d994804673ee7000140800bcb27fbc8800a01a25c003608012cd0092888012176c1c001a080083f01b43080360fea2c00160803b030006488060782148007808c720b0000788278080128f0053c88006088e94000609b352f00002080a60d292400300808e8d00e424808606801800120800a6107efa48210419d4c0084096f9d900001483f439d1ac00ba080003504530080560c9a897000004800408016f9010ddc803608000470a8d20801203c3fc00440803bcb05e0fc80100800e0904a1cc80240800ec333ccb480320801051016eb8807c0a0bf0006008013190339f0801e1ed2b40044,
  0x8036e900fc84805a3c7830005c30f098003a0a2324002a08012bf0c3a50803c0a0848001808194570000a88038080d247001b5880820812f3500021c812202d4100720080115900fa1080189b2fa0000606158c001c080275f002c7c8012088618b000078803c080022d03ffc0802a9d005c002008008cb03aa2c8030081a53d001c04801022728c0060428ff4009e0801b9d02b1f08034a5f7680018080013d049cf8807408006df038c308054031b8800460c01a400181cc83c00240226ec000c08000c757b91c806e085eeb90001908040a1de1000180826dcb0007e0804a0800883018cd4800a0802fdd000888806008f64bd00004880743cb4d0024a0800655022c2c8066080078b07e33080fc0807759006dc88014084a9bd0003b080763430bc008a0800067505d7080b6080067f8f9c8c85c40810c6700022c800ad36638000291792c001e081a7970000c8800c,
  0x2c980016c09459ed000018801e08010930038c480420832c810003a88018080d2a3000768806008009710097f880080800e6b003c08800608008c31134148084104bcc00ee0807ef70048488162d06eb4016827984c004808010bb00546c806005be3c001809e34c001a0804807007490804008293390002108008371de0002a1ad42400220830c85000558804a11947c003a08000b508000c508c281002cb8236800241451e00012196454002a036808000a08759730001a4808c080c6f1000604804808000b50567bc811a066bc8044a0805d17001d0c838a01ae9000700800b51006bd080260800355020b04802808030950041f4800242e870001203259c000c01b2ec000c08210dd001064801608008c3641190801e08034c9037ee4807208079f30067b0802c342fc8001c9470a0003c01cbd800440802fe7000b2080641310e8002a0480e40030,
  0x802f7501c1c480180802cb304965c800e08004c103af78808e0801ab118881480120820bc7000198805c080107300929080280800c732f59e080660827f25000204809c080535d026094800c080297500146480260ad0d80006080095f00188c800a2e0308000e0800a99007bec800a080012503d2d8807a028dfc00340805c6f003b7c806001992c0006154d4001700801337004c60804c08004fd07585880500804f910180b880ac1f94100200080a1ab00035080e413bc0800540801949004de082b008015f71d6e808066082037700018c80da080258d071500801208059d10041b4804608007d3016530809808003fb0133a0804e2d76fc00160806a3d0135a8800c34794000561924f4005401bbb4004e020ff000280812095004200805a09c7b4900000c801e08002ab03087080240801613092868800c08168e30002d0803008087c700ad108018042060000c08000e9014868801208cbca1000054801a19dad00498,
  0x800f7f007d84802e36d098007a080c5a100157c800415cdbc002c08006410d1cfc80be023da80038972968001008002f9006d3880d22ebe7c00fc08000a708000b54da535003008f3b6300003c806c052e9c00500800c610375748072080c88f005f90803021b650001c080f47500019880320801d7b0019e480640801b23004dc4800e37ea90008406a94801d2086c7c02c4096b15700000c818892c71400fa08006fb413868815808024cd00a7d880100815c7300016880440808771000260804208003fd187114800a0800c5f31a8c8802c0802485000c5080d80736000006080096b0dbc7c801208dca650000108022080228504c71c8048301adc001413aa6400ee03c10800747ea7b00016183f6c002608006492906688028080521b0013688048080003b0c7f3881100c76b8009408bdd002b40801e2f1193a883780395f80136080085100d6ec801e08022a3002490801e,
  0x2fcfa80088080023b019f98802c02e100001808005a7015a1080dc07108800300800d2b133b48803c0cbac00068086447d0001d080900803ec5000e308018a81ca0005a080a2b300127480345e2f9c001208012fd3a76a0801e080010776d97c809208007e1033f80814408002f904d03883220a455c001401be840022080009d044a18807208017c900f09c80e608021850e1cb88046b6769c03080329e40016080006b115350804e0803d79000a74802c0801c730063f480c050e8f4006a1512d800720808351000324803607c008003e5e01b4005808028210134f480380800655058564804208886c90000c880340808df50003908048080069d0080a0807e0800233a614cc80148544f4002201bb2800600801d9f0015188086080118309b3e480781661a400ee02b92000c82e6a50008a080005906dc0485860e3790001808014e32a1bc0800227fb14000c,
  0xce6ce40024327784001e083cd09000100802e080db8500146480202a966400c432f34c00023812d800be86ae34003c047e14006e0978c13000028805880e068006614411400bc63b74c0024a9acb4007e0aa0f0000408000b31af1188026080027702a254804602367002d20802e1f00595c812a08145150002b88188c521f8001e5d14b40006080259f01f220801608018df00d974800c0295bc00ec08057c5000514801207c0a000a6080413b016adc8018080279d022644801e839cb8000c080107943cdd081ee02930c00300800a75001ae4801608005db003798810808008c30111d881500801d53000a6880540800aab01dbb0802008003ad1c615080540ba5980006080015d08002a1062aad001e1abee0006608003fd323a7c801c884d0c006c0809e3300024c83c61b23b800260b260c001209fe4800040c45c0002c,
  0x1f7238007e08009d9003ffc802608012bf06d460802a2831ec00160800f6b03936080f82a6430001802c54001de05a66c002406ba9c00380800509074434805e13b9f001b20800cf1017bac82460a0c60014403113800d80d4078004008001010800283036e29017c0440f0000a08010b100b334804299fcd80018080011900ea788018022878000c080092301206080084a60b0001628f134006805b4e4002a080af4f00b68080400800e4b00ba00801a03dacc00ca0b338800380325d8006a080025f00d91481200947edd00000c8186ab5ad802d8080024b288d18823e080317308fd3c802608004cd0057b0803ca56a28002a9db08c001c08016cf006bac808c08324a70002ec8042080038b02557080521bdcbc000801f9cc001608035090156308032081eebd0001f4800a0d1ad800620800cb390e62c802a4f1d20004e,
  0x8001a50bd890800a08107b7000114800802efcc00401f7db40006080142f0014a0800802da3000100858f0001a0bef6400f0080674501168480cc0800acf0258ac8046080018d122568800e1abc64001e0802afb000b208004081227b001c08802a0800e2f003fb4801e4a53c8002401b30000a8080028d0e9af080140e3e88000c08011a54afc908028080134902ec2080180801d750021f0806c09dae80066080148d170e7480fe095e3000cc1080980328573e8802240b86600040080266900102080120857ef500012c80660824337000f3080120b0b4400c008023d5000c0c800808000a3038054800404b9e40026080283d002f78802a60268402b20dbc7000240fe2b8001e080322903a69c803a080760f00d33880962287bc00600554dc01d408032c9001cbc80560800f0713a57880060eb9b400120c4b98002808000d3039ac88048,
  0x8ee2c01246f63cc00c6067cc8005c115750000691e17c005a0ae5300024cacc78002808009590047e8802408000bf080026b029c71000262bea400663ab8c00006ba944c00040588840072080038b0044b8805407f32000c612ac8c022a3d24c0048c0801b3b014bd88064080c38300156080980800137192a308022080e2ff00015c8012080051b09b1a8805a0804393003924807808000a7080019102082d004e08000b3060798803e5ac32c004e08797e1000050808e080063d69681c800c08006a30031d48042080df37001068800c08016330208e0816a1ad9ec00062e6e40001808064670159d08040068310000c0806bef000438803202e7fc008a10000131b6a0080704c5ea0001e27900c00361323480018085275f00010880920810a0f0015948010080142107461c813e145e48002c58975002f808005030138c08488080093502e75080f0,
  0x8000df08002330120f100120d758c004e080006b023c7080026b2cf4003a31cf9800200824a4b0005c880b201c71c000e1e270800c615780400160c18c0002a08039eb0004a48122082ee95000068819e03469400281d0fac000e080245f000680815601aa140346080103f4e6e88817a77f2a40002080023b01c490811e080035b679eb4802408000d301b1a4801808002830800481006955000e08004ff1fad808070023ee0004241e7f400a4034514000a02f340003c080a7fb000918800e0800aab2fd784804611a660000c08011a100d72881944cd3e0000a08109570002ac801e3b45d000120af254001a5d64d800781cdc680006080063d61b97c803608051f501109080c4080009d08000b503b6e90540081c6a30000a8809208001f30313fc806a08004090e547080c60800a13004c8c8002080112d395e408052681bdc00b05c499400340800a3158a28c808c,
  0x87b28900014080a0025080003e07587400060800fa32f1748804208092d500272c8060088c657000064800a0800727c9f360802c02e6880028080002b5544d8c00e08001fd080040702a16d000c02b994014405b834002e08016db04f560801401b9b80030080833f0062c8803608009a3001c5480420b760800100820617000288801408010790049a0807614649c007a08000fb01f9408012080059f1b2b9c809c8e031c00ac080221b1095b4800c080bd8f0009848080080020901ab94808e0cbfb803c0080b40b0009a8832004e1b80060aacea800be0802b31075f9c805a0803b5f0051d880147c408000060800ddb00cf7480a0083457700087c80500800c91113b4c80364b9728000a080dfb50011f4803e01c4a8001c0803ca7032a60801e0806d7b00e55c802005d944001c0801a4d000bdc802a0801d87000d98800c0803c5b02d540802408e43c500001880b0052088007208026530653548022,
  0x8005572603688018854a2800124dbe74000a03a290001a0802ac5002b64807c0386dc002a08004e122725080cc2d25c8002a0805dc70052bc809606e20800547d3490001a0c45f40012061d38007808018ad001b888084080017f00d8e081ea093b97300003c819407da340148080093502a48c800808005e70076ac803a128bb0000e4a3924004203f0d000f4080201b0242b880600c7098008608000890e3c2c80ee08000e501a9a0805c0a9372f000008806a0807bef0003e4800e0801a8900113880a00823bcf00037880080804c7900089880a00830ed100007880ae6b53d40018059b74000e01b640006a03561c005a18313800920803cd1000c4c802808008bf00fb64802608029ab00a298802a0815f6700148480ee08005cf005ce882280800b9bad21e8801a080ae2b00044c852c080083f003114800e1c09f000220e1e9400200801051006c648006,
  0x86e3bf000024803c080092308ed1c80440801387362cd48040080685901b23480fe0875b030000388028032da800140802da900a6d08028080040900b100801a01d1d4002e08002dd359df08030080151f003690801807686000624a617c006c03209c00160802cb700b2988396043d3400d205d0d800323b71dc020a03ee900280080100f18c630800808005c91b1240800a08001f308002c5012bf500540a2357d00000c8026080055d00863880840ae490004c098feef00001880560801b83049fcc803c2566e400123cca7000b4baf59800281a383800980808c170038a880880807d9f0142f880260c729ff00000480060a4180003a08004270182348026081ee7700014080be08000d308000f101e8ad037e080039771d82880b4124320017c0801145002458801c0904fcf000030807424de580046080074b01dba48074080125314546c80dc04bc8402fc0fae2c0028081ad2300018c803e,
  0x822f0300022880320822a890004b4800608d36a5000028812c08002810106d0819808001f703a30084f20801d35002d4c819e05d920003604bee4001c0264e4000204cd98001c2a3f00009eda0404003673cac8001c08010bb0f27608012065eec00540800167094d9480061aeea8003c0800551004770809008021b50032108032b444ec00100800a6f05a39c80ba077058001801acb8001e0585b40036080786d0003608026083175100049c80221b49b0010a553fac001c0818ccd000204802a08034d3003cf0803612fc0c001a080050b03bbf0802808000f108001612c934101c408029f3015c2884e008040a9017bd880ea0800943002c148012083cb510000808034080749b001ed880120806f4d007074805a04df4000240807c070010c8800e03b284003004426400820812e47000348800c384c6000480481b000060d7b2c006e0486e80052,
  0x80a4d1008b14801e01e2b800a26391ec00620802e39000520814402a818039404fd7000fc1ec738000c020e20000c03cb88003608000fb08002090883bd01c408084e3004dbc802a08014b1002a408052988be4000edbe1800024080058104a428806a080c71900594c801e0805399000ac8802608030670022b48046080086901a19080481d31c00002546d64006c8a30f4000408008f90098dc801208000ef1a63e8803c0800dff0063c0808a082ba050000b4801e08020ab070cb0800e08004810f03c480ea0802ce300110080100800e75007fe084c8080a3af0034b082587b072001da081f25f0000fc803e2d92b0000a080121f062d9c80320262d8005808000351be3588060287e98005608007cf006094801008024bb01be04802603119000360801db301823c802a080836900caf08004080592101f4b8807a08015b5003944801e08fb1cd0000288012080052919f53480041fef84002a,
  0x80055d061248801e08007270028ec809c01bf3c003e4fdeb800a0080098f0adc28800272887c000a04bcf0003c0fa278003c1e6960016a01b04c004e2a4c1001c220c8f400ca0800d0f0b77f88068241f78000409e7c0001a080b30300b2b4801e088cd00034080085da2b688809e08014bd030cd4800a07bd9800240801003007830801e08001d3007fd480240b8434004414d86c00400800c070048cc81140808f4b0045fc80de0800a8b1825e084040800a9915ea8880460804bbb000c848068370a4400660815f9b000d10807e07f77400946a695c0014081088b00011c800a0a48b000560800b5701242480ea0841d000905b6cf0005a080013700bef480de4b9a40001cb2f0080024080224f0a89c0804808000611eaf50800c080c3d30020b88012080686b00030c80120911c430000308068080001f36a000801249a944001c,
  0x801b2f04cc74806608002ef080052900fcf100329770cc005a08006df02d538803618514c00a001cc44002a70348800360804b0700420c80860803001006340803c0804d2f0218c880726d9a4402e0080120d001a1c804a427d50001c080017514fa7880480b8de800bc088790d00005080762f3de4001a08021e500077080181cba000040080004908002f909a08100560838c8f0004e482f2087303d00009081fa23811400160806d93000690801202643c00540996505000024806c11f9f4001e01c2f00008082466d000e208018080118d17d3508016080100f009fcc8054080139f21f1bc800208001df036f3881ba7a064c00e408001c908002ef01640500482c3f4c0198048594007215e29800260801993002bcc803c7505cc000c082f09b0000a480540854cc004259b070006047383000a00801d35013a1080b6080325900130c81ce080a6cf00402881320839b290000648016,
  0x80008351b1c0806608006c59fb3f4805a4b0240007408115070006888018080793f016c18802808001f703a15881341ca750001e25f904001e080065526d0b8800c37e6e0005a0a683400300802e970148848040080240b006d8c806c5a4c140044080332f0019dc80540800665003a0480be0800425003e2883140969d1b00002081360845a6300006c80620804e910004108064080403f0009d880d208000b50807b4800c0801a7d0ae87c80304905fc001e08003a98da770804a3f91dc001e879a00005802e530010a086a07f00003481ce0803775000aa08054120838010808098c3000268802a08027530c1c3c80640801e4d00210c80120646c800ae08000df5001b48030080035f03a49480f80f487400a696b7f000d808004a90af50081f8270e10028a02d634004c084047700003c800208021c700d7e080881f47900096080051b08b92c81102d1fcc000c0800455816fec8028,
  0x80079f0800823002ef90060080011b02e338804e0802ddf014454802c08e8ccf00002c809408008dd01557c822e07e0f00408899b80003008012230a84e080380802d1d00b3f0801c0800053039d08803260bd74000a08013d9007200800202ed0c003a080327b0388f8803e0800d6923a634803619b1a000060290bc0046083a28500013880560810895000154802a0806fcb0132f880ca0a77d5d00000c8044317894024c080023b0086ec80d6080028d0088f8800e41230c0006c0808000360800a5726d31c80403106d401020800a8100bc7080084c04800010c78de0004e87e1840062080e25b004600829808052db00063082fc504d78004608001cf008e148018b356bc00121000035d4bae8800e5656640022113058002a080183b00452480260881ae10000e8800a080016f023664801a267530042cb36738005804acb8008608068ef01e9dc801008002510ce004801e,
  0x807eb9000ec8801c08001610f69f080620822573000fac802e028d100038080b1b3000aa0807c0800eb10059b880061388dc006608000250800097602d310002080007f03001c8018080085f00a454802e08f4c000cc0800611022b18802c7cedf0001675a6a4000801e584000a08022b70028808020ac5ac0002e080f97700198c8018b539ec008a13d460014008001f32e5460810e4a066c00580803109001734808408049b50050f48030a7aa440054080111526487c8012080743900c7e080bc084264300048880a208041b7007c0c83700800c5b14e0bc80020422800022080745d003f2480ec080074f0269ec80f601fe28001608004cd1141748024277ecc001402143c004c01d8740026080026551e0d8811e46b2f400140801acf001d8480460d3938001a0826ffb00013c800a08609dd0000c080240847e1f000348808c01a86002ca0800ce31e94f4807c080247d0813cc8006,
  0x80747b001c508042281ff4000e08beb000100806779003ed0801e0d2bf4003601aad8008665ca8c001e0fd3c00024080b3770006f88132080029301eb5486600806d990004648058080009501e1a4800ebeb21800100800b99004c6880180a54080026080143300b44c80100b6b740048080002508000656c7e250036026b5000800805189000a10803a080074f013524807208022730011e8813405273000a008013df000ed0803c0814c650001f8800208022910a1c148040081fdb30005048006080794b00aab880540801eef0038a0800208040f9002b84808e080033503f18080b0082306b0000e0804c07453800e60832a9700010c81200807c37000314802421be540018290c54011e03a5a805b411a160002a0801181002b0c805e30afb0001e04f884000608004070040388018026f280068080014b028fe8801608003c70083f480300280bc001e0800011080006b0e3641002c,
  0x806b57002eb4803c089eb7b000074800608003a1004030801008008db0078f0800208024f5000d3c80100814c11000f9c80600800047080008b194f7d00a80854c25000054802a04f9c8000e08009851d3bc48046080a111001260801a0ae88c004c0807be9000564806808035d500604c805e46537801040800f6702dd40807e82862c002e311898004408001011baca080180801e95003670801c83b008002a080b1e500036c800801bddc0022b575b0001a122b5400941d4e04069208005fbaebf5080d00801ddb00b0d0814c1580d8002808000bf01c908800c08079ff0083d08012019bcc005a0800e5900133880200ab96800160800115080015b055e6d00506d675400300813931000f04801c080b8670003fc802a08059ed0011a08026080373f02326c801e0801445001c48814408028bb04cd908012080c97d00022c801608080e7008580801ec107ac00861e22a8006448c3f001ee151d9c0052,
  0x80050b002bd0806a08001c900eba4811a0201480096442cbc000c08043af0431f48074ad10ac001e080f4990005c0800c76b9e800480804e3501ac7880a6878334001a0803ebf003478808a0814cff00028481ea080079f008c7080420803b7b0689dc80680800f2506fdfc80160512d0002c08024191039b88564080998500061081c84db28000222c41140018179afc000208001bb96df7880060856555000064803a1782a8000c6a6cb000120807e6b007d04805a11f748001a0735ac004208025b10064a0801c0801b370022c8802c0800a6700e630800c01b778002242f99c00180802ec101a91c804408000e51b9fa4805802751c007e080074f0149d080aac0e17c002e081f3250001e0800e080416500b35c8046033678002c0828c130003a0804c01a8f80260080c2bd00483880763523d404b2023c7801b40c2670002c08033830119488042,
  0x2e278c001e0801aab000870806808003d700980080180dc7f0002a6a2aac0034080009d4127dc800cb569d400ae1b94e00006087fd7700002480b003a4440022080634f000c9080cc0804c9901135880242000003d01ad080740fd778004e04792401c60800083080025f088b0104f20806040192080076d010d88802a0801b9102bb54801a6f64d000400412500002084a4830001348018080038fa6791480160802e5b000c3080860825e4300019c8022080ac09000240802a084562900003c801e08002650800277024bd100500f889001681acd40002a05cefc001c0800b65007a1c80fe0800e5d02d838802e038bbc0110048c5c0058080020b00c9cc80f02d78b4004a09e3e9f000008800a12e1b400120458a0004408000430800083082209005a08008690023b4809608000c1012c28801c080184317c04082180801b410e6930819e080429d001154816c080322900456c80c00803c1f06351c8026,
  0x800a1f03a080837e0800d8d02e38c80d8080b2c0036096fa80056080061741949480b4080d283001cc48028083145d00018c801a02db30001808077b9000e2080340bbf08000e1340140072098888001608001c905f244801420650c001e08000a34cbc88803c0203500022080048b0e7bdc80080801147009ff4801c082b05d0000b480203f9e44006608000ef08003df03bff9007e08002cf23e5c4801e054ce000121891b400060813a8f000fb0803608007555a1564800a0508b000320b95cc0132080038b009d18807e081bd7b000eec83880808d8500033c801245e5f800de2b23e4002c081f5af00158c83e40bdb2400182bf97c00700800f0d01c8cc8014080a41d00026c8022061fe0000e0512440024080024b042634804206bf08000a243ccc006cc9b8d400660800c070ae9c0802a06d8cc001208000a74eeaa880123ae7d4000c,
  0x8001850a3d70801e023b5c00e6cbb978006a0800be10033fc807208000e5027210800c0800abd0721c8803e3176cc0084080127900398c802e0800b9305ce68800c08002a5598c80806208000e3053c3c8004a22f94006e3a3b2800367b8aec008467c85c00640801d9900dfd48030080006d080084102793d015806346403d202d898005e08000350800089a5e785024e080023300afd080280841581000540808a0800295c5dc0c803e0801f99019150805a08004e1012844800608012410034d0804608000ad015aa4803677a3d8003808d068003c0c193000481b728000160ad25c005408a9240018080059528bb048012080001f554cb8803e0584ec006c0801b73002ddc802a0803413036250800a0520740066194370002c05c438003611e1ec001cbe404c008a08000bf1cc5c080680800959366950811e1711d40048080389902673c81c24fdee00210,
  0x1dd740010a65984004208000d30fe0108054081c62d00013881da03300c028204a1f000b6080214f02a10480668bd4f8007ece615c001208020770009c88022080004f12a20c8002087d503000070805408009a300fd18802a0800d8b23eccc802206051000600853d610000f08408080006514ac00803808bb07f00007080960804ecd02c294800a080059904a250800e269b2400343116c400081c027c002a028a98001e08020c3000a04801c0290c401101526840022049f5000382baae0005a04da4c001c081f4dd00011481b0080298f018e0480e006e764000404161c00420802923001ae880020807051001bbc8058080ae4900036c8060080169f0019bc8008082914d0003f4800608005c90056a8805a080092f0852c4819c084626d00012c82d20d850802800800a3101bc7880b608660c00305301040064766b24000208d9b00040,
  0x809fc700f0488054477600002c080089f0041688124085266700012080061da81c0062080365900313081060801bc5015a2c81a489ebe400de08058f1020e8081100803cbf0004a0802283141400200378ac00040801eef0124a480920800bcb067cf0800497e37801d009bf0370000088234080455300ede082921dd33c000c09fe0d900000c8026081ca51000118800404b45000140832353000218803008046d30007488034080047f1dcfa0804a01cd1403580800dd525440c8014083aadb00023c8010080055d038acc801e0800029176ad880683c0428000408021e5009480802008002652df8c080300800aa9001ee0800ac8a75c003c6a7d84002a0800449c63900805c080136900a6e880b2080e03500029481f408003f101dac482f2021528001e603e7c00140eed8400280801e2501da6c8030bdcd2c00440800293024acc808230000038225a880260800d0f0063dc801e080b903000970801e,
  0x6c83800a00809095000318814a875d9c05463fc4c8006e0884c9100013c80d005694c006e080035f005240800c084278d00029880120811c0300109c807e08006cd049e88809690ca9c007009c324002a6a2dc8000608465d10004a480783761c400e00800bdd71f5648058080003b18cb1c8008080591b000344802a05bd38001608004d501c6a4801e080055d030030804408007b52bd15880940801565001140805608063c100b3448042080c7d5000370807008009e30feaf080260a78b4000c0801d2300574c81ba0803afd000c488056080052f01bdb480340aa60f100000c80b6080758b0005d880942c757001a00800527006dd0803607e5ec001c3310bc002c0808a4900127c81c00800ae74845fc80aa51d8a000d2064bac003a082fd89000438803202687c0070081d3050004a480b4080648d000f5480660817ba3000150805006bff0002408001f31cac78803008008f9081e788010,
  0x800e350025ac825c08104cb00240c804e66ea9000200b1d7000480824f8500040081b40800cbb04729881a607ef8c008805898c00660800281020c108096080451100099c801e0eeea800500800757061a0880660853dfb0000c480060802345044350803c08017a5005c488040b1fa68000cd48f8000442be95800963d97140046029940009260cc74007e088f86f000020814e077c94004a0804e8b00557081cc0808c5d005ce8801a0931ba300001c802a08002d702fb70806408002590b065882063363ac022608001c90156f081bc041c280020080049306ce388060080058f03c578800a0809539001f2c804a0824eef0009d080427aef0400280801c9917c0dc804a3f9128003608018070052248004080006b04e0e48024080038f00de54805c67080400dc08a2ed700003c802073d3ec001c15f05400500845743000104800a08038a7004dd0800e0801aad0032bc801e,
  0x9daf9b00000c802a0823e5700031880600205f800140800097080031301bda100400800b2303cae0801208018b302283c801e08335e30000c0802a0800be915b2448018080d4dd003ccc80de0b8b00003c08020c502a738802603483400040358bc008c0800737c8db0c803c45261400304689bc0082029040000e1efe2c00760806faf00022881dc37e280009a0802cef06548486d2080019100ad58c0028b5b8c00360805387001528800a05e764003cd5bfac001a080016f05f39880640492f00002063424001e081d8cf000a90800c08006830600f880107ebe680014080002f0c391080640800a93c2f088802008027170008d8806a08000d308001b1058b3d002008039ef01534c801e08023f9077218802808002e30f9858804808169d30000d88008963188003608000df011fcc801224b078009c08004fd1660008070080018500b220802c080135712dda880420915dc007208069170015a0819e,
  0x8000c108000d3020cb100b2080022d22c43483f60805675010c80821808050ef0006d0800420dd68000c0305d000300edc30001205abf4002c0806dc30026e4802808005b31aa9548026248638001e6f353c000606173000402e9e30001401b038003005efd8006c080006708001cf041ad100160bed340098080275f0067e480940800493156a44835c080013336345482c8203754002002228c003019529c0028080236300720c81a40800be102478c80080818d45000cbc805a0800bdd037ca88054cb432000880800025080002b08133100020854ff5000044805208017f5001ed8807201c614000c0ccf9c003c0a682400f808008a5c6b944801e0800e4b005af8800424c6c0001a080386f0033c4801e02d130004cc61878003c03f9c0001a035e6c010818b28407d4037f040036080cd090013188006084bb1b00022c802808019ed0252848018,
  0x80113901727c81b61cfff00066a69124002202de400032088273300005c801e08491f90003a0804608011270ca08c80cc0800a8b1582ec80020807b3b0002c8802e213b1c0014080184d0011e480040a7dfdb00000c80420806ef900070880120800419007e248078080edd70001748006248ce800900c0888002a08000fb0202ec801203d290009c080917b0051d88266080a7c03b8080021d2f6304804a0800989016bc880280811327003168801e0806f1f000ad4801e082574d000060801208062d50004bc80380323ec004c080187716a85c8024985f44003034dfac007e0803a4b018cf0806e080744100cb2c80dc080075103549c81dc01b88c001829728400360800529049838803cdb6df0000a2a5d840018083119300006c8020080ed8b003934803608021b302bb4080220aabec300000c8080087601300017c802208009491a69e8801e0802d4900116480ea080065b00262880a208002a1008cdc828a,
  0xa52f28003222425400126c6ec00040105240004408014d52668b880780808ebd003568801cc683100012080433900a074802a03103800180800233012bb880560800fa102605c803a6a0878002c0801d39001250808e0801d1b1012d4800e08035dd03a7f8814208008bd01190480980800bfb16780c80c408001df007eb48104c87a5404c801d734002808079c900063c80420821cbb0009f08018080006d07c0e080f6080094300b18480f0cc01d400560824b47000538800606e834003a080108540c4888014080157d052ac080400802ed3006240805c0804c07004d98800461f6800054597258000206f47c002e22dc88000e3af1bc00ba0824ba70004d880280804a8703fd6880a8080341308920880020859b1f000104805208bde8f00006080022ae15c0058041acc017c08002ef03626c811a7e6ac0003a080303b001c1482304e911c00b45be7540264,
  0xfa8f000380802a9d001cc080b80805c4b000450801a08008c300fdac800a0801eef00fd9880140800a8100b7208028080006508002bd06e731003c02ce98000e0804d2f01540c801e0fb4400004084eb0f0001c8802008003051227f8802a042f14000a08003474ce990800687c17400360241c8006c08cdc00464080470500fce8803c0800cc700f880802e080001f83096480c6208ff8017466c510006e4aebec00a804951c01a451d99c0064080091d021e6480020252b0003c080214f03bc68804e08028db006e5c8018080285d002ccc801c4116e40030023d6c002013d134007c08007ed0613bc807808020290c04ec80380376cc000c0c2ae35000004803a0388b00030d912b0003e11885c001e080063d037e38803001dcf8005e1fe6b402f4080283f00116481e206121002880800fa7001580816208069e50005cc80e40801c2d001a2c8016,
  0xb17d8001c080009508005d503672100140209f8000a08200e70014c4802a080112d01f5908116080c42d0071b4812406c5ac00b608008cb00215080a808000d30fa820804008db601000060814608006651c285c809a08004cf026e208128080bb4f0005f0804003e5500042080038f00ce7c81380800cc72e78748272025fd800a2237134003410341c00242dd4f4001e080118d0045488006c4068c000e8cf3600024080247f000ec880180800d0100270880480c33e80034845f70009c7ec2b801ee4ab63c000c0804b3100ed4c8024b3dc4c00760eba7000480800757bb3500802a0805917000ef4801408002d70062ec801c08094c3009f9c80d20800935123108817c02b9d0008abcf09c02f808003a101500c8212080451103aaa8809c0883a830000b0802831f500005009037e1000020800a080c8ef000e34809008003e56a8d2c802c080082700358c800c0821d550004fc8046,
  0x800eb702c2d48060080047f00b004800208015f70040308058080019100960080260812f9b00313c800408001bb01e81c80a2081d72b0009488018080004f0b1a38801432c2700006080012502f05c809a1f14f0007808002950d392081380803ad50112b080e4198a38014602e2c4005a0802a5f0100e8802e383fc4001803cfcc001e0801fe10062a0801e4315bc004a04ebf000108262f00014064d180162081c93d0001c48028363d44000602fad80012baf804002602325800660801dd7074924801c03915c013408f77c019c02781c009e09e9d802b6080024b0399b48026077420001808003fd010b708018080022d00f700806a0bc5bc00060858da50001e0805c01f9b8027c1195300028397e60003c080189b1c6248802a32526c00020803d1f005350807019e990003c166878004e0a886cd00000c8062,
  0x8026ac004e04c5580042080877f00695c80461816380092088f45900012480ae070d98004c080ce2f000390803c467e380030078858005a0800c91087aec803010001cf0b74bc80cc0276cc001e080004708000491ffa11010a08002c507dbf4808208000351859e88008080ce650009b8806a044574006e080070906509885d667ee7400180802cb7002e848016048090000606c8f4003208093f70020808018080098501a71080901ff6f0016008001e700b6d0801202217c00060803e570066c08032295d44001c089e3c5000084801e080d74d0003d8804810000132cb3088122065b3c022c0800c9d3f780c808c0808a6d0017fc8004116e8c00300438fc0066080e35f000390800e0830bb10004648028080013d080022d02b11d002c02b904002a08013811d2fe880040eedd0002408038210006a88060097c98024e08026b300175c8246080b92f000560801229da4c0004,
  0x401a480132559e540002080074b352ff0802808002f9040b00800e382d0c00060804f810022d88036080193110e22c80120801a3f093bf8808a0da354004e08511db00009880480803109005ca88022080fdf3005754802602cb18002a0cf494007608005e74ccba880260800161196ff480c0026fec003a458f5800ae027684015c100002543ce54802a0800f29001470834e08000a7080011b0174e501200e394c040a338e60003c0800e210cf6088016080030106c8c4800e080015d08001eb049c610084037618003008019ab008b2880040801fbb004350807408005bf024028802a080018d080026b025635000a0800e8f00cc60800e08009ef497fcc802e08000ef3e8a2880120a0b0c000e2c88880034025e00007443b0e8019c08000830800481050a61000c08002090800259010f0902ea01a20c00ae080e695000d28821a1456bc012802185c00100800cb305cd24801808ecd400200800419077f248018,
  0x27e8700010648390000c0ca368002a8e710c000e10860800220808357002acc801e1717c8003c0806079011bb0802a080038b0f7ca4800804e2cc000a08006b93ffa08806608030c70247a480bc100006d05c3e48208085f6c300006c803c07259400020800f4323fe28801008033c1049f98806e01d114000c089ed6700004c804e85cf78009408015bb1b8bb080140809ca3002858804c0800a39024510801802c460000c080078b0106f8800208109d5002714809c0800e87002a8c804808041bf01903c803a177108004808035e7000438803608007551ab704801a0800e7501a88880dc0565e001f20803f0b0103d48624080055701002c803c0800ad9025d64800e080374f003aa08028080023308005110096310078080134508a1e0803c080010768b99880080823a67000d788046080062b43cb6c800808c7b1f00001480a86750a400060e1d6000300806e93018f80801e081d7eb0015748006080d7a70006388040,
  0x80009702fe64800a104ac0002a940734000608009eb01392080c0084213d00012080444e38380004165150006008007db063e708032080114700da5c80581a5b0c01802305a400484bd4c40312080004f44ffe880140800449012f208562081f3c000c081cedd000744800e080d1bd0005f8803c08009a9003ef0802490db98001c4fa850001e096a7c100000c803808000df01af3c801832883400222742300062080028d07a51c801e0800125080016f0d52f1007808002399e21e0800c07f178000c0800043080019111d9d100ea0803d9d037754803c08029470146d4801808001f7020b648030080061111cdbc802808008f52f5fbc803e081231f0031e8800a083ac430004d4801e0803e63000c78822402c0b001a487c3c800540c13c00004080474b006df88006081a1650005f4802c080493d00200c803c082354011401dd3401c2420b50042c08031a9000908802e080026500c45c8056,
  0x8dd869000060801a08372dd00012480780258f4020ab3c5b8000a61b87c00080801e49000ae4801e7269080028080026b00820881b20800af300718c80a8080022366b9bc80283a60ec004e08001c900cb8882000d43c801ec080062f00ec80801c0810439002238806c04f4d0004808005e702c6a0804808010a50075f080f6080187d01dcc4819201a7c000147edfd800460d1fc4000208bb080076035f3400140a4c2c00940804c0d005ff4800e0c0a10002a35db84004c08702590000b480b601e058011804f9f8006617e1c4000802825c004c01d1e40024080062301206c800e42eb30001e03ba2c00900802a8300280c80c40789e4020a0b59c8004a1cd794025813cbc40252080086991e0d0800c1b2a880012082e37b00037480f408039af015aec800208000d38229f880c6080035902aed480b4,
  0x8010a3010fe0800808013af003eb080040804cfd0033d8801e028314004208014800861bf8440156080035500ea5081da083f7a30002a480ea08015cd0188d8800a080011b080013706b7fd002008028ed0007b480dc08005816d07648018080065319767c8038302c8c000418f38401380fb25c0012080015d0ea000801806af50002408266f50000a880380cb348004c08004fd19fc80805a02f88c00300801f9901713c80b4030a7400743a428401120801b3111d5888014478370000a09774c01a0865cc4001008002f92d0f3c803c08019a900102c8008040c24002a079b80004008010c9008400803284dcac017855080c000c1de59c00080800e950069dc820208018071a2080833223912c012a35da68001e0849a1700003c806e08004070064f0802285af64001e0808837004f50804e080624b000e6480380b90e71000004801e08012c1115b088004,
  0x1137c0003602c88c000808000bf0136b4803c40879c009a08016cf044088801e0232a400360800f95001050800e08035e700979480701cf314001a08000d3080014b047a410028080005902f0d0801eb3381400f203439000340805f1100049880061000013100001d7fa5bd00c84cf07c00dc054a74003205fd700070200000720f8b0803003a890005c55725803d2058cb4003c1f9424040e031e80007c4409b8005c0277d0001c7820b8006c0801d7b0972c0804e080044507a73c80184b16a40012080004308001510d82710018c347a000180854e53000030804a0cb4c40010873e64008643e350000a051abc00260802f81000b90807c4d42280024080026910635080360bd0cc004232d2a000200811fc90035e0807e33d144003429589c008408007790055ec8024084b74300006c802a080001730f6d8803c,
  0x37060000a0800e59002d54804a03e16800061b77440042076e58007208170e700108480180804e5f008d1c8016087ac800720805eaf0011c4806208006d3019100815c1349080022083b89700008480720800a4903c72080b408034e106f948834a01afcc002808029a1009dbc84aa0800277164580800e09bda4001e283f2800421577840058b214cc001a5e57c0002208005fb14412c8008087007f00008c801218b00800460821b5700036c800e14cc20001c08013191c86a8802a0274ec000819f58c0046080517902dac8801201bcfc00c0d538c4004e03cb580060090a2c100004880260445dc0096080281b08f300801606c114010208007bb005610812e61ad2c05dc03a7cc008808009f515be2c801e021570008a08004fd00fe648002080018d0800301023b19006c0800cbb01378080180779b00034d0cb780054,
  0x36510000e2932c4000a1e306000120800b4746f374806c0bdaec0090049c5c00e0228c9403cc0800b2364132480e8080079d00fa448024204c6c001e0801d6900d6c88042080028d3d0ca481c2c5f7900144080080f134298802aae2ff4000208004c1035f50805a080ca750018dc812a08196390009d8802a080047f06ae8480620813195000230801e08e4cc000c0809bdd002354807e08001cd0800469008a4100340806a670039a8800201e8e4000c03709c0076799ad000088a21400016080013d080033b00e7e50014159a2400300805d1700312480ac23b41c008c24e8dc001c08002e700639c80e408012fd00aac481e2081eb2f0001b8802a0bb50fd000004850808000bf0201fc800e081ad31000148803a0800cf7174c0c800256a0a000128535d4001015df4400060803119014df0801e2a1f4400623e8bd0001201f07c00040dcb9c0122,
  0x734c1c001a04193800281f42f80122080025900f49c825208002a1080033700698102fe0804e2b000564819e0800ce50a4d188008080061f1d8bb88042286ebc0004080e8750000fc80060953a0005c08006f7002cd88072023a04007c08000ad3480fc80020892d8000a080016f1de76480801424ec014e0811d250004c8804e0812d87003b4c801208009d9085c388020119d8800302075080034080b2fd000c30802c080016f0530a880603d1738003c0806d9901bd0080460800d03137e8c80a2080136d0018f0801a080549100c61c80e23417a8028e0ea33c007208001fd019518805a020ed4024e82b59800660800e6b00226c802414cd8c00360aed20f00000880245901a002ce082580b000d74800c08859a500003c801401d54c01662d21d8000c814f200002080b33f008dd4805a08004eb0573b880700800e5d0031088056088c1af000104801208d9f550000588034,
  0xedb6c002e187f68004e4c0fd4003c0dc11c0006093e7df000018800808000290a15e880280800d3f21c048800c080983b003c90802c09f434b0000088070414498000c0800a9729c400800208006173a783c80100813ba90004ec80660807669016b308006d28dfc005c0f6d240070080092b0046a4808003541c0040908ba4001e2e7790009c42376800145ad25000407bb9d00176080181d00a73c81e004eadc03d61ceeb800ae080010f08001cf019c15000808004b100764c800a461d48007e080353b01e45c801a0a428800460801f9d0016a4805a020538000894cf18003008015370032c880120805975000cf480040865299000054804801d64c0012080184900118880fc08005d5018fc080ba088570900012c802608001b7013a80808408c3b0f000028801e0800e5d009664802a2bd378001e18ba9400be0891189000030809e080026501b1ac8004,
  0x436f5c000e080220f03aa7880e4454db0001204027c003008014d5002df480960800bf500530080240a15a8003c08037a9033bc080100800551009420801e0fe4fc002c0e638c00827ba84800261e6fbc073c6290040012080013908ee60807a083061d00009480100800b6f01235480140b9fb4001c080067f048da4801a1075d8001e088df5300005c805a08023a7007d6880223de8dc001e0b08c800420800419007dac8006601878005a08092cb001824803c217a64000e08004eb082a30806408001750d0c3880080800a7b0e97b8803a080005908005db0766ed00c6080006d080010d0afc39002a08c752b00003c800804da74000a119fa0002457f1f8002c080328d0549408048080020b00d070805408021b300e9a880a808044f90064e881140809ebf009d108372080008308001d3090575022808015d700278c8288080059f7079d4803a471498002008496800e8080352d0044288002,
  0x800119016b90801e08021dd036cfc802406486c005c7cdbac002a42d5e0001c3d63c8006c4a979000020826dcb0003348046080003b048a808018080366d00f510803008035330055b0800c08023830041888026080250700a094803c0800f5b19754c801c0800095139a34803208007376870688046105c0c004808002ef03210c802001e8bc0028080b005001d34800608010692c6dc080e008056ff02f20080460800373064374808a080042d11a720800608093dd0013a4805a080075700216080360801a3f00135c801e03f798005c0b0740004e0b086c003a03d77002580205800372080007f02e1dc8002072a18002201d34c001e080313900073883a2106c14003e809198000c083b8f1000040804808021c703f290801c49b8b8003c58f8000002678d7c001e030140000ac83c1c009e0800fb3006bf0801208005b3052ef480c608062ff0003408016,
  0x8dacbf000040806a08bc0510000248098075cc4007240937800640f213000540340c8007e0803ad50006e480c805932c008808009f7026a8481220800fb50428d8807808018df000de880700801e2f005448800604c5e4004a08001a50092c88060259918008208009770b9b14803c0801a6b00330c811c0804043000be4800a08016b5077bb08186c1d79c015e03e06801c80eb74800160800b650192e4805096bc5c000a0803599029bf8805a080caed001a048176355468010c021120015e03560c007ece11a8000408011ab053b2080980802d490006b0804c02cbc8003c08000170e19608030533940009808128d7000190802a9c82fc008a01c59800120bc90c002234b3c000242a1f38002a08ac5f700003c80308758ec0060028254010a080665b00073083720700ac002a382d3804f24fdf6c0052,
  0x8021d70147c0800e0801c3d0e206c808e0801d41003c7880261dffd4000a35c508001a080375d013c9c801e0801ca3003c08803636d12c006a080327700466880545be1b0005a23df54008608085b7004cd0800c080155f03f71880b229b79400740a37cc003408039e5012d2c8044121dcc001e08002bd07d800807805e6900018080093500886080b20f8994000c0803c1f00125480a808000fb4c494c8068080260f02b8bc81b6328358014a07a18c0006081c9c7000158800a3f0504002a0800a9f00b31082c0080090500ead0803008001af01c370829a08e3b49000044801621cff0008c08023f3011288801c32a24000063e951400a806d4040030080029500b6948072080012514112080360801d5d003cfc801e088a0dd0000a8802c133220001602445c0012095df0006008994c70000308006080358d00552c8038237f1c000a0800f590069008020,
  0x10cc50000e0802b6d015094805445a7ec00062ff32000060800283938dd4805e08065ff000768806008001a522ae9880320800c7713b9c480c008057b502339c807633dd5801020cb9dc007405957c050405c30c0156080128f219d7880160808843005a6c8012039eb8002c0806a750098c080227afe44007808d091b0000248002080006b103df88120080ae2b000f88800638b1240028080b98300a68c812c08004e13df4c48024085911d00003c802608001852b7680805208014b1002814800e4a60c0001e692c1400063d8f380004080a427001cb080060bf9dc00900b0e44002405a564002c2fa6dc00946df74c009c08018130328a4800608010730b7ac880a808010873d6ed8806c022dd003fe55bc2c0046082ac190001f884ce1355340020084b3710000a4801061cc2c005a0805cdd015018801e1cea44006e08001070501408040,
  0x8012df01467c80540800be1a925ac80441a323400460400f80030056478017c044480029808045f503a59080380ad3e000660805815006ae4802a08001d304b740804008001e7013440806808018d100185080940341e802c6080fa5b0003ac812602a110014a080045d2d9ebc801c08007bb018d5c8030b9ab7c003601f3980032d3bb8c000408001af28f38c807a08002570181288072583ab400120856cc90000d0801c0811dad000168806cd829a0009008048ef00bac080b4029fe801fa0e102c00d20869e41000040800a02412c00020802af100be7880280801e4d0423d8823c0800269045be081cc080619d0016c8809c080025f9580b0802408003711af68880601fa29800e60801e8f15769c81425f7ac8004208001eb015c3c8020080098991d96c80181c2784005405894c000c080250105308480160821a790000d8802a3798b40198083b3110000fc8012,
  0x9806f801e4080c03700015082f40800acf0057488012ae38940182c35f80005a080102b52ae4c800a08016eb23eea88048a922e8004a08c1d9b00002c800620357800662348d4002e08029a10303608024a6108800265a791c006c08000fb01ce94802a2650a000281fbc30000206758c00300801669071dac802e035a3000d40fc8c8003604df74003608002a1689e70806408cabcd00001880240803f0b00cc008024a61c88006c043c2000020296e400c60f3f10005a08021d70112e4816001a9dc01ac04ba2400f408009fd02459482ba08014330096288016080f1fd001a3480060800f31000f3080020b56e400ae080006108007bb036cb1000654a57400760801da500139880cc08016db0df5008050355ea0001208096cb000ab480400604d4001a0803bad032c0880180238a8000403bbb0007a08001df08004bd023c6d0064,
  0x804c7f00035c80480800dd5001a5c803002dbcc0052041e200132b95554001a56804800363e5394004c0801a2d15e46c807e0335b800bc0652f000060801241040e0480720802e7900aa20802201c254008c090c32d00002c80122289e00046080032b005a3c8276080004f13d41882940729c00080080378d0295c080c407f7e800328b882c002829e1ac0008793334001e041378007808850c300003880640800c8912270081ce08005cb166a7c80261204b8001e393d4c00120801273011378801810e4e800102c93b800267478fc001008002ef4302b480e608148630013908060080151100fcd0805408009e300f9e880240bc48000360802bcd0c76c4809a107d6000c00813d83001c208054c100c8000e85c7cc002a26c578000c1198d0000c080088300267880366692a4008209dbd80128,
  0x80c63c003a274e00002008d37ad0000408004080161b088f38801408006d9002810803408009890cfaf8802603379c002a086b6e70000c88058120588006ebe379c05142ef13400c208007c90190108058a0d52000440800ec30019a880161e41dc0062080a5d90057c8800c0800517337b1082440803a67020e68800e08016af0559e4804c08011c500326480180801f75036d5c808a0859c4700003080927b377c0018b065cc00522c04a8009e08010fd001714800c081f8b900025c80400a520e500000c802408536e10000548038080077902fd1480281337c4004a0801f490c8278803627a654002259848800c0093588037e0800fbb0e907c82be08006490b1a80805c080080f101c4880c607f33c00120800641500798800c08003dfb9f00080300801d9f0017e0801808001b12ea0f0802408009c712f4e880062a43e4000408006110028d480060802e7f001cf880a808047a50075188062,
  0x6a2b800585b8768006202960c00e282a700005629defc000a0800c7705064080140816abd0000c8800c09d00000340800823004398801808042530004f8801e08840290000e4806e08e17d30000108034080074500331880d2062ebc02fc080009508000c514216d001008000bf05f9c482e408023b1000c9482fa01dcf0000a08040210081b4802008005a70075ac8036174bb0000a08008c3002124800e08004cf078880800c080132702c198806a497ab40054b4fc84001817d78c001a0809eb30009688036081482b00029c802209063d500001880b402df90005008007e107c750803a08002950a7a6c801808007bb0c2214800e0800503006e908078080b069006ce080d2080114503a3e481f00800dd3089f64802c0803a1f0036d4809a080033b2aff90810a06b3cc0340080059f0376a4803e081a27300110080c0080db73004580801c09676800a2080050302b35c803c1af5bc002408010390333248068,
  0x807c49000248800c08000c53d469080fa080824f00030c803c084697f0000b4800e080022307c1d880540802ce9011fc0806008000c702450080d0080374905d7e081ac05c1e80040b389c800ba082cdd30000b480980e5e7c01980f742c004008020630020ac80084c28d4002e0800e71026f58807e087fd93000084802c049f04002a09ea2001e40809c7f00046880900730f800c008362b1000438803e080a83b005b9c80164ebcd0001801f6e0000c080c37f005208802c05c9b000880800e170a032080080c14f0001608606d90001a4801801adfc009e080366d0168b8801c080010708002b3058981000ec167fc003c0801ca5000b6c80880803ae1001be480e402f51401be0804ee900116884aa113704002a383dd0002808125470010e0803203550c002a0801a930365c8801c0809bdd0004b0800208139b5000e8c80340801ce108ba7c81140416f4004e03fa8000a4,
  0x12bf44003a02e5c000f212a86402a4080128f047a54806608002931eb5388030080cd3d005118803602604c00083a0f94000605e5e0002207ed8c00080807e01012304805e0c2a90006010df10000c0800edb06a54880020809b2700106c80f617964800d008011a70166688156081ca0b0005dc82883306fc0098af5974001e08022f707d3c0802a0398d40076080006726778080861af114001c069ccc001a0800727003568806401d34000380806d25003cd081360826ef100027c808608003ad05ac988004d058100030104af0007a08000c771b39c800c35ee14007608008f9036288814c080568d0003a08028080057751aad081980d45e000d20812eb3000894808008008e900607c80b804665c04040701b4001642e9e80012080099b0028bc80ce08004e1062c488066080006b08003290293250094098acc001896e91c0056,
  0x80782b0001dc822e081c71b000190807613b0cc00189513e4008402f22c001208389810004c88042236fc400ae0801387000d08800c36fff00122023d2c022208007eb01515880cc08009071e2f90804602ff7c000e0800c11002c68800c08007f700569080480803119003e2080d808086c50002f080c4030498001808094a5000fa8800222f2f4005e05b188007e1fcb24012204b3e8014201b054001223b590000c0826fe9000e288048040ed800a401b0e0004c740118000e0800301230ecc83541b117400ae08010a50052b8813e4f1fe400c01c73bc00f607a080001c576378003c080040703c330801e4497b4000c0800259042fcc804e0801e2b0019e0805c08d478001c36969000720805e850002f48006238e0000660801c4f0a3df4803c1262f4002602dcb0025c01bca80002,
  0x1144a4003c080161b094d1c805608030230184708028080004308000bf05820100020800fb5016ed48030614c5c001c08001910e34fc800208008ad0d1f6080fc25f53801020801337003df4814a031790000408302800140803a87039b60802e0a4cf4004a0800493cf10108010080064d08e17080cc080051b011628802408001f700b1308096080670300f21c80d20e646000f217cc84005a0800d790bda58848aa13a6c00a82a4d7c002011bc3400581dc21400140800dd30154848030086619f000064804608004a96316e0800e080075102680c801c03cef4000608030fd027780807a08bc4e500008c805a0812c250003988004080334106a530804a08062fb000e8c8022d5e598006e059c3c020408004691448fc81680806e45000d9c80060805539000da8800a08206f30000fc8060091383700003c8116080008308000bf0963c9006a03a46400620801d7d12a5e0803a080008301f73480320810519000e3881ce,
  0x1932d8001e09642c003c08002512b308c80420800d216a4eb0805001cbb0009001f790000a1c6b54003c6f02940012080060700e520824e084e9c0106080007104fff884c20fd47c002a048ea0003801b53000180800c6d0034c0802448cf38000c080013d3071208016693bdc00740975a990000148034107e2c004e04fb78004409240c70000408054080da9f000388801c080022d0140a080c00800377080046300bfa1003ea2a56400420910a00040080020902df6081142406a8002a29a96c012e1bfb6800060800949069bcc8018a8859c001209c2680042080029300ecfc803c080acf90006d4800a0716e8008c080009d03c080c13c244db8004a087a1c05320b3130014602c6cc004608020e3008b088030080ce4d000a6880a208016d3009534803208067bd008a108058081afe70000c0801e0379d40048,
  0xbd184003008010f1293254803608000b508000fb067439001c080a80b0002a080060c641400981a11fc00b815a58404c208003c70095d0819a41354c00160804e790387908008ae41800006025ce40088080068300ad94801208001cd080038f00a7410168080004708001bb0610b1000cb31228001a080b46b00033480120b2100006608100fd003d7c8046271a280002085cd29000044802a21713000040802bbd0204a880860544dc00420800277080050b005979003c0a2d40014e08000c7043f7480fc1621ec006208054df0003f8809c100ff0000a08000ef0498fc807e080307107e2a08146080023301741c80524dd390048e0800641005f5c80840801a69078b54800441e04400261793d8001c5fa3c000fe067f7c001c080045d01aa3c80563c25a0000ca58db8007c0801f85124830800e3ecdd4003c23f9d400520801c9900bb08800208015f70cab748106,
  0x80bea90004b0801808002570bf940800e080033b018104800c031574006408001911a7b4c8014093d63f00001480360801afb1592f08072086d75f0001e4802e203610004a022c0c00c0080f20f0009c4801c040bfc002a082eaff0000f0801208008410c5e8c80c80800e1d00208c8046080080f122d308056042e540012022540000a0823a310002dc8032161c18005208006cd6f0a5c805479592401880f7864000a08006df1da5888672330d74004a08c4e95000020802e088832700003c8086080025904bdd88018290a98006a080689f00084c80240802ab9054aec80080801237046d6c804608002cf01e3f08108081cd930004808056107314000a508140004a0804b0700ae2c803045dae40022036dc800301c6758000808db949000028800c0b02000012080033d44efe4802204e438001e0802351020d5480d80bf7fc00b40800c8900b7fc80fe080020901a8188012,
  0xc1238008e6cdecc009c080312701a25c802a057f00000c091252f00004880ae08076df000bc4800608025430be680804234667400080bb3e4002212c498005002c048005808001cf08bf38804a09b78c003a21c9f0007e080016f268e6c805430c864008a4b9498003e080132d0044e480de051a60015a08426890000b483a4080011511864c8094120804006808003fb06adb4809c05fa8c00400347ac003c080a0b7000624807e080028100b040803e149a8c0012100002908000a3147da1003a6216fc001e08055c9003bd0816401bc5800400feb0800683cacd800dc08340e10001208038080059f01a5f0802e3ff9840056025e68001608106bd003fcc861a08002ab0ade48803a080187d009e4c809c080e6d50002dc8042080026908002bd0068590026081daeb0000ec80240800e8f01657c80520800bb7006ea0802026a0e0002408107db001bc88034,
  0x68f87c006a08014b1221340806e07f93c001808217ed000364803c08000e9080017504acb500100800f0d02c8a4803c47d6840008080191515cbe4801e08000d306ae98806689258c0172050928050a03174c02ca080031d3630008002080138b11e7d4800a08dd8b7000078806e0800097080069d0231a50018080906d000344801e16fea0001e080050933dd5c800608010250caeb880120632bc001608f958003e16094c003060b33c00360800f4d002840806c0b56e800580f787800180307f80038189bd800040803eef000e70807e080006b1410cc80360801b73001c088006da12f4005008004cd017354806c01a4ec001608001f707a238805a3040bc008604b18800ae0ca294028e080f755003940848028ebc000f008011d73ceb608024d1a6c8001c0811d35000420805c411dd800040800d55007f20801e080836900a0d4804e080008b02a3488050,
  0x13731c0050025994002e131e0801323f258c038603b1b802920c61ec0014038824001208002e30ad3a8802e38103c00140804c33009a84800408004fd146d3c8042080610f00037880800803e3300257880be089384d000024812e02ef1000120417c400300b8dbc003608001bb0a5ec080182db230005e08390bf000414802a080002f09c0008018447e70002031b550001c08001910c7fc8808c081c4330011c080820803ee7000bac81140a0d4a900000c82041d766c037208139670003a881740645c00032aa95b40042095565f000028803a189024006e0844d9b0000e88042083ba1d00007c803a080017502ddb0800c080029309f738801a0852441000154803008588550000ac804208088910066a0801034cec0003e08001992a0b24804e0800d4f029e78800c0971b00030028870002a04061c000601a750000a1b165c0014,
  0x83d90300052880149e3950001e24bbac003c0496c4001802410c00b406a514004c082943100021c800e08007b5026770801008012472850f080120800ffb0010d48048080056500990c818844c8c4004c08005ad007854805408001c90357e480121f98480294080211300db60804409c5d800060842e15000254803008061c702017480101214dc00360800f311da5a0810a0fa57c002ea492b000240800305062e08833269895401cc17dffc001e0800c9500d83080422612c400380ccbb4003a10c338000202ea54001610408800f208050830022ac804208099470009b08198052000001e08010a300119c80524a33a0005c08009550034e8806a04b1ec00023c5e10005807c620005409885e500001880440805f770131f0817208003fb0065f4802c76d17400060800191353e7880280a6e78000c0800251a8a8008006,
  0x141c0c003608037df077508800657f6fc000c08008f9020d6c802608026d507677880645ffdc0000c412548000c63bd30007e0800d3f07407c801208003b313f170802c08013ff10431882043c98b0000a038d84003e080018d03d90081d425e2c803ae03d8ec001c53c34c00ea081cba7000270800208000d3014da480220801f0f0485b88054099300002409b508002c08001cd080065b00e2a1001c08001bb045ee880308ef7e8002a080089ba9446c80d208200b1000870804a0804e3d002e3c80e26e8db8000e1123840010600f54000c080636d0013448074080e17f00376c82f21d73a80056083a1b100005c8016081d8000200821e590001c081d22b83e4001824000c00265bb7600012080079f6cebf4800a042be8000e080f87b0044ec803419f0a400747bd84c056e35c820000208125db00083c802e08001eb08002bd0141c10084,
  0x53af0003ec0474b8001c3a4850003208001cfd8647c8012d522d8000a080cb090027e4800c08002f900ce04804408015650184c480100812497000b948006080035b148cc8806608003df00bf4c815e080da1d001c0081fe0f9364015c1140a4001c08300830005f4801801baa4007a5ec870001c0c26e800e40807c1b00be5080140804b0d00101880360830b050002a4801c92d2c4004e08015cd3143b8810e0801fe7044fac80544dbb3c007411cd44003608010870016f0804c0800a6f00a1b880e0db7bb8002469979000940856f4d0002e8800605c61c00140801bd11b8b2483d8065314047884942c004208009d904be70800e2cc31400120800133080026b090011005e081723d000b1c8030186abc00080d1a74000a1c593000e4081295b0002b880c204fd3c002408359b90003148006170950005a74045c0046083da210003308006,
  0x806f8500a26c81f42e8c2c003a05eda0000c082db39000078804a0216f4000410947c00541fcddc002a0405f000381fae00002a081302700013c8024080335f0072948112bc43c000b00802a8305cce08064081458d0000d8801a0811e87000284801c080435700732c80200807f13001f0c80360800313046c00801003d7a000087f47d0010008011d7006b108060080153d01a0108060080538100519081346afe680214080003b08000c7086c4102f602b6dc01320800d2106d630802208004a908004cf00363d00380847675000254807e08039fb0503c0800a20d4ec002a08002dd0390d8808c08001cf07b440803c0a3308f000008801c0834ea70000f080360842f6b0001bc801a08002331ea690801c0449e800ec0800c5b17c260805a238d440010080b387002d3c8030080028d029f34803e0a3390005e08922c70000548056080cf370011f880ac0800fd1069b708084091ece700001880302c95680204,
  0x5f17d4010201d028000e030e8c001c08002e7b2a3f48018080065b04f23c80d80842b5100003c802067c8bc006a080003508001f71700d100e00802077090f70805a08026350133fc803c080a2c500055c80280816b7d00060c801e09d368006208019971bf3dc82500c300c01324ee7f00020084ac3f000050806679438c004c1b9174035451624c018e080065b00e37880406f193800480801445002d188038049958001c0e89b000420804f7b00f24c8054088188700009c80240800b9393333c807808019490b616c800630e1c0008c081d2cf0002f8800c08059db003cb08016057a5c000e08000e90c8f1880ba0800dab002bc4801e7c782800180800a75028eb880a007a7a8006e0803119002534809c61c9f402b8080035b0268f48318af3a740064080224f1223c48012467c88001808330850002b8804e091123f000024801208046430071e88018080061f002f2880f6,
  0x800fd901cd40805408009eb0050888060047fb802e26adb5c013a080741b0030e080161c98fc004a080102b04db6081da0802f4101f09c8084080015b00fe3c802238a2a0009c04ad48002408002f56b99a0801233df5c000608227cf000330800e11df34002419c1a4006c08038350287a480940c4fa4008c21dc84000a317220002008003f50b5660802a7f2884012a080125f016e488038080068303abc880700840f8500052881269494ac006eb489c000823069cc021204efc800dc080079f1c3560839805a850002e040b3c00140976bf1000014800c080220f01f744807e73536800880a8738001820869800060801d870fda7c80420800ce3028488805c024710000c08004bd22fc5880360cb5dc004808f1be500001480a22f5948001e080020b06469c8084a8e2040012089330001cb08128001e,
  0x80074f1db3e48048080132d1f4b3c80240d6c040028120264002a08002d7024cd8803c081b64700045080244448e8002075bea8001c07fb90000c08017e124c4f8806208008bf036f94802e08000ef0644e8802c047c6000520801bd11b6354802a0801bd7099d38801a080096b0667dc80520278d001520455d4009043706c0240126f1403a889a04c008a080e22d000308803c0803f0b000530805817ac00004e0803775000bac80d8522bac003008140770013a4806007eec4001a3e05600006730b2c000a02f940010e245694002a08109030014108044455d5800a20804a5701a7bc800604db18001008000c1080026b02aca900301b04980030c327d8000c0801b0500150080301bfc6000140800bb701a1f880220807e7d0007ec80a80830dff0008c4809c08008f9013b8482de062e9000240210f8000405e8600030,
  0xfe2e00030080b53f000180804208004cf2a94a4805a2685a800061e1b6c00440800abd0061b48082080359901887080067a0ebc004a13c93000100800e57027d50800ed2e7340048080011900dc64802a0823dfd000310808208015bb007cd4804e08106610000f08054080003508002330ca0990030084ec1f0000d880260800833001e14809671c050007008004c100a89080d2080d1d5001c2c80aa098f6801fc08005f315180082300801459001720822e08000c508005d501bcd500600803e2f004004803a054930008a080275f00191480120804d590041b8800c0803dc9004ec0802608148af000c4c804c043c8c006cae1d4c001e08179db0001f88140082b2470000e8802a0ca39c003c0800c9506ef6c804008006493dd2ec800ece24e000460805671005bec807a139c600012080064700ecbc801001dfdc0066022fb000862250d40292080b31d009a20818815ea7001fc0800665085428819a,
  0x80033bb7a098803e081dcd500007c801c0875dc0044080042d471ee4800a083e0770002888092080080f0b826480041b6b64000c582c6c004808ca6a50000248032360a3002f808000b508000c1030a8103fc0800329053bc88026080427d002d8c80580f050400a401b1f400ba0807621004a50806a0801f7b0a4304800608007d30690f08098080017b00de40801209f2ab5000014803a08000bf9a591880200813a170002a8801e09f56d7000014802a0218a800160800f6b003e4c80500981c4006c0254e4010c08009eb0da82c804a082e1050001588024080b26d0001408012080cd9f000464801612fb1000082552e0005216461c000c0800313d5204c801a053e10001009e91000620677d4007e06587000d8084e20021c08010f1001ca8803a0a254c002a080007f080029504fc21001e08a0e400960d6a280248100002b60011881260801ac90023a481c8080c7d500013c8016,
  0x877699000070803a080035f021e348062082d5f90002a88052080151f08031c8056080c86b0001a880180803eff002078806a03c39c002a0800a97026d90806e8fab2404120800b290122d080844dc238000808a2c7d0000888048052ee800a61ffbe401fe08007cf46b90082a2080038f00504480600a108ff000014801c0800fb3006f24801a080153702e4b080060359e4002a080a52b0008f08052989184006c650724000c08002e306603c809208001b101ea78800a82dbec003e0800ac100cfb88042019afc002484fd6c003a1b1878008a08002dd00a9ec80bc0800685006ddc802e08024a10282c082300800a75007820834cba27a8006808044ab0049d8814206114c01ca0802b1302e460802e0802af10535bc803c08065ff01f9bc805029735c004608001a52a1860800c08030b900796880620801bd70040dc80060804ce10017a8805825de080080086a4170001b8801208036cd008b848016,
  0x108bf8003c080189b0a77d0802a07a05c002e080016f051cc08012080044f0d1c64800208033d3007fa8810c080d37b0006008018281910017a08011d1000ec485ae11438000d20bba5c0030100003d17f08c803408044fb0016a480500203cc005e0eab58008c030220006a02784c001442c8d4000a083590f0001b0800801dc80002e081624000c0800d210017ac80360e7de00018080034700879080360807217019404805a0832c51000090805c5379f8004e0800c73208ed4805aa7d4a8000a08537430000fc80260a8958003c080332f000af0800408b0c21000018814008008a5001f58805e3a78ec02700801d35006ccc8102080033d08004fd00a669022e0800e6b00e58c81387b10ec00203fe10400e808156050005048062097678000c080637d0010d081020812a4f000a2480127dd728004603f53400440800d8b00f61c802808008c300ee14801a,
  0x8001a50099c0801e06c5340002a65f8000300a9ba000820803f8b028d3481623ffb5800060803c1f00210c80120851e930000488014404800001e080986f00019c804202eb40009608010a501699480040a377c002c04e1dc004e0803623001ce8813e15ba1401b0080011b14d46c80ae080017f08c36080c608112250009ac8076080857b004e4881f8080007f18f108802622aa5c008a0800d874f57188162080a1e30007f480120802f45002330803c9d0588004c08393e3000060801808066b50025b0802ab2556400241ec594003603b3e8006c1400100012446de4011608022a30010c080700800115021660801201ee94002408005ad0d1bbc8062ae55d00444080015d01ad6880e4080efc50005e08142054174010a02276800400802089002c2880080a99da3000008801c08001d307bc008026a699dc0004080345700108c80320d712800f0,
  0x802acd09f79c804608000c7080014b02d3310006068784003e1328d80028080060d4ded88801e0805b1f00cf6c8014020774001e080e61d000a2880547cdff00004093809b00001880021b925c00487b016400760800bf5004c6880360802db50668c4815eada80001f808021e5021e50801e08009e308e424800603ffc8004c080067f1d4750804405c40801a8097968020a084bf5300009c821808017b9002e7c805489e27c0054270be4004648628800c20802d9d00905c8066082961d00009880100b7d68000e08002cf0151f4800a01af2800369cd2e4000c08005b30a512c802a08005291f4c40804e080116f001dc4803008057b500737480380806be100d22c819608003e50054d881341cc3400010080386f0163208008080007105879080841bd388002803c138004e071f7c004e0802d4300780080c6048bdc0132082ad9f0003908392038d140016,
  0x82943b00005880304995980010080b4770012d8800c08045af0201c0803e07261c002e0801fe10b1018800e080269f0095b480240800e4b007b7c807008009551590b480486f9e64008a08000b5320a00802c1346f800280800fbb07e5e8805a080028d080058100ce4d00920804b07002f80806601f3e4001e3e216801f20801e3d0021ac82706ffd84038ac72fe0000408001e70800287018019008a01acc400260801d090925b880040327f00018080005309c300800e0806ceb01e38c80d80800b2d009a948040080018d200ebc805a0800107020a00807e082a5f900072c801a0df1300028073680009e021e84001608007ed018918801e0802f4b025af480180800137068a84803607f74000060812b8100018c80020800a673a89508022080004908001b7066b7d004e184a100038067c60006012ac60024c08000a308000f139b339013206ea0400880a1b14060c080c277002a0c802a0b7bb80026,
  0x8189d70005d0801a080035b1d9284806a1a97a80120080586d01ebe880a408000e508001751cee0100ac01ab98074001aa6800162ea6040030043f44000208000b50194788042084c1a10000f480f4b5b72c0002085774b0001d880280803413000f488032082ca2500016480308223d4001008661c000c0800a6f03e36480803c550c004832c9cc008a01d5e8001e080cf9b0006bc8034080993b005424803c08000950499bc80c0030b040042080064d2b0398802408137f5000270806e0801a3f00757c804008008cb00d1648014408844002408078770004e4802208003a10800425003cc100561154bc00220803fe900363080544708f8006602b91401080808c8900078c87d4082aac002008341050000bc801807ad7c000a080023b10f2608032256024002208b69d7000018803e0813a3f0037cc8024081181b0019dc801e3271e8003a0926b2700000c801808006c5011f04803e,
  0x20bf004ec533af800ae080195100a39c80100832705000144801ad4ec1800883e70d8006201ac9c000a08060230006c0800c041028003008057a900b4a8800c080bdbb0078f0807808008295e61408020027b8000701741e0003c08060df0004c8805408007d3a07b8080140801c270014a88066080004908f44480340804d33000e04800649486800140802f110008f080d8080275500cac080040800199080068300f46900540658500042080443b00419480202cc6e402aa44f148060e08407050002548048080b69f00254c800a069678005608059570014b4801608000b50443a0804201b90c0066080316d005cd0803c080065305aac880bc08142630002e0800408000b301bb88800608005c9002b4480020d6fd8000408000c50682808006080422901101c8026080016f031dd88018080c691005728801c080f7790038408090d3cda0003232fabc0010080011b0b393480261f69f000a0,
  0x82dbf30001a4803e08011e701534080d8099623d00001080640805b19022bd882280802ccf009678824c0800fa102bda0800e342c14004e080078da1e7a8801e08018d900e4ac802a09e834b000008800c0800b1badba808018080b4e3001b50800622f7b4007e0801337007238803608069b5012ea4801207a5b80024483c10000608034c9001f3480300801cb5000c048030080215906edd4800a0800199c3c7b0803e100022300ddbc800a08000bf08001911260010048d5de90004244253c003e04fe50001e0c971530000048030096a0cf0000148012082277b000f108010080151703d2f080320802ba9004e7c802408002cf01d18c80840800d3f00113c802a2f2d180010080009737b7988062024fd400067f5548004c7242000008175af00066021a8400ca08001e7021f9080d408100610012088018dc0318000a0800b5154bb4480140801e4d004fe480a2080c9bf000398804e08000d30800851018ae500ae75a9c001c8,
  0x800bfb00382880480401e8005406618001f808005db00dbf0836208e3c5300007480aea69d900012080029508005ad008a5d002836e124000c12324c0074081b2c000a08042d3000468803806d568002e0831d8d00083481340804b43000b0c81566a9208008208589eb00003c807803852c00f80801f67000de4802a27e1100012aa15140024179fcc0028082834b000114801e064e7800360196ec00a404609c011e0841bc30001c880d40422c00004080ea43000588805a3fdb540024d22f1c01560900f001f449836800ca080334700105c800eaff978006a08045f700dcec808608008bf07c82881360805149000bdc80ba84f138005005f3180058a4ca78002a080043f008bbc801a024fe000180833151000070801813750001300800fef000de081740ca548001408005cb074bf0801c0365e8004e,
  0x5076c00da408b30020e19517401320e907001b09083d0017a08180170021fc804e138fc0001808006bb02c8b0820608000e39213dc8066147308004e08004190dd75c805819374c001a080064904c8c88010080025104a17880020829825000b6c806405f7b400260800377174800801eb3180c008a08009fd0937d08060475150005408004bd045e08801eb6a31c037cc4e3fc00d408000b30ebb5c812c080033b0800515007395008208000ad02d3f0802008001af1cddd080280766800030080013302a96080061a9fac00183bc67c000808013670926448004080575f00c93c801e080c641002bb08062b3141c0486080108702314080043e1cd8000e08b034000a8ceba800985f8b88000a0aad0c004a0ee3f0009c08245750011f8802a2e7a04006408015cd000dbc800c33f3cc001e47554800240801951000b408084,
  0x80136d046bcc80f2080005905fab8804608052190025d480062e08900036147294000208002f903574080461efe0401da08004a900a800834a07f59400281f101c0018093f373000024801808024cb0025a4802008e11d30000148046080003d080006b19ce91001208028810206c48042081e763000228803c036e1000ae03018c00ceb621f8001212ebb40058080160900e31c8062081980b0005c0800a08018490e9d0c80741c193c0012080040f026aa0807608007db41931c804a0804d590011e0801209ac9bf00001c81720800b03004db8802007cc4800900802fcf006628821403ec1002e403617801860b471c01200800b9b001d5c802a021ae8000a08001915172b48026081bd93000158802e08008f50e78dc804208001150228a8800e2bc69c008222177800142eff6000043fc4f80006181e84000e0809007001c3080101c989000c696bb8c0030,
  0x9e4a1b000008801808cfd8005a08000e908000fb070ff5004c025a4c00b4083777500006c801a08003ad08004e100b831000a01fa1c001208001e706115880120c696c00bc0377fc0322080204d00313880f80808b21000d7880105b6ea800b4101280005010000118d5320800a0e47ec004e085608f0001b0801e097cb3300000c801408008ad004f3c804608016c30401408042170dfc00140802f2900057480060801b4f000a5880c60800ce5001e4c805a081ff9900071880dc1f37700282080454900660c800e0805a7f0014908082af3b0c004808002e3005ba480660804f190075f0806c0f9c18003e080850d00083c803a0fba18009e08045310024ac809608029ed0006208006080008b08001af020b9d01bc8bb40400cc799c0c024003a48c0010d475040038071c8c00280801aad012bc4807808004c107b08480140812ea500053c80460803ff100294080022cae5401360a34100012,
  0x800359008b80805c0dd278000a08003cb01b48c81760803cdd0004e880d2080b27b00516481240664a400180801127001a1c801a0861dd1000028802a05e814004608005a7aeef8880141f0850004c06e0880048080fc61001f688054089df2d000060810801a0d0002a0800a6109054c80e01c13a40178080963d01082482ac080080f019a1c8024085a6fb00003c80080800a490756f4800a09c7380006080085101527c806279acf80034914190001e206d3c000e1e75c8009a08007cd17745c808c170b94002a28ba48006045ad08003a08002e70b60c4805608308ad000088800408018d70026d080b00801d39005630803a0803109002d6c82ea08010f309fbf8801673bf540122060fb800f408314510006f0801a026624003a406e78003253edec00dc0306fc001a080448f0043e880100800b6f03130882486bac5801c0080069d380a7880b0,
  0xbb33c032e0803b710376088012080f0bf0001bc802414fc64001808000b504bd44800621a1a0000e08033eb014314812408005d11c716c801806dddc000e09856c9000010800a0800a2113fe3c80380801543000ed480ca06b238002a081f69d000084801a0805c1d007510815a080035f4c122c8036144870000e08f22ed00002c80840727ac000a0806791002988818c08007c34a2c2080a207616400ce0800a99001c00803c0814e8b0000f881cc6698d001a434bf7800380800a1f001678801e080968f001e1c80dc08d9bf1000054804a021310001808074890003808028080cab500225080060801a87000fcc806e17dc6800240800503005800810008000351cb600803e083365b00077c813c1a5164000208abb5f000028804e01a884005e56cc1000b61e68bc017a0915807000010829204dea40068080201b01f94c803a731a480066bc7c54001808006a10082ec8036,
  0x1be0d000240804d950059e8800e0800bcb0da324803408007130ead4480ea9383d001700801fb50031908010080c827001230800e0c3afdd000004801e01b2a80030d07258000c08034910221808094a1a798006803ada800a801ab48006c0e5f60005a080673101b56c80760800d3f009e4080140800977003c68804c080077303ea00803808006df0b257080220803541004e3c80e08187ac000425f8cc007e7b94c801e208eda4b00001480ee0801871001d2881aa326994001a0809ce9000fa0800c4c8fc800dc08196d300153080a8241bc00026080570b019e7c8084093814008408004cdc2267c80b203e5800012080538100540c8014b9db4400460f20b80056080335b071d5c81b6076630044802cd00000e08008e102c8648034084ee4d00006c800808012c111ed5c801c0812b3f0009248008080017510f934805e080393d004f68803e0bbbd9f0000048024,
  0x8c10140096084e93700033880160801837000cfc801e0800053080032903fe1100241143d80036081e0a90005c4800e0800859002c00801608003710af7948032080445100ea1080547736080042092ff41000014801e080280d009b7881a830ae1800269ae3dc01000800071080013906b43d008c0827d610002248016019de80008080316100c98880840840cb7000050804638b044004a033fb001a2725d3c03f03998c4001408009d9009a9c804008000a702262c803c0813b8f000cb4801e0800455053790800e0800d810127ac8036080021d0741c8809c084749d0000d0805a084793b00007c80e803384c016a08006d953af68802e080166d006654807a08c668003a01e5ac00b4988f4400020800755005348800c0800fa330b890804e5bf16c00160808663001188803e08013eb2da174800408026cb00b0dc801801e0540092224230005eca6ddc04fe4021f800cc143e200018,
  0x8011a52e89188020080753b000458802403e4400028080e071005af0802c081ed630001e880180800d8b00582880220800301028e6c80ba0801345000b70800e08178e700023c802a0906787000040805e08006d3004794811c0803ab700352c83180354c4043c05f1fc001808000df03da1c800c04da2400267c8d7000305784b000040800287086a18818c0800277006270810e08006f782fe24800e0d827800100800a3154094880da080020911426c801056adbc002610e238002434b2900036082a4eb00005c800a0800755030270801a08036e300142c8016080022d08002830078f1008c0800fe90e01c8801239f7dc0042080016708001df00be71008a08054fd004064800a08021b50026b8806ebfac7c013c0801e1300129c859ad41900004e080127d0041dc805c080219709ceec8028080064d01793480449a1e24000408b06390000548006076d40001408153800725f218c007e080319f004718802a,
  0x8589070000bc800c6964840054080015d016acc8022080004fc98b80800608007090028ec80140bdfbc000a080472f004398803c0801231213b408002811c1c000c0800d0f002654803a08033eb000870800c080074f02a018801a080f2ed00196c80349d57ec00660802fcf0005708042035a54009802d6f4036ad25ef801bc080030100855080c2080052900d234804c083da8f000144800c01c32c000e5616a000882319f0015e08005db089d1480cc9290d4017a08013ed2945f880243034c0002412047800280388c8005a08001cf048da4800606b32800321f75ac00160fcb58001a63031400104dee840024433014012e089b48b000020821a08000e3011ae4810e08002dd0692d082ba4542ac00a60cf57000c8080022d191b40801e0826ff90006ec8024024cd401181b5cc4005442d35c00360207480018,
  0x9b1bc00060805827000448803a1be454006208042d3040880803402cfb80030080067f0280c88126080bc77006b04801208c274700004880600800dd5005688802a089c99d00003c813e0800fb302437880c2080038fa0f15c802a08001c1085b2080642eeb5801761d662405b8080059344c764807e080080500acc0807e080de290005fc806008010a52b3e8c804041151c001e1a09b8000e0801297006f1c8052080013d08b4e8804e0242040036080004309078080a8c9ccf0002a08008f5002ff4802487e244003808013d9001f4c804c0801147003ad4802008001b77c3ebc802e86cb500018395040002002c180000a0800c5b15aefc81340cfc440460080ac1b0001ec849404d1440010483dd4005a0800409003b888096033b94000e024800002208009eb2ef17c804842b544003c08000e50cafbc8032d14430000c0800665013508803c0809f77002840801e,
  0x1f6080002080a05b000a7c802a0226c00018080013300de1080ba08002e773141c815a3d3218011c0844461000110812a08026830056ac813e086f2ef0001e0807a080a3510010dc8046080c02f003ba0806e0265dc00e23d86c00006080319f001f5c816e9273180210080263b002a48801a02f374004202c3800004429b58008c2586a000b808029ab056cd0805c082355b0000c8803c0800355c4a2c0802a080110b007b7c803408083cb006a8c80620801bd700e2c0803065e46001a808ea97900003081c8080008b08001251df10140620bba74006402274c0048047ff4000c0555cc00020800af33a2e6880240d8680001c0d5f18000208000e508001392b8d250054094acc003c3ffa5400960800e7d1dbf5880c604438c00a803b4ac0346080b983005010804808093a7009600800e0803dbb050644803a0800cbb002a908014529c58002a08003f100589c8018,
  0x8011fb008ca0800c080179b1d2c388048080122b0036a8817a50901c010208000ef7dc580802c65391800ba080bc45009d6c80360dfcb80004080229f0018c0801e0dcf4403fe080bbb1000488801258b46400341a36dc0036023df000aa08dda49000034802e0800a670de120807a0801d9513bc6481fc07b354001408512ad00006480340804ed7001cbc802a0802e3f00a11080d21828bc0062cba5d8000c080015bcc0bb080189837a000a2b8e14c01a2080551b001008800c0801ab100dd40804a0818ed700013480100846fc002a08111eb0004c880080800191016738808e0a4ea40020080055d03cb84802e081cb8b000a50812e0803d9700ab64806c03f28c04b4110f7c000e01bfe80004080d29d0011108012080017f5d3edc802a080269f002268801e0801d4b005c7c8042080013708001b704c189004a14bbc400a008000e380c2ec800208626000ba824344000a,
  0x7a70880018080ee490000f880180802e030019d8800c0800059080084103f7010070080045d03fd208276080051b0066b4827c080014b053c1c800e09abe000604e9020007204cbec002a083efa1000368810e542ffc00f001993400284912ec0054ba081c003e53879800169934440014080170f03286c80e84079f40074461be4002202b60800143eac4000640801381280608813e080020b080047f01fd3500261765100012d80e4400060800971010880800419f8d8003e2b5c14001c08143cb0005ac802c0802b97001bac811e081573d00129080060807087002874810a0800a8b00505082160800287080039700ec25007e1d2d3802346dd980000a0805d31000e1c8074080b443000154804e0800329231f28806408027730007e0805408000b52a33d881100b333801a208000131335848024093adf1000024800e080116f06eb1080163b43e400620807a5f00c7c080d0,
  0x29d70001e049004012c9409b4001c0802e1f00dc14800c080c14900054c801a080004f04cf488052080f9cd004344803c080045d2a597c8002082d2ef0001588028082155900097880480806377000d68805a0800b99021b7c80da0821bc30000b080ba07516c006604ac9000760800a570859a4828a04a35000a00801093293130803808012972636c0802201bd5c007a245f68001608158410000fc81b608009adb98e30830c08084f10016f8816849045800666945e4005008029c300211480120800371046348803c0802f2905168080841bce38002a08026c30a4bf4801e08025f7004d18802e0800fe91e37148072025f680026864a6c01d80820c2f0001bc819e3f23d0000eb9938c007e080442302700880dc9775e001f408063c10051c880220ce1b4005c0623b4001c0800dd52f3f948032290020014208003f112bbd48018087f4650000fc8006029e200074,
  0x422cfc000a05ab28000205e60c001e28f3280076110e74006210fb58005a0801307092d74801607b52800243f0a80001808545810000308008080cb5900064080360347fc01e40804c57014d2480320807f610003c8824a0d4bec021004c32c00020800d03013390800601e8fc000a0800fd1002c108080027e9000541f47e800c4080035b00a920805c080346d053ea88082080003d080047f05a745002c0840f3f00010c8022082b7b70003a8803c081e7f7000150800e08015431ae0ac80520a2db000140dad380024d8d42000c6761644024a0400800008080074f0777b080300800b893fbab0806408e1e80072084728100023481fa0c2a10024cd7b44802f20800511011de4800c0802d6100059480060809ab7001ef08014081a53d0002f8801609de46900000c806006d20c001a0800c5b029788805e08002dd013944800608007553776408008,
  0x800c912a96e88084026cc0004e0822a400ac080013d015e1c80601a7da400323f185800de18ccc4008822821c03d8063c6c004e0226500020023f3000c0a06d900006080629500076c8052081f127000360802008006d90044e080303be600008e080059f002ba480fe080060d00ff68808824abd8019e08000f1080016702031d002a2422c8002008004c156afe8802a07de5400109e4d8c00082e9d8c003c08025ab0013b48016080002f052620805c0d9d08004e08127610017d48018ca93cc009a080e875004818802c080aa1700097080840802831000bc8801203808c003a20cf1001040800cb9144308841e080388f01766480740800107027704801e08018e5013448809a080188f0e7fb48018095e9bd00000c802c0345a4003a04459803780801ea101bf48801a0800cb511eb2c8018c0161c00402800003080007169c92500481a19840044,
  0x8001d3189c6081860f2d6c001408bffc002e1000ddb057db0802c080beb70013588034080048b0a90b08008056a8000421e49dc00720c9cc800242ef9d0001e0800f070a7414802e0801b3b0d0bd8802c03c5e004ec44eb580024080642b0008c0803a923994002a0800fad3344888032080dbf70001cc801202101000040804fff0008b8803809b9f5f0000088028080540d0006d8807472134000300800ac1001820801c392808005401ff80000e19331c0340080076d003444800c080032924a9ec81381746cc0042080017f461dd8808008003a10274b8800a08006d901169480365b1e08008c080283d081a40801079ede0003e04b53c001c0815aeb00017480380a17a400128730c800100355380054080305b04d370811a08040f90402b4808008020e7024fac803408005c900ecac8092082429b000d708054496ce8000a080011901356c8026,
  0x8007c907f53880760631a400a20804ce703e0e880440802d1d0053f083e40802405033028849808366800041b4e30000c0ada4800020800b9900dc7c80fccf4754000a080799300a218800608035c30006cc806201f34800041c4430009c080dff3005658800e5405fc003a08002a108002e700a7590084157140001a0801e0b00b5648046080006d68ee00800608008ef09cce4801e09ce880006a53444002a102558009c3242a00042050d3c0044080ed650001348006025628000c09b4b0002203df14000808009f50b702c808e0800061093d80804e08000a36fe84480300e4e1c003c08029d7001b6c803208018b90178b8808e0805e69002a84808426f22c013205e920014c08010a3002018801c02409002000800067085bd081c08c4c9000ae06ba3c00ae16a778001a05d58c0042080f9110003208022081824d0007d4819e,
  0x83332500006c805608000b30252b080409c42f00006080201100cef48032083d8c50000a080cad303a4000808021c700233c803c2143b400180800c950143e4808a06f640003a44c064003208015112177f880120a18f400183a060c004201aff0001808007610171e081b653fbc4052c080b9a10002dc83200d700c0010080001f080025923d175003608019150145b08024080007f08000ad09c01900260b2f9c0016080038b01e4b08012080439302ca5480542a0a2c0026673838003c18ad800012293d5c00c44289dc00060872409000078801e080416b0006cc802a080f35b002d18805a51a08c0008d9d53c000cb30a04003a5ad18800083041f8000c080b4dd000140804e08a92c00100f8e7400060822a5d000e888036b1444c00600825b8500021c802608214cf0005808028724e90002a080076100cfe4800e4f34c0003c,
  0xb2fcc003a02abb80002033eec00463800003cd4a78803808018f514a3e8801e080c1c30001cc8016080009d017d60806209efd4001c080e92d000264802a0814cfb0000f080bc0806e0300a688878c080a6c900b5408210081ab9d0007a0801608002c500558c800e0b5b039000008800a01c73400180800e09021744801e08004c7079728802a08000651a89d4802618b128007008015910029b8801e082f63500012c801408001bb0363bc8018080033d02d73c800a08182510006f0800e080991f000bbc802e08002878399e88012080194500a0ec804808011a70181a4808a019e3000243d96c8000202130400b208004b1020ac080901714e0002a03798c0038080763f000dac800a0801bef020b988002080010701091c86ca08000e901ec3081d43fead80020080146b0059d8801e3a901c001608025270106e080081e1630001c08856130000a8805008061c900c7e8802208008e100d62c800822c7fc00f4,
  0x333b0003a0800aa94ce1ec8068bf0f440034080059501cd64801a08001cf00d43080300fabb0003c0841b210003f880960805fe30004fc83c02340dc00901384fc015c08138730000dc832e08003774093f8800604455c004a035f68004c08002870574e0803c77b848004e085976100006c80320817a8b0000e88010080316d037d288038030778002208035d50004d480081d165c001c081a9d5001f2c8050080524b001cac800408071c3004c74804448575c001c58c6a40012080082100e6408018084f5890000908002080c7f900587c80723872f8001070135800d20800a3d8bb6fc80501de07c00061719980022080138b02dcfc8500047774033c0dd68401900800bcf0012b481920634f80008080c0d70006388046024834001a2c8bc800360801223002bdc800603eef0002883e860000608093970004a4803c0802afb0047348050,
  0x80011908001fd00d8410040080101f02a540805602e66c003608011d728c0d880e208e92c03fc080032b023fdc804a07a458003a0406d4001408082b500ab4480520804b6d008748808608715a300002c811801c8e40038080983b00039480c6080018d0750a08288070a30002a01e344000a081003f001c68803808004490ef0788004080159701341080840806e29010d5880500800da3025fd8803a08004e1004f14807a052fa000228cb0740048085217d00021c80320808a5f002eb8800c104710002e0800443022e2485d608000ef0b5ea880420800d3f0050c48060080266903432c8026080e095003ad8801008044ad0095e88038036758005408000a7070340802a0800aed00aba4801c08002870800517014f4d0020080099bc149a48004085b77d0001ec801e075f90002408000e9080013d010609007a080023b08002690097250096081b00b0000988058080122912b53880a8386d18002c080ece90053b0801e6a463c01005545a40002,
  0x9b6598005c08002a101823080880801a87000d20829cb48ff80042b7ffa40040082f1cb000054802008050e3000e2480a2096277500002080100800a3d0063c0802001f40000540800823032cc8802208002410d0cec8014080509f013dfc8018878a94013608000a308001f305a27100480800f5b005f40803216da34007e1f14e00072a6394c018a087cc870000a880501091980066080092f0082b48058af137c0054080b6e10001d4801e2c4a68004461de600112044fdc0036160890003c1e46f800c0080821f004038824c64644001c40807c37000578827406a7100006085a10f0000cc8018081f5230012b4804a439a80001e08005110096bc80120800a630033e0803462d948009203a954000c1a500400540ca3c4006a01ef0001b807139000160803d03003204806022f14c000c0800e174d835c80de0800ef917b5f08008,
  0x36c8a80016507ef40026b6f57000e2037c8c006008001df25c43480f8b994bc002e1156e0000e29b2ac001e1d2fa8001e080065b00a4cc8052127a2800080e0ba8007208256c10002b480060c7ef80034024180000e080c0ef009514803c01fae40022096a380032080064d04d64480220801a2f00120080380389900004229ff8008008008bf053728813603fbc4012c94794c01a6a73798028c0304e001e6085491d00021c80440807c8100ac0c8054080430700104c80841373cc002808002332e326c802657a4c00048111b90003a08013f9000c54803807a3240048080101f002fe4801874b9b400888f9f94002a080259d107c88801a027fa400100801d5300222c8062082ac7d0002b0802eb879ac004a0573e0006acd1d8403900800a1300c06c806c09951c0036,
  0x804de10086c4804a1943c8010269468400420800cb30836608004046e48003e0807901001afc8046163dd002d890082000ac0801a690023588018081645d001788800c08253d30003c0802608006f78df83c800a080003508000710458a10098080551b00dcf0800425fdb800360a55f40074080e8db00018480040800de50084fc800208039cd04cce8808a25d45c00220868d4d000090810a13168400e8080836f000474822a02fe2800721ac38c0340771834001e080004904ef4880c0080680300b80880268b82ec00cc08023f300430c816c03a824000c0b5af4003e086eb550000b880840451c0001208070390007fc80280800a8102550c803c15689400240802905000f0c80320e673800c0080068384410880223f7b3c043418d1d4001e02abc00094080010f3349988284080066507619080c4080091d1f906880143689600016080023b022c2c8026,
  0x757ffc00ba080045d0336f8801c12186000020808f1d002f6c80221c609800d20801d75127bfc808a080074f0316e0803008000950461408048080136700147081980800737003c0082a0082b4390008408032afc64c0082055908005c44cc20002408006b960d8f88004080326b021150801824dc20007a365ccc00406a0614024808032ad0815bc81bc0800f2900101c805808ed20900003c80322cf8d000040237780018080116305aaf8802c080002b08001b114ab0100120660440022081aaad0014b88092080033505db9c800a080001d4dfb208050080e3fb00014080163996cc006e08020c3011b78802808015cd027be8821816e53800dc08fb80006e16562c007e08020ff0083a8807e080025701d36c804008001914f5f6c804e01fbf0003c98ddc8003027c3d800c80800bcb07b868809a080260f0158dc8308b8decc0124174d2c000643aaf0002a,
  0x469800020080015d161fc0808a08008830195bc807c49070400b40b2a4c0236080b21f00022080dc080303b06595880480803e050539588002090e44013e0800295019bb8807201c7e4008804329c00260703e80004080081539045080063de66c000c08001a503a94480620800821003388800c24b53001b001c150008a1801dc00be044ca0000cbdc138005c0800bb70173b0805808000e903d3e0832c08185cb0003c883c60801ca300125c80340611dc002461cb84000608000c7101c4080060801e25002b5c80680bd3c61000004801c09a7ac008408bc1df00006c806e080027700ce48808208004cd3073bc802c0d68ec005e08015672104b08104639aa8001c08000830624308062029434000aa6fdb8005c5b72a00048080036d03bed081ec08095e90014088006859544000a080006b3a4b98800c0cf240006c0800047031d58800e,
  0x321ad000e208015c100d05c8084089472100002480420821f0d000600800220ee8c008e08002b302d0608050080051100584080967c672c024c3e27a4021409a4c4006e0aa4c5d00000880160ae42c000e3571d0000c0806a37000758807233a60c0028c7fb8400180285cc000e5da8e8003a116cdc001208002c53d830080ae2a12540422020260000a0800277013ca480020801da700f518801c080467b006db08044080189b08e25880340e3b20006808037df00f590805408007c3008de880780248c8004c2669a00090080012508005fb01b0010416694744001008023b10007bc802608005270079d880481992b80012041614005e08b52df00001880b0132028002a0b002c000a0804453001950802a01cd340014080010d04c624809404a484005c083e02f0000c481780803cf1001b84800225a62000dc07f87801d4,
  0x81c7d10001e4803a0365a00002162a7c036a0970bf70000188068080bbcf0012b8801c02a30000121f3fbc008619eef000fc288cb8002e01a25c0068080ec5100056c8022096e84d000018802c6bced002e60800b1b0150fc801e0870a7d0000d8801a08081df000fdc80460801697109938800c080aa59000f30800c082166d0007c880560800e5d00152c8022080058f003d38806e08055fd0009ac806a0800a75049cc8806c0800493004f20824804b850017e0814a970038ac8288080285b049734802608085b7002788801201b25c001e0804739008e7880e80802ab901c458800e735d4c003c08007550050a4801275be700082081413d000264802a0800c7301654880ae080249b004af481ec0f470400cc080312d0040bc804e5c6490001a1a63e40006080031dbda21080d208011390dc00c800613d9e00012087a22100016c8004b848740008020864003a0800ec3017b508290,
  0x80021d20543480a20808be10003a88114080289f002df081b0164370004408048190268188040073998003803fd180040987378000808021dd0dc58881200801c2b1b7c18810c0802c2300189082cc01d48800540800b1176c01080163217d400861150b800820988e5500002480060803457001608801e210e1c008408006cd002c6480060814aad002bc8805c081f3630000a080345b459800620801253037384800a0800b6f08e9e08026036f64004808000c532206c801208047fb0064608054daeda8004c523860018001d520009808006f7b026708244aea7e801aa0803a270014dc804408001cd080022301f79d002a0273f8009609c28400220c6f1801b208018c1004e048112080150b002880815e0840ded0005748028079e8400020804f91006cd080066ba904001c080074b79dfdc8014080562f002074800a08003df020e50802c1c67d80048082eb6b000148805a,
  0x3d272001400801d3504f2208012104c2400300800bb909e32c854ad31958004e0800757003abc801a080063d03fcb8803cd73600000a080092b471b04805a08fd669000018801a087369100013c8078080067f00b6ec8012199b100028080260501e72080380fcb30001e08003290067cc8048080d65d00053c807808055ed002ecc803c58e6340012024e180036d4c17c00a6061f20003c0801ad70020b880560859bd5000274804203d928002a08425890000a4802808028510951cc80606465fc002092368c005801e51c000e08000f131e1a88060020338002402b600009415aff800ec0a3f000252214c5402140e808c003808011f5064b2c80120b6b60001e0387dc001608001df17e0088008645c28005a6dcdd40082080332b000bd0800201aa7c003a0801a050073f88084080070900dc50801e091e25f00003c800c,
  0x80da29000afc81ea08671e100004884ac08028d9003380805a1782dc005437fe64002e1e6198008c08048a100a6308004126e280018080112702323880124970dc00180808a5b00068480300800ceb63be8c801208006f7494760800c08015110555a8800203ff4400b288b0600006035b14005c08008f5bfca5c80220267a8002c0800ffd0336408426082309500067c82aa0d0da0027801c510003602f95c000a080019908003cb009871002008218a7000f50802809d260000e1788d4000408001a501875c8060021dbc001e397200001e2f11d400b07e908c001208003d10398c080880574b0003008008dd0356d0803846e8e000060800ae766271c80460562f80012624b94002a080006708006830457b100180800f950eec20802c080135d001f88801c080991f003ed080ae0800d3d002844812c08012233311c48030032ff400489298ec0186,
  0x1cff0001c080106919f99880380aec9801380801e13003368803417583000480802a55051a808038081d365001090802a07f1a4003a08002bd047fb880300800191306888802008005c9017f9880480803481011a9880fa0a876ad00000c80e406d34402b40807e2f001e9480d01f13dc003e238798002e08001c101731c801a08046d50007b88082080037713fe24806c27d77c001217cc58004a08555350001c48190081853b0000fc81760800e27142478802e422d6c01f404d50c003019a90c004e0dcb68003c1b5e90000c0a8e223000008804c080008303ec4080f00804e37002460805c08007733d24a8801e0e4cdc002808070ff019bcc802c0803d3304c22c80640800029397bcc801a080099b0e6ac8808a100002b17c54c82320800191101df0801e080006d030e1c80080ea3d40022cf9240007808042550365708012080060700cc24806608006bb6097e0801408040db02bcb88006,
  0x80023904954081c00387c0000282106c008a25c7680004080134f00126080500f4480007603f51c00440800a7b00238c808e0800de7003d50801e04b8dc00444028ec00520800a8b513be886720a83cf300000c80301006440014085606f0000dc80120804b770008f88064353730003c6382980060080004f05bf088008264e98001233267400120204a0006a1b55ec00aa080a32b004ca880c4080950900eb50801808006df1f8cc080080800b57001390806a0801b2f003e04801408a914003c080137b197eb4801e0804b6d029b00806647ab6c00a8082e94900025c802a7368b000704a9af000b0ac15f0012612863c01f008010930a5fcc821803c70c00ae116738002e080edf700015c807208019ab00b4a8803287f0c40024082a52300005c804012c6b40018086a2b300009c804e0800d4f00186080440210280024,
  0x3908e00184080022d8d6138800c080028d008f40804a10000f104528c802841d4a4001e0244200018a427d0007a0804b43003acc801c03e85c0026083b12b0004d880d0080021d0338e8807a080007f04bc1c80040801fbb02597480d208023f905362880060c312c00080a1b0c0034089047300003c805408838c0074080b9ad000a6480120e11000010082b69f000060801408047ed00d828801c080af0900948080740801645001fd88042c95c6c002ea53b8802f608699b900022c83e2080067900916880aa0801b7f0be5bc80300800a63761e3480400800757267a2c801408001990233bc800608000c508002810b252100304a1ac0000401d688003e185834005e08002bd007b00807a01e3d4022008010bb00995480180801d0900683480060e3d30001408007e11c66a8801e67a8940076081e3350000c080063d722c00560805003017578802e03cbf400142fc45c00a2,
  0x549648013218ae6c001a080a7e3009dd0802202f9dc009c080010d0a0f8c8048328efc002601d8a8003c080030101a68080360831e470000ac806a1d2a40002c135a78005a1c49bc016230f4f004980800035080035518304100100f5820001e027e34001e08005bf00d1888018080011908005a701408900060800e2f01fd4c805c080230b00188c80060803f670059c8801e0807d45013d5481b008004c7004394813e080c64f0027d080640801a8700b8c8809c08002590abd508018082665f0007e0802a081cc5b00120c80a42c6f2c00580806421000c24802001d23c001075f51c003008001a503ae2480028697500004081059d00541880060804a870013ec8090082b7dd000054801a7bc668019e0b57a400040aa52c004217d7e00012066f9c000808210b9000154800ac57a38005a5669f40030082ba81000084802c125564016807751c049e,
  0x8029e3000eec8036051ec0002809f870002408536c5000078805c0808e8d00707080ac08094e1000fd8817c17e2a00004162e58003c08001eb322c2080200d0ca0008a30f52400540830bf900074c801cc595a4006e08096ef006b308004c16d2800440807d3900058086fc088616500002880040808c1700588080080800ffb0b59d0802e08da513000054801808003357fe7bc80200808995005df480040ed0fc006008032cf009f5480360801ab1003330802a08008053ac2e4802608001250367708042088e7c004008000e3080028106f36d006029a534012c0841e4900008480da0802f57009400801e0800ec300572c800a080077966ef70806c0800d55003408804408231350000d080a04f44f000b037fdb001f84f16c0001ed3b664022008135d70008c481a6038c68016c0800abd15f5a0803c080aa35000e2880b63b2964009a33fd980038080316d003ef880300825723000d288028,
  0x80014b01d7188014080722f000e60802208019b100e70c80180807f8d00051c802a080289708d018802c12f140001e7d0284000a0801471042930801247936400a20871c800300800b931f7508806c1ad15000121d2efc0098080195b00580c80900800713014944813eba9020021a0802db5006a2c817a031de803cc08008e100e6a0800808ebfd90000108054072a48003408000f1012900806e177e6c00ae3dd1b8001606f0cc00181e0da4000825c384006a27c828000c1529d00072692a0c00126c4ae80098080c047000ab88018030b080042a9b7ac0024089250d00008c80340810dc5000b64802067408c006408051110002dc81220804fdb00135881121b290400606c720c0230088c7190000f483e4ae928c001678fb1000800800c1117d6d0801208052930189bc80160762000012029eec0098,
  0x806539005718804208003c70345cc802404095c00441f1824000a36cab0000e080026b1080d4803c0800acf3fc11c804e080be25000280800408068990002e8808608016bd1145d4822208000bf01ef3886225983a4007e09fee8000202c23c004249e6a0001e04408c0078080065b01d85480060811221000e08801e0d397c0010021a5c0012044c5800b00813753000268800a1d39c400240792fc00320727b800760521dc00325ddbc800160800709052a94802a05635800ba0801ef700aa1c8002070e4000280800e1738c9d080261685e40024080bac100274481361bdc5000b02073d00018030fa00040062ee0038636363402b20801b3b0ec270813008003fd04fe308014080034702c43880040833a0000e082b0e10001648058080008901f02c811631fe08001e08c4639000034802e08025f901c5f08024,
  0x44d44003a2a8e20003c08000b38cd558800608000110d467cc03c09b8d6d00000c8038082cfd100010c80302c30ec002a190b8000240801df500089881803be08800d616fd1c01c201c3c8001a03ad3c0046080002b0f11e880360825aef0000fc800e061ac000585561d0002c08c7543000068802460bcb0005e080050b0049bc804a11fb60002a3e470c000a921be8009e08a144d00001c802e0b016005d80813811001130804008748b100003080080800bb909706080e808050b700c6f0808c080142f001778801217d19c001e0a04c8003a080121f000ce4801208037f3037800804a08281b700040c8042080ad8100b968803c0e9fb0014e0feb7400d808055f30049448002414920005a0809de700079480221cfb18000ec8966c004c113bd4000e0837c010000f8800a0802dc5002a3c802008006fd2582e4802a0802dc703e830804c,
  0x843fe50001a8800408000b3080033b0775810006080028303d6d4801a049340002a0815ddb00028c80d8024db40028056cf4005063be6c000a080050b1ff788803c6c6b40004a5a6d54001e74795000de0806467004c3c81683a0414042a080f8f90000f081980800851035fa080182de0d00012080022d010b6c806208090c1000508803c08036370239508010080de830007b08026080bd1d000d1c804208d99bb00002080166b484c002a0869dc700006080200c3520003008032b7000f40801e08013d500353c801e082434d0001d8803408001510800443011461003c0800f4d5ef9f8802408001f7bcd36080660635ac013e1108c801f8c67f68011c081755d0002f0800c08038c5006428801e02894c000a08018430ac0f8803e035dbc008a10a338001808013ff023b2880300810e7f000aa880ac080374f01929084e808002b3025a8080281f6cb000022764fc00060805beb00dea08006,
  0x424e04004608004690e122880c2ae0fdc00f403afa4023a08192d30000a880145e00f00024507628002a0802e970045748022080adf9006e1080620848ba5000074804c08023bf00086486060801ff30044e8801227312c006808003c702e3f4801008019510f7104800236bf5000308eb0d000240800dcd09c418801c9239d0000208bb975000094807808073df0077e4806c55528c00422e012000160876cc001e08005cb0092b8801e080018d0d7064802681bbd00084045218000c080269f000a1080767311e4000e13104800066f1abc003608033eb0362508030080610900049080280b7ea0002008095b90066a080464c7244000ea0968801ec080229d0ba4a0814a882fd40460080003d09180c80185df90c009c08006fb5d224480023a672000708ac180000665d4d400a208004cd9e6af0808c080102b0913588048,
  0x1e324003e024c40010c0805701023628801e0802db3013c5c81a08faf2c02c801f7ac0054080006d096cb4800608000a70161e880083f78880028081886b0027a8808607ccac0030b356dc001216cd38000a0ce4240084025ecc00cc080d37b00267c8006080061130d7e88036081c17b000324807e080098f071250801808152e100036080360801c190171fc802c06fd54002a082312500009880300802267026378801ec291dc028c083d73b000054818e0d985802f408000b508001f310bd1100ae0bb6deb00000480c6080017f016e68803c080079f002030817a0c3a8b1000004804008180a3001104800208000615a249880460827f1d0002f4806808012b938c644802808004cd00c744800c40617c00a20813e91001230801e0800bfb002e5c801e080007f064c6880668629ec00240803cc7019a64800241b0a000c40d03c800140827e53000350802e08007ed07f86c804a921040007e,
  0x4871800300760a8003a08003b300468c80120874c710000c080840800c911febb880bc775840000c08053f5000c08801e08006cd0e35e4800a96a2a800904f5d680024cafcb000200800067080016f15173100060b0a64002a0825eb50005f08028080130d382980803608031a908eb9c86f225e010021c1269b800160829d41000414802408006f100783c802a0801c2d00303080300804b0d02c79080021b31840066619100001c02a16800260e11f4005e08032f9000840801a1cc6f400280846db9000294804408019ab00920c8004080015d98d54c8014bd718c00300801ab90177648012c43000000a0975bdf00000c801e0521d0001e031c140036020da800f808001f3673ec880840805f950003b0820a0800c7700184481a2523b7800bc10b940000a08182a5001824808a08001cd06814880020803533022984801208010f30b9ed0805e0801537001f8c803c,
  0x803835009f78801401cf300054065eb8003c0a38607000010803c090e87b0000388006080122b009e3c802e0b9e500086082f6470000bc8024042974009c080015d01c78c83de22aee804320800d8107e5bc804e08016bd003f38800a08000a304c044803e5f8a08004e058484000a0800f4703ac98807e0806ac1001c14800e0800481003a90801692d99c001208087c7000660801a08008690d936c80040c06b4002408010af01284c802a048cd8008a0804801001b2480480801a5106bf9480d438c434001c080052f00684c809607f96800a2080467b0059f480240e445c000608013670bf880803808008bf02bed080220800959006cb480080fdf3c02b216eed801380c0c2803d2092984004c9b26bc002c973d2c002e08009eba3b198804208cdb400368925a8000c08007ed0267f0802a0207fc0066d6f4d00078156ba00014,
  0x8009719021f48268080036d0912e4859a0800bcb23301081f82e6b00000e0835a010000ac803a080033d007ad0802c019948003608dba40004080017b080023900dd35008006f284000c0805d0b0022f4802a1cbe680004080018d00c930806808c724d000020800624778400060800b2d618d88801c43af10002608040a300067c8022081767d001c80800e5e582c003c276704000c082162f000c9480c6065d9800460803497001614800208001fd35e5f8805e0800b030be74c800e080009501fc6080a0080091d0208e0806806daf0003c047e48083e0809d010046a480660f70b0006e08039b3034c7c8036080059300459880040801997001140805c0801d870235a8801008002e7016b48800e107b1c00360291e0000a0a990ef00000c800c3e27f4004e08008ef014148800c01f680000e08002831bff5c8004084688b000054803c0803a150010ec802a08017e1022470805408107c3004c088018,
  0x8004eb009c1880180c1a2800380800a63347ee88034080d03d001da0804208004ff053f64800c0355d400181da6840030096c27300000c8074d46a1c00400f411c007e08aff0006038ce5000620aaa74001c080001f08001bb1a75350050080007f080030109964d007208023a70f3550805aaef73c01fc080302901f62c859c08002bd12a2a4804208029f30006c880120b693c000a08000c708000e50fd3b1001a4cf0fc006a0821d85000cd8801408021dd01b98080d008004930034e08012080f9a3002c4c8002176d68000a09975c900000c803208834000306e28a000300850dfb00008080280b0970004208000674ea65c801e7be1f00054080006511f8f8800c0a8b1000200d02100016020784001208047ed005160802a08008ad04df348038089d8c004870013c007008056330123248074080857b0099d4801608000e908b698808c0803f5f0032c0803a080058f0d2474802c,
  0x800065097e0080140802467000b68800a08000ad016a94803c184584001e0803bd7050190803208008232bdf2c802808168d100012c809e08019a30011e0814e080060d0043ec81284768040330080049d01a2b4819008000611e714c801a656f80001e08235f900008c8004089fb8d0000cc807e080013d027240800208136f10008ec808201ab98000606d9bc00c8083363700004c809a080f017000eb8800813b578007008027e300f8b8804404e4d001120800a7b04ad84807805b7c4001208009770176588006308e74005490b5d400120800c5b3c23a0802a07f7f400023f6478009a03ea840056085a0d90001e880e202699400260802cef0004e88090080b26900029881e6080202d09edac820a0800aa917fa9884fe0b8fd7d000004800a1b16c800322f188400100847fff00020480440800089025d9c8012080d9390006b880700806187001f08800c080044f0151e0806e2a5374002e,
  0xada280024085ea630000b0802a208244003008022910068448052080007f1dc658815c0853ce3000060832a081c43900027c827c020244002c0c1b145000004808e0ffd200020039020003a1b0ef401380812b6900090c808c2778f4003c08001850800347028d8d006a08008cb0ba558800206c7dc00167965d800021ba30400061c57780028522a380062080f7730001ac80180805e85026d34800c08070750017a4807e41a64000e40531c80574159930017c1fa1c80010080032b077268800201a49400d00800bb7762ec4803c0808af50070bc804408009eb274fc480343a230c0002080378d002c68800c08077ad00caf08010080092f004830806c08004cd007e7880201ed13800180803607018908801c103ef000bc39933800180800419158c08801e7affa400062312c0001c080147113a9588042080025708003290253bd00264040c8001c,
  0x18acdc003408007db004a94804a08085a3000f08802a1de96c007c5596bc0026083a4a700007080d0080da29002c10803c0801381002508800c0c48c00042044e14001408008db04ae548060616ce400061adad8003608065f30013ac8102107ca8021418ecd0005a1ba95c05ae064ae000100c4f80004a492b240006082261b0002e08006080ea6d00314c801c6828fc000c08004ff06cd2c800c08001bb00a07480620878b21000118805808001752608f88042080132d04b9cc8030080170f11c10c808491b804008626b700000a01c77c005c08001eb0fd6c4805a08006073c3e8080040800115080037302aa6900260800b03001844809c080e02700014c808e0805e3900b56880e00cec6800be0802063004bcc801e082f6170000608008036130003a080084110e12c80140199c4002a67c16000100856cb30000c0803c0800d8703a2a88006ac54ec0062,
  0x9765a800c80800f29025a0880be9d8ce401100803f67003a7c801204f4480018166cb8003a081103b00054c805c080006714bec481b60805e07000b30806a77ec74037208001c90800209009499012008000d308002d701ca89000c08170d5000780802a01a4cc0020272804001c02b56c0014c3a17400280801bf700b7b480080913c930000148018080cbc009c0800b9b039e5480340a34dcf00000c80e4080cd3f0005dc81c40c1fc4001205b2e800345dee80010a04af440004037e6c002408023c50018b480600801c3d00578480b021058400a80337240006080006d9af8e08028080092300b3d080741b12c8001809093b500003881080800d6900c15883c6080045d3294a4802e08000250918c08066157164002a08008152b2f60807e08000671391c4815c08021f503180c80d2080a74500067881be407e5400580800905020d24806e11cfc0001e,
]

theorem S0 : RSFrame.seg 52065370000000 52065370997464 0x410400000110500114000114100000414410014410104104004104110005115005144001545004004144510144501445050510005104454114551544505440050510545514414114550105504451104500104515115144144545155411155551555515545555105545555555145155555554555555545545455555555155545555145154555145155155505155554155515555545145515515555555155145545145555545555555555554555545555515554545555555555545545545555555555555555545145551544555555554115555555555155555555555155555555545515555555551555554555555555545155555544555555555555555555555545555555115545555545155545155155555555555545555555555555555555555555555545555545555555445555555555555554545155555555545555515555155555515555555555555555555555155555555555555555555555515555555555555555555555555555555555555545555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065369991808 0x0 D0 7545 = true := by decide +kernel

theorem F : RSFrame.finOK 52065370000000 52065371000000 52065370997464 0x410400000110500114000114100000414410014410104104004104110005115005144001545004004144510144501445050510005104454114551544505440050510545514414114550105504451104500104515115144144545155411155551555515545555105545555555145155555554555555545545455555555155545555145154555145155155505155554155515555545145515515555555155145545145555545555555555554555545555515554545555555555545545545555555555555555545145551544555555554115555555555155555555555155555555545515555555551555554555555555545155555544555555555555555555555545555555115545555545155545155155555555555545555555555555555555555555555545555545555555445555555555555554545155555555545555515555155555515555555555555555555555155555555555555555555555515555555555555555555555555555555555555545555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065370 * 1000000 ≤ n → n < 52065371 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065370000000 52065369991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065370 <= b) (hhi : b < 52065371) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065370 52065371 RSData.cov b hb hlo hhi
