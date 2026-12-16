-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999949
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:31:42.926175+00:00
-- url     : https://prove2.me/submissions/5befdca4-8f94-414a-8237-817dd49c1c58

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999949. Every even n in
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
  0x8002ef3d18a0801211ff5c0006080050363f31080401e8af0002408003fb011e3880304b613800060802dd300762c800208005d100e7688022027774002c3e2fb400c00864981000064807c083386900024c80bc4415b400b208020ab025e18801e0802acd007a948008080151f0027ac802804e8dc003808033eb001034801c0805d13002c0480f80801e2b00170c8130080b587002cac81bc0808ff900027c8536080008b1e6890802a913c24006c083e4cb0000d480060800b9900f428802208011394abac48002080133700121080940815aeb000468803e08009a901e29c8004997134004845da94000e0a9388004c080002508000c72c7ea10014064ca80036082306b00040c8010080606b000d5c801e0807b5f005370802608030fb0264648028080349700126c80c8080038b04f7bc8018080b8130001e4803ad22760003c0802bbd05b7e8804408005a7009fe080520800d790a2ef48002198b98002808114bb0008889558,
  0xc5df4009aa83198001eb218140036080078b13fe00807808002ef073350801208003fb004e0c8062080f8ab0000e8808253294400060803ebf000b888060ce8218003c221820006c08006bb158b38802008007cd014708800a08010e746689c804a080cae50033a0800408000d301297884bc0800e9b001860835a0800b3f02d354803804c35400286c1a640038111f340058028d04000e06265000302000005675cd0c01208014e30012ec807c080040f6a1f7c801a0837d0b0000408024081c265001828805a39328c002e080166d09f58880022fdc5c0064080109d00d17c8044214ea4001e397bc80028172ed800320800049080010d04bcbd00160800419004758802a080115f0053c4803208003f5c0944080401c02c0003208000df08001c90feb35023e052860004291e68400060c17d00056054484017405cb9403a0185754002008f5e4004e,
  0x800191012dc8803669eff4004209f45f1000018818e08004a302b9cc8046080c5ef00045080c608034370056f4810208001611a8200808408055d90026e8803011d738007a08085fd001acc81f60d33f801b8080f709005f08800c34df90000a08011a500c2dc801408005ab00473c80b4096b8400f008018b30150bc8024089543d00010480a00801639000fb4803008009f7015abc808c0803413001c4c803c080036d0470bc80d87a04c4004e080017f016928803a34d334011a902dc0008a080020902ab348096080002f180600808a2e371c0006087a52700006080080b75f000f00800b9b026d7080521bd55400140da63c009008006490027a4802ab5333004aa080151118afac804608007c303f270808601b24400de0800d55013948800a08252b9000924808607a5d800120813627000164801c1a412c00141882c4007808098c900026c802208010a50c4dd0801a08d43c0090,
  0x38031c003208007d35c6c68809604472c000c222a04001c0803ae501e324809c08291a10000fc8102080094f02c400806605de4c002608020a1006a78806c080013d46d1b08054080a5a900cab88010080d559007c3880fe1849cc0018080277f05c0ec80ac08856a300012c803202a620000c08297e5000298800c0805029023210801c08b681b0000188066061e24010a08000892999d884b408088430018f080260802ba502a2cc804249bfa0000409a00e900001880e4080048133ced080260d9a8c00181999e4008408069b30007dc80220800971735b88805a080074509f7ec802c0b1fdc001e0800119011f0080420db454004002760c000c06855c003607a2f800060800c83086f7c80300801fb5009264808c06e86c0010068334000e080063d0fde68804c08040430091e080b408369bf0001088084080016708001f7108e7100260800e6b209404807c3aef3c0008123824009a,
  0x8014710011b880560806c6700157c81ba0800ffd001cc8802a01f7c4003c0800e87020cac8018080014ba3cb8480c804066c00280802c17005f04812c0413f401260800815007b1880140800419003fa083ac08001bb0156d8804808032b30229388044664930004801fe2000300820851000100800c47b02800240307a0001c3fdc0800322ec42c00042a4c1400140802ccf09532c802e01fa28002a08004d500792c806ea44ef800480b5dc8006650223400120814053001e6882b21ec674001e06f7a8006a2eeda4000c080007f04e00c80120802f050013688054082249b000390807856f8800042080933b00107480b4994944000c0805dd300099c80a805b80c028e7cf35002423ac38400163e1ea0000205f644009a097223d000018800e0800eb702625480060800a972cd400808860cab0000e08004490070fc80dc,
  0x800a6f023eb080120800ec300d5b48042083573d0000d8806208012230179b480ac080149900b4fc80060a35c00002080138b01de3c8060080089f00acdc802a08000bf02fd2880ea62c6b400300bbc795000004804c0802cdb000fe480327c1458000a0c0eac00020801c8b00c3a0800a03159c001208007130566e8800eabc974003c3e35ac006a080489b0342c080380800ceb011870801c3005880030089c3cd0000788090a6b07800500d3268004e0b04040088022f5c005608013eb0011e0824008000b30df660848c7aa5480024080118301d240804008013f3124740801e0806f4d01d6c48006082d8fb000078801e0800e09009bdc80020bd9f8004ed058a40022080004710d4d8801a0803b21000604801c080ac5b00bb5c803608025010030008006080007f08002831df6f50024058be400060aafa0001e080005908000c503a3a5000e310208005a0800955066ba4803608256e1000e988100,
  0x5f610006208004a900332c80a008003d10576fc8252080c4b700085882b24c00d4005408045af00bd548066081b0b30002d08026080123700112c80180841615000194801c08010a3050ba4806c0359f4006e08038710003f88078136c4800e22bf5b40038073a14002a028d30002e02dbdc00180800fd9004f14801427dc6c0042063c58007808477e900009880f6080031308006a100700d0040074bd40140152aec006408059b30006fc8054059a6c0002080474b0018b8801e08003f51dfec4806003a9e4009608002e3114f4080700802a89000a20806608010930bff9480567d93a800a251695c003015886c00280800727006aa4804a3a60a00202080741b00207c80c0080e8e500030c803207dca80030052ef8002a0801cf30323fc805e08006f730ed18806c0800e4b015ed0847a0806241023f3480420800a9700e41880560809535006d4c80360800cf700d5a08088,
  0x8128e3000380805e083bec007a256130003c0808759000218804c1bd8c00086080163d02e1ec8244044f4c008a080062f3bea8882d002b5d800f80805e0700138880be0931e3900003c802010b19c000620adc000220899f55000084800808b86ab000014802a229a3800460800a9f016f74807a5c53e8007808001df9b540880241719200048048050007e15823c002805d9fc005661989800186ceb88003408000ef027240800e08152330010fc80103835ec00840809d55000504813803e574053c080ea85000cac80221cb5d0004a08d4fc001e080115904570080600800aab0031c080ac080029500994880140800ae7182540803a0805a7700059480182510dc005c0800757931e748018164e94000410000294764fc809c640a34010e14be480020038ab8003a080790700b5448020083a08b000064804608000bf7079e88084,
  0x420d6800b0021898000a080018500939c80cc055e0c008a03676802661ddacc025608026c9000d8081a60ad7940004080006b049164801a080036d6e7ec8806008007cf1bf328801c080011bcd9800801e0833bdd000054803e08021e900dc2880460801a2d0009248044083bb0d00004c81da0823461000080803408110c3001908803008004450383e8800805d0e80004501c60008a0800fb33ce97c801e39fff000488abac0000e0cb1edd000004800a08016b5258b7080180806d270107a080300f4b00004808001af01881080eca7b5c8031008032f9001e4880c608082c7000744802a735678003e0222bc000669569000d608007791b660c8158050704006008023ad03b17c80d65dee08007401bc20013c08000e3442cf8800c135870000c1b8928003819bf68003004d04800420803b81003f7c8006080071302f4b88016085bf6f0002348056,
  0x2ef5c016e0801a89021918815802d218000a1eaaf40020080d709000a6480480743cc0034080015d67959c80600809cbf008d54800ec83080004c08008c3002328801e0800101a4f8bc80ea1b8f5800e608008e91113ec806a07c12801102fc0a8000c1e830001f006126001b20800dbd0b43f48030042c6400480dcde4004e080792b002a10803a0800425089814802a6cca98008a080002b1ef7bc805c1d1ea4008804136400547e894c003c59f46c00261050e000780800655003e3080a24e995c01420801c3d01c7b8821223615c00ea096a6b30000108160080065306f27080628be454004236a4f80004292620004a07b40c000a0800d87053b68800c401a60008007e620001c0323e8008c18353000040800d0f004a58806803d4480010080745d000228802c032c0000f4,
  0x80368b000a18802e0800115057594805008004bd00b41480ac080ad5f0001bc837a754a80017a1eac94001e08078dd0005f0800a5bf6bc003c0fc42c002c087e85900004c8006080048100a960801208008cb004c3c80280801981084c84800e08074b90004308060080946700e350815a080022302e71c801a0805d170006b8816cabec7000961b7aac000e08000b526777880ac0800dbd59f1f0801e02db04000c084a6a7000234801e0800dab0019e0800623a7140068081d5630000ec801e137a38033408000ad01872080ce083cb8f0000a4818a1282b0010423a308000c5c4cb0000ac2da8c006c08004bd02403c800808001b1064154805e0800fa1029f58801a085ac8b000244802a20f3b001b6080011508002cf0a03850036080227f0565d8801004a9e8004e0800eb904c92c8024080dfc300243c8044236b24001e01c0d001427ab9ec00784fda0c02c0080048b00e9748064,
  0x80007f080021d071e590028746418008430960000021d8ce40022080566b00be688002094f8a9000014802208000e39d6b308030084d4d900003080380808a79003260800a91b594000c0396fc007807fcec00140670fc00de080121f0036a080ee01d2a4003c4a1a8c00c808000c107cf4c805ac061d8001c0800a3d0c04b0800e0804dc9000ac480f601f58800242e4680002409ee58000c06e62000be08000a302229c821c0800c910f0d448186080020b076aa0818e5bdaec00f43a4de400260fd45000165992440090057e4c00662b1448000e08018a7001cc4803c1a12440006080120d129ff88048208ef8001e08014331542648006035080002808007ed0c5e5080980800a81081b00800408028ed0360188140021da8005a08000d31448b480180800eef0012bc8034080387100fa8c805001b56c001c092847900000c8146,
  0x25fdd00090321330003e0800e3b4bacb4807c08011d700717c801808003cb00b76c806608007d30022e08014286df8013c0800047080011ba008c1409808000650342d0806c0868a13000028802a56f83400280801ad700c4d4804e043698006c023ee00066080a8c700029480307e8ff400720fc4b000021a5b0400d00800f0d5b512c824202e10801da0800f4d00c4c480ea2c82e000480846021000050803a080041900df7480020860ec5000028800a0873b5300003c8012080166d2b8d20801e08002ab0e4b648002080063d0d1ce08058080040f057570800671c2ec007e08023e30d153880f2094622d00003481aa08008f900919080100800097d0aeb081509f867000620221e400b808217d900033c8020080082303dafc8046399930001201a28c0006100000b75b400805c363b4800300806f3d001b38809c0800053080017f0f8e11001c08002d708006530076f9038601aecc037608002830241808014,
  0x800b15003de080800800329016fa084d80800dd30e2dd080c8080017504aa20809c297878005e08007bb00fcfc807a080562f000b6880460800eb70a4de480140557e40028080166903672c801e081ae310007f8800e03c134001208001cf00c578802e08008e10a6314801e084e1f90000608038080172706d490802e3a427400320b171000300a4cf000345791f8003608013eb105c9c8038062534004608001c1014a00801808037f30005108014080bb270009f8806a69a17c000e0491980078071a0803b4080025f025ba083901a54c0012c081a0e1000d88801008035d50143e88014080636d01a0e08016063e1c00c00800aab1cb15c8008955f84001cb24c4c00260810639000a60802e0800b6f003b34803c08030fd001d34801e0825300074080221b0dcd988034895e000002080655f0007f48006080653900037080ca08004cd00795c804207c24800981a5658001c,
  0x805b0f001790814408c798033411b0e0001a0806e7b008ecc8106117ba0026008d0b73000020800a0803f5f00069c803c08034c90180cc800e021a780012091b1ad000014809408211bd000084800e4d987000520800773128304801ea46c10001418e3d8000408013073b64008006ceb4c400900800a99053394808c080884300023c80060804eb30003d0802803ed60000e080008322cf1c801008013490063b4836608005510082f8817c626860001808885000280801e170085e0801a08239110001c48454080ac9d0016a480602b2bc40006084d617000138801808017ff0277f8801a080dfb700257c802208032f3000db08014024bd80010092028002c080160f074c90805a10184c000c01a644000a080023308003130089d100140800593002b48800c1a0470002a080ac0900389c802208079cf0029e880062485a400cc028464004a08000491a08008070080003508002cf0acc210240,
  0x81c58b000bb4800608057ef001f7880160800c890ee67480140f54c4000a08114eb000780800e0e9344001014dd2c003e11597800780ad3d8000c08140f300094081e408000e308002ab03d1e9000e72d66c002a08009710b5678806c080013302c4b080245d43e80042080076d0055cc805a08006fb0025f08018080142f002600808408000350cd528808e08008ad002214804e080003d080006b060cc100440802d61003b78813c08000df080051b01f141008a14d5f4004e6ef370002a0800a2106ea848014946c3c041208047890021f0801e6aaa6c00ba0805ed90003c082661ce08c0006092f18005206bfc400b012a834005208003fd00f3c08014025af800160802bf300096c80480801df9008fdc8008080051100a714803c080e537000ed4800608043250023088042081f7c00580803a2705f0f48020380a8c00226829b00036080033d0e3f4c80d20800593307f8080022f3fd40036,
  0xbdce8002e080713301b78c803613b720000c0811f050009d8800c045e10003c080326b00ae18801207eb1c005008233710001f4809a11478000240800d130155b88014cff850000a0805707000b04804a46c07800460f54cc0012083a0c30005b88006080159b003aec871c0223ac00360800a75004ce8801cb07cf0006622c8fc001e12b4d80038112a1800e8080dff3002b988012080c8110002f4802ab8227000020a08a40010080746b0004bc8072855768002408005b3167f40806008033cb00c6008044d35d18003c2f1d00003082dde00012a2c52c00240802429005ecc80282de94c006e08007cf002e28804208000e94027ac813e08030ef00c08880a26cc1f400041f4db403f80800fd300ca6c803a081963d000498803e0244dc0076087de75000030805c079c48002808168cb000258806c156f90000e,
  0x8034d3008618803408006112580008026072acc0070080044501287c806c0800833575b44807a080135715ff68825c080775900237081aa04bdd4004429cccc00541a14dc00a6023880023c0800133039148822008026dd001db8801202b77c001e08028bd009e58803e08113ad0002d4800a08005fb342468800608052150006cc800e083db3b0002b0801c080025904b318800808099af000208801608009f7392814805611101000427c3f7c001e33091000220800199008c4c801a275b18001c56b860000202d394004e080462700038080c6081565900152c80520801df50d72b080ce080087109ef54802a02dbe0019246960400ac080cd3d003edc810e042d0802840800eed0e5cc083060ac82c0010080435701725c8014080007f17a1ac800604a26000760801ec10060b4802008021e9070f34801e0800d030016e8803a080051b0270548030bf3574004a9541f00054,
  0x53a18003e081000f0001e48004576234002408008150b71a4800608166af00186080500800a630049c080580808bd5000330800e66cb740064296f7c00326079e8005a0801bd9000f9480a2032cb0000608001b1b6bda481740295fc004e0238c001800801f910287c0800a08039dd0132b4808004ad2c00163c5700003002e7a0000208025810045a4800a09dae29000018802c080099b04f690804808009c76fbda080a808b610009a0725ac04944e681401d2389cd0003608006d300e634802c1eee54003c0c81793000004802e5779380042056cac002a08034690011a08056a005bc004008008e105db64802a080260f0019e0804208000970439a480c8062ffc005a08011a1018cb8802a951a94004c064494003e08047e1014b9080120801e0b01e31c801e08005d5013c7080700804b3b0195f08032080118100535c8004080008b05367c800e,
  0x265e000140800a971197f880e4080259d005230801203284c002e0664b00044034fd800120800053080006b2bca3d002808093a700396c800c0818b990000e4804408ffda3000014803408b74c0008255c4c0004080b4650002c480240800cf7004a4c803c080025712f17480480800359042e9481a40b5ee4008a0800d3f323958809077f838037a08050b700032c805e09b6cad000018802a0801b3b004f74803e080175d059ea880460c6b040012699ee800866780dc004208029bf0013d8800408002dd0cd680803c08001a50464b8800e2ca62c0028080043f00bd6c800ccc71940026083ee8700009880a208007eb009394801e08006fb00e998803c0800bc304024083ca0801acf05463c80140415b4000c08004431fe3c4806a0802b3f0047588054080002f13bf30802a0d2204004e5ffd00018806dff000220a494db00000c801a023ba80136080187d005e148092171b7801d8,
  0x22c90007c1ad4f800a469fb3000100806a7b00b370805a080013902175c807e04db200044494f78030606c9f4007ebadcd0002a08d8ec003c0409fc0004125b1400360f46b0003e080892d003e6c800a14b680000e08036530057d480b808000c101ae44802c08005cb019f24801008005c900cc0c81aa080042d0102a8800606ec94007208be0490000188006093e40100003c80025800d80012080211300427c802208867850000c08074080d7d100011880180c5a2802760800595002d4c80dc2d68f40060080031d1130dc80145995fc00400794ac001808000490b0634823c05164400820800301a5fe1080e008000e9093c50808808014a1001c20800208020110880ac801e646a200010080a7930009c0802a08001b105e86c8014096bf65000014808ecc451800b6080033500cac481801e09a404b6021290001c402c18003c,
  0x8121b700100880a808029e9003318809808003f12aa9e8806a05b1640002080563903115080284ba6e00062093ed4006a0e90b800262f857c0028a14aec001492149c006c066bd4001806931c002208001cd08001df007b79010408013872e69f0833001d6b0028e443efc02be0801a4d086308800a2c3184004e080298f006e88801808026ef00d9388048080384b00fa68800e08112b1001534802408379130002a48046080ca7f000798801e0802ecd00edb480360802f6f03a3b0802408003fd02b338802459f6a0001419e3580076080010700f804803c0835bf700078c800c7e0504001209548a1000018802c08221ef000080801008470e1000060800e14cad40052080023b010aa080320861e65000094800608051c10009b080b20804289021e6481620808b0d005478823008238690000b88010075228002405ed40000e08bbad700001c800c0801da701a91480cc3b957c0042,
  0x46a568004408054f7005e1080901c6f3000101419f000082ec820002213b71400300808023012a5c8008080016f00f134804015ee8c001411e35402f4c0112c047a4f911801c208840eb000044816210b520001008002ef0228c080242ce9f8000815df5800347b6600001e08000e92c685c800e0dde580010080076100a0c8800c080dc49004d1080200c223000041de758001808f5aa1000018803c082c0930001808014080050919f928802808028d5070218801233da4c00663fad58005c089afeb00002080221a2a7c00480ec16c00300b89ec005c080c36500035c80340800595004ddc817a0803c3502488885b27557fc005466792c00300800a490102fc800828d21c000c08001f74d30148040a4bd6400120725a00038074d700034080ebfd000528803e19a9b400660803703000440801c,
  0x8513190000b08076899964002644a518001608013192a795c800c0a44b7900000c80240ec01c000e0801b731cb5f0801c081de79000bb8813808002ef1bc378803242bcd401ba04089002ba04de24008a08000a308007510167d900c6084e2270000a4814408a8f1700009480c65acf08001626b1c4003805deb4011a6c4b98000403d7d0001201da0c005a0802ab903e478801208026c303dbe4803625e1c800143337c0002e0802197001be48048080024b00dd1c8060080041b7379c480de080a7bf0018d8811c0801079001f6080a8080094d00ec508012080033574b094801601c380001e08002cf05a39c80020800fa10011c0801c30d5d8001a0800f070018dc81365c76a800b4b12d0004144f12c801ec080179f04f50080146ea448002801f638000e08035710025c4800c08002f508003d70085fd000a3ed3c0001808035330006f0801a02317c0052,
  0xa39b600008080c83f0005908030232670001e7f405400a2080148d005c5080820829087000abc82720275c802f8080042d08e518800c08008cb0b298080440800d2d3a37388018213b78009c510eb0003c0a0e68008208200e100009c802a0800281005dc0803c085310d00016880c8081267d003598800a08001150e26bc80260f04e8000a040e6c00020c6ac0002203284400aa0831223000698800602132c004808072b30002ec819c022fd400140800c410028c4817208039bb00dff8803c19941000a8080a0003a8080007f024e7080021102c4000aa8bbc80014059bf000544b161800a60800bc30d8dec802c082aeed0000a4802408eb50100001480123571480048080029504620880640800b6517aa20805c080769f000868803a08003ad399b94802c06e75c006c080c731008894806a89a1b0016a01b01c00a0d5ca1400b6,
  0x515ef80012080028d02dc6c8008080d0cd000814803c0806265009c4c807003b9340002d95fe80042842bc40084025cc4004e213be0017e0802ccb00bbbc819a197b70003602d9ac013c08005cf0067d480aa1bde8800040800071033390800e8bde24011221d5f0015e261194020e01a9b800540730b00014080067f006278803a1076c4000e90eb58002809b4a80008082ad010004a880344af6d0000808000670800175226c61004c081546d0019688042080442902b98c837a080326b008d70803c080160f002b7880460800d0f27159c80540816baf00011480f21a48c000a008000c53651008192080673f013674801a0ce138003c08004ff0041b0800c0800cf7005c08803c08012412117e0809a0803fe902631c8054081034f003954801808013df00b28c80980800cbb2d01e48010080080f7e840c801e08010bb000d98802608000ad048434802a0803941005ac88004,
  0x208714007c1bd0ec0024080e90f0002dc80380804513004474801c08856f3000024801e068c70007a01dd740018080007103331480d60801da511cdc080081ce2b0005803d080000c811398004a080350900aacc80423139900052083d33900006c80925c5778026408002f52e7840808208002e3422d54801208003b300a428805c082496500046080300801567004780802e909f24005a07cb90001202e70400da0806d2700bf68806c0859381000040818c029938005e032c6400f257fb9800b2024684005c08017e90029a4800a080076d34f2d880300486180014080107326cb3080700800295009ab08012694464007410e9a4002872033c02e20802735024570811a14ed3401220801327016bb880400841e810000d8803e08005ad0e79648012023af8003408006fd02b8908008085a3950000408078039b900070080644f000690800c,
  0xf29e00018082422d0000b080100800923080610803008004191e0d5080784bf600008c08000d308001510811a9032405caa00132774f04000a2cda68009c08785f3000030800e0812ca30012f4800a080a4d500c540806602439c001e0800133014a7880e609244e900001480f008225310003ac801c080bdcd00017480b6080fd850006b880e408014e30051a0801e08007f73a877c80220801a0312cde0803c080037101b078801e0801b2f0203f480604e1e3c000c080004fb01bac8012080024b1507b08054152dd800080e9368004008000fb080021d01180900540803eff0085b0800c2145a8001e34029c00b4080099b6291fc81945af2fc003a21da88001a08011ef03ba14807c081230d0003e482e40b068c014206474000300598e0002401ada8001e0800d7902ce7480321d7368000c0800bb9650fe08070080011511778080560800d4f0130e481380804997001144813008008cb0037a48068,
  0x8011630fdd10807e2363640074080010708003b3029f2d0078a358cc00ee0f156000180800925003c30803c0800be905b038807402dc700220083e831000090818c08123df001368828e33a9740060255dd400360802c2f004ef08038080f7ff005d40808e30f17400680836d01000314802208017e9006870802c91bc08001c40650000260801b7f00be24808810f53c001408028ed03fed4801209a29800600323780004107d300062227194006c08018df001f9c8036080478301db8880063227d40006080030102447080240800cbb0ec3d8801c080630d018990801e07c6d400b00800cc700315480363d2068001e0856fed00016c805408000c701b8e4801208871c90000a0801c163f380060080004f08e8a8819406f740004c9c79c8015e3bc714001c08051c10047c4802a0800a7f01c9e0804a0800ce302191480d608009d90017a08044987e98003c,
  0x8008e9307f7880b208234400e00805a3b0004b481a4080074b0053e4810207bae8000a0800cf1005ab4808a08185e1000540803c0801ca50008b8800c0800f5b0109508026d54744004808001af08f1c48156080f8470041a88042080273500212c801e080040f02d908805e08017e1001014801202ff58006c08557b9000150801801b6000048a70f10000608001fd239ed4808a080166f0076508020080009d020d50805a0807aa50001f480ee080015b031f80842808005cf21a5b080241b4b98026e107a840012080134500de4880a208000e508001c1015fcd005c0ac474004e1c70f00004400398004408188ab0001c080340802d4300c1f880960806a3d01c6a480140803805005cd4802e080035900d09880024325cc0024041bb400b40b85e43000004803c36b24c00061d3b30001c1094580006582d14002008000b520768c801623a0c000380c0370007ea197740022,
  0x8082f10027d880e405cdc0000e080009702c9e4802a0241f00004048f18016408009430c2e0081549e8b1801988b80d800080800b2d648a4880541a953000240419d8002a2837fc006c08243e900008c800ca1eb4c001e190a08001c080008b341d90802a04911c005008004630045448066081410000625cd4400901bad5c005e482f28003c08066e30033f08182ac800401440df15c00e8080cee70004ec80440b221c0016080115900a8c080b6038e0c00520219f00078080329f057fc0801401d828007c08001a5051960800c08013df026c288062be96fc0010099e12100000c808c0800bb90033d481260801c13019840810836175001a219a58c000c0dd7540008080b17f00035c802a080207700071080160806f9d000414800608111470008e8807208018e50deb64804208014330c30f0807a029f6c0102,
  0x50584000608000a308000c503511100460800761004434800e02be280088080079d0e5c6880080247a8004c3000003869290c0061ff02c004e08273c5000c488020084f27f0002a880c601f9c4002205ca4800420804c930005c480842ea70c00020a7a88005a07f2bc00241dbc9c002a0801387079e288028985a5800bc6beb70000a0f2d54000c080025744279480860959380132080010701c4bc81c206e41001f650c82c005a08007bb00d77080923ced8c03b80800a7b2e4154801e080580f00d980800e01d564000a2183d0002c0803383003a888004080064d0800737002e510020080013d00d4508012025eec004203654800180811fcf0005d88058080007f080069d0435a9000e0c1204004e08052970003d080100a9f500018080067f2975a080420800af30a938c82580fd37401ce0800577003750805c05009800467592040102,
  0x8024cd01ed70804e080b9990011748006082b6fd0006f8800608009710703dc809a5566680026302d64002e080003b19674080320a405c001e0802275000c2080be496a04000226d5e0006602f884003c0d5874004208150fd00060880360f3ff4003404d4b40042050280003c08001bba5aa2880360803ea1001b9c80801a0d94000c1a20c4003a080349d003090801a0807a1500040480540835b0700037c80161504380050033f98016608d7beb000024804e1c6b00001e08000fb9e9cc4800c03bcc4002a3a0008010a082bbc70001f481c6080015d080018d015eb905600800083163ac880283877c8000808016250044d880be02037c002a1b08280020086cdaf000148800c0805c29000530800449567800061f11e400560800089080009704e9d1002a10cf9400280803209001d7c800608000670dce00801e061ca4000c082780f0007bc8068,
  0x80b0b10004f8805a080d979002b14804493f6ac00c06c6ff4000c0803a510606d48030027cdc0064bd4e0c035c0815bfb00179c804e754108000a7d58fc002c080023b080052700657500580805d6500165c803e774220001e0800923178304801806f37c004c0803a670527dc80620800e9b03f8d88294099550015c0802ed3005488810e08006d39a202c805a0297980016080161b0c882c802a176b3800180802ecd008748800c0ab720000e08007790042d4801eaeffe8001808015d7002ca880ac0800515006540808a02e1f40020539ecc001e019ff0009a080586d003a448024080141b10872c80129d0fb001aa080036d66e66482100808a2300fad480d808006fb0093b480480803463000b7c81d4056e740306112cf80026404e1c004e08003475b55c0801011a720002638ba1400a24a881000240810d27000118802a100003561e8b48012,
  0x189978000e1fcfe40280cc65c401a008036bb0052fc80be0800e213b54a080260c66d4002803222c007e82a268000e4f68ec0078080c289001bc480de080036d009ac082b8080010d02251080288cb68000120801e250013d4802408678d3000024803808005d5003bec801c08039b300176480420800fe900d6f88026c5d7dc0012080158f01ae28801208007db001d8480720801c8b00b1b0803c08054130045b88052087172f00005480120800e95039bd0808a08004c14cbabc801e450420000c03283800320801f7b00146c803c0800dc906637c80b208016c300430882940802851006720812eb7c9a400303935b4002a08028f7088ff08028a3ec00001208000df08000e9039ef5002a1a5998000204670c004208007bb018b0080a00803c290047408396082ee2f0007d4801a16e1a00046083d6630002c48012080303b001650803c080139f071268800808001b1b5ec088048080735b0149a88028,
  0x80a9c100054c80382b0dbc0304080006102e914c2b44eb9ec0012496358000c08155d7001480810c0802dd30416b8803c080008908000c73a1b5101e85be56000880295b0005444fcb800321920dc0004025704000609549000180802add00a440800808019b102dd7080160802a4f002cf4801e0277c80020080131901b51880580faf68004204e39c007a08002e3078320804e080ece900055480242ad6fc03a2c062680240081006f003868819816932800de08000d303cc9480de080051508007510037310024167188003408006170041a0805a08b41e700003c802a0858d7d00004880060805a1100036c800e1d7070001008001b7010fb0804808000e5080023b02490100024a77cc001c08820c001e08086390056b8800c080394100063080067154f400240816c45000fcc80080bd4ac7000004800c0e24cc002e0800eed4cdda8800c347e800006080029302f8a4807e,
  0x1aeb48006808000490913b8804c0477f00002081990d0002bc80960807b9b001900801e031204004608001eb22df58810e0808a5b00056480663bcc10000808113bd0008c080220801faf0c648c80260801a350017f0803c080422f001d08805808004e1029bf880b6144d34000608fcee3000010801808002ef014da0800c081b6470005a8801208051f501405c802891cbcc00080802b4f00d0ac805208003ad0e3220802a11dc24009608144e90002a08026085c0e300019c804208036ad00b2d0804202dd54015008018a703640c841e080321d0005108288086ca00012081721b0004ec80540806c97000d74802c0800209014f84807c08014a10014ac807a06fbb0004c08008a5009678801858d148000e01d2ac00480801e8f003ee4800a0806c5f011f58801e04ae5c002a415308000602514c002a080028d080033b00d27900020a325c002a080163d006a0080540563f800540805fa1000670800a,
  0x3912400a822688c040c0b0d3c003608057d300148880c0a6ced800d808000c702ccb8800808f303500003880280807c1b0002b8800c08008e901fa40804a08dd71700001c80540802b3f001a5c802a0800bfb44a89080461b482400a4082df1d00009480240800dff20cca480161459c8000c08002ef103b30802c0800dc7190508805a080028d08003a100909500242a9b540006094b10001e0800a3902795c8012082529500029080642b303802d28fa76400f4080085d01edec806e0801a2d0045e0807808055630073d08022080090702039480140800b7b045c1c806a08001255d6270808608008c31ef5e4823a1000017b9e6d081000800853007bf0804e0800119cc087c80620801e6d000b90801e08026f501ff54801c8ff16c00140800bf5001664800a08002a10089a0800c080018d025878c0020800355009cc4803a08116a10000f0804808067270003008050080058f039e208058019f50002a08003f5376d3482d0080d16b0039cc8312,
  0x412a800461c4f9400320337e800160808ec700b364808001cad4006c531d54009a080009d147600804e10000530ee584802a051390007a14821c005e0800305005760801e2a96fc001e02da68001801f1b800780801cb70a789880500800f951523a8830c08023c502d0b083960217b4005a08c41450000508018081c2dd000100804c0806e77001608803608023ad000864803c080006d09b6dc80062e60f800120800ddb043794810a01c9c0002e080139d01e0b4800c08017230dc74c8012080119b01501880120aa2ec00541629e4000c0e394c0032080015d123160809a055614004808001b708003e501395d00668b9d1000800801fb503809080220800b1100719480140803cd100370c80400800409007764803c0268d400540829e330001d480749a837c002e080076d01e1808018080b32d0070b080320800065187a6c80ba0800b6500a808800a021a740014,
  0x80228700e1f8803608004cf336734802408005e70d5adc804208f5d8b000020803a2a9eac004408114c500481c803a0fd71000c0155a9003d208007c90e29bc8098082772100017c801208e6b8005259d51c00320800fa1057df0800a08009c70017ac800e0803d6f0037c0801c08036bb000588806c0800bc303309081100804c0d000c7080de0acd2400a80b939c00a8080004f08000830d13450004094c84f00002480321ca608001e08016d9018374802e0a947000320800acf9d2d6c80d2083464b000118801c08000fb080010f29ca31001808003fb0324c0800801c390006c02a6c8007c0801345062be0805a08001c108003b3009b7d005608000a30800185225501013001d46000b00802a73003140802417b10804d80b64d800920800f070026fc803008017e90035e48034080013d0194c4801208040db00f1f8802008011d700a2f880300801025005468805211ef2c0080218c14002a080146f03caa0803407a8080008,
  0x803e57002ae8806a080a1b7000174801e75526801aa136b54033208231350008008004081000f000498808c85afe000060825a6300043480160800151080023b011059001e08911cb00003c80441c001c002208032630029a0802a0b3cdc001410738400300832e0700097c8142080020b25d1c0808c08a1e09000098809607d8e40010080018521152481080806be100039c80a8080005908000716c725500aa14e1f8020e19fc2c004a0802597003608801c51b940002008003df00da00816e10747c01aa7c967000065a44840052a219e0003210fb4c002e52dca000140814f57001bb880840810ba9001bd0807008011c3372870802a0285cc004eb771a000300802e1f03930080780802e0d0a677082c008011a500ac10806a08000fb0e1384806802d86c009a0809c2300046880f227ae34008e2e58e8020001b988005e0f50f40024080c01100039c800e,
  0x8202a5001788800c08000e3497a00805c0803d85000538807009a1dbb0000188012182a24004401dccc003c0802395002c9c8048489a3c002a0b43e000280c47d0002c02cae8000c088f8790000a0800a0cdadc0062080022d02c19880a208005272a0ae4801c3d0e24001a1a24c80036080137b1b69dc805208002a5a3b768802c0804c4b007f10809cdb2068000c080007f08005ab0321a100244e5f7800540802f45004eb0812a08013ff0132cc802c0800e71025e8c802e0f94980096082bc750000b483180887fb500002480e60803533086e408042031bac005a08003470090c8804201e70c015c080103d00b51c803a080556f02104880360830307000204801404625c007208002a51151e0800a0800f59001ca480560800e9b0763a0801c08010391f9ab88060080f5030018a88032037f940040081490f0010448128081ab4b000194800c05d0d40022080064d8d0d98804205b8240026,
  0x3e7c7c002201e8b8001293dc14006e080161b004508801c4f1fa0008410000970cd5a8807e45f1bc0032081ccd9000b38805e08009fd032b748020026c8400220803be10162a8807808056750007c880680800c2f028478803008074b70004d881cc07e54000020803631002dac80520802bf90076c8808c080024b08002ef008181001c29de88000606aac4005c1cf82c00520800f4d002460800c087df800122af5c40042260b20005ac0e8d4011c080daf5006e84846001edbc010a161ce0005a081257d0000d4800c62cd34001c13b804007e0800013a612e0805019d140002408413b9000578802808000c103f9a8800226b004002a1e4730003a1f5ffc00960a78b001f209f54c008a1835e80168080f697004cc8800c42ab300020064150008a0800cf7014e24802a8fd668004608001d300915c8402,
  0x810b95000200804208015c521964c8022080969d0031c8805c08021850264808058080236b000750805a08015f72d72e48014080368f045f2c800c613f64001c080004727c4bc80b6026138016008110410022988074081ba090000b081aa08008ef009e2c840c080009d080026b08dded001201aa00000e02699c00340802c9f00090c809e0e11c0002a023e34003c081d5eb00043c80d2080003504ef5080040800cb3002538801808012b50f1938800c0800d01007680801e08021a1000b948050080020905932c803a0839997000090804403ae58004008007f74cfde880245e6e60001e8145fc000c08001b7008664801a08060230009e8802803e778000e3b744c006c2d5e2400580800283018cb480b608001cf014708800480715000a8590220008c02079800102048b80524080aefd00c1a083420805a0d00197c8034080019904c7ac803e53ac88003c080009d02a740800a08017d526a99c8008,
  0x37956c00f00f626400c209387d9000020802e0800397029b1480ea08001cd033510802c08014a1142f78813c0201600018080099b99ef10800808002dd69956080720805293011b9480100802c87091b54800e958e80002e080002506e58c806c08019451046dc8156cabde000d208010e717c49c80181a784c002cb3a904000c08d194003608513cd000070801e080391d0005fc807845ef54027ad1ba70011405b3f804160442b40012080007f08003cb03d9890004138750003e0808bbb0023ec80240693d40012080004303be18800a0845589000054809c080afd500018c801e0803d0d0004e0804e1528bc000246e8c000060d4a94005208001d30c6630809c1f6fc8003e14d7b40048dd1cbc000a080035503f25880c0024d08022e0847fd500042c8044080794b009a9c80ea080a985001d00807808008c33212b0804c080011b08001cd0911b9008408002690066908038,
  0xfea60002608012fd003fec81120223500050080af5700a2b0817a080399500baf485aa0800679ad0a4880020892f5d00011c80069ce9780084086e5f70000508018080850d012d0080b40801c270b93788046080049350757c80240323ac00121984e00018081a5000060d6674002c0805e6900388c804c0800eb123f5ec806e228e380130054dc800601bf678000e08000670291ec808e08038e10024c080c80801607001f70811408014bd02334882c8081e2570014e881b6219f6c000269d2b8003a085eb110000b4804e080150b3607c880600803ae10451688054649ad00048080355102aa8080661d8dc40002080033b011ed080548ac3c8011e27132c00440b4f9400ba08004630482908208032940004a0ca4547000004801c088208d00003c809e0800dd523b028804608baac000e0800e7143969080060801183005eb4807c42e72400bcac0e7c01a8,
  0x1032d8007252a76c000e083be870000b8802a08030790494fc8096058b9800d2080817f00025c80c60815b690008188394080dd1700396080cc106de8003e033b5c000a10cba8003608000a3022794805008012d10012bc804008000fb080022d074eed00060801105004320806804a41000480d36400018165770001e01e7cc006004433c002803885c019a080018d0148f080400ea69000020800edb006694803c0803191009fec802808005ab062214803c0e255404401a0e0402f808135b30027cc801e080bb970008a080960ad934001a02354000460801445155cdc806e080cbd5001aa880545281100048081396900046080822ed9ac00080801a210009ac8010049d94004a08064ab0019e8800c080ec5d000140800c08e3a0500003880460fb13c00140cc1d1100000480de082bae9000058801008005150191b8800e059624002208003051eeaa8800c,
  0x8c81cb000054813201e4b00014080fc9b000668801e9c002c00841eb6d4003ca1199400a80260fc000c08002e3130d24801002078400200800883038af48012085af3b000040804808034bb0007d0800c08022bd0009f88012c0f01c00a8080050308372c800601dd28000a24a32c003208000d308001a30546e100580810283003330801e0800821d77aec80204170ac004208092710005f0804e4e4c340054089b3f300005c802e05c730001a0801d6900623c80280800e09002cac804a08005c9009418801e080d43b000cec806408009fd2dd71c808c03352400180801583210c7c81de080041b07611082f6080107300a5c48022080eb5b00060081fe084df7d000174800256ce000030200fe0009404a8f80080082f695000088805a18a87c002806dd64003c0867a6f00005480603c57fc00780802dd300b13c805a10000173133f880560fdb740084091adbb0000448016,
  0x80015101e6cc80080f50bc009a0808d0d0007b0803008006110caad08018081f7db0005408036136c74000c02d4ec000e080281f020920800408004a9055068800c08004e1188d00802a63543c00120801e8f0ac2d8813e08044530017dc8056080027701b2e080040800a63007068806827b4f8009c07303000040812515000108803208025d9000cac807608164ad002d7880c20271f4053231ebd0017c9476c8006a08000c73d04dc803e080021d0800959007df9001c01b03000260803e23006a84802a0800abd00ded08094080007f0d88b8801412e320005402abd8000c0832989000220800a0290dc003002d594006e08025f7021590800a08003a90065dc80323a0718000c0559000036463d7400540aa1c4004608041b70110a0803e120fbc001c1977e400800ee19c0034080406701e204803c0824d2b0003b48174080051b017c0480f60800265031a888342,
  0x14c4800006d78d5c002e3a91e8011a080127101670480120486c0002c34404800185d0718002a07dbf4010c080202701493480500801d89000d64827aac80a80486080ebed0063248032047ab8007861f8c8001e3652f4000401ea4400380802ce3060dc4800c033a9c00522bc6080026080012500d834802408000975adc4c800c607bc40040057054001e080006d08000e5138601005a09b124002602a10000123c247c00764bafb0001e080092f021294802a080049d4129e080263f28540018081f5af00007c8100080006d04902c80140804c1500176c80106e88fc000e083ddcb00008080a208004d5004c7c8040080026911631c803008005990e7d8c80980802da90011b4810202ed6805a0051088008a2f7e84001e08001a501b008800408300a3000210801401b248001c2f50500014084a68d000238803a,
  0x80b087000be8809c0800107075a20800e0678ec005e08027af0013f881200802ec3005b68802c080e5750002f080401a7870002a0800095080018d02b945001e080030500b9a0802608000e5016214801608004c70192a880140a89800064302e38006608039bf00108c801e041430004208009d9d1306481b2b4b7f8008a08034c906cee48234081963d000544802203799800182ad8d8000c08009f70018c0800610307400aa0800515073960801608007513b675480b0db02d40082b4cf90007e08001190151148006080059f003a9880180800f43030ca880180800e3b019428800e080055d0df1bc80482bb74c0040085b4650000cc806e2193e0055e01a104004c083ffe90005c4800c0805d17000c6c804408002e7012c04801e0a548a500001080040800a8b03f5b8802a058fec00c20805b1f00511080340be84800120ea5040002080023b0800841009741005a203564007c04908c004a,
  0x63c77c002808008c302910c807a020120001609681c0050080986f0001c4803009ff32d00001480360801039005ba8803c0806efb002ff0801c080c0f100019880987f0f880004080b755000a208302905a5c00ac08025bd07164c80d220ce20012e0816aff002e8480a20af48000120e03ec00b205cd7800b408444d10000f0808009d8339000010815608021e900312480400808eaf0001ec802c7a101c002202e0c800060800047174ffc8090080032bbe2ccc806206ba5800fc49a86001d8090ff0001e080a60300525c806808006530062a4800a0800f6b0075f0803c0d3188000c2d2580006e080cd9f000ba481209a679c006a08e050004431605800ee1b80dc000208009ad029348801002a2e8005a24e9f4005a08002bd00b160805408024f500b9888002506aec030c085c2a900003481680814dcb001804808a0803d790540688010,
  0x104fb8006802ffc8001c0801cb7000ff0804a08001f70678148054080425500045480181490b40052187da000300801675003d808020050d400562080061f0133d4802a05b7b800b00811933001928800a05517c00020801aab004a5080100235b0009c082785700022880a808284db000978808a08016250032dc8012080c43700231080143646a800a003bb98000c052710006e02fc9c00f00e4494002811466c000c0800095080013d0657b50080080043f033af4801201de88003408002570e6be08044080624b0030b880060c1c0c009004c1ec01f6080008310a40082ac8eddd8001e082a19900006c806e0831cc9000430807808002cf0711208030d651c000961fd23c0066080015100f548807c193830022801ef00003c34f7880014062de0005436d2280046080017b08003a902e26d000e0801343006e90800c080637f003598808a,
  0x80fe1d000c7c800a08018c702a1f8809e10f2d4001808000ad08001b10c11bd006c0809ebf001664816e118648013c0801ba7023fd08008089ed670000e08070080017b080030104440100060840e0100003c806870ef1c0004080080fc3f4a4802c08003c702cb84817a6dc0900096080179511155c83ae0815c1300038880fc0807ded00083080303446f0001608548db00009c804e111fd80048170c580018080eb310003d8801e08bcf3f00006c80360531c000260d9ae40022085b9cf0000908074080d2a30005c88052080003d1185cc82be4b5238002408000f1041be0800e080c39d000dcc802e08002330800251042a69002a0af5cc00301497cc003ec3fdd8008a09adaf3000014805a2c8a30000a2374a4007208009050d4568808a0887e5f000024815e1f98f8017a08002f50634fc80ae08ab48004c08000e50a71c0801401db780072080947b00025c801e0240f800280425580018,
  0x80025f6fcde080da08007733c3be480060800bb7b0e2a080d6081384700033c803894e9d4035a34f9f0014a022624003408016a9000ad4803c0aa42a900000c80500800a97819d6c810208c62b7000088815a99209400f2083a8070000a080280831a590002d0803208016f7003e44801c0801b83050c0480020802513009b50807c0b33880060080010f01ba08805a08006cd00371480c80803a2700dcb4809a080019100dbc080320800f674bc7f48004080417700048c801808006c513b984801408034f1024c94807803da74000a084139f000048807809886690000188024080004f1d72408036314bbc00247532ac0084031ca400320800419080041b0091a102ac081313b001a3880283d7838000e0801b250011d4805e08008270e0ca0839608009ef432f24811a0801381002040800604a6f400aa0814615000b608052080003b0a09ec801408c924005a5a82a000580800527005a90800c0801b3b0041288002a491d4003c,
  0x809c6700110c806a07d5200060080013d08004a9013561003e180494004801c21c00060806dc100453880521eeb2c000808009eb29b2ec80a00fc15c000e31b838003c0801ad51d5f0080123349640016080206300ce7080729cb4b40024046e540014080a88f0069a480ea01a52808260817a1f0002048008064b44000a08000c5233a1880421b30cc000c08011a1001be4804a080467f00aeb8800608065930018c4803408271750001448030091e46300003c80321281d000967bc53c000a0802ee700b4f0800c080037301525880020801511001d44803037df44003a1669800030529260001e0804ccd000d7480181adf6c0020080100f019e34806008025b1000cbc803a0a65c0001e05a42c002a5ac210005c080bcf30023088024080141b3093d080b8103d400024081058f004a28811c0803ae100164080a2080a58500b0fc80240800265a62fd4800a,
  0x80efdb000100803c0800cb5261ef88130082562d0000d8843a1f83740042080042700aeb080540810e0700563880c4080371b000f00804408023ef047f48805e11415c005a039b8800800801529000f288022080fb1700075c80ba0800d870368d08026752c8c00340800e9b001c5c810e0800c2f002580809e08add2500001c800608606bf0000688006388024008e242130007a0803dab000c348352080035f01927880387223d8009408005ab0af62082306020800010080074502b9e0808a02f6f4016a08008150044c8801e027b5c005a63acd8000408000efd62780802c0303e8003a08000290e147480120aee100032248b3400a606a560006259efcc003c0801ca50012ec804209b040f00002080046ada78006c01c5c0001e2f23bc04d00805b2b00115480ee08032a7001ba882c408000654ed20080366d6fbc000823a1cc001208009ad0027e08096,
  0xa29540002081c289000098805808000a30800133016b49002c080078dbaa6108010080b39300519080082378c00006080150515a6ac8046080683f0009a8814a0800b291f86e4818e03f44802ec08439550001e0805c3e7f58001c8306d00102080094f003ec4806e0801ce1092e30804c09b718000e080020b0120ec803c08025f70007848084130c54001e080184d0053208072080086912f63480420800959002968804e929414000411898c00ba320ca0000c08001f70197588054080090700f1208062086d5d90000bc817e18aaa00290080009d02e7c0802808002c500d6b0801401ff1800280800c9d1de908801209a1dfd00002480200800283ae9944804e0801b2f06acd88048080202d16019880760bc34c00ae0809d9f001f2080c00802cb300666080300480c0001a25b3d4006a08128890000d8801e080071305520c8042050898000e423ddc001e0804f19028ea0802805e8900068,
  0x800db71fd11880440800151020e9080544a3fc8018a08011271a2d94803695ce0800840801e3d028020804a080652100230c81ba630a3800aa136474015ccd673c00b8ac962c005608054c50024d081b008000e98ba4708292086cfef0001d4800208020e30ac14880160803bb900df14804871007c001e080002908001eb27f3f14018080063d081540801a080114700188c804e082bba70002f080a80801d99002c608036080c46f001dcc800a080079d4940a08024080007f1fd8088014082b4690001908030080036d2627908052080010d080035901692d00360800665005940806e0814a3500046c80280d37c4003c08000df01f314842c01d514004e0806d0d00403880c8080088305b6a882e80813267003008800610e71c0016491cd00080029db00018080012508007c900cce10078a8743000220806ceb0005ac80200802c9f07d8fc807608020ef003a8080fe16e43400a6080303b02f1a8803223f14c00180809b2700ec3c8094,
  0x17d694017e080013d042b88811a0800329012c0c806c08052430024e4800806573400220dba68007e08001e701665c8020080d6c7000bfc80060808bf700020080042617c800020ff07c0042088db0005e406284002c0315dc003c9309d4003608075b90003b8801e4ca5b400420800e7d071708805a5028bc005a080089f001c30813608009ad0330248146cf7438003c6e7ca0029e0800115080029504f015004208003d10c8fa08030080158f0050408024080007f080015d2b7e99003808004a9005668800a08001fd05b2fc803c1b1d7c003c71b86c018e08032590007d881d8097158003008006c52376d8805c08000f103e260804601c7dc002608060bf0012c88072080022d1c1d14804c0800833001b84802a08018fd001ba8801e043bfc000e0f926000d62e214400c20806b89000cb080469c7dc40020080046303c8b480100425f400e4813e1c0072,
  0x8011f502e034802e0fa230002a08052b10006fc803805bb640006026e4000240806ac9000398804002d108001408003f516b0508028d8a980004408001b708001c901400900300aa93800a00ea0d8034a3b43bc02b80816af9001334801808125f50002d48012080024b1df60080c60836499000184804608011ab0b7b2880608e59d80072c42a440084080036d080040f006edd00a40803ebd0059cc818606852800040800b23002460801e097c08100000c80360800709024d9880740358f00028080004f03e700800c08649e500007880368642c4005a199c08000603780c0012080031d004de880320804c4b002d4c80220807f1500327080560869a9900012480100800a6100345c804e09c4f800300801093001428806e0818ebd00033484120aced8010e080018503855c805631a6e0003622cc7c000607aca800407921c80002080018d0cc0a4802808c45d90000548038,
  0x8000950ab2a0800808027c1001870805a02545c001c08092e7006f54804410b494007e5fd7600004d8d27800380801b4f008cf8803008e888004e0800115187c84801645a500007a0800805336dc4810226d09804fe024cd401f226b13800ae08030b9059fa48030081b2ed0001cc80160801327012e40800c080004908002411d1cd9000612f534004e087830b00018080480803ca70031b080b40800115018768803608030ef000dbc801a0802d61037d98800c08016f9000e50800608021f1013f04802208003c7080045d004c81008c0800eb1030418803a082bb4d0000b4801e085ea8001808009eb30fdc880783bc6e801044f8c7002a4040a88001e203d0c0054086762500006c808a10c5f00032080f3050002b480340c05ac00302b011c0218085e883000164801808002cf98daac8148490c8c0018080048b2a2a54802608157c1000338803a080062b3d9794800802e5d40024,
  0x876d8d0000c0806056a900003208224a500017c80a80803c850466c480ca0803e09000618802a080220f000b3483a24485600332080249b0006a480482938c4005a1262f8003008151c3000cf8800a03a944003c0da37c00020800c1103b848804202faac0072981ee0007801ff30001008001cd0c1d10800205f30c000a0888d5d00007880480802353014bc8801a051c8c00886070a40024080045d1ba4048018080006d08000b307d2a500080566fc00300801d3500fc44801248f0b8007e6488440012080009d9bd968808a2cf45c003403a5b4000c080f281000624800e08005110031b880ac080006508004c707b751008018dcf003180f6f4000941a43d8008408011c5098490826410441801ce0a48a4001a2e605800720292cc00120800871059350804c0800f0d006738803c2b9e60001810407000260887d40022,
  0x803b89002528801008002f900b598807e042f0c0042080005905f5c880b60800ac100f4ac82f4080176301532c80ac02925c01d0021cac00ae081d285000ac0812608023e303ec4480120800df3008c508004080017f3db3a88008080048b004d3880121d99e400dcb19aa4006608648590001b0800c08117a90006a8804a1ff42400ea082ae8d0006d080a8af5dc0003a080298300150c800608005bf00c9c080180800a9f9f5a30803c081603d0007c8800e139cac05440cbf34001e88d26800185f53c800120804b25003e4c802a08069470017d0807408039bb055f78807608000b3748d4c801a40b928003a0801549040854808c080843b0099c4804c5ce07400b4311e44004208017cb0097c88024077f10002008000c115dd5080240800f5b00bf78802a041104004e080025100e7288006051404000a152808001a0802d0705e394804808013370017bc80105b85dc00ba,
  0x8000d3019b788074339d700016058074001208143c90001e08018080653f00213080147043680054080a759004ae0801e3b2ba4002208457cf000060801209a0ec00180800c5f00534c800e5a29500016080233510f28480f80803a1300211481380801c990637cc80a20800b3f002060853201a79c0012bd193800625a7dec004008029f302e7f480023048b00036245264002810878c002038525c00466f5ec800660223ec007808001610800565017365003812b8dc003c094d740064040104002a08009a96e59388050080e7f10007a8800cc3bad00016082afd90006fc80d8020ae4004a59c9e0003c085fc3b000098802e0806a8d0003fc805a96f168001208004190b1bf4801820a4ec004edc00c8001208009430bdf6c8038210154000a0802267002880804e080422f01d72480260300e80028023a780020,
  0x2476000ba0800a3100eccc808208003f5bb61888078080b91b0034f8801208018fd016c2c8054080ed6b001adc8048084aba30003cc800e06e800005e08001fd7818fc806c6058ec0012080e6b70001f8800692eaf40006081228f0000f08002080004f76ee9c8088080326f000a7480b608043e1018fb08004026ad8007e080a3e50001a48002869608003c080036d3fb530800aaf7bbc0048080281f00573c8248080648d02267c8004080bdef000f8480920804be9005890807e01de1c001e0280a80004083f2db000210805404d8080132080275505964c80427029000114080215b004a88817a55bf2401e21f37e00016046e6c00ce08012bf016e58807e02417c00462df1b00018305460000c08001d300aed880084da5d800067c3ad4002e08000830a6ef080140802f45002828821474f1c0005001ee2000f0028340001627990c001e,
  0x2f5700002a1721b4007e24e410009a77717400180802beb00d5cc803e080135703331080a008029ed0ac170806c0801471190a88800c08005ad1071608054551da80036a5168c006e0800bb7022270829831cf8002dc080016f29aaf880060844c9300012c803c08017bf1c041c8012080368f000420803e081325b000e2480780801345136f3c80400804f090015e4802c024ac400422b3f8800180c7f180028bf7768003203077c0036080827b0028d880460807edf000ffc8204034854016e09c45ed00001880082582680010080a1a50095e880020c1d54002a08015d7001f10803c080274d014ff880160801f1b031e9c8054040c14000608008ddd7f238801e0800295015804801418dbec007e080015b015608811a08013870093c4806c0802db300080c8072195e4800ae0818b27000094806408010c9001f1480ec080f94f00313c82d00c18003000004824003e4040036,
  0xd372a4014c77b7e4001208016750067608004080017b0380288048505a880024083543b0003c0809e080025705f56c802e080b9470001f88030080682d000eb8804201c44c01c473065400c021dd6c00ee123ae0002c0a7ee73000008802495aec0003a08000970b13fc80c8082141f00019481da0978e8022275b0ec0004dca4fc003c2f67fc006c05b0a400120800745540798802405b98000080816a150000d080062e274c003408001d30098948012030e280042080062b0054fc813e08005d10559c8817c1c44a003787c08d0002a0a311400341a6ba40018080337f008b8c80180469440060027e4c001a5a34a0009c0802737025c888016080009d08ee3c8006b879700018acb240001408345b30005a88088081111700355880fe026374007808003970800509007d5500b46666dc00160808f710004088044,
  0x8002f55ba85c8042080d74d004bf0804a02e02400120801b591068388058b882880062177dcc00366f6ea8000c080384b05eb8085a0080047f09cac08024080463d024568800c08005a7053ce0804c2eae98002008749710001188028080024153c118805427e5b0001e0801163017ba4801e0e2a280062081962b0000a48012081807d000550813803284000120800f5300373c801e0800ce506c7a0809608010b1008e1c808e0805f7b00dd2880562075a400700cb73c005008004fd02edec801608002e3025740804e064cbc0018080015dcb6afc8018097044003c08003c753cb748006083da2f00024080ec08009eb04b208802a080049d03982c802a0556c0020408f4a63000028804008134d700271880060224ac005c080003d5c84fc800a08211d5000120800c08013450133c88090081357f00166880240820e190004208006080007f0ad19c806e0806b390004d8820a4a8f3c006a0d2e70005a,
  0x42e7c005001ca2c000653ceb8002208047dd000da4803e1ed9a8000a048e7c0084068064003208033c1016f48801e023764007006360c00440852cd9000214808201a9d000140800a81027e3880dc480c300012231a2c002608000b50183e080041584780080082a3c70009388022080017f00d37480540801db304659c8032a7ff48040608017cb006ffc814a037698002a08015c50404ac803e09e92ab0000088076080003508000431de2b5000209379bf000038803008004e1002dc88040162e8800360806fcd0026dc801a082df970000588012080107908cefc80120326e0018408001bba574588098080059f0ae9988214080006106e70080e4026688000208021850069a4800c08023c9001f4c802e080004703e1c080780800ec30ab09080540809e47000888801808ea613000048800208002e701da4c805416fa7400e2080059500fca8808047a868000a080d6c30001448060,
  0x803f3d0008a0800e4d3b4c0006081794d00071880180801e890017d880420801f0100344c809a2900d0003c080233302e0f8802a0800abd0428c48026258e78005e0800d8500be4480e6080730d000ad082ce0a2d8c000ea2d1c80018080040f0452c88036b707c4003a080158f001248804811149800d2084e19d000054819a081c1bd0011c08172080236b016dc4814608016db0034f080460803aa5024f9c80500800e710019c4808e08001672c8f08801e08006fd7dcbd4800e0802fab00173080304d9b10007639d88400021e7520007e080497300047c800a08001750104d08006418f74000e07f77800040800e270022e080de080345701680c80c60808fe1006eb88098786778011e08b07400f803bb04026e08005030df3e0826a08e06470000548036080b5ab000ae08104232e38002a0b9714005a0e8c9000129ac55c004ecb95d0003c0870aa7000118812a,
  0x8000a3080026b028fe100140802bf900054880100800c95003d08805a023f04003c040494003203c6e800720c9e740070c4b89400620800751080095900248100a608008bf14829c828e082b8470000a8839e283f4c00be0800d550112e0800698174400380804429008f5c801e0808d01002738800c0a4689f000010807e9cf4ac002a08004a900eec0801209ad140022031368004e51b544008c0801a110086248022068ca00024080055d0e82d88018086191f0000488116080068502068c805a0810a4b000338802a46e83c00a80bab0c01a255992001da0800f29003894802c02119400420804f8100a5d080180803565000ce08042a4873c00044ee19c00200988b4003c022b64000c0802e3f00596c80640801d4100fc9c801e080037134ae80805c0805171000428803c086647b0000b0803047f110007891c400040612045c000c08a3bf7000084801e,
  0x93dbbd000020800408002dd009558802610a57c0048080026b1413bc8034211e6c001a325be000be0df32c0086080329f017e2881300800bcf00166880025b2b9c01da0807e9d002b00801c19b7680038080091d0067a88114058450038a0852331000064801654e01000f208001eb06b5f480640eb0ec00420800f0b015cc0802a2452ec001e080137b040b90802608008c30d8784802208021d7019860800e087dcc0034083648b00029480aa08003fd006158800a3cf4ec005447bd04000e5685d0000401cff8003810a5e8002203230400ec89603c02a03b027c03a2080022301f0188046743c7c000e12f310002e08008e131c02c8036065898001a0800a7500d44480160b8668001a08013af021164807018c6e40002082df0001008051a3017cd08066080147101e4ec805a03fb100072198aa400c6,
  0x7f5c800340818199000d20802a08008594d190c80123b71f8006e18ca040070372f9c017025916c005e081ad11001ad080361a651400980b41f4001608046c7016b7883c006bd4800500dcb38001e080464300070c803a080038b668d488110027ae8005208002dd1fc0ec810a0803853052c6080400800a610ace60805a4e4fa4000e0d9870000a025eb4007408008f90985fc800a08012af01e300808c507cb8004c080201d0330908050080155f048e9081ea080d53500038480081125d400340801609019974803e0415b8004e07d1f40054060b74003604866801ce08031b100170c8046db3f30008467c15800b6bbc174002208e8d83000018801808002b3008f28801a022f1c009c146794024407b5c400920706700174080222b00de68819c906ed0004257795c000c0802267000864801a,
  0x9997c03ba94565801ae0821a7900009c80c00802e1f001ac480262012b0001608016251a2b0c800e05c0c800645f2200000208005cf05305c8022020b680018080153700b3e8800c0800fa304b0f0804a08001af08004eb0086fd0018080753b00197c800485ce54001e20dd38002608006ad018c2c80340806d610009e480a83465fc0014080426100206c806408002690248c48014209edc0048951764000608046b100a750802a95261c003008007ed00a63481360800043080004f145951003e0800d2b005a648118c2310c008408065c501fb5484f40316640004101c64002409386400081000029a8c6448052080002905ca308134166348000668383400b8080179b00ae0c80cea38fd0003a727cbc004e0569a0000e79c474000482d6ac000208001f70e9cc880520800101bbfbcc805006a72c00d808235f700041c80160c79980008,
  0x800ef9117360805612068c00f4086a8c1000084802a222a680026854fb40018080010d04907c8048080010108e214800a20593800c20806409017984807e01cfb80024080051500efb080540800445016dd88004098520003c08001a500a8a8803c080250711f79080920809151001abc8112080dca9000468806e26bab402320298380098081048d000328802e30dc44007e084c1390000608008080c5c3006970808202c55c0212080118102a5c881ae3b706c006e0805a5b0003b0803408009f7076b188024080d2fd001a4080d2080ebdf00396c80440818d8b001d0c801e0801613204b38800c1921c0001e08004e104197480367bea98003c08028f700d360801e08061cd001fac800a029eb0006c01cf68007e07505400b60800095018dd0809439b0b800600800c5b001b1880620805b6700a394802a0800517865b108028080018d5e1c4080360803cdd00296480d20724b00302,
  0x8001190f288080120800a2105607c8020748a44004c0837c450004d480060800ae5005b98808a067bfc00120800c1106edc0801e08023bf003354801408174eb000104802248ec8800ae080003d51c84c802006a43c00540802eb702c4a481321fced0018611416c01ce0800869c9917880300814da300174882b21311040016089d16f0000a8803008e3eaf00007880e40800a1f6e6d908020080271905947080543cc938002e019e24004e0800bcb004950801e080015d01d19c804808002230308f48062092e03300004080242bef88001808008f50125688022db990c002a94d9700054247758000c246f30005401c3f80030adf11800440524e00102caf21401ba081a79700034881c4080038f03aee081d8080ace100ce1080300bbbf000b60800f531f308480a608001bb1e09d8807a08000d3017194802a0df270005808005f30acaa0802408032150005b8803c,
  0xe5560004808007cf002a90813e0800907193b2480260805b19001af8809a29efbc00a8036bdc0014080006d08000bf10aeb5000c0800c1100b14c802a08000678b2cb0802e080008903564c800c75542400f6170df000426b601c0090454adc0072080170f001818825a04cd1401f8348db4004642f19800320801549084ac4800a086624d00012080ce080d157001e1c8010080771d00882c800c0800239080055100b935005c08008bf04330480ea5355400354080f0bf000c08800a119ff400120800469709e60801e60ce040002081b3430000a0801608063eb00153c801a08000a308000bf03bcc100e8041cd00054c54588009c0809e27002c10804e0800fd356114480060897480024080004708000490f54610050081e583000280806608003d7003d248228bf65cc027a0794d0001e08023a707596c8038026e84006008008710d40e4803c0c6e44007608069e3000ba0807432f338001c,
  0x5d3600032080038f04812480120803a6d0016788006039fdc008802255400900824ef90006248014041254002a21b420007c85a448005a051e0401082b158c000cdd36640002080159701af08804e1e832c001e081c231000af0806c0800ddb001558804c080222b02e380831a080e92d00031482fa62b858012c08000258912008004082a6670000a88012c1586400060801d41000c18805608007e10177948006a1d790000a08059bd001f2c802c081802b002854802e4e54a8000807b088000a081069f00260480c813693c004c08027ef001bb4809003714c003811f7dc000a88b5b800440804445005e308042080be27000134805e0802fb3007a70806c080067901f7e880300800b99008238809c08004e105f5208014040778007c02310000420801f4b00bf4c8072042ca8005408000df05be90801e08319f1000534806c08000a30b0e14801e,
  0x85ef4900002c802a0802fe7004c1880226fe5ec000e09f6b8007239b9ec006408000f10159248096082b4c30000c0827208000b30232dc82b608005b304ac70816a080a9d90013dc819831d5dc0042d684e80054081762d0007c08012314fd400180802e25002474801209b098001602b4ac00127c306800aa080cfcd00079c802e248a48002008000e9141388800405e200006e080009d0eb234801eaf3b58006408007b5045d2080180800425003b7080744bf778000a0cd31400aa03e56000640800a3903a6c88026080601100effc80e813713c00cc08001d309803480ea0800065157a1080065ba91c005a08027b90f4050801a051c9401de01ce6003f009ccc0008622b10c0012080a4590007108012080082100db4c801e08004810f785080405e785000b008001a308002e3036971004008016090020108030814650000808013ed0077608040,
  0x80160f0075e0818a65e67400420801337030a68800808012b90014f8800608237d10001b4800408024dd00b55c803208008f500efc0800a5286e4003008002ef0602ac810e2fdff0003c0800617c8a258804e0800e270021e4807a11a1e8005408001fd01ab008060626ec000b8080006108000e5053eb101aa02736c03720803eb900a548803809f2d8003c0e7050009008612fd00007080ca3aa76c004e0801f0d00ca20801e08002953cf18c802a1da870001a04eb740048087ce8b000034803408001eb048534803208428b300004080540a425e50000088006ccc844004c08072f5002814800203abd000280862200008aa69f004363d7f4c00f008003052012ac82ea0803f3b003230800a080009701d97c8014293c74001806f56c00344de3740002b27318001ea802740012086ff250000c8805e08006850072cc80ba08001c1080033701a56900540801e71084060804a,
  0x8001335304548012a1dd800026080316d01b28c801802ec6c003408042cb002f4c80540801f1b000aa4803e0383d8008e064434001e1798e0006c2446680086063c64034625a19000785a18c000240800e2f1b3918801a2e11dc002808000a3080013d02c79d000e0806fa30044f8800c0814a130008c08012899b4c00180809c7f0001dc802a0805f5d0219e8809c08003b90128e081d801dcd00032058384001608012370128a08042159bf400080800fad08b2bc80460800f250022808068069130005808000350be500808c08010bb00566883ca080011b096c6c803e0801a89006b78807608111400120a26780006093b27500000c80380801855002134801649dfa00050dd5d8001209815c00018106730007801e9200010080034707080080480827aa900051080606226b00042080ff65001d1c8012d2799800c008000890241988014,
  0x80384b04a324801e0800029080002b09b069008e030bc40012042ac80032080ec4d0003648010080554f00a86c801801fc14009c0803a5b02b6a4800e03de80005e0800f670132848020082d540018075f34008e43e888002c0800685104ce0805a0245b400180950cc00a20b4fc8010c08002b303a620801a080044f429d64800415915c001466e104009a08d11f700001880620869e5f00006482c4185884037e08066470002c08078080062b03e750800a05eb54004408007e1001e148058081dfcb00018c800608006110042d880726b92a4001e62b39800426150b400180800ce3004adc802a080119b03741080620803d370243d48028634d1c00020d0c280052706c74003e08001016e0b28801c0801c8b000c60805a08026c3002154804208003b902fc58801a709bc400b20800407360bd0800842fe000090080006d05dbe0811408003d1a8e0a8848a,
  0x69ae400841743640058339abc046a1966b8040210a6b400880807a5700030c801208001190ef16080060800e35017db48014322714001c1cb23400a8080366d0083f48002081cde70012e0800c1df068001c080020b0800727009631004808000d303d5008030080101f39d020804408f1ea70000288012080ffa90001348004a9cbcc003008022f700288c801e022a100036080006503ce64802614c8b80006080189d010bac800449a58c00200803e81002464812008038a70332748030080152900440c80040803c85016104804e0800a9300d5008006086720700002480900200dc009c080f21d0045cc801e085d53b00006080b0080038f00650080a69a266c01340802b6900088c805421f25c018404662c00120800b2d012f18805a08004a308005a7006bc5033015b5a4023a0332d00044350c38004808026dd00efa88012299e3c001c08005991f58c4808a08012af03a0088032,
  0x2d60bc010c0804561000b0480e63301a800b2080093509696c8056080014b00b58881b628f5d4006c04aeac001e1b5be8002812a81800120802195002574804a080005920ec1080b208002b3018c54801818e2d400262a2f9000060bc4dc000636c908001c0f2700009c0809ff500f0a8802a0800d0f00d944802a3af9e0003202bae400d808012792ecec481240802d7106d16481e0080002906dd1c83de080035b02a46881d4263820001808023270138908032080655700adbc80160d37a0002c06a04800c02acc68000c08029d5094af0805a28250c000c1b88e4002e082f39900007880a80801871004ff8803e274d2c004e1bb6e00010084bed50000c08018089061100003080020802b99023014803a08001a50113588014080033b00f890807e080090701a35480100823ec10004ec806c10ead4002c082f9a5000194802a3536900036,
  0x52d62c00581040ac00320800371022c7080280801f4b00360080480801aff0f5eb0802a081da7d00009c801408012291be12c82c8080060d2b0e9c80f808025730013f4802e08229eb000108800e5932b400120973875000028805808012fd0013f8800e0353bc0010652fa40002080082902bf4880b2080004f038d0c801e02452800c80801fb5000bc88004085be490000308012080539900ce7c80269b1340000a01cf7401261df460007408001910800335038eb901da042fac00d00dd5a4004e95b33801a60800e7d1b920c8040aa9d840018080033d3da19c803208083dd00ddd882a408000490ddfa080e6083b58500010c801c48144c004e0b2d400026a44794001e08000ef080015b161649002408001af016a5080600811aaf00109080700800a6300183080980857efb0001a080b209bde5500000c82cc27adfc001008174fb001074803c05a1140014080035901760c804c0802c69005e748110,
  0x80016f035a84805a303f180228d4650800483dab38000808198710012288088080f94f004b4880560f8adc009a5a094800560807d5300040c80120806c67018f68800c080130d001060804208009d94e7154803058817c002824a65c0020080d343006554800a03d068005008043eb00084880a2089916100004482280816c6100031482b60b1bb800240800bc30f06f08018064ec0000e080114500137c801c08b95c002008007bb3440e4803003064c00e4083f39700007c832e01c998005a1e356400140bc4d23000004801003ef4c00248672f40032080534700268080120b657c0024080cbd1000d1c802808042dd011f4c802008005bf0138448030080006d08000c7285f3500a2080003b04876080ca080008b08000ad0c0d45003c0800fd9051fe480260800b7b0173188040089417b0000a8803008070c3002a4880240800407004c20802c08001f3032e18803c0805747012a908148115800024e,
  0x188c580002073954008a081d700058080008b0aaa0080120c23c4005408119e100045c800c0c0e3402c60800607003d70806a38e6a4009e080067f01e88081420eff4c00140990ac000a06f5400030080069d00e8e08096080011901fb9c803cc4995c00ae0800eef0a9b6083c225594c002276df28000207acec003c1e5adc002a080997d00a1d8801008006f114b69880240800ae701b660802c08360e500006880160801c3d195d5c809e0372e0003c2b0b9802040800611020aa082b60800bb92af9e480200800305005c6c800c045f140010080033705c4e4807a08017f5000cf8800a0877bc0008b4f0a40066320618000a080d5970001a48050026f5c00163a0c9800324dbae4003a0800a67af15e0809e5b409c0034080cc230004ec803c0801d35054eac80fc08007094d47bc801e05589000de080b54b0026c4809c,
  0x8002c50072248018080188f000ad4800e080010f03487080520801c99035994800e02a7f0001c0809bb100310880120800089080008b022b3d0108080044387e61c8038080011b02f9cc803c3bebc405460804d270009b080400802cff01a250803008ab8cf000090801208000b50df05c804a194248001c186fc0001a0800df3027b0c8064045a44004808002e700d1c4804408008e1017b1c805a080f8c9001418812c1a3020001008001151692008006288bc400120800593008f10801e0c9354004a251900000a080146f000c9c8012088431d000078803c098670005c080357b003e68804c080bc5d008d0080244a839800180aa1780002299e240034098c85f00000c80061de9500036080175d0266f4807e135c78002a79c9bc002a08004931db8008066080139f09954c8006038fb8006809ca58000a0801241000ccc803008afe4002a080b7c1009cf08032261d3c00b2,
  0x4a088001e08053450119f4801208016db0247088084080017b00e880800208002a5009194800a0801e2f0dd418806c080033500de308008068c80003c0802c35000e0880060806899006d64803036605c002e080c00500084080063fe3040008081ffc30007dc80600800dc708e94c800a0800377119490800c080009508009050208c9001e05150400a408016190032ec804c081c35b0003fc8026314dd0001e080242902c0b4802e08d88c500004880080800527005a08800c0f1d9001000800043070cb0813a08ffcc006a080128f008d1880027cda5c02a0080094300c934810e08ead8022e0800cb3007f3c804e080008b02b7508028083d95d0001e0801808007510173d08006102d2c00020802af1008ea0803a080250100099c805c080d261000c348082080c211000bd0801a0a28cc009a25b4380006882b7c00c0080050317037c800c15d5540048080006b080018d027d8d001a080eb01000aa08094035dd800de,
  0x804f630011b88006080187f009dbc801208000a74e3d08804229f5ec0038025724002a7bfe0000a010a94000b033682005100800ad90667c080880801af3013bf0803c08002dd08f59880121c0f8c00060800f2912d008806c03fdb00038085fe9300004080220ede1c0012020b98001e0e41ec001408002930bfb1c804608013af0d6e488018d48d88003008003c70fa42880085c9b5800b20808ee70011ac80a2406e60000206b9d4005208003ad0105488102080036d04b894801208118fd001b308008080acf70013408010080025701ec6080080802ccb03b6908012a7d1f4001e02cc9000b808005db0045c080180813c21000930804808006072bd4008020020a40004c30067800020814f15001e14805e0810ab90001988164022f60052008005ad01afa0822808046c90030f080800277d0000602a1f4002a0800287006e50803008e7e0b0000108034,
  0x35198000a0801a3500090c802609ef9800180819b97000128801e08000fb0800287011af50022080108502287880960b4e7c006e1b0be000969b99ec00045486dc00420c2868002c080521f001df0804652aab400029e1bc00054084bc3d00003880ba15d3b40036080298f000a18809c08260a100020080ae080c8f900037c804008179830003248080060be400ae0800eb10063988298080016f00e3e880a20800b9b0016bc803eb9d028001ca3bf6004280803199014e30800a080001d08000612b56e50014080e9c006c0818ba700030480160960055000030801e0802c0903893480320808335014710800406ab7800740800b29006c8080100493e0005c0801541005678802e080042702f4fc802a07d4d8002a082fa4100039c801e034578000201e13c001e0802f570545f88150080065b5359a8800c08f2a790000108096112bac0138080025f00ce3c819832a65c0016,
  0x802e6f000eac804a0f74d8006c0801223336350802a080109337411c8016080070902fe5080120219240006080017ba32de080240895b930000a8800e05b40c001e08000bf08000d352690100a6029334002c08098810075d48004082811500014480500802cad029c6c80e238985000fc081be99000168849a021eec003674f2780010081708d00022880249ea21000605c7510000e0831e6d000724800608064150179a880541c8aa0004c081fba700007882d80801d09047c08800634e2140060a66f94001c0800be9a76574800208075250007d08018683ae0004c080047f00bdd880260806bef0022e48046080008b08000c77e4ad1004808001b7012a20805c459da8002e08001150c08c48006256a4000080daff000100818e290006f080420813d83000264800608003e5295e00802a0eae1c00c608001f3080031303dfe10458080549d000d3082ce08eb80100003c80c6080d1e30010f88024080009508001b1027c010044,
  0x80010126af0c816874f874008005884c000408173c9000144803e0803dbb0278b080220c75fc002a080044f006018806e0a67d4001801a084007206260800240eb4000012080059f0cfbb4800a905e38003208001157d11ac807e2a7118002804627800ba0fe00400120800071a7838080da01de84005a080116f20fc38800408007451f155080e62cbd24001232dfe00030080026b129bc080482df770001e82ff8400460806929007218803211654c0030d08e14000c18df7c0012080009d01c6d880b20544ec023408003a10089ac80560805399003850834e08014e7001abc801004d9f4001e08001d300a398805c084d609000040804e44906c006408007eb953b5c800e0801039012040804c080413f000d9880440812f770005e0802a0800257006cac8072044d08000608001c1080024b01b38d001e06d420009008015b50026008022,
  0x8cf63500002480120800cb3187578801a30b00c00340806863005604802a08003290230e88026113d340054084cf730000bc80f408007090c8e44802c08057a9000e54803003c1cc0442080ce4d000f0083b60901a7f000014803469a8240012b25138007a02072c00102ff22c001808216b9000324802608008270066588082087154900003c800806c7240010097396300002480860809ebf000268803608009430d8b8c80240278b4003c52904c0018241984002e0801efd05bc80805008086d700076080240801a87000ff8803a08646c0002b7b260001c0807507003fd8801a080020b01528c80163f07c8002a6673d400120803ff10013b0806e080011908001250c99dd001604a4a8003e0224cc008201ff08001e0f687c00c690294000ba01fbcc005cc8d994000c614794007e08056d501a98081a46ca08801960807e2b0010ec82f4,
  0xea648000808000e50963c8800a0803f0b01a24480080800cb35e3ea4806604faa80006080b449000f4c80820801e710a8108805a080099b089f64805c080c09100049c823e1fa5b0009c082a3b5000ac8832a19779c001408fe10b00001480a2035a0800a004177800aa6b44cc00b42632dc0034080075500806480d802646c0014080351d0069dc814a0486e8001808cb5cd00003880180801091005548800a09fc26700000c80180808aa30014f480620803659000e6080160804555011eec805a06d50000960800dd500af5c815e080135d0620188418080fd31001158802c18be300054080410900069880100802519004398801e08065b9010c8c80540285e4007a08008dd0488f080c6ccbfe4005e083a4d100004880120800047080037105049d00c6080015b00b0e8808c08034f104cde0806408036bb000eb8806060fd6800241464f00018457020000e08147410003c48028080032b724bfc8024,
  0x8011e7055de08066875bb400180860d7b00004c8052ab2e8000180800167091cb0802408017bf0009d88048a28aa8001e48d91400980800dc70010c4807809038c00045763e4000c22fb3c003c081bae50000b480c20801655000e0080221629540014a8fb5c002808090c100467480242554740114074cac00d208003053b99d0809e08186cb00027482b80573f401780806c67000564800cc11d2400141cb55c00ac1b557400960801fbb003e7080081bb540002e080005308000b52ffff500029d59e0004e08035ef00c2bc80b8086439700009c8056080048b006e088022080a2c500068482b46cf8bc0040080092502705481646ea7c401000802e3700bc348018080588d01b87c801a0850287000050802208013d5012384803842769c00d213cd38032a435db4007c6066e40006caa760004413320800600800f531448788028,
  0x80094f065e20801a05b5ac00ba77d1b8002e04124401b85a904c0070080016708a81c801a0807a69001f8880960800b03078ca4808808052a5019b6c82ae08008e94f6a008052130b9c003e0802d0701e9e0802408063ef0039f880fa5bb7ec00c21cd92000300808153000f4080248c9b58006a080478703210c80545ed37c0036080009d326b50808c12a3d8002877a918003c080391d00081083d2081b3ad0000b480080539a400060802597002090801e06406c0102146b10001e087b93b0000f4801608a28bd0000188036071274005608063e900043080460807a4b0007ec808a1ec270020618c52c02820800eb702d880801c0809a13005b68801808b42800360803b530028d4801e060030000e02cb1c00460804dd7008b988002c06b8c002e08052c30191b8803008012bf373e188002067c3c00360840f610000f8813e0868ac01fe,
  0x8139310000ec80600808be1000bb480100805f3500fa1487800800f673f4b0c802c068e6c004008009c70498fc80180d959c005008043cf00caf480160800d55293dc0802c08030bf009ed88060080043f783898800a01a9340014b9f3440028080157d00381c802c1b6b44000a6edab000140bcc980028042af8005008343f3000148806a0823fc900042c8042081c6370003c080120425340098113adc00180429a4003008057c50035bc808208002d7080031d0138790006081a98f00009c81820802dc7075a1881f20800b6510680481f00800d690b6d2482a208467dd000340801c080069d00778880b40804f81004920807208059f50013a4800e0800a3d0022a0800408007cf004368805c0803cf1006fa08024082e38000a080085325650c80500f152c003a08000c1080033d03cbd101380801471069780809e080013905cee4800408020c30013d480320d30780042080500302d9dc808260f99000140801709062e788004,
  0x8012b300147080200800d1f001730801c10000133302b88056192d6c001e22fff0005a181b9400160801f01160e9080020803437041ccc80780810d9300055c80ac0800049080006b09af150006080011b080019104b16900aa76c0b4000408296d100006c802c081ef890001c4800c0a6d24000c025d2c005208003ad0dee70804a083be1f0000d4806403399c00ec26de74006a080177b001ab8805c08000e903ded0802409ca480070080005907f96881346b1040056a080f02b00025c807e08001fd27c8b0804808012410d5aa080762dd23c000e085168005e0807f3d0075b48024080003b04efcc801e01c6980080085e447000038800a198b94005a632cd00008036ec0011808133cd0004b080142f40b800040803b1100876080081c6eb000766327fc000c080035b2de19c802a2d0b58001808000ad02f9e88036080349d00f7a4805a0802231002c28800c461d30000e,
  0x8036ad01bb888012048774002008060650042d480068fcc380054050590000a080019101070480420800641116bc8804a080283f008a64800a6413d0001e0818ca1001014803008001390eb80c800e0801e170b7838803018eb58000c080010f04fea0804e08066970095a480782ef4cc002885316401460801807000ab88540080008b08000a302c33902c208060bf0044dc803e08002d70496d8807063a48800aa0315940010172be4003269f700001014142000141c55a80010077cb8000c08000c1490680801a79e8a4002408023e3000c74802e080062b0137b880300801feb00f318808c080d44b0013708006080f5170047ec804c080e1fd00576c806e29e9100004023b3800780800c31528fd880540800d4f001110820a0881fc500003c801e080010f02814080620520cc00220803347004ed8805a08016e5115794864a044cb0006a0a7b74000202f3c80034,
  0x80326b004558804c618450001a05920c00762c6c1000240800d1f063f788048522678004e3582e400d2080b8f90001f880740495b002c2083e39f00003c800e20eb10004008011fb09f5d08036080c0b30001448182401de000102a1680009c0808c4700f618800e9e06a4001026e29c0008080078b09f74c8078037574001860eeac004c02f60403060807dbf0093788026080101f23b25c805e194a30001e1140b400ae080111508c0b880680236d8000a082303b0013bc805608014710030c8803408005650d99e080020d2764005a0802527012128805a46291c00f601ce28038a9564d4004c08009a900198c802a08001150ae2288038c2e7d8001608000650670d480aa080187f001658845408006d90f25508042080d0c100024c801208013d52e48f8800c08006a302bdd08008080de290030e0803a083b4ef0000b4807287c1080030,
  0x2b19e8005c0359000118b2f5f000141c75b8004c080214f0048f0802461baf8000e3aadec00360800a63180a40802e08005990116f4803208000ad0aa680800a080cc4d0002648066140be000541bd63801fa96d37c032208016bd17244080120473c4001e080092f00c120804e082d95300033c804a080208900bc3080a8080169f001220809008000830c6f40810808253d50001308022087f0a50000248048046c2c0044af7f3c004c08033ad02b64480140829b1900005c806601d7b800120800b4742fdb4804c0801d870054848018a9ddfc002417708400120802d89002f108074089a6ed00003880d60806cb30084b4805c11207c0216091cee500003881780800aa9097188803008023c9001908804208431230000548150c9da1c009cc3099c00f80816d3f0001e482280806929002fbc805422501c0006086ed23000028810cdd454000200800a39259400800c,
  0x7405200050080b8af00040080880801147020070802a495b4c00180cef3400d80868bb100003c8054092bd40014080043f0078d48012080824f013f28801208198bf0011bc8028080a82b0004748032356bf0002a0800185009a34801c08001750800515024c0d00c686b87801c8197088001808004c7da7d08801a0804adb00032c80100804799006b1c800213e440002a0801241000ff480d8083596300049c800a08036b900304880e6081b1b50012ac81260811c77001430802408004ff0ff89880de23707401f2080016702f4b881022bd0e4014224bee00048080103f1efed0804208001670186e480180812907000dbc800608002a10800805007fb1002a080037101dcf4805006a0f4000a037de8002a84a7940066030af80050080059f10fc58810c0801b830043b0812e080ae6b0050cc8018430fdc005208000c5080015d0120c1001201d7b40038080ec7b00412c806408000bf2b665c80f803403401de,
  0x100b180024027ba0003632f484001435db8c001e08013f900823080100800b5d1d23b0800c714bb8000608003f52123f4800608000970273c0807804a310003c390a38000edb4c1c00ac091021b00003c80c20287e0007e0d6c5404b008031d50022c4801250d1a000040802c35049518806e08001f70296cc8010032e5c00200813171004024804e0809de7001a80801630daf40090657ec400720a6cb0006e639e3c000408001cf009f0c803004c89c0072080064970a838800608ef93f00003c8008088e7b300001c8070040e84008add09e8008408010c90fbe50804e238c2c00600801567014184801e46dc88001a2b1fec001c0fb85c0020080169701c8a4802a01aac800600800515363398807008001a501042880900691980078080037100adb88092080018d08003f5017ee501f6086c3350000a8828a76c13c0082,
  0x8044d7002cc480b6080092f11f470803c081692d000b0880341485300062087f4c003008073930003ac805a6d2568000a0800b6f006dec806208005cf009bc080606e8f00001e08000e304d08c800a08016cf037590804a08001fd022094808208148df0003a8802a080024101a43c80140803b2301366480542930cc002e0c64f80036095e43500000c80620b85f801aa69bbdc05ac0801d2300cf4480180fcf8c000a0800223376a588006080033b907a04800c080099b014c7c80660800107183798807e08000ef0800209150d7500140883cbd0001048154080040959e5fc80020800329acaa6880281b4308000208082df000e5c803a08013670f2130800255642c005e080064700c9f080240a91e800300801ab900a1e8800232150c005e0801e3d001638804808000ad08001b70552a9002c0818de70025a0800a04a544007402371c006c0a2f34018c3f57d401e002149c00300bf49b70000048016,
  0x1982c4003c6788ac006008005030254dc80540801fe701023c8116083c7d90000a0804e080f49900211480240af214001017a26400320800025080002b1c5db9007803680800fa082387b0008ac80361bc7c800440801b5500c5e080160470340018081a7a9001044802c080d2a300022c828c05e71c02e4080b25b0021bc80400896b3500006c80aa080161907a93880660812ec50000dc80540801af3000d6c806410000ad9ad94c808a1cbca800020af3c40010113514000e0807aa10038a880100824ed500007880c6677e4400020800eb100aac88004149bb0004e0aadc7f00000c807e88801800180800409011ad8800c0b76f0003608000bf0253a4800e080b15b000ae8801e08113e3000224803a60c8b80090972198000808027d108b5e8802acbd76401b6abacb804c008001a36ba348802c14359000520800a67052b5480c6080085901a2e080022b1d040010,
  0x83655d00048c8038080032b00736c802e08128e30001b0805408517fd0001c8800e31805c00642c98ec0002080026b0d45a0801808462cd00017080041aa078001e0800b6504e1a481a60800eed00106081c00fe160010a08005990171ac8024080586d00068c80a60800c1100a66880500961b0d0000288040936468007e04ea5c02f0080e24300034c808e089ef65000060803289593c00282c58fc002408029bf0044ac800e0765c8004008b6ec900001880321cf63400220801387014ee08066137b8c005a877ce000261a6fb400703f1b0c01d607e4a800dc0929d000423e6124001eb11c50003c2b900800a4cd9430009c0858cd30001b880a80805f630021f8819292e6540372080184d002ec08010080248500a0208018034d70001408040870056c880520806fe9000f6c809e0801f0d009e68800a080016f080048101302d002a080027708002a5039c01008a,
  0x80223901af4480760814615000f7880660e0bbc008c04f6ac02880800167039404804608ef0800265150b4004221c698002408008051948d0800411b9c80036d052f40036080d6d9007770801e0e72dc015e12755800120800b9932053c811208000c50f729082cc08120a90006688012a9d764002a080007f07634080180805777008350800a080cd09000a5c808a080c28f00181880500804a390079e8800a67f98c00500984dc0006099998002a0801ebb00265c8022080060706ec10805466d4b8005408009850064e0801256b74c004447096c0010c6a91400c6080715f007b18802615b24c0054080426103e354835a081820057a08037d50019a480420316c8000c081d9dd000f3080301dd210000c034a880008080042d02db68801208030a902bbac805a04f75000160802149002274801401f4b4006c244edc0004,
  0x841f110001d480300d5ad4006221566800a033d09801d608015c5002704801e119e300010586530001e16d7fc003601fb78004208316f1000264801a08000c5b41810801608008230263c4800c0804c0d0149648012080094d065268800c3af3500006d5b7cc001206c1e000029e1d94005e1579200054049938000c080155f011ee0802c0fe36801d4542f6002a602fe5400ae071dc8030c1d51200036030c040004c4659c001e0802329070e30803803e18001d208004a3323b2c8024080047f08495480120801c3d0077d080360ac85400200874a1f00019c8012270860001c054948003220213c00340866eb70000fc800c8eff7400122d67e0000816e1d00004080461300073880ba08007e1007a9480d27b10b00002132b240012080050900764880820e31fc0188,
  0x9e6f58000c080010f00ea608008528430000a03f054002008002bd005b04800c081543f00022c8106080006d1953d8802c0818883000e0080340808663003c7880320801609001b448052055cb00032089f5b30000d4805a1d0e58002808037f707750880660800853048da48036081242d0001b083ec084ca93000088803a5e1c94006e080004908002f90c479900040800a817f68c080120802a5f03d53c8006080102b04689080980801d630055a0805e088d98f0000cc804208000f10448e0800808faf5b000010802a0827b3f000064825c8f763c00440efa1400340801b8300096c800e02ada800240801e3d0554908082065274000608000c71564e080aa08007cd00224c8048288bcc00300808ed300a3ac82a60811401000f10817402622801080810111000cb8804008034bb0011288036080064719677c80060833de5000660808c815ff800160807a65004074802a0800de522822880027e2464001c080055700cb948078,
  0x5e3a000280801433038730808c05cbd80004a7d0900054073c3800120804e4f00731480081d3e9c009607ef2800d2080269b0f719c80420d7ec00268ad4b700242048ebc0048080035b098d64802808000531300ec801e08006ad017430801408d1e1f000028803408068ed005940801e0800db702ed348012059e20002008010e701c6a080120805f9501cbec800408544af0000cc802c0a0d14009a08000df0117a8806c0800595010ef0803c08001d300ca08806c0800e8708ae4080021598fc008a08031610374c880de08079a30002bc8082083c85d000168807a04c954004659eb480026080094f0068248064080410b000b04821209e39001c6bf2524004a062630002e0e424c00146537dc008821b5ec00300801ea1008b5c800e08001bbbb66008042bbf45c002809120c008c070da402ca08052c3005f80801c087856f00007880a8,
  0x80136d220da086ba080057715b424800e0800bf5090910800a0803c5301937480e0080817f00761c801c08233d500021c805408172990001bc804a080007108000f1221d29001808003e50786e8806c080015d027100802ab93e64007608051f5000b40801e08110410001a4804a4c6570000691ace400220b96a0001a031a9c001c08013872337e48002080089f395710802808001f72fefe0802a08dc74b000054800203de58006c0805c3900a390800c0550b80064080009508000ad16cad1004a2d8344002801aed40018083e4d700011480620803f3b001838806608024dd0051ec800a0800b3f07d9b880c80800c89032c3880baa0b10c02627ebf70008c080038b03083880060801ba712ecd4804c0833ebd0000b4809008010214c860c811408000c59ae71480fe08005990055308060031510003008023b1000950801e082cc17000074827c01e3040004080031d008e148084083de1d000384805a0801d09007d28800803ad980024,
  0x4c1074013008b2fc006601b10803f63f8c040182084fb3100008880960800d0f031604803a080279b013de8815eade714002e13bc00006808007b5015ad080100800f2965ac308176080b729000184801c0806b390005dc801405251c00480801633000db4800a0809d150002a0802608012d100c9048016095a3b1000018800207f85c004c0814a4700254480626269d800709e1588002a04f134001e080011904a1d8803e03437c00b4081ba87000644845c0cfb5c016805f8ac00f4561114004e0800edb0121f8800841e448000c080293f000ac080120800fa70bd22c8004144a140062069e300030080062f0084d0800c0807633000268803408004ff0060308090055e30003c0f0ee80018081102d000c78801ad2e1bc0022631a70000c0800cfb53305880120a68540014ba70b40006080669b002ec08088073bf000a8,
  0x8006a19cc99c802a08000950d98f0802a08d1a4001e080017f2f3d00801404b218001c08010910405608080607a60002a0a63c4003a080032b0094f8804a2a7c6c0078080153d0093f4808201e810003c1764a8007e4c14240098196e14001c080141b0bc3c4801a02764001368984ac00260801c2b0010d8816809f122100000880ee080125314ebb4806608006a3003090803808185950023e082e8095de2300001081c8080dc930003408010071760006e0809d01000a6c80100956dc001e0800c61046c08800e0800443468f2c805a08123bf000148806a080024b2e2624800e0800469a668e88072138f5c002a080665b00037080340801529000b8880120804111000384803601b31800603ff31800360817c630002048072080178d009468800605cb2c002c03da84004609d7367000018800608000e30166ec806ed55b3000a0152670009c08016972473688062,
  0x8d2a4500004c806403b12401040801951003e5c805e080de4d0010c8800e44fb6c0010080064d0069cc800e0c8ae0005a080138700122c801208000c108001251f88f9005456d8e00028123b1000440886b79000098801c0800a21003390803c081678009e0cd0a91000004822008003971a406c80a22115a803dac3c4f40028080015db44efc802074bb94004e080187700f2a880840805077001fd08094020508001e0800119757d9480660800fbb01a340804e08000970a887c8002080006702bea0804c12b6e800240270c00006080051b03fbc4808a050760000e080289702a8bc803008002a103b894804622ae98002c032d40001008001013fd4a0808008000e508004b1028061000c100003b2953d880c00802ce1006f88806c25283001680823f930003208208080003b08000c5cd8cf1001808046cf002220807234697400f208163990011f883640812f71000810800e080b8930001fc802417ec040064,
  0xcb7d94003c08093d70101d4802264df580056080bbf7000214802e9833400216081f06900008486c608000b308c41880029cb65400300840d150000a48012080195b032c80801e279fd400be0805c7d000438801ec10fd400121410d80014a1b3c000849122380004080035f0601b080263a819c000c08003a106b584803a080a65d000198802408002571c7d30802008004ff2396f080480800623005840800c0803e1104c8c88010dd5d880002185fcc00460398e80002080146b1e5b9c807e08001cf00c418802811d618006e080057701430c803c080059900c88c8028106ddc003e0800047319a788042310e640042080100f10ac00801e0ad0540010081d7cb0000b4803e08010030ebc78837208000491c4b5482a40800f43008a84800e1b1ae0001e07c99c00100800f95001dc4801208004c70173a080a2080004f178194812052d2a4006e080010f22ca00807e,
  0x176a68005808000c5074d78800c6f5a00001e08000c1080015b01bcb5001a60f95000160227ac00304ffefc015e0801d9f01a6f8801608000ef05c16c80fc2b7f7c004a0803a5b007070811a0800a31cd58d48012166258000c021b60001608e5c430000248024080535d003c54802a0801f39022c6880b617e94c0016080240b00c2408038083137f000230801e0803b1b03418480522bf1700014081e265000248801c0801c19000a5080de0800b6f5bee048024081ce47000c84802a3586080002031d3c0088080629f000e3482dc08918401440f09b400623cfb60037608034f101d1848140102cc40040081c2310004bc803c08001af080021d02151d00204716ec00121b9d18006c08000bf8b6f008004080038b0c4b7880240813f990002d0806c275a18001801ac28000239dd14000604e778004608003370122dc8032064208000c080031d0115708006,
  0x8009e3001860801208004a3053cac8014080024132c1648028080019907a5ec803645bb38004e080014b7f4694810837cadc0036080008307740080021b452c001c055854001a083ed0001208064c100b35480340808699000b1c801808049e10011348014a6ac8c002208003130c2b98805c02c81000540800f07607f588034129c60003008172e70000c0805a08009590570248002080017b08cc0882322f05a4009694564801642d4df0031809010000de48d2c40006113548000a0858d8d00009c805a0eddb00024080db73000588801408002ab01c600801e0812e870005ec8018080783d0009948060112474003cde010400400993b4000c08005570041dc800e0cc4b800065ba28400460801bef03dd10801e080045d68138480b408005d5053a0c80b408a1ec002a159ed0000608002810d998c803c02028c05ba0801a110039288078,
  0x8002e7009008805a081a7d100127480040800209031d0480a8080049309e0348054083a3c10000548014699df400123afd08004c0803b21006d8084bc080001f078d9881a43d554001ce0865bc00020c06e000cc635048002a08063c10188e48022d9e4b00014080044559f10880460800bb700bd3c808a0851ee7000138801a084459f00016c8046080001f130b48803c2ca570000cd89258007a0ab2b40006080172701ead88042080214102546c800408018b307239c802a080c6dd00070880088b08c8000c08209a5001630802a05f71400240817a1f001f0c8060817814001c2839ec0098093682900001c809a0800139486a688056095bcc00cc0258040276080da29001fd881e00808fe100096882fa080a22f00017c8016089088001e0807781016f148008080484702641c800a06cf4800a4080094900c0e0801c08079f30034988024301b60007848d2900048,
  0xb2914004208000ef080021d04ac41008008013870790c0801e0800d8d0041fc809031979c0066080335f0008f8800a080564b019aac803208000f1080010107cd61006a080006d07731c80a206f3a801e801b508010c1738e0001a42bf2c00600800fd1016f9480641744a4002a0804b85005bb081b09f2af0000e4d8e04001608092830047b8800808e4d800180801051536638802a5acdcc0012080109100b5d0802808f460067e0427a4015825a554004201bf1000401d82f00014923bd800161dba64000808030950047e48022082e48003e08019b1003cd480420800581172d48802201d4cc003009a172700000c8012080037300b7c080301f54200050ab2240000ac1c434001a5a1f48004e080652f01172c808a080006b08002770269a900660867a2100022480341770e400120644d0004207a7cc00240800f072d4a948086,
  0x8016690310c88060080358101300880540800cb965295080320802cb30018f4804e0a2350001608003590da97c80481505dc00128a00f0000c5f4b880026090087300001c80a6080501b009900813a01f98401500808bdb00e734804627fea0003666d4dc000c0803fdd0054fc803c082554100006c80445a9cdc00a60800709012f30802c0807c1b0151e880c40ad97000f20803b9b005f8c8070080538f00393c8042b8d2c8005c2043b00054080134f017b2880e20c777c0002a5a0c000341496e8005ab87064008cc92cec003a0800a39004c38803e0801a6b057a04800a444fd8006001a658001e08010850858cc80a8051eac007a0803509006fb8803a0a01dc00b6042518015c080c95f0051b0823e083dbd70003b4807a0a8bc000060831bf1000794801c07e354003208057c5000298802802029800320538340010,
  0x2b71400042f601c001a029608007c0801d23051f3080141edc18002208004270116dc80320218c00046ba56dc0020059d1c001c01e1ec00540a8cdc900000c8062028ff003d80800bfb019a60816804423000cc01b5c800340800bb76683708090080d62d0001b0804e068ba4010202ed1001c20829f23000744800c255f54000208003551d1d30804c6402a8003e0831a63000184805a24729800700812b3b00013880240822a870007808030080063d01a3a0801486a2a8000c084122d00046080520a9f73700000c803e0825f330003408060080030509dd00803a0c0c3c000e0802fc3008a50805a88bbe40042080c2110003c8805e655bb400661b6e70040a7fcaa401060ccab001220800e71031934801608003d1033d20800202c66c006c4b47d40132082941f0006208042950f8c006a080a9a3000d988048,
  0x14807801420800d037270a4811c080035f6013fc801e16dc9004de0804f2d02e5cc806603e9280008080049d005f788054030770001c0785e800560800269022324800a1563d8003608360770000548002678ad8002e08281d50008ac80320840397000118812a080aee9000234801e4154b8005c08000610ae2e0801e46198c0046083cccd0001688090080075517b638803c0800b2d0837008032080c29f0002248006080004f63b69080540805b4b001858801008003f106907880623a3afc00489becf4002a7b742000a820a670001c08006f19f35b8805605bd440012087a60900008880a808ca26700002882c8080246b056328803e08004930bc2cc80941ecc6c001402dfbc001224bd28003c039080002a033d7c002883e284000c085775500024c801a080560b001270801c57bd48007e080665b00125480445825a4006a098100021e,
  0x80135d00334080340803dab0292388006083049300042c801a080014b01b39880460dc16400300809025003954800803369400b420ceac000a30b2e000302abc40000604305c00300802d3b0174b4804208016e114e4d0806e186bb400340a3b24000e0d027000580483c000d2080106901f14c80c008004d50415d480681dbb340142080006703bf8880da0803cb5000494800a37ae80001e08e0617000024805008022e1001e4c80ca5606d0051202842c008208003ad96a15880380495b8001c08002dd14b8c080200849fa300040080c4081a0ad000e888018a683d80026055c3c004602b1d000240800805177f4880020801433150a0480040972ac500002480380802c1700c0bc807807f8dc0054080028700d3ac8040080008901bf0c80b00803df300367c8004084166f0001d48048080b82b00021c802c1595e40054080db1d00041c80a60800b573fe6d080a4,
  0x80c385000264804e083c8d5000348800e08135e900055c807208020e3003068801e0333ac002808047cb001ca4800c08001670800191042c0d00540815bd100078c8092080bedb005d9880d008007cd00d5a8802a51497400aa0cbed0007608005cbc9b5d480d8080480b00068484ac11fe7c004608002cf102390801816eba000500800049215000805e08004b114b5b4808c0801343006014801e08012b30152308022080b1a9000684803ed58dd0007842ac400004bf47c800ba505a7c009c0300fc004e08004490d30b08042080085900399c80260803aa50005608016082e181000264807204acd000020805f7b0030ac80227b81180014126fa000b408005cb02b01881500808c3901268883720803cdf001b64800601b8080336080181d003d7c812c080610f0004c480226191a0003c055458001223583c001e96df08001aa7e204000608083b9002c48801c0802dc50077d08008,
  0x18ea90001e0804807005d3c80088d4e4c00308849840022115740003c08629800c608d5e2f00003c81bc08129dd000414805a15d11000300810079003030802008001cf03b5d0812643a99c00520800b15001e0080440800fa10536188016100000b53a804803208006cd2664e8803036c178002408004d5003a4081001c2b40005c088bab7000098806408107530015c0802a082bebb000144800e08009a3005e308054143758006608b8c7500004c801208225ad000928834e080c4eb00131c82b209de88005e080ae9d0023f480240342cc00060d4ad8001a08005d11574bc800a1847a000180800191013770801a080012508001b100c225001c103674005408005ad002e448012080055da1380880aa106c4c0148080157f00a86c801a0d3e2002d0083f8dd0000408042080029501c354815c080b683002a0480880ea00c00120801cf3005430806c080401b0035e88012080b443003b048018,
  0x1627f8000c08037ab0016b08032080f03500022c8018117f64005e0831327000120806e06a64c0138093dac00ae11e7a8034204663c000a0784e0002408135fd0020e8803803bf08001e0800e8714174c80220862699000198802008001251585d88016576abc00060800727008670802008003b30ab1308324088b980082d9287c0078080492b00b55c802608002f5b333d880701c85e8007e054e34006c08017d5089694801809651c008c0800b6f01f87c80100624b4003e0a93d003d2080044501657c800c080386502b6c4802a0812445000400802e08001f738391c801408012b5003844802208026cb0b55a8805a0e562c001e0779b8001e080015100bf4c8002080363b004318807e6a96cc005e10dbb0010a08019a9007d1481a2080092b07fc988084100003b080006503db310044085b1dd0000388130080351d00343880480843c3f0003d88044080052f08007d30043f100a0,
  0x8002590800419009f250066080049d056970801e0804bbb00200480125374b0001408028db0296a88018106c5800120f6ba400dc10896c00ba080047f009ac8801a126c5c00e21a8a10024c3b20f8009008000a708000ad2ba299002a080092500291c806c159bac010a1fe4a800881acad8006208095b7000d4c813207e56001aa08044090348bc804601bb4000f8050270001044cf10003608006a110461c805a032fd00026080009d080011b0334dd0054b9e334006008001bb048f4480400e922c000e08d5c0004008009a91d43c0806208000e50386e480b408024d9003c1480a85443e400ac080048b01890c820abe29d802460800581003eac803808030ef008fd4805a027e98003c080090701b8f08076080037302b02c805c08001cf073bf48076080963b000ea0802c0839a4b000098802408003f1005d8080100800e2700612080180212d0009001fe9001a4,
  0x8050470013bc80240800e8f02e8248026a024d0001008005cb0027908038080017b080033d00de8101ae080008908c58c800805a3140060020c4400780802527002504807808099fb0001c4802e067368002008005c900b2b883900800511aa1b6880581210680006082a82900006c8048081d4a30004ec804808008db008f94800802f9a4023a21a4f800045a84900078084da9b00012080182cead00048080044906ac2080180c2c10003008514930002108014080136d004a18800a3231540012080909b0121b0802c0cef98001208001c11f1d34802e78049800ae3eacb40030085573300003c802a08008dd005628803e02a02c00588b4eec015e54cbe00198080cb990004108034080147103712880b60800119080037101a1d50384bb1a0400d00800d87004a7c80c608005db2f73a8808008005a7016f88801608000c1047694807208002a1005b38800e09dd5c005a0800de52514988016,
  0x8043f903f1b080260803653000b9c800409322f300000c8008080051701a28480a0080224f0014dc80180801a7b0011dc8006080002b08001850e3c1100080a77e00016026304000809910400ae415a180052083276b00008480780846a03000114838060b29c0012080076d007c708024080b4f7001aa88010080016103eaa880140800dab6cf20080dc9706f8000c080006b0231f080321286cc00760828ac90001e0804e1d4abc011c2cef3c009c2dea5c007e0801e2b0010a8828608011630cfa448084080031300c00c803c03e8a400300803a87018024808a080259f0005e88068d32e980024025f400084080047f00953880ea086c05900004c81ae0802fc300b44880d8080159706fe28812c5683800012080069d0066b48014508f1c003601be48001c0810ec10004b080140801a2d070148805e06dee40182080044f02127881b091f6d80010080268f02c6b88002a7b5340040,
  0x809af70006908018080001f6c9f008056443f540126080028303ff3880a008000fb30d9f880561e91b400220802db30013c880560864d0f00008c80d2086b2e100011880045f4180009c080254f04d3288032163fb4001c08016af00a85480200805bf1000dfc802a0800bdd020e28803a08008c316b2648030de249c01880804f810009c48306093db8005e08a2623000024803cb2c434007e23b48801940800029080009d80ca7100d60a3036300000c80020817d4d00182080b4cd6508003a1bb9340030080035b73c04480080805261024f8c8036080988100f0b8801c1486b0002a0638040006082a7c100045080900800a755ee51080447bda680082100007150049c81880806139009fd4829a081f8610002208090542840003c100001144d86880101a3c28000c1b3690006208022f70018ac801013ecfc0090080aa710009cc80720e1a9800f60a0d1c032608004a35e80708010,
  0x298de8012629a9e4006001ad0c001a081f787000b98800618f66400340872dc70000848032192dc000300800a219129e0801e04af24000a0d0c5000960800d1308d7d480320800191080035b00d701000a080072713c89c801402ee64002a0803ee100e950802e54ab84005c080b131000d3480ae08032ed07d80080f6081ad3b00157c812408003d71a63ac805c038cec00884128b4004e041aa801320ab673500000c805641a7a800dc08000970187e080080800fd1008470804c22cc6800067b26f402ba027a28009c08008690b7040808a08012290d03e4800a080013300bfe88042080c317000414805a1163a000b012e78002d01807a0010247e5a400b4080010d08002510405a5000a578ca0009c0819ce5000f18802a021534000c18dac4001455ff2400107492d400240803d91020964801e3305d0004a3c592c0016,
  0x80ecc3000c348102024db8002edaf694003e0800943004970803408008c30c0858815c0b26b0004a8b988c0036087fd0007008000590379b08108080019115df2081b21a2dbc00c4080618b0145d4806208025e10011f0800608046a900815c80460639a800b4036b10001e11ec44000c5e1f64003e14722000840316880018080247f095c788060080018502b02882101c713800700800c730a74a880780800e870ba40880300803929012cd880601da37800a220ac9c003204cc700126022ea4008a080233504b530803472c2580102080431f00086481e6080a9df00343880362f70e4000208002a108008bf005ea9003c0807c8b00119080587f4640003e0831f3700013c809a48ecd0007201c1ac00140a04cc00129f1fa00058300ff0004208009050045e4801a0804fdb002ff8803a0802ddf037b84802c0dff6c042a,
  0x801ecb0038d8802a10f8940012145250009c0825363000158807c08001c90800287013861006cce5ab800080538d8001e54610c007e08001f738e4c0804008001a3751440805008dffff00002080660908bc028e08009553771c8836c08032f30190a08022080f0f10002ac803808672c005e0801163001890801238ef2c000608011d102b1408020080006106ef0080a0239c40002008002f508003b9014d810034055968003210a494002e0800761152e0880200949ac5000038804c925c80002a5cbdf4013e0800bc300303080b4080052900ac98808453afc000540927d80008080889100bbe880ba080161900106c8040bd183c012e090458001c234300034e044cf400480249b4000208011a1009d7080d00800ac1011a30815e080094d014bf4800a080009d419a6080a40800241019b28806c1469c00070255ba000380216100048080006b02b720c02a,
  0x802615012ec4802607f61800580800047048828802c0813f25003b2080400800dbd0485a0800208002c5015a54800a0d0ae8016a01cab40016080015d11cbf8803808077050006b8801e1018dc006c08029bf0758e4800408299570003cc8044080380b019ba48018080ed2f00055c8012bd8f60001e0803b230026bc8076080009d080059f038749000e080121f001fac800408002950058a4801a0802ccb011aa0804c1f9fc8006c080305b01f530800e0807d4004e64d318001208187f7000134830408001c9939c0c852206edd800060801b7f002a6c806e080f0e3000fa080640839f1f00070880260804339003b5c80960809cf1001de0802405b23800280805071005b9880060800da300146480a412b74c001815383c0028080021d0db4a4806808001190184f48006080246b000c28802a08017d5005bcc80160800fd1006ca88006257d9c001ec74cd0001e081217300077480480800517006054800e080033b08003fb004dc90030,
  0x8d214000ac5f5e000060803055017064802c10e49400b23295380002080594b005c9c801203bc90002a20f5cc001c73341c00200800b03001d44800c0809b2700163c807808001a302a254801c4c659c006609673800260827a570002b4800c0424fc003a08000a7080035507548100383c895000640800119080017f0227e900025b4e9c00ac155a0c026c080022302691482e008756c70000e482ae0a2bccd0000088118b6098800380428d8006c2c2580000c083fffb0004d880280deaf8001e080063d016e5480121193b8002a08036bb07c7048018080f59900129c8024080098900f0b480860304a000180805c3300365080780801241001840805e08345400140f97c4007608001cf21f57080da30e45c004c080522700188480800800e27003f8c8028193b3c001a08004d56f75e08018094e93f00001080a6080044f0c60e482160367380282,
  0x8008f506e0a4814a0800f43002518809c0800d8d598250800c08056d50006688456080003b080021d0e3ced002a080349700209880280801d9f00bb68805c0803367002f50803c080092306395880100802eb1003f488030c63318001808018f5016458806245f13c001c080002f2f23748048081515500021c80780804a1d0041dc80d2380a18003c2fb4d0000204a33c00100802b31000fcc801e1dd270000c08026ad09fdf880b4661e30008640ac9c0082080003d6294c080120817acd0001ec80bc0c90f400222e7fa00012081526500354c803c09ac64b00000c8030080024b2c103c80a20c222000d40805c47003bc88004080285b03a9b08042486b34001a0704180018063f08007c0cc99000c00c12f000c008273af00039082dc084ee80026080260f03b71c83d60d5d20000e139f24001e8e2fc80084080b17300aa008018092210001e0800b470013b48030,
  0x800d5501b690807a036c2c001208004ff754ca880b43982f00006023714004076d8a400a208000f1014640816204f22400ba52e2e8021c11eb3001bc09989f100001880e602f21c004e080d9390028d0813e080127d001f5480e4255ed40024087fd9500003480180faed4002e02ae8800c645c534001208051d300124880120343bc0014080763d0002d480780801741000a9c807268d038006c080067901d8d0801603df5c0014092ca400462d6750017a1095b4022e0801ff3005b80845601c1dc0014044cd4007e08036f70054d08006080b0b1004fc480540800e2f0316cc8040081962d0000e48122080ef9f003118802408162c700049080467effe4002c731f0c0010080187712567c801e0800239080049d0171310050043610004c080094d0f6108801408000ef0176b0800a08003f1021b4c805008097490094fc8028080042d00af8c8278,
  0x80092f003ba08032955b1c003a1e24a801b608000df080050303f1ed00c6080020902301080b41b2c58003804ee4800820829dfd00078c8062080015b0990b0802a6d0acc003a088a5800080ef6c80018039e7800280800293a9dd48807808075910023e880320800f47001ae4802208001b1080020b00f9c1000602cdfc000e0801cc917e838800a10000e5168ffc800e0800b47052978803c080b56700373080ca0802795000b1c80c60802077001710803808916e7000020811a08029e3000fdc80040807969000bac804401cc9c0028080377500cfb48066080071f050d0080f6080207d0552e4804a08000d3080012503fc81001e0800d3d57aedc80548daa1403720801c091723e881ae4cdf4c002008012b30898e480240b7bb5f00000480280800f2500bebc80020801df90fe38080828f8464007258c45800062d6d74005409496db00000c800e054f08002401fe80004208ce17d00008c805e0800029080004321ef410018,
  0x25241800c48dc4e0000c0886897000078802a08123d3003d8c8006024af800420b810400120294c00066080046300ee8c8006544bd8000c080043f15a3508044027178005408044f90012a081a8154bf0048e1cb50c004204a4700034080116900ce588012080a4570013ec80140800959013b648046080c1e100825080200777d0001e15d16c0034080316d0010bc8006082383f000f00804a1701a4005a0e5118009071a26801720801a69008b5c803c0a812d300000c805408008ddbd3b7c80080800fe900355c803411190c00b60802b6d000790813c0a6ba8007a44080c004c0805a1f001d1c801e080edd7000810803268b88c0004085fff90000e480422fb68000140a365804f60824b390000fc800e464590004690adc400ba0287700050080b6ef005ef0800c5c6638001206bcfc0034080d0ab0033548036,
  0x800dcd031db880b47df2b000ce5f842400c008016ed00175c80b4a105cc001e3a1fb0000a080028710ce6c80660800e271af85080b0080563300dc7080ba0498c4005e082688d00012080ae62313c0048610d1c009c87fbf4007a0800c73002168802e233394023608610e50000408046085044900006c805a17fa000044112e5800c0022ac80112bc013c019a08cb5af00002081ea081542b0000e4800e8e3490005814820000d2aac904001e0b8ce000080807ead00095080060800bc3738bcc80120979600052080215b034efc80260e3090001c08000f108002390bd499002c080c28f0007a080280a83f00030080de6d000990815605736c0332090c8dd00002082b80814e87001f1081001159b000aa0849b0700011c80180c19aaf000004803608027170197c0800666fadc00040847555000114808002065c0036080448f005fc0806c,
  0x8b0bbd0000348018090e1400280929f4000608004a906244880864ba93c000a53d588005a02d3e400a86e83a4002c38882c011e0800b99002b2080900814f81000600802608007ed0352fc802e038958008408000711b021084bc023ad8003008000fb0b1918802c080006d0321a08018080005904b1d08010081c6a3000090809c08000bf06d21880ae0800fd9001ac4803019f6ec0026932ab0000c09e1d05000008807e46588c003c080006d03ed448010046be400080800449004fdc80fc080037707b6d4800a61d1a8005009e0c8007c02c370012c4c5858000cbcf340005c01c5b8002a08002330f2e64801208001d308002a1046511002e0f64a4005c08006add2a49c80b286bd88001451e99000781b920000f026cf60039c01d60800160353dc002408040b10056f4800e080002f08001392e4129000a03f6cc00c6,
  0x8090df000e9c803c305da4000408116ad000234802604b56800280a8d9800140673a000940987d8011608006a306628c80041bedb400381f21b400660882cc7000028803a01ce24002a080113905fa00803608d71cb0000248008076e04006408000c505844c8032255728017a08000efb0999c838201c860007a08035a103131c80220804c8d00bad8801477a7000012094b75300001c80ee080001f07cb0080c80805441000370831676f58400180800a996166148050080277f01fc04800a20e6e00024080005908df18802a0800469010e9c801208000670ba720802008325ab0000e0803c039098000a08000610ad8ec801208062530040b080546b05980008097f880094040fb000080800a39031fc0846249fb7400481b118c0114080cd0900254c80102f34cc000e267908002e44526c004e080006b0336f080420800b51004cd48014,
  0x8000ad080017b19185100241fd898001e0ab6fb700000c805608095cf0006e0800a080013d03fad480201e4bc40010028bb4002430201c00500805723013f3480ae019f5800c43be1a0000802bf3000300801051000eb08016080df130005c4801408003b3095624804ec01c000294086127f0000c881e476f7700086715754025208004cd08a4a0800c0816f1b000bf8803a085104006c0800bdd00666c800208afb8001c03a5c0001e0817ef900012c803c0801537008bec8050080e91700535c8040081133b0002f480062b74600068080026b362510801c66dba800120857b8f00029480660803b4500db78809e02b804008e0826825000090803c080103f084948808c080976f00040082460bb16c00640806011000414800e0da27000040800449008e9880980801697000d5880100800cf100e44880a2526d94018c08b3bf300005481dca3822401b408002571c0764808c,
  0x805cbd000e70804235f0f4002402c88c001e08001cf0838c880120808be100027c80140270d40058080041b29c1248018080534b0096e4801a080060710df38802a046a2c00467bd578006c080018527add080e09401f0052c080128f0abac8808c080028310e020800c080df85001388801e08c41fb000014805e0800de70ff330802608079f7000bd4802ece5cc800842ec7a00014082094b00084880222ebad400180393cc00f2080230900fbe0800a080a72d0077c48026080425b00838080641def38001403d1f001300279f000aa0851bfb000074800c080004f043c04805408b33cf00001c800a0801f51009078804a13f964003408028c1000ef4804a10388802f208038c500a98c83a4080038b004b1c800408001a301599c80200b7944000a08008a504f830801e08009d9031d1c80cc08001b1010704800822006400b2080008908002810fd6390002080085f001cf4800c09929c005e,
  0x20fa00012080010d3f4af4802408012cd002c94801e021eb8000c0800985003660803208004d517472480840805107007d2c8010038604003e081980b0002f8806608003e5081ae4801c0c194400022a14b00016dc86b4002608011d7107ca8801c08046090259e08078082814d0000f080145a359800fa08000e905c2ec834808000a755a3ac802a08014d5001650800c0213a8001a02a29c003476e80400b627b0b0001808038d50103a0800a0801c81006d2c800c080151f01ebf480500343dc000c0800cf71f12cc8030049c3c003008023f900068c801e028d80001008560ff00006082de0801ac900f7b4829812bd240200bbf78c005a75934001aa08006f70a2364805e08106bd001230801808000df1d1180802008026ef011440803c080020b0096c88004080004908001eb4479c1001e08134b700050480080801f0d12c23c80160826eaf0004688026080080f03f7fc801c06c96c002a,
  0x47fb78000a01e51c0024080546b00396c8014c02d1c001208028bd0021a08096141de4005e08004bd0056e880b420de7000f808023b101dba0801608649a90001d4808a080a1c50014a080260800e9b01237480f608021b3074668805808001cf03bef88114080006704059081b028bdb003b60800d79004cf480a801a2c4003c081144900010c804636d2f00024080384706d638801e0816739000edc800811fce4006671029000040800c41028cc8801e0800bcf0027fc800608001850ad640805a0cdd04004208018d1003e588036bc673c00da20fbd8010e0802ff900356c803408001c001a080052f027dd0800a080004308005d506e3ad00020807079000808800c0800065a21f00805a08016c3002d5c80120800905031d48802a6234ec0088080002f2a5904804a02941002e80800b65006620850e031a94006e08002831110b8808e080040f2d8a6c80140806f2f0005bc8006080045561a0a8807c,
  0x800d8d0012a8802c0802cad0011c0806a08142810006848002219a58001e038194000c082f7d9000364801e7a6f18001e407eac004c0e754c0074080013700ec2481501e18ec000a0807e7100f43880f206128c0378081643900085c81d80c18e40060080685d00063c802c17656c001205b1080018cd56e80004054cf0007406ea3800b80801ca300c4f8802408013d902bef0804215050400027fc3e800b4080548f000560808808009e3123a5080cc01e0a8003808010f1006c88802a08000ef09194c8034a340ac001a08003130390688042080d5f5001724802e08000953d7c28810869f7980578080047f00500880040dccb0002008001cf008890803002eeb000360bd0f40012d064c000302763a00024080b1b3000268802e080197900279c80300833aeb00014480860805507002150801e08001bb2685dc802e1812480038,
  0x8001c9030b58800e080bd0d0026bc802e01e540000e080ac5b0004ac80527bde00002a0800ceb8a336c822e08277e10002d0834219335c01f80263ac00666b535001d4d9de68006e08006b90146ec80360801d87026360801c08002b307b0488062082f1c10002248006080048100cc58803008024a1003f88801c080118d2a2880800e0802fdb00082c803c0812bd100028480120db5f80016c4f38c005a0846cdb0000488092080276d00d96c8012081d9650000e08022080266f002934808c0800137080019108ed0d004208a3c1300004082260806a87003474807808006a3005ae480d865ca24000801d554002a091b7000180800527450ac0802a0804229006acc807808077030008fc8424086c91d0001a4810819a934004a080c99d000ef0802e081cb250001d480120804417004530800204c46c003001aa4401180802777000c5480020e8a68002e0807a1b00308480480ca1f400086e69b400b2,
  0x2023940046080467900195080323812ec0022bab1d8001a08643f90001cc801e53eaa800302a9bd8002e08066310053648018615e4c003608013d507e4e080149bd51801600800e1702c1a881aa08005db00ad3480300815bfb00132c8054080036d08a66c80080802405002b84806c97b05c005408e114000c081de4b00022c80a0080121f00d1dc82ae191f68007808017c9067c28801c0b0cd0000c06001800781d6898013809f04800500479380010a5bad800ec08001330291e0803c08007f7004168827c0806d0d0007d080cc02f66800040d4eb000e60b897c007ec1001800120801b2500484c807608004cd00ab1880360261cc0018080074b01c3d4804808052ff000384802a0800a7f02a048802408006f7533370800e0800c2f01234c801e08002dd11bbe88028051318001209c93c0012080014b04b180800c04b1680018,
  0x9fcd8000a206f0cc005001f2ac00ae083a3a300004080100b0d60006801c5d0002271f6f4002a080d6ed0004388032097aa4001201f87000427fafcc007208320b300032881748058e0064808034d3021a3080160805e9f002ae4801e75ad280036080300d03bae480320800e9b164048806c0804f81006440800a080539500045c80a21067e80050031ef800104499b8004805bed8002a080035b0092c480120804f7b02df60800608005ad1dacfc804208001b1441f90801268f58c00628baf380036090a7c000608003290cd690801608466f30000548020a2df4c0030025334000a0802e39079a10804e0801a05017afc8108080092f00183c81080809e0b00162c800e142c480042051994000a08001a3a9ed20808c080245f0008c883d6065f7c022408006df0257548016aa2d28002c088036b0000b080b41927580006,
  0x1d171400120800c9d0729c0801808004093443708056491024000c0804b6d0003c4801034b47400d2097529500001881f4080009d08001013420a100e2694a64002c08001250117f48006080326b048358805e1853c4005c20b994001e02dcf8000c031bd0023a291394013808009070142c4815006de34001c0204240036080a585005a188048080091d05695880725594c4002a08001190b784080480af89000960bcdb400200837cf90003a4800a080052914ba70800608033c100bbbc8098080107900c104800a08137470017a08056035c0c00521e6db0018e080310900244c807c08082b500168c81200802c5706435c83a40299e40030388a9c0036034a380010086a00f000078804e095874002a675b88002a08030370005ac80241ad35400b6080029304669080300811fed0004708004085f30f000198801e0802a01005e4480801764d40076,
  0x80005908002572351d10006082f3b700006c803610000ef019c98800c081019f00198080380a5cd000d008001f72120108006aaf09402300800cbb003814811e08000bf08001e707ab990032073ec400040936de100000c80142ea0ec003608025d904ec38804608129610019ec803e0801885001f408036080738501d5cc8072080017500ed7080c008018e500569082ac080005908004630ade49000a08a18c004e08009a30168d8805a0801541000c848006080001708000f11b0bb9001a08111e900016c800475594c003208012df045a48802e09d3d5b00000c801a080191500e498801e08026ad002bac803ac10a8800783b374800c29b2b0404540800c1113aa2482284dd3b400260800751018bf0805e272ba4000e0800745012e48801e47b0dc00ae080d12f000220803a1200fc002a08001bb0a22e8803e03d3dc00060803ab7007c1080ca0810c1f0002048008080033502812c80180808285002dd4801c0e35ec00d807d7540018,
  0x80016708001c1105e7d01bc32259c007a082b73b000488804e0805a9d01a72c804c0803173008d0c804203e490012608bcef700006c802c0fb18c0060109a5c001e0832909000290805a08000e92cfa348030088ad7b0000948024059014007e080177b012dd880124808bc001208006b90028f08018080005308000e503aae100120bee640016085b7ff00021080a808008690045c0805c08402e3000088804c730d70001e080062b854184800c0832bb7000954809e23e420001e10465400369e3458016602cd0c02363a4b0000040800a85025ae880203a5298009c080011b06dd80816c01f5a8011608302400e80c855c001a08004493d33a8800a0800f43003c3c80025e9ea0000c62fd38001e08324d10000c48030028e34001c0800f25002ea4805a07fbc00084080946d0009188056080f0670001b48018080025f4f09e4810c0bcafc04be0819c450024f8801c,
  0x801127517088802e08009a3586524802c4cea1c003c1087b4005a08021f1071468802e080027704a394801e080035922f470806e01da74000a08027c100618080c20ba226300000480781838e4010803e9140040091915f00002480207b17b400300809ba100746c804e080089f3c8840808201c584001808025e10197dc801e08f1f0004a02611401ba0651a8023c080682d003a10812c0b198a7000008806a0801f0f00f7ec805608003df08006f10041d9003a126cb4001a866e3000520800f17457284800803fbd40022034c6800d20800f290a2144801208007ed58953080363e86ec001208152bf00048080d82ebcf0012e17d0a4011a0818c2b000a40800a08001a508001bb00ec1d003c5b521c000c01d304004e92340000480800be90129f080ba0800ad900cc2480080e2f3400240805a1f001d5c8090080f319004c0c80d615202802d8080065b0760e8809a,
  0x8001750907e0816a08cf7400c008086d100021480880800bcb60eeec825208034f1019a88802c27d4c0000a068db40050858ed40010022b24003004650c004e5d3090000e494434004624c678004e0a071a900000c8098080048bd50274803604b4f000540a3f9b300000880a25a572c013608061b500a998808c049ea001dac05a2c014408000b308003e5051545016608d978002a452c4c00620804e2b03070080300b25a000220821211000714800818860c007001ab1400bc08038d7009c2c80520800a2165bd70803c33a0f80008080010108001151e40d9005e08006175f8a7c8006080029363ba00800e08041bf00868480d006978c0074082626d000124803408465f70004ec80260805a0d0005188004080045502736081021b2f4c00f23db398028008081b30004f8811608ba7401ba08054a90002b8800608008db007fd4802408026cb011f04806e,
  0x841bc8011208001cf03b27480385543cc0220080a65d00069c803e08032ed0033b8803c0800b230080c083780802605076cd08228080ba7d00028080300800dab00c8e0801601c5fc00720350d000304b111000060bb8cc002a08274f90000f0806201a8940010080317f029de4801408029a7007f24809408007730048248026080041901171080dc081da05000078800c080e0f9006c00803808003293e5af0800408584590000a8800608449c900035480cc0800fa300e36480480625740024080468b0006548086080003b0478008240080121d13fd8080a80925ed9000010810608053ff0006cc800e1ac468004288fe640022080ea6d0036c081040259d8001c080009508001bb0f99010012081b227000a1480ea277698003808000c1080010702b4a9001604ff44007808004fd00a50c8012080018502d078822e082563f00036c80a494f39c007e13b9e800b82f4dc8011401d460007a080c4cf0001548046,
  0x80008908000b30b070d006c08013190b76b480060246900006092831d00003c80620833ded0003408064080067f0607f881040767b0009a3e232c00aa08507c7000058810e4c50d400ee080195b0eac90806e08000e90800283019a3d003a080021d00b3a0800c27bc5800bc08001334b4130811e2a0f0c039e080b65700237880466d581c000c061bb40020058e1400040ad1fc0002080068500e2b8802808004fd003f4880500800be101e938800c08006a106926080701c3ec0015c0854b17000138811a0800bb908748c80243cc7ec00320cc6c8007cbefad0000e2fe4ec001001b9e40006084a1bf000438804403902000060800bdd0b84b4801e08002cf00bd68804c01ab8000ae080c73100143480361dc268001a36a9e40010080783d00b61c800e020408006c0802735000d3080120800ae74202fc808242c4f8002c080632f01d590802e0800af3010be48086,
  0x36e6b4001805096c001e0233e000a808002c508007b5005871000a0bf8ec008a3f9c7800666a6ddc004a61d8b800940853200020080409100b4e080548906a80004080341b00495080a8b6b020014c1cc28800c4080009508574081284be4b0006408006a100898880e60a662400280bd06c000e03d3700018080c9df000940800a080022301e72c80c0080028706d794801a0807195011cd8801c080438d00114080060855115000234801843110c003e1638e8004e080221b0085f4812408001330990fc82ca0800d0300b190803299efd4000a7760e8004a021134003604cbc800d0777f18015c080062b28944081c808006cd17f310800841de20000608a138f000044805a02866000240218d8008a08013d5000d9c801008108ad0026dc801a200000b294470800691bbe40030080188f000eb480a208097cd0002808046,
  0x801d7d01f3ec80180804333015294806801d7ec009605d14000820800e6b0061ec821203c3680016080067f00ed6c801208002f508003ad008299005a09cc1ab00000c80780800a818e91ac801408e2961000074800c0800061057224804e105ef80016080032903852c80080fad14002e0c45f00006048abc0012080062f01260080061fff8c001a3409400040080172300264080241b1098000c08020c50040e0808008022730aece080d60801147335a6c80cc0801f1b0009fc806e0800751001fc080480863d510001908028080001d150ae080ea086556100009c813209355800660437dc003e45aae0000a50a7d4001a0770380018080f7550003c880cc08009f50a0150800c2fc9480082080846500119480bc08011270071e480a6080095f017fd0810e080017f9245f480140dfa440012080b5e7000d8880a83afb88003c05e9c002140800607467f8880f8096c08004e,
  0x51cfc001e080a0db001ba88030033858002a1f541400080a5de400220800b2300819080621c343c000a15e7a800722f4924004e0378d80012082307b0001a4803c08024df002634800219823800e40860d03000050802a07f45c0046d65d5000740810a03001538800408009350db12080260804c330019b480663b124800d00800a3d00c738817c08000890244f0851c080055114135880723243ac00ee08004cf04639880e6d31f6c005213d358009601d9040012079518000808002cf0512f880040800955047b20804208097b1000894800e3e09c00034080265903772880086de9980028235d5800200567c8000a1a34e4004a0802e250128f0803616aa74000608018550d5d588028080098512d1b8805a90c99c00ba5234a0026008034010011e0839608065f30010f480460800c9500d5488014080018d809300800a,
  0x2b404003e080f341002f30804008000c51a901080440800e2f0162e88052080008925d82c8014080038b02971c80820813a3f000858800607874400080800653006494803608c330001c0800137164bf8800208004270959ec80843aa734013608001f308002ab0157e1020c0800c891cac1880340804ecd00d7a080c8046370001c4c9458017605c834028008008dd007584805c4a6a1c000a0801c1309b3a0804203e184015208000890a0af88048097c489000028801208051cb00095c8028083f0950002ac804208001e75e22d08006080307100740480780363e400500eb154001e080b2810034a88076043fa40032080089b6f4228802a3d938402d00801a9301b88c803a08016f9002fa0800e080082900dde480420800c83004780806a080055d2f472c8030080037700750c809c76d1b4005417f5ec023a08009f50171788188085cc09000038810c08010a300c270802011ddd00024080136904ddc8800a,
  0x18ecf4001e0849f970002a080260ae8fc00e855292400140801b25001a448030080068300cfdc80121aa7480036670bac004c1e3354006c08063770055bc808408000df211bb48374080283d00d67c80122382380016080066500b304803c081032b000174800e080023b027bf88028080017b08001a300d3f9002a029f04001808036e3008b5c805a080008908001c902f2e1000e034e8c00b8080047f00869480d48a124c010208008bd133e98805a1d704c001e080657d0019b8802a20343400402d167401860c00d801dc080135d0011e08010083400002c0698080046082fb1f0001d480607b0084001e0a2c600036083ecef0000fc801808008f5004b9c80ea0803b59029250800c08001990156d8802c08000ef02804081ba08005cb013fec808c08011150047a480220802e7f019e30804269d5fc00c2081f1dd000508818c080b0ed008ed0804008007516761d0806ea50e2c0004,
  0x8018c10be01480620835a970000e0810808037f3061730800c08007270398a8810c3a2a2002f41532e801880819f7500039880120b8b6f9000004801e08035ef002ab8803408007bb005be08050080019108001f3012d4100dc01f51801342a59600004080458f00193880244803300006229a1c00320804e9b0031a0800635c99c00041fd454007e6b89b000120996bfb00000c818208004271203888030080636d0012888016,
]

theorem S0 : RSFrame.seg 52999949000000 52999949997334 0x410400000110500114000114104100414454154455104145040000115104015104145041504004044005514001545504151155144145145055555541105545115145145055155150455145505455145555555555105415145544145555145554555551550514104144555145545144544155555155145505151554545155555545505515555144154414515155551155544005145545555555554155051445555145555505115114154144505540550555555505515455551555544105515555551555515545155015515514115555155141555515505555555555154515505545545144055555555555555555555555155555555555555555555055555555555555555155145555455145545155555155554555545155555515555545545555555555515555555555515545555555145555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999948991808 0x0 D0 8060 = true := by decide +kernel

theorem F : RSFrame.finOK 52999949000000 52999950000000 52999949997334 0x410400000110500114000114104100414454154455104145040000115104015104145041504004044005514001545504151155144145145055555541105545115145145055155150455145505455145555555555105415145544145555145554555551550514104144555145545144544155555155145505151554545155555545505515555144154414515155551155544005145545555555554155051445555145555505115114154144505540550555555505515455551555544105515555551555515545155015515514115555155141555515505555555555154515505545545144055555555555555555555555155555555555555555555055555555555555555155145555455145545155555155554555545155555515555545545555555555515555555555515545555555145555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999949 * 1000000 ≤ n → n < 52999950 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999949000000 52999948991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999949 <= b) (hhi : b < 52999950) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999949 52999950 RSData.cov b hb hlo hhi
