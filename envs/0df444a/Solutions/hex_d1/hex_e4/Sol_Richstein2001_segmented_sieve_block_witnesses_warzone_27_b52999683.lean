-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999683
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:42.160862+00:00
-- url     : https://prove2.me/submissions/48b6db55-72e3-4d76-b8bd-21480985531e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999683. Every even n in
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
  0x800fd92aae18803608015f700125480060801c09001680805a0800e0900e5ec800208002510165c8803408006f10046e0800e6179cc009a37cbf00060080083f0f8c7080200a7f3000b405886800180800049045758804c0804b0d016da0801e4636740018346bfc010a769ee0066a0800dc700531c82ba0800b1b001748800c10ca0000100474600018080031d022410c02a08bf5190000248024080220f0cca74800e0ab4131000008800a182db4001e0800277bac94880141f14800046080062b3921fc800608a25dd00007880020d45fc00780cb27c000c0808fb9003b44801c08005d5033f9c80148d53b4001c0800c73064dac804408000431b06bc80060800805309010801808007cf432f8080243876e8001c0800709037b008020080004f1738c080900615e0002808035bd005970801e4d09dc000c0800b29002364800208079ab0003f880643115b0007808004b102124095e4,
  0x800cb50923c482700800b230026f48144323424000e346310001203023c00285cf544002c0801c190046cc804e080015101f35880c608002650078648598cd2924000c084e8f30000fc800e112d18009a080328d0179ac800c09f6cc001e0803eb9057b10800e4af23c00280234cc00740803e41000544801c03e784000808196f70003ac806408006f700abcc80080800527011924801608001fd01833080202984900034029b68005603be84002a0800259013f48802408138110003a0804608019a300498c80140809f2f000a7c801008000b509d1f480420800d2d0016f8803c5d59d00050080634f005e10854a08043b5001a1c804e08000bf015600808a080b10500387c8050080121d010e8c800408051250007d4802605ddd8007e0802e570005bc838e0822a1d0001208074080050b449f6880182d0218001e08f81c0036080281b00c520801608123eb000c9c8038082d9f50000648046,
  0x136080000803e1d0001208003f10090ec801c01bb4c000c0848640002177b0800100351480074b1a190009001ed90004601dba4045c080e22d0065c480920800f47000ed88012090f20d000044808208001cd013440807a0801675019334801c0892cf500008480c80803a15001bdc80060803c29002768801c0800dc9165240801208008cb025b8480a408002f502c56480308d03ac001e0800f7f003dd8808a6bcca4000c0820e190004dc801e08003b900da90805a1a4df4006456da2c00800800851008fd4812c0e1eec014e0802b3f013aa081fa1de8f4005e817cb000262479b4001c1f64f4042608cbf5d0000608020082528b0000e08004d9fab8005c080ce6500082080040803d2d0006788026080754d00028c800c1dbbac000408000b308002e701635d000c08003b300477c802c081826f0001dc8042050c08001c080030504d64080b071842000a6,
  0x807d3300a7f4805cc3ac1c00542f95dc002e080ef8001407fc60005a08091ed0001cc8064847a4c01740ff53400325878d8000c14bdc0004208003df135b3c80222964d8002408052b1000690802a080442900de248038080247d002e0c816c0800a1f0055a48060081164500086482de0b6f5ef000008801c1f0fe001b808005d5d84730803c080132d0c87f8803c08003a900410080300a3e2000c008026290bb3a08120c4b1a000b808584d70000308182080c6a9005c84807e08049190296f080125329840034080fd2b0021b4804207eae000080551f0004608024f500063c80720800d790cc66080a2081234d0024b4809c081279f000fb4803e1e9e18000a0806f4d003384802a0801025040f80801a08000b508000e3030c8d007808027a7002134808a1b24b80088087ba5d0000a881b60801247001f74836c0265a4001e08003b30734b880740801223006d7080241c18a80004,
  0x80002b1f59c0806608334bd0000548014427fb4006a6a3128006627bb14006208016c300dd1882708ee038003017e17800d22de534008a08000d30128908004bc46d8006c2796f000328b168c006403db0c0012080001f15c0c0805408015650147d8806c15d8c000b0392f20005208000e30100a4809614a2d0005408002f90129488092080095f09d1d4803c0d3d24003408076c002a080021d05679080bc080030109d108810008005d505e78881760800bf50024948010199cec003e02f3f0000a0800b5d002814805c04762c001008000ef10d214808609d44cd000008817e080b6d7000cb4804a02f978016c01d490041c0800509140b28805417ce9000164c4d0c0084080017f0109d480020800fad1d982880540800af1002a508064304b780066080314b024c0c801410000117de934800a0800ed5006360801eb6aabc0030,
  0x3a7e400040802e03029d0c803e029b580028166098027002b42801f212a31400660802fe700c3a880ea0807f3100f60c800c03861c004408015831dd9d4800c0c0bd4002a2e3328006008104a1000d288006080220f08b1448006396e800030080033755f760803c08cd95d000088806601f75c005e08087c50008a0839808420fb0001708036080006b04051c80220f84c0001acb2634005214f5c8005c179ff0001e45a8a4008208001a50b31908008080023b00b860803a6413f401ee08002a108567081a208001014c802481f436adbc0004104cc4000e080157f0a9340800a081e45500042c80060c8d600044043fd800060801afb06cd34800608000a3029800801e0805179001bac80720b2fa0000408000b31392a880065661e400ba0801e07000c188176244f2403a2d889c8004c9d6cb000300835ee50002108078,
  0x8038cf001e308068081851700010080420800be100181c800402667c0024027a4400140800a1f0143cc80247e6724038e0801357073aa0820c0806c190041a8801804afc800280802263004638809c03477000180816a59001f20803202edd400240806d3100086c81d4080aa1500061480de0808369000a9080e20804c07003da480121322b8002a89c39400da0f1a60002a2551fc005e0801f1b00e3108012095c81b00000c804e01fef0002a5446d4000c29f6f4002608008dd0dc318800a06e88c0024405da400a2438528006ea9fb1401ea08000491803a8800e0555440040080069d02994c80020c0968001e081357f0019b4801e084348f0000508028080ca000442bf978004c0801871028740801408001bb05e25880ba080059501a02c81d84a73b40288081178b0029048062155a20000408017cb00b8c8802ace673c0014,
  0xcb7a68005a0828dff000084808a080dc39006660800c080090505eff880121c0e84000c080036d0875f4800e0934d0005e08106d900086480320800f291dc530800a0f57fc00063830d0001411dad800662ae3ec000c0801da70131ec803a08000fb281a90801e0800a131faf7c80020801dc500c110804e083a27f00008c8154a6d40c00c2081686d000248809467e180001e02a744000c08010910217ec8006765a20004805aed0000c6f83b80024080b21f00087080fe05e1cc014e08007bbb0dd688380082e1ef0001788102a843cc0024080648500397c802e15e8500006080009702a15c802009295c001c6d51140008080064900f1fc80720f7d680034084481f000270835a08003130166ec80b408005f300753c8014080040f007c0c804e0842e15000050803623f8cc00120801327004b2080160800107cce85c8030081c7710005048044080377f0369d4805e,
  0x340f2c000e0805b1900035880660802b270016dc80101c014c001e080771b0005a08014080ee490001b880180b4c499000008803c0802ea5025e7080e40800c0b0dc3d880dc0807c3700ff90803c08000c503fdc881e20800409005b24850e3ceec800060aca040068168d3c002e3bb800000608005ab039d8c80ae1bb2f8001e03282c00120b3748003e0803bc30021bc80540845e2900004c801008083a700057c801e08000470989e880383ce3080066083555b00065c80b20c85c8007214174400240804633026afc801e080095f00cf30802c086c871000188808207413c00320bf03000545c4758001e08002cf025f24802e0849f0004208001cd08001d301e0b5000e080a1b700085080540ff608003c0806157012bf080dc08000fb016ae8803e08029d5008b9c800a01f6f800500803b7b000b6881560873a402f40805da30175e4800a03e2e0041c020fa80040,
  0x92d2c003c1318f4002a025808001c0800d1f08706080200801f0f0102a080c408003f50bfb0880860773240064080049301616480360801c4f0708d8803e0801c2d0057bc81420800557003108827c176be000741707f80036cfae4c007008008a50345e4801474737c002841ef7400d204af10016208017d50667d480c808034a5008f4480940807a2700948c80aa03acc0004e08000f11d043480a8219994005a080098f3c6ca08016ac3bcc00540d6fbc003030449402120813d0500024883f0081bda30005c8800c08002a5007a508010067bf000f008001f32299508014080052f006d4880ba1c793c000408004e1004d34805a080040900a6c8801e080160f0017f480ae3ba4e0002a080621d00af2c801808050ef004a1c80baa85e98004208a72ff0000b480660db048004e19035c000e08390110000e080100800b2d1d1b40801208005a72eed8c803c,
  0x8025f701a3108018501120001808002bd22ea50809208090070050e4806c0f2f84003a08001fd009240804403e9a800060804b0b00b1ec80e4082d9670003f480105b88f4005c08011a10098e4808208053830055c881e00800191082398826a0800b995be9cc802a0800c0b054420800e0800e9500ebe4801e08011f50127e88030110c680228080184d01be3880468ef34400fe01fb700202080010702b89c800608a600003604fa7c0048312aec000808009ef056d2c801e080038b132758804608f8bff000024804e2edd3000504c6df0000c083ca8010208008330217dc8022080006531f950806e02de3c036a08024b50148e080ce0800d3d01addc80881408d40242a29710027a836de4003e0460c0005808003c7065010803c08003a9012fa88008080388f028ac8803a0804a03018cfc800c0263f4003c0800905024f54800c1a426400aa0584c8005a,
  0x6568800240811389001dd08032080205f047044812c080f517002d9480663d31c8000a0800709004bb4801e02cad8001216e27c000242db50001c08988db00004880540816b8300057080c00800e8f006cf0814005a3d0004c08006bb003d688036087809500009c81400897dc022e080011b0304f083002aadf000460800dbd00f0b48012080018d0364e0800c0800a85a274e8800e24482c002210fb48003e08001e71c2c948096080caed000a00809a080451101f0148006027240001408004090c7ee880700804a8100a098800808001df4b4948804e08038cf0026bc813077db040024041c7c00741b63ec00120e5f4800280809e17000b5880d4084328f000260801c081d5870007688114080004920bb008596080451300073c80dc083b5cd00032480560801f9d00c470801e33312400d6035bc800140801bef000d60803605c6cc001c46c0bc003c081d843000ec4805a,
  0x622848003c080064d0ffe10805a08000e311a954800e0803e33000ac080360800371004864806a080015b03ac8080540324480014171110015a080cc0d000c3c813a08047cb00311882ca01d3b400f65e85d8002a19a17c000409308c500000c80620913a800060e8dd400280802c87002eec80541828d4004224b6a000d408000df03f778812c0800ce3001d6080760800c8304742480c00800ae502d744803e15f08800460816793000dbc8024cc5874002a0800329a6df10805a0819f210000b4800e080016714f080803a08035d50482ac80d201dd1800200803b2d00b9a8802201d72400ba0e66d0015e1315e4000408010510dead4802a0882b5b00007880ae0805579001314805414693401ee080722500233880c60801b8300cc748052d56eb80080cfd98801ce329ee4006a57a06800e60430b40034239f4c00120802a9d01a8808054,
  0x5fea0001077bd400020080164502be808016108b9400300800a7b027dbc806255f8b006be080040722017c8030080035b08003770105250006038b680054036ea00014027368001c022ec0001408170530015688058157c0800721bb6f4009e08240bf0002a8814208024bb002694800c4c770c00d81adaec006861289c0036080039779d2c0808e0350ac0054081743700009c803c0801b23076e3c800e080078d1058488052080085901b3b4802c0802221000c3480ba080013304e098843003d87800480802803000d08800603602400020c8d3800e4d608d00040080acab0008d0828a1ee2b400245d4724000c3386cc0058080518f0004ec801e0801f7b021b10802602032c0016080007f05f2f880080801ac9000968809c08009f7007a908018084e6000280801327006e7080180c2fa0001208000e9c872c4803c031efc001e,
  0x802335001de0802e10023c004e1d4c48008a086b140002299cb0001e080c2b30002fc803a020b20029cb73e4800a6084624027c02f90402fc07e46c0090083fb9300005c80360800565020c208046080008302fed4804428319c007208116fb000188800612760400700823f8d0002348008082a6530002bc80528b90c8000608007b50e68bc800617b890000e08046d3000b84806a080021d7569c0804e10869c0032093950b0000408120cf440001c039f480001e087f0630000cc8020052db4000a10dd30004408004fd5e2998806408002dd019020806e1ad70c01c601be28009608089ef00203480260800e9b003340840e080050b158014800608023ef0013a8802808065f3007848801e080290300840c800816697c00300800f430054ec8016058050000cd59108001408744d1000170802808054e9014b208078d70b500008,
  0x36d440108080080500870c815202b90000c00b8e8000460571a400cc080040f03b79c818808014d5008d7c82dc16e9ac01b009463c004c40a04c00140800e5d005adc801608779b70000488026d558f4002a0801df9007b28801005056800180800a1f1534c8804808759830000a8803c04767000620d0bf4001002a8f400360803ab700570080ce0803cdf0063a480700800d8b03dd4c803008025b100ec4c80202c81fc001c0803c6500eafc8074080118101c83480907efe54019c08009eb001914809e080142f3159b08046d0566c00920800e3506d48082d408014b100490883801ce998002e08004a955ca94803604ccb0003807b7a0000a08006d9009f24804408161270015d4802a2d85700004148c98001e36dd04002608001cd013a208028055fb000c608000e306b274800e08f4b80090082a60500014880700806ca10170e88044,
  0x80188f00aaa081f408208850002f880a0054588004a0801e0700485c806008013bb001bbc813e082c07b0006c8809a08007d31b26ac804808004c10800527004d7d0032083d8000060800355057ea48034080442301056c818e080024108004eb0162b1014e08016d900132c809e080246b000ef880764ac964011a0800dd3004788803c080a021000480806c0800167080018d011d7900201e66b8004c2de8500018627720002a05db6400865077400018c62110002a541c340022034ba800420ee07400ae08000a3080031d018739001a0800347009c348078080023b0313cc81de08011050cc5e883cc086760000e02448400169391f80008084fb8007e08002930cbca4803c747c440058089d58900005480980803eff008b6c8054b1f6a4000c262514001827179c005e01af88002c081d5270002f080420825b310009bc801e5ed2900064811cc8005008006c500527880ca,
  0xc9570002c0800493062128800a03b244006e178828002ecd5c54002405364c004e0e6ec8005a18a644001a060100001008458330001e08020080100f009b20803a08002f91ffa0480020aa0f6b000008802801f278001a0a8404000408008f50097148074125ac40252080096b09769081d20800c2503164480cc08437050002f4801a08189010002e0801008006ad3df98080180804a8900057080240807c1b0012a880a40800f430c3ac08042080099b015dfc81ea081bacd000eb882a808000712f6d98800a08038e30008dc80120803b7b0029a08062080013703e42c801808014e3029b84804203f5480066080008305b594802877a0cc005a08000f1080035f03b47902543cc07000d63278ac007e2b24c800fc050190005401b3a8001a080062301700c80280478740002080040971d0a080300808c8f001cc0800a1850c400443d8fbc009c082adb7000bbc80a6,
  0x80008308000970235c9002a0802a5500081c802a080ed95000c60826a0adfc4005608004bd012a60809a21da1c00921a3c9800e80801381028668819203e49c003c74337c007a0a7c680030080052f071d588016232f2c001e080170914b6e0801e0868c2d000054800e08007cf15cba880640802051027fc0806608092e7004efc804e06bd48000e100006536814c8028081997f00027c808408004fd028b8481160af01800e405b6d000ae20738c0226080623b0003d8802c4326d0001808019cf002140800c08ca8805260808ab500381c806208001e708002bd02cc69001c080028329be60800c084f043000078804e0b78ac0036080399b03b7c080d208004194579bc804e08096cb005a00803016a8e0003608013f9005c7c8026423218003a08003f5017cf4807a08e5800016081328f002424804408b954900001480b4080009d08001cd025c4d0022080378d00066080084f163000421743a4020e,
  0x4da29401a408013370886ec80a426440c0036080074f002d80802a08006f1008e4c802e085003b0002d080260800065080045d0c53cd00420819f4300160080108c7120023c08006550055b8842c08000bf8b9930806408036d100a938801e0801ab91a69f48014080020900f604803a0805aef00123080140800119046df88022c5e6740174080296f00327c800e4c940000c0080020b042b808012086a1050000ac8024025924002208926bd0000308006c48cb4004e08000c508000ef134449001e2fcab4019a080122b005788817e0801625024084810e08041090004e0802c08000b5242668802a080030530f19c80a08c922c00c20a3d5000ee0a7064000808008f500bf54802a466af0001c0801d3f072fd8801e080064706b54480cc0fed9c001a08183410021708090080800f0053f0835a1dbf8400060800e5d002270801608014b700c24c806e08001335f3f98801c082bfd30007508048080001d15f900800808000a718cad08034,
  0x3f9c8c001e08248e10008b0805e080275f00122480200a505c000a051840000897ed30002e080d59700024c800c0b4bf4002c0dec34005a03841000060fe18c010c0801a7b000e1c819208008bf023988821e0801a050229948042082071700090880540800d6901b1008010080112713c920802c080cad90015f88006080e0d500018480160806fd3009330800e3125d400d208065ff0002f080d84a006000b801fbf002c608001bb01213c800a0db210003204ad8c001c08021fb001404801a141b000006033c9400a60811ca70035e880660801391235b0c81b0080009518b214805a080013d62863880b008001d3080033d01b96900de196ce4024c45707c004e0801795008f68809a080051100a74c800839937400340cfe34001264f848001e15273c00d2082c5eb000078801208cf9400cc29321400264441c0001808002e7006e30800a,
  0xa1f7c4000a080d0210003008012080013900d41c8008478ffc000673b14000b24053b400201687fc01261db610005e10d9c4001e09181800420843ef50000fc801a100006b1c342084a408000a7123d2880f008034a5039da8842601e5ec001002b50c001e85fe30001407d8e800040856c330000608012080035b0079bc800608544df000090801a09f74c00b43c83bc002e080100302b278804e83c244002012df54001e081b6a900122080040a186800382f8a7800160cfa2c00300822a090000b4801818231c0018080d76b000e0480200800727122adc80280801d95002ea48050c2a7cc00284cc2b400900b7a74013e038e2002a08360a0001a0801ad500134c801e082d461000050805a080049d08004cf0037b500280805dd700371480b6080094d1bd9c080280ac83001a4080002b08001fd788d79047a0281640014,
  0x8fa34001e035548007c0f29d0008a08007790044948110080c719000ff4804e0804fdb00070081f00c25e0012c657108008672020c026e077d6000a808001bb03cbd0809c08271090000a880ec08018d702d6808022040b0c0054080006b080010d30d255000c19b06c001808003f1005cac802008000b3035624800a0801877002f588098081ca3b00021880484f17e8001207069400242f7c640024080277704174c80060803059008cc880fc034d8000a8c88f70001e080145900f4c48022ad3d30000eda7484004c08025cf001614810280c83800620628540640080193100b9dc81da101100001408034bb000f08806a0802f7500065480300805395007a0480cc9b7e94002608003fd0c10c0803606338c0010080089f3a28ac803008040f70018cc803e0800d2d895be88012d8b924000c080028716bfac805a0800e872391c8801c0807663000390800e,
  0x80254f0cde84802a080079d0ef3d0800c08014b71adeb8800604274400182447f4002009754c007808207c0090080003d0c7d5c80100805e1b000e9480442e12e4002ea695a80042080092b1eb58c800608003b32b88888036080138b311ff4801a08011a50028288004308df0006008002cf1c5b108030081195f001ad0804807d640002c084636d000038801202d304007e080092500b188809c0800d4f0c0eb084360841ef7000234806e1ebd58036c08068ef00161080b4043fb8015a0800851004b9c80083687dc0012080be210091a0808e0800ce50da10c80120d8ea00032442d5c001c080015d05acfc80025bacc0001642bc7c000c22ad0c001e080115906f3c08060080002b797e80803202c0240046156f3000d2a4103c003c08000350800083069b0500ae07b9d8004216ffbc0002080fd2b000770801e3cafe400240800617071d448084,
  0x801c4508cbbc805008068ed01f10c801c08004e10354fc801203c0f0005cbbb1e80030d66708001c08007cd56b02080860802d49024e44800a080468d02ba4080840c1a8800900801d090c2148804802cbc800080800071080018d0e8e3900900ae9c8001c02d5a00032080250108251486fc02b6dc0156080001f1ce05880a8b7edf800600802a650096e8807c0801ea111aa508036081f2e50005948006080351d00484880060557ac0012053e38004208006f707c8cc80380ee9dc001e0803e77000ab8801e35cd94001008024d704ead480ae027a800014059068002e08244c0014080011b0cd1a480700862a9b0001d4800630c798000608001cf01d55c80080ba6ac00160800e871774e080360aa358900000c80f2080007f08001670cc651001c080002f0817c88018215e38006c0e38500032080860f00eccc85ee0802e0300e6b0828068c1f00038090235f000020805e,
  0x8003cb0acf8c80060343c8000e0801609124eec8040080123100528c800608001f708003e500c811001852b72000b4081a2a3000468807208061c700d4c4802608011590231b88004080f079000c008078080040900d0b083000800a7539ef1080de080150b004aac84aa080004713860080380800b29a70c508018bc48e000221dc27400203ade3400400804ac3007914803eb514e0003008043a501e8808028080359b01d31080140804d050071388028c99588005408002a522cbf0801e02585400aa08011a7157780800c08116450000f880180e1b98000c082890d000be0805408579dd000068801e080189b00e74480e4084b80300004c80b408001a501051480b2069bb8002c0812b35000110812608051b900030480c436f21c00240800b4705823c803612f5b801f4080010d02036083de08008290115ac810cb9a8f400084c99c4000a1696f800a8026a18004225aa24006008004cf01926c8054,
  0x805e69000308806a2e1c64002c0801d090016c4803a0807d53000348805a3414e4007808022db0084e4803c083b70d00012c800c026e8c002004f874002208b4d00066080700f000564802c07004c013608272a7000d8081ee03dd3c0006024bd8000408008f9385170802a080071303b13c82b408009070099448084085ebe300007c81301d4fe401ee09f730003008000bf0369708016080088303a37480380801e01006f1c801650a16800300800ce30cce288086080582d001c648058058854007a080040904ec8880285265180020037e08001e282524001c084d0cf0001ec80b4022d7c007e080136d067ef081b8023980010e08009f5001eac816e0de398004c08001390285f0801808006d92fcdc080a80800a8500501082b4080024bbb0c48819e08001eb1570c4813204c68800c6080040f031a2c801208003f100840880401706e8000808732e50001788052,
  0x800209007038801237d4fc0006080a4cb0020b8801403490000703f3360001e0800053588dec8050080044f03b18c80180802b1304189c82d008011470028f48046d90b78008610492c00544bfd04012008e2f5d00006481720807e05000c30807808246970001e0802a085f140032a62da8004c4a9fd00024080125317bf68801a08005c929bef48064080067900387c8032093ec6500002880a80804601003358805221fda400020f6eb0005a20b2d4008a08363f70003e88034080006d099000802408005951776a8801e0800517483714801e592bc0004201fcec00360baed0000c080002b12fe588012027d8c0230081bfb90000c480d6080079d08b278803e7f241c000408176d700039c801a08054fd001c10804e0800949002df480d00ffb0400aa09f7400528080120d000eb080180800463024440801c081d1970001c880080800779183f088034083e6a50002108014,
  0x3afc88000c15a4500070080077318ca50826a03fe1c003034d8bc0018080a4ad00bfdc80620459e80070082434f000138815c08002874e921081c2080062f445b9c812e0800e87222110802a17440c007286a638007808085db0012b8806008006c5005998801c084ad8300003082060801ca30098e48028080d37b0043bc8062280e70000aad15940074080048101669c809c4ffaec0018080035f01c604803604930000665b3de400120800067080038b0429b100be20838c006e04d1580016080830b0034448012080052994ef4880060800d0f00234c800e0802185031f40805e9e0d0c008c0ac16c00d0085363500003c80d467791402ce09364800a4698bc00040adbd400006443f64010a1194a001803295a0003008007c33ca6c0838a08002ef00d54c80180fc0ac0016087f7e300003080185a7f200018480570000c,
  0x8002a1006350800a080010d08448c8012080010103e2388084086832300003080300800047953a3080900801a11001830801202b0a40006105f0000060827640008080681700191c804c69fa4403ec08782400460800fb302a348807a12692c00060a9f88001c02817000d46879c800b8080179f03b3b8804408006831be57080c608efc050000148016083f8750000a8801401d9b0005809fd800072021fcc0006080205f009e70802c94c918005408ffb0000a304e240036080031d015e7080442a2c1801420800f59008f1c802a0800e7d55e4b0809208b57402a60802b3f00224081c8080052908006fb0046d100f4bb55280050075598000408fcb23000060803029e14000da08008dd00244480342ed934002a080296f002070801202178c003c08253c001e08002a550e6c88062626ce4002408000a7051b8480dcb61e640086,
  0x83a63f00048480a20800eb7367eb880461c278c001408061570078ec8018061bc4005401d15c01d40817dfd000b2c818a080051124a4708114a4cce80012080894d0090b4808c06f484000c18516400667ddfc8006408a4200002080ae4f0044bc804e4097c0003c0800373013838807608011a53405e4801232e72800066d236c003c082c5f7000114806249a470001e0800305035f3c80300b59b4024608001d320d1d8824c080c2ff000410804e0800b0300cdc4801603f5e8000c080298f002cd0808463244800540800305be716080c2053a7c015c0803d7305bb44819809ff8c016e080402100cfb8801c049ce0003819ca90001624525c00720dcfe0001224dbcc000c080044503ea9c80367f9638004249fe3c0008080105103406480162919d8013408055ed001550808e0802669003234802c080023b04ecd48036,
  0x803b53021644800ac38400000607f10401ca0803be101bd6082fa0804db1037d1482b2080151f015ae880640800a49001bc0804a03bdf4002e2bd2b0003c1cadd8001e02b53c009c0801c2d017124801e08009e30b1dc880260ab7540022081041b0013988032080d9a9002dac803c0800e0906391c8012086e1c50000288076163a94005a080afa3001a58805a0831d0f00048c80aa0800c61004cd0827009679fb000010800601a014005208003fb004560802c08021e90030288004363600004808256c10002d0803608001df007d94803608000f1266208800c08ef80000801ff30005208164fb000c6c80aa0816145002738805e1dc10c00ba0801645133f0880e6080207d0b11ac829e0804bad0003c0806c0801c8d0192d8808608000b308001510453a50030080044937490c80be08000b5080035504b781007a080a6f700b09c8082032298002a080047f1b978c8126080102b012d3880ae080242900108c8066080079d094bc08062,
  0x1da8c00c00800ed50112c4807c135864041ab25e88000e080ae5900052480060386000004149aa800ea081ee1b0017dc800808000d3080016f02308d000a4f3800004a9b97dc005e01a1f0000e0bbda4003001a20c004001cb6c009c0f58d400080cec74001653c640003c02a55800aabd905c010e08002410cae68804e94e61401f057831c0038080202d030bec816861141c00c00800dff001b4c80640800a6f01beac801a0233e0005408143c3001ee880e42a7b5000fa0800161090b64804e0802f5100e7608078080021d009cf08006029d5400600800f6709a95c8158080a2b3000464801008133c300030c80860c0ec80010080016f0163c88036046efc0042080089f5498b881ec0806fe3005220801208000f123e2548020027a1c00126c7028003003c5f80034080040f05b1d0806e0834b370001048030,
  0x800425016038801a0647bc001c2bbf5400560805e21000c208036404324002e0227e800360800b1514f9f4800c080028100bb448054081dd230001d480260801e010072e080240812bed00026880480241580028080b5ab00034880540252900018080038f00b160803e21a55c0082080e5a30005a0800e23532400820ac200000e080b93b0003bc8034080107b001af480120348d8003c28152003300800be9342a808300080008b464b80832c080a5a30011c880244e5f20002a4aaa1c004e08021af00aff08030081dd970000b0802a08060bf0005b4804808002a10107a4801c04ceb4001e0804fcf01baf8800e0804df9000e8c807e08001d33db620803c080051b0061a8801c10a7f0001a027f7c001c0818c7100051c801a0800425ac09d0808ebe44fc001e08000bf076188803e0808e6300019c802a080071f00ce088010080004908001e709e599008623798c000a0808bd5005688804a,
  0xa2f0c000e123a88002e10bdbc004a087a4d9000158804e08016e1001acc802a06686800642519100050252ad00066760544001008001c1078dd48014459b9c00480891a0900002c802a0800a63027518800607d6cc003008001a508001df00928d001008030a9004a64837e08031c3004110848008015833293d080445beb480078444398000c080142f00280080ea04058c004c0f0c6c003c0802ea5001c5c80320d8dd8004004a148001ac57fec006c09f89c000a08018d10096d8803c1ea4a0002408002b343aef8801208003d1003c9c80384a66ec001e0800bc300faa88024077fc0004c081207700016880a40426a0001e1011640010a8ecc4013a0803b9b033110824c01b7b8059208000d303dcbc8086192818007008042dd01f3f8800e08001b100d6cc80460800f47033b40800c3ddbc80012125ea40006,
  0x80044902fafc80081167d40084b652a400300ba4ae3000004803a115788002602a77c001608252530011d0801808000e908002a10bc2e1013a28b6a4014e01be70023c08018b90edf68809408000e3dad39085003f17b0001c0800727009498802c032f2000460811eed000174800608003378b8288802a082d2bd00011480020801aab1111f080820349bc0008081ecf700050c802e08005d102d9c08020081c8e9000c8080400800293261c0080060801e6d00317480080d0c94004c08001bb08006cd011c35000e0840ca50001f0802a080010d03fdf480d209166cf0000288022083683b0000e4804a0804a87000b60801088ca40001a080163d00143c808e70b8d00138028f80034e236ff405a008105bb00030c801232fb80000609633c0008080113907c8ec80300849a21000154801808021d706085c805e08011a52f722880200800cb3001978803657c2d40054080564b00040c800c070954001c,
  0x8020c30eaa08801a0803a1f00d56480300c3ae40070080157d007a7c8038081f9010001f481ce2fdba8004202b18c004008015bb006a7480840800191080044f00ee45022408224a10003ec80648f2df4022e0860ff50000f082820800b570018e4802407e0b4004a0822d51000070800c08000c1080018d01d64900060800347009344801c0800dd50204fc803208000fb080016f049fd1001008010e7173af08026080135d0a511c80060802ff50009b8804603756c00500e349400b803c50402220a00080020339ed8004e211d24000608003d100f1d08042059614003aaada08008c0b410000ac08001b7080024b00ddb9012646fd9400a4481b64014a0833367000080802a684b9c0294080109113c054813801e59c001c08085e1000384802a080b633007a2880980227080004083e77d0001b0802a080055702583c801e08000a708002e302ae4100840800f672317c8801e080031302b7f4802a0806cc7000888805a,
  0x12a49c005209e47c500001880140b8bd0009408001b100b20883840800025080011514cb81038408001c10b45e8806e838354001c080624b005c94800208007ebd95ce08030162b000022080041b004f44802c106ad400a202c1a0007c082b1ad00040880d25a6f2400d857fbac004a080078b004e4080060800c31370244807208000650868f08010080774b000e10803c03cac80044213470000c33e43800480800647586b88802402e4c000361abb940064080008308004190782dd002032d874000a023bf8007801f27800d201ee9400181d2704024e23438803e20800577030924803e1d05a8002e080024130852c809e0800c9d124880803408005e77f15988068080079d3543088028111a38000608004a968aaec803e084790002808000df0e1ea0800205386c002e08002cf00ce4080120803e1d02c55c802c08000ad1a610480245e8adc000a,
  0xc07d700024049f08000c08072d900177080180806f85013260804e080091d13407c800608000bf016ab8805a4588d400382e2a04000621a59800b21f1334020a08010b1016cb080e43e2c08003608003f51af3f480080810237002cec805807dd6c002c0834b9100016480062b1f48001e1db144000a025818000c08002dd010d10801e080c3c70006548036080153d0d6788816e581844025a1a102800de0585040006083db13000050806c30726800ea3ea41c02387112f4005408051b900282c801a080f13d0004d88054630cb0002808143470022e08056585994005e0801115010db8800ed08f4c001e0801e07000ce0800ca552a80136080062b02529c80ea0809a5500b8f8803608177610000e4800237a938002202ea1c000eaa3a58001808003712248788064080013308002a50a5cc1000808041bf00091080a80395600072,
  0x98f2740032b94718007608001af080026b00a74d00d20801f39001278801808002330069a8809e020ef400300800f291ebffc80400e591400021daf680004080023b021270801e08006b980cb748054047afc04bc04988400080800bb7036df4802a08002658949b08006d61834003002591c0048080058f0b5874802a19bb0001aa080035b004d2c824a085fff9000288801a080006b080033d060825001e02ac380048080866300036880340871b0f00009080440811933001df8802ea3b15c00600b15c400080807d7500c40c808208004092f3778807e080071f004f14803c080823f00420c802439219c004a01f86802b818749800360803e7700be0c8078081a4e3000274800a19bc180048b78928002a2046b4001a080a0d9004bb080906124f000761ff64400022a50200288134c500354080285b0c20488060029ea80046094a11f00000c8036,
  0x8be85b00002080a84a105001540813f3f0017e880080d4e58006408001f728c770803c5e381800c0080094315790882ac08008832e7a0080720800167502bb4801a148438005e0800d691b18e483b0080260f0913b480760286e0001248720c00200875de5000064801808009f564219c801c080175d004f5c80784fd07c005a0805f65000330801a0808c8900d75c801e08000c10a2700803c8351c800180806ae70006f88012075404005a08281f500028080b8080026b0163b08074080f6890002f8800c080284900b470810ca508e8005c0ada4000e25377d400180de54c00300814e0d000654844c08033830020bc82e6081057f000198805a0800053080051b02becd00200489bc0036046d6800640800373080050301002100ce081444f002254805e3ee96800685f1008001c080023901e00080080800d0f08ea508024529a48004e441a0c00280876cd90000e48024048084000c,
  0x8303910006f0806c08005f337000880da08095f9004aec803a0808f990015f0806e080341b0023fc80de0801d7d002af88514080024b00915081b6150594008408011c301476c817a15007800240804f7503b3a08030448bc0004208001257cdf34802a08558fb000168809e08647890000bc80189135140024080da3f00121480180811fdd002e34800c05e5ac00540db72400400801d390023348014db031400240800407017254804c7050fc0014080d9510002cc80060821c070003e8803621f0dc003a02aac80122082771b0003ec82a60801ae3002c38812c0800251266ec081980508d0002208004ff2a069c80929c2a0802e00802719004908800e52ddf4000a020478001802d798001e4f58c400300802a8b0170ac80360807c8b000300803c0801517003af8803223b45c001208000add61800800c1d7508001e04421c003a0610c8004e285e4c003e,
  0x1d55c001e0c0498000c08006ad12e1c0803c08006170136c8803c08697790000f0801e08001bb436764803e0801741000998802807c09801c4b67dc0004e08002c51d28f480060328d800060bb58c001008007d3007e548126080008b01f02080680a08d00040021630004808168dd0027c082b808018c100465084260800119080019900ebd5007e080c3bf0035b880200832a490007a8801e080003d055154801e0293b0002a8aa984000612797000040800049080033b198a3900068f330400a4a591cc000cdba2bc001008006a1a86c54803c04df1c003e08012711c61d8805a080170907d33c80960803ea10053c8811e080aa4700852c804a0803d970023f8803c080015100d3c0801e0800a63013c9c80601234cc005a094130002a0800acf05c9cc800a0844815000078800213d02400240bef0c003c08002bd5e2dfc800c08000c50182a48012080b39300396880180801607020cc88034,
  0x92904001e03a6e0000e08a13b9000044802824a104001809a6d40026490408003cc85dc000280804025004bf0810813c1a0007208000e90a2ec48042081dda1000b2880261c4d04003a080004739d39880680801aff01dba881849230a000660256a401f40800aed08674c859e36c390001408014452f3c188024035b00001008010851dac608008084c45d000350805808047830032a080840800fad142c6880ba03068400060ac998000e587b9c004608000ad08002a1066db1003c080002f08007cd0799f90054062910000808012cd2885c08102097e2c006008b2e7f00001c801e08002e3011cc081c808003e501031080220800de708823c80360910800048abddd0003608049630015fc806808000c5018b0c8096052678031817018804800803f790010d8802a04abcc004c08017c9007a948014080184300f76c804008225b9000f0c80124ae0e00006,
  0x8006bb018084801e08673ab000090800808001f31f0d608012080d09f001ae4808808005c9933eac803c080077330c66c80240317f4007803078c003e03d28001660804c0f005c9482fa64e6c000481d6f100012080221b01fc2c800232fb7800a6573bf4002c08012b50072ac834c08002dd0b72ac81620f86e8001a0800da3490b048006080010f21470880280800fbb3558a88008075298001e3ff76c00c60801b83070ee0805a080a37b006d9c80280800d793026f4800c080397d0398ac80260817f3500219880583fa7e8000c509f10006c08002b33474788014080134500cb90802408007c903d058809a8b647c0066080003d166ae8805a01ea14005c082155d0000c48076080014b9dfad080320b854c04260800b7b010b20858e05defc004603886800240800b1b0ea330800e038b7c001e080d7830015f8800a0801237007ee48032daa6200058081fb0b0014d0802a,
  0xd5e934000619c4e8008008007cd060f9880600800c0717655880a0024b280014080187f000ce080845d76180016080194920b1648002022798002808000f108002bd00ed790024080a3b70011d08018080028720d2a080920800d4f20c3e480160808609004050802029663000243fd92800040801b590ab3c080720803a2b0004bc801a0a801e9000008804603ab840042085f323000078804e080024101e11480240801bf7030c9c803c1934c4001e0801d630028808038250fd0011208285f700024c8554873a5400fc130e5c0070080094f01175480120ceb0800180291780014082ad490000d0801e0954c4500001c800407d4b4001e70b0300042080199912c624807e0800593899a90816a08207af000754806c08003130157348030051e2c00042d0e340084080013d14a3e480781970340060030264002a18855000480b13c0003612ce340054,
  0xa6234002ac3867801420800199030b7c800e10d8b800ae92ea0c023808045a3011e2c824c09e2a6100000c8048080023b01e21c800803c96400100800b470027cc800e08000972476e8803609ce0c0030056dc4000a08001f3033c48804a080096b00194c80060803ebd04fdf88094080059939eeb080d896ff60031408009230080c880162b94dc004208012bf026d1880125da38c00920810843000940802e085907d00021c801208077c500bac08020080064722ee80802208013f900368480c8080d415000434800ad71ee8001a080f175000424808e087c4800140800503005fe080120800fa7092cfc803c080950900134c800a18fc900062081562500318480d20808f9f0006f88010080014bb31a688092b6bf34011a080771b0001f0800c08022310486c880b2080124700690c80060815a9900097880d80839bdb00022883c6995124024e08002ab01fbd0805e0901a5900002480500804fb70004048040,
  0x8013bb001914812c080059915e1cc81160800bcb6aea10816208020ed00af4c800c61f06400d00801807016f1480aa080063d04f04080a24fa40400308fcc0c004e0804a4102ad0080764d625c000208000fb058ed080185552e00064284fb8000608004270c7ca4805a0801997001ba880b65c7e2c038a377fc80004080a1ab000210802a0852f730000e48036031cb00042083877900051c809008f5d2b000054804809ca2c003c1b4a7c004a080621d0016f0803c3f7498005e4fb5040086080150b05cf5080b2080141b0032dc833c08003e508007c3003a2d007208004bd011d30800807db4000120802ce3013904800c08011050cb67480180801c2b00103c803c1db60c00062e51d000763dbdbc000c2a2a9c002c0800167080017500f125011208000e91195b081ce080089b09135c815c0ce2ec0002d38d58003605464c006403dbb400ae08100f1000138803e,
  0x439c8c00e602f258003a42ccb4005a08000f10ba5408102261504006008000a7027654802c08112b1000a0c80e8060b9400f808003c72292048130080303701a94c816a0409d00060318cb000480802047009ca0805a7c81b4004655a9a00030080006d08000e56516c1000208c187300001c801c0800e3b0191f4802a084e04f000150803e08006f7202ff480289c996c0140cd9f7c001208231c5000ec0802808000ad017af0801a759e0c002e080151f0013e080b4080594500775882700955c8002008097150002a8804e32933c001601d79000020800137080028708a70d0006080031d9c6e8080700529e005e8080051735bd1080201adef000100800827014730803208125d70005b48012929c1800040800acf07b5a08062041dac0066081d8430000b0806a60a8fc00180565140002087b23b000058801c08002f90076508026b8b1f400840801f1b0008148094,
  0x8008270b70cc801e0dffc80066080a2a900387c804e1dfca0001e08005ad00f3cc805a0803d0d0362708096080033700e1e480d408c8e6100001481f8670364002213c578002a022614003e0800125014228803a0209f4006cd71e340192080032902758882f6080387100064c800c43caec002208000a7019260802c7dce28001008051a100085880307d00880024080004fc6a50080140a6d4800540802abb02a290801e052e6400f00804a5d00065c85b20800f4f003e30801802f780001c3b7468000611cc4c008608000bf09f1d0801c08009ad07fc3880ae20238c00961c76d0015201f274004cd1d7d4004208006adc10710803001fd70001a08000ef025ebc80060dd230005807bba00096611a540002b2e0100018080002b07700080660ca9f4002a0800dff4cc22080340802e6f0005e880ce77ccfc0214,
  0x8038530004d0804204202c01380815adf00021483ae32408000c40c5aa800140b2ed000225ad74c00360800ce50b7960801833b070001408007d301e6c8800a02a174005c046a2400ae08004a90585a0807c38647800926910c4003404a48400a20b99e800140998a1900001080580800529003c00804408011a70023a88010af996800262c310400a8083c22f000064812408018431db95c805008021c7004b44808a08001d3029a4084bc08030b90005988016080350903ab54803010af64007e2c43c00020080015d790b8080407d8e00003c69a4b8010a080023b00c56c802816227c005c082ec150000ac807824ad140030033e8c000a08006850fcaf8809608008053fcec4801e08002ab00762080bc03dad800780806b11000428802e08af54001808000df37e9cc801e0800607003f30800208007c9011954803608000c702e000805e,
  0x420e4005a084392b0002e8803806c47800400fc9d800560802a25000c7c80a20803a63001a18801608c2d40014b3a36400ca6069c0013227e82c034a0801565001898825006ffd8013203f3cc005408009a301035c802c5bef04005434f2d4002408002ab0ce65c800c89209c007208001f30800509016df900120815fd900023c804c14f19c001e0683a00054052ed80002095ab2900001c8006080102b00eb788004700e6000240808ab300697881ca080035501619c800c11213c0052080763f001a58816808000b307d1d8806208754ab00010481c60929d450000188330409908021e081385f0025ac804802b27c00102b5e940012081e64d00022880322dcc04000c08000e5080014b13004d00840808c0b00b0fc801c411b94001808009078c2c14804a080059957d0d8804c02136000124914b4001e01bf00001a080325d009c14807e,
  0x292bb4000608029f3013f50800c08001fd021a98805c097a2000120a0a2a500001480960800c950020308046081816d001d4c805401ad0c0030224f1c00f80f896c01a222b67801d008001c9011e588256080101f2574fc817002d9dc000a01a4d8006808002a5018e78807e023374001e08280c700040080480800f59174fd0809408220090000a8800c2309100048080008308000ef03b8e100140b3b88000a072c9c000213cca0001e0f9c640004080259d0135e4801808323f900006c804e080157f04e5708068034e8000a608006b90ddd24803e080162505b02880e21a2a7c01100804a810008fc836408000c708002f501d455010a08012cd005f188258afb7a8014a026e9c002293057000486c0a200018080188505af90802c0802a1d05b628805e0c9354000298d418001c08000a7038460806232968c0054080eb81000134801008007eb2ecee4800c,
  0x690ff0001e080c211005334808a0811a910006008014a50ff80018080ceed000278802e08018a7000ffc802a08004a308007db0049990002080193103e0ec801e081156f000428810008503ad000108806008004bd13978882ee087538f0000e481f28eb0a801f2080103909dfbc80020272f001388beee0001e4afddc004208001251ef0a0801c0805d3102af48800e080011917cd8c80240832d670001b4804278ac00002e0801c551043ac80261994780004080049d00c9308012080066500954c80020a5f98006c0835b4900055080527b11f4002003617c00720ce73800100800e57046cc880e07d6b48005408004553aee008132085831500007481f875517c026a080335f07cda8800c0aa240006a471b940066a8ba60006c080002b08005930986b900060834b770001bc80b008019db00134c80182e99ac0082123b28005a0806ee9005d54802408004550f119480080306a40130,
  0x800239021aac806c10b55c002e512b8000140806b41000548811808024cb0024d8804208028bd0709a4800c03a2e40092080268100155880900c82e8009c08001df095ef0809a08024af0f1bfc81c4080082103d0fc80400808d370002048018080349100b1b480500c1b04002a0801b31004490800a08004cf0096e4801a03fcc8003c08001f7080032b00c711001c080fb2d003fa886620801a21001204800a6aaa60007832e7d000200802c41013f9080061e71fc003a0806187002f70801a04c544000a0800eb70014b880080817639000268805a183efc004601bb8800260801a7b00105480040800b7b025d4c803c3924e400620e9de8002a226f94004601f39800080856c6300014880a2185e94002413621c00580800d4f00f60c8018052f5c006c08b296d0000b480180882e400720357c00098080010d080013d21b0b10054021f880028080032b0483188024,
  0x211d340042080035b082ed880080802291000bd8805e080288101a76c810a58cad80028080002b179a18801e0804f63000abc802a68959800182e855800800800191080025100f069007e08004fd0046c480480834bfd000154805e7ef3f00038032b4000ac080166d12ecb8806609146400500dde24002817af6c000608000c70800295029221001808bf42f000030801e080050300a92c80380800eb700b9148028023eec005c080204d000c4c8058080325906f414800c0800fa301de8c80560828e2f00018880048ae040014a764d8400120705a80012d58d0c01ce03eaa80168080007f12d608801e02df3c04b0080048b0328d4804a083004900023880247785800078080c829000190804041c37000141f8a58003c080051b156b90807e03ebfc002ac4862000100a5300002459bae8005a09ffaed00000c802c097ce400d22d8738002a,
  0x80121d003038802e2f2ac4004e08000fb1eed00806e08017b9001604807c08009050087e480742b329400100ad4ac500000c8032080ae490003408010080017f2f8e60800cd5706800e602e63400600800b03018af4802a08000e3080010d08cc09003445ad400062080026904971481560801f4b000c50842c137e28027008033a3001538804c080031d121b00804e0800097080037702f3ad001806981c00240801ae3002a3c801e99b2b0007408000f10ce0388010144b28007808120df000bb8800c0800b1106b160801a1db5740052080041b00bb08814cc19e70001c08000530469388008b004e80078228cf800281534380048234d08005408020a1000ab08038947f000040080b80001403cf0800ee0800c2f1ac1b480c63c375001d40861b7300004884820d0f4c000c081e8ff0004648010087cde700003c800208063c50191d88030080f769003e08801c08002cf41ecb08042,
  0x809f37005ca880160800eb70014ac801e2d90c0004e030624005c0804b3b00185c803a0811bc300052880260800425341d9480480e3e54002abc74e8000608002950244348040073ecc00260a249000a80800b5100e2a080d20803cd105c90c808e080097700d7a0800806611005160749b4017408021b501763c80423cfbf8002808002b304bbe8800c080038f195c3080723d320c00682bb38c0084080069d0070e480720802d43000b30801008016db27f6f08012152b2c00720951a8003c080013d4f9f50801208014210249b480300805cbd001794802008040b70019dc80ae082021b0010f08010470130000c2968f800260800b2d1c1fec803c08034c90035d4801c114114002a1f8c18004876df8800b60959bc019808005d122a42c8580080008908002ef0821f5003603141000300a99500044102ae800d203f23c001c0818bf30007ec810a,
  0x24b4001269f753c00020800cf75e921080400800db72403f0802a1be7fc003608006d919e7b0804e080326f0159fc800608006c500a7e8804207794c001808ee07900002480b608003ad01ae7880040976e00030080025944730080ba0803cb501869c811c084986100032c801c0801319056a548080be3f24003c0815cb900034c81860816ef1000db8809c020ea001f228be54049e08013df0b72c0800603d3240036dbfd48001008021731424b880366e502c00680b4284000408001af737a9c800601cba800600f36480006080026b249ec48012083cd0f000048802a0912eb300003c800e0802c870b7658801c73dc4000660802bcd075444801206b370002a08000b504739482ba0804fff00eeb8817205d864007a080058136fad0824a04824c001e08000d30113a08030080760f000300809608000fb08005510362650114080032b004fd4803c085d1370000cc803608000ad080013d08eb190110,
  0x146b98000808148f3000a2880a83482180070080006d08c028800e080074f00485c804608001fdba9a20809c0897d800661be04c0080081fad50006a480049b5d4c001a4adee0004602880c0002080ddc5000110803c0848f6d0002c880ca2189c4037a18d0700004071da8002c08144ad0003d0801e081548b0000c48012080049d63cc70803408005ad84e2088042095ebc00560239480006028834002244ab28008008f92290000588016080010108001670392350026080543b010f10802e08008c30847d4805c06160c030c14689c011208543590000608044083ad110000588078082169d00090880820d6e6c00120802ba90021c0807808650ad0000f0800c098d685000018801408004fd026710805897a5e0005c08009590032f880460800a93018384811006616c015c0802ddf00176c81563577e8014408047390053f080040800161067968801a0800a6f00ae04800a,
  0x801fbb00e144843c0209940018080123100249c8012d5d9c80014080128f38ac70800a0800c89053b74800e0801a4d1063c0807c08ed880066aa5974000c6a602c00200269fc001008002935e527c807a0a30d00052080035500504c801e08001751a0f708014551b88005a080019124414480040282840018080091d0231b4801e080064179e8a08026073fb40064099a5c006eac6b10003408dc18004e0801ab1023fdc8018391adc00ce401d20003c08070ab01a018813e0800b6f01a2548016080a11b009d80803e3e33e40084080266f0b795c80e2080016108001e700fca9078e08172d50001fc805819302c000c080e8e100087c80367586580078039e2800180800b1b35e12880bc080395b01adb080160e949c0008080031322d3b48054d81f040006085cf230000a08022080058f0091ec8008063334002e0475b0002408edaf90000188030,
  0x800eef002d5c80e408031db0023e4816808aa94003a0800b2d1d3df0801810a1c0001208146990015e4801a080d6e1000c688004080006108000670854a1007e0810a75001c748020263dc404aa024730000405f568000e080280d003dc4804237b8780022083c9b300006c806c080055702d7bc80da04169800220803263028fbc8012080009d0b3d308012048e3400062106c0004208d5f40108139e3c00d8c36b1c021c39770400142de72c0052080c0650055f8801a0802ab900193480462941f800140800419062b70804c081b2570000d8801809a8bc700001880680b0878001205f35c002a0809b4500728080de0800e2f31b2d480220800a7b01de808006adad8c003c085ef8b00008480260803a03001bb0802e080008308001514a9e150048144e340032080f2230033e080e803d2f000606578d0003808a3e5b00002081f2b0e55c00d801a58402f4,
  0x8002091cc87880624a7004003c3355cc0064080a9df0040748008110a74011e13fb4801dc081d1e3000370807c08007270116b8834407319002700800fe9006eb080120816933000b1480420800d1301a3c8800a08052b100753c804a03100000647fb9480042080d4050018b4802a0ac9e0003c08003d10fa848802c08000d309a67080181ef8600010080015d00d1408036245364007208083e90117f080020f745c001c2edff4007a08001e700c5c082680800049080004f1639b1003c041988005c6bb94000066bea8c002208006d300ad1080da029be4004e2dc820009a03126c0048080609d0005948036798c30011a080009d08001cf03951d040e0218a000c208053f500104c802808016e504683c801424fa34003a08001c108005f300c5d10008080037303b1e0800c0c52d8002242a104001e085ae27000048801839880800d408003b304f5b081da,
  0x4bb38002e08002590249fc801a068e88001c08001bb038be080d40805d3d01436885fe08005ad07bdd480240bfed4001a5f960000300842c8f000560804c0800709020d48803808003f100593880342309d0001208007610d758c80320801ba7000c588022091d211000024808a08009f568eef08012057f6c001e081f2c10011d0804a0806d4f0113e4801e01b9200028080136d0371d0826002e3f00106080187702f31c800e08016eb01be3880220cfeac01862fa978018c7d2c8000b008023f3016ea08006069d8400340801b7f000c848026131aa000fc08007cf3aca08803007b958005a0646f4003c08002090575448030754294003c0562b400660801d4109a49880300823aad000068805225ed7400080800ceb00122c80160ee6380008129ad800f4080001321ab00805008068110003e0801c0801d7b00223881220800ad90015048012080055d010dc08004,
  0x8a0a9f0000848050080f21b0001ac800c080022d010604800a082748700015082b80800d1301fa4081440800313375c78805a0b3fdc000897cacc0006cf4528000c080b345001bd0801e0f6bbc000c04997c004e3232a0003a0800059051a5c800c080014b08001910e1ec5007a08007cd0096e0807e2aab44003605dcf80030080c6b30005c880480800ae7009818804e0801fff001b1c804648b1600054080f4130011e880321273cc009a0800071080011b177de10068486290003004141000581e594000b00937a11000020806a08002570d16dc825a080085901479881363bfae402fa080bc03000408807e0800e75038acc8032080bb43004cb8805a2370440036080374f0580b8805a01e724001208002390536e08016756f2400122eb45000020272b4005e09c8d0002c02f678001c080074558db8080a2080016104c47c801a08013f900135880840801bef07d500800c,
  0x8431b30003a08024092fa8003aa96314000c0800577009654809e090670031270877c000c080102508d0f4802204005000600800a75005910800e1a2a2c000a08001d30b10608038080109d02cfb0805a0800115080020b01c69d009608028f70022108576080319101846480e2a9b4e00042080006505dffc800e08000b53f010080220805fe70034ec800c0800ae70029f4800808013ed00578c802a08053150053c0805859c730001e0800a63cef814802a0a050000020804eb500ce14803a341e0800660802a4f0d42d480d488a6a400b8080d6430016a4808c08030bf0125e480046da064002a0800c9d0317d080aa08125cb000f2c821c080128f000d3c811e0800071080013d05d229002a08251c300006c8474080c71b00032480082a9be4004e080025904558080100370e00038bdbe100078026200004008008a5002e80801e08296b100006c8044067ccc000a080812f014388805a3c1b84003c,
  0x30e640066080b31d0022b0802a1f466400120ecec800680800833051b688028076a8801626c420c0014080f5950003f481720a576802f412a320004e08025d9000c5483c00800dfd68249480140260bc00660800af103d7f0807202142400241995640030088ce3900005c808208001eb08004630076810008080357105b310805403c4e800060800b1b98281c8022080017b0808c88032080006b0a8dfc80240802a6b005c6c80720801367002e78800a08069e500027c808608000bf0620188022080016f08001d301686d005c64754c004c056e8c00440805f7b009bec80480800061029d7480040289bc0074080032b48dfdc80660c7de000061468b40016059088005008027190bff6880161d9814009e025c60000a080060702673c80440800b650017ec805a080080f426fb0801e06740c005a1f4ae000249432c8002e05a6540110087e343000044807e,
  0x32228000408000530800065275a010008b934d000520810843000cb48006a3464000500800851003e6082288b2130005a0812f2b00268480161e30f0004e08020b90776dc800802de8c00660aeda80004080003508000718a90f1002c0800727d46558804008269800120804fdb0053ac80aa08001a511396080be080003b0d139481200915abd000024802423db940014089af1b00007480d008000ef080088300f06d00209d7594002234ccb000240802f81002ec8801a080152b002d8c800a10824002e40255f8017e41c004029008003b905383c80fc08007450ddedc800a0a5ff0007a0da7a4000c01dd04001e08006850baf388022080568f0004d48066080944b011c88800ebb8674001c0a1584b00000c8078080159100312c809c080452b00114c8056080b4c100031080c607cf94002a1000089dd87b080121b5cbc002a03d598003675659c000a0800455128e98801e,
  0x202240052062c40004414d818001c21c480003e0c63f4018008012d10018ac80ae029308020a08791bf000104802a02d34000060801e2f05b06c803c080009d04e8ec80104de5840024085272100003c805401bf9c00060800335155220802c081195f000698802802467800360815151000264800c0af71c002a0932a001220810ff70005848100080006d080013d0783cd03f60823b1b000270801401ab48004c09c0f000140801e2b02cd28801e4a335c00360816ee300056080940805b87000438812e0804c2100322c823865e9ec004e080357b01125080025b0f04003426600400300800e17072f9c800e1800011b5c8f8803603b84c00be080007f03540080184fd430003c09f40ef0000188066155e2c000e080009726bf7080665bb9f4001808078070176d4809c0a092400b43855a403d80802e6f015d9480a05939dc01ee,
  0x8024c511455c803008039b300382c8012dbd6a800040800059114a50801416c5680048080131900e188801e0257840004084353700018c801808037f30005f48024082bda700015c80ba081f5550000a88030a323780006083a42f0002c4800e08ff149000020803c25877801ba08007797caf64814a033ba00122080028100927480120c404800ee01d9340008113d7c002208a3513000018804e080021d01110c803e03ae10000637973c005e080862f0002b881321a477400423840c000260faa2c00dc22728c0008080009d099a3480300800b1500221c807e08003b3019b70801205998c000a080017b01cde8804408000970970908096080150503b81c8022225d20006808699fd0001f080d808009430983e080ae08026c3005fd480be0800ac116996881a007fca80274083c971000060802008095e3002b60802e086801b00003c8008080033505acd4802201a9d00026,
  0x8014bd00f064803a598e780038080082700500880180b6e5800b808040db013e18800680255400060802581007830804402ec58001c0feb50006e08001e713865c80280f8304003005a57c000c06c62400960800025080003d08dae1001208009a309d70480368231d0002a0f720c00b4080022302073c80082b1c24008408132f100083c80400802ce100081c809808000fb160fe4801c0805f33000864800e7bc8d800ac4e91e001bc0813991001218814a078ffc011a08018d104d3a082dc18994800200800fbb06d7d880580be878000217eb8c00940801b6b057534800608008f95fca00802c1b9f880010085600f0000d8801a6932a401a8080433700dc5c811a0811d11001d108044080101f000f588048555fc8002a06c4ac0030179044003c0800617015acc80540800655157c348018d597e4000c01c264006c08915850000348054,
  0xd929400028086164900015080e0080071315d27080640802da1001de880440804c0100046080040808f65000858800e080187d000d64807e199dc00060b1c88000be0835a290000b48032080ba79009ce08072080049319ecac80b2080280700112880a80bbf08004e0f7a0401560800107080017f010a41012e0800259009b84803a080632f00b4f080bc0391d800ae08001b1008d94800a080008b01f1e88078080004708000490919090218081a1d30003c880f40800a57002700803864e41000160849a0b00030c80a291dfa0009208024fb007624803408004a347697c8096107c28006c080eccf000cf0803c09f138005c029fe0001e044b24002808d0cc00d2080312d003570802c169538003c0417a0003a3aabbc0062080049d005ed880700803e63000e2882e408001a500878082880bb2b001ec080492b013a088034252990000608031ed0007448054694c8c001a09c1a8001e,
  0xba2000006091c64001c4ea20c001e0286800138080030117ca3080560833bb3000794808208133e70010e080660800059c18fb4802408003fb00708c800e0800ceb003e908082080050300b01c822e08019c70e907085b408c7421000028800a080006b087c6c800203e33000caa5a8cc006c080cca30011ac803812967c00160d7f2800140800e1d36f2e08004030a680026021154007e3995f000160839df30001a480a4080b32d00019480400816cdf001254801e480a20004a0936c40006080138b025400809ac304440026840f80005408201350001d8801ed8fe240036081641b0001d080220bbe3c003808038c5001174814a04e268010008010fd06cd38815c08002773eca3080ec08042f10046d8808e0801297019bcc81e211e5e802a40772b000680807fc3000c2080de080028d03e05c80042cf9f4000681615000080203800060,
  0x80166d007790813e08021af000c4480400e2cbc0006080004f08001514d32090036154efc02840820c7100007482520802f4101f7308094070f08005429d78000246b91a8000c08012b50416a080122a43ec0012437058005008003970fc7a88066080070900a21c806427c8c40020437ad4001608044090004c880062d6dec0018080032bcbe6a480060803d75016530809008089450001b0801a040a240096080085d00a550804016b6f00120bfd450010ac4312400a008186cb0005348072080157d0122e88008084bda500011880460800065086394808c0aaa8c002801bf6c005a0a9ec000682c9ab004240802a9d0010f8803008b7d7f00004880920247dc003408000ad02ac2481ee080038b0952a0800a05e8fc00420805293018ee880140d9c600028080348b0289b080020800623099c7c801e08008f90931308156080043f02089c80060719a8006c,
  0x81215d00047c8130c14ab401045cb10c007642a1d0003234867c000c0fb4d4004e11da28002a050284003c6b156c002e021ff000360800c5f4dd114803223c5a000a001e66000f833a1300142030684007e0200100462080153d026a84802a4525080012080094300210c805a08000610308408020080004f030580800a6db42c00920812ab7000f08801808198eb000f988006080b4e50025548028d0b624000208006c50e40e8801e336224000c087fec006a87d71001380808d2900a32083e60800a61019e7c80667a19f8008407ad80005208028ed000ccc80060800493007ad0800c0801d210031c8801a048b8c001e2bd7c800f408033eb00072080b6d02914021c0801639008ecc809c0802b4b0037dc80402228340054080344500063c802a0a1ce8000c0800d2b156db0802408001d3095b08811c,
  0x8004c712f0fc801839e304003608dca8001808001cf0081188038080115900102880660800493020a44806603ff80006c02e478000c080010f84f230803a08000c108002570ad64d003e2289a0000a0812dd50000cc80ce1408100024080d3150004b8804ed31a4c002a023818016c0860a00188080a943000230830601b28400cc080438d0004ac8004080187d00a6ec801e080ce21000a98805001fd78007008000c5411eb881640ae1a00034080135d0049688032080059308005950042dd0046081da3b0001388030080e68d0048a880020823837000dc4830c0800a57c73afc800c0802a65010f4c80101de8cc000c09536610000248006080b9a7000210802a4bab5400320b6a58003a08004a903c50481fe080016108002a1065e6903680805fe3011af880b8080060d01c8d88086083ffdf000044806603223000b8080016700c3c0801a22552400767181a0002402fb080012080030107086c8038,
  0x63a8a8000c0800d8b01f470802a080298700129c800e08001cd047d20806a0804f6d0022a480144c80d40018080343703574c803c0800eb7007dfc80dc080c2b3001b54806601f8d8003028a4a801c203737401866dbc48010a08b7f5b00005c836c080004305341c806c080b15b00078481e44849ec002a080028122ad1880140802e2d0433c0800609a8db1000014801e08025810007a880340804b0b002010800208003a100446c802e0cc8d000c214ab3c0010a88bbc000e08042730088d0801008009350046508078080009d0628e0800e01eecc001c08e545300002480601c82f400cc226284005008018c100cdf4801208052ab0004108018080052757d24080600813091000280801e024784001c0800f174e3f0c80ce08001c908004c700a3f101120a3df3700000c801a080062b0027e881e40800e2f0f83d0801e087a1730000cc811a2bf020029408006bb01f338821c4c608000680bc830002e,
  0x8cc5f300001c8010090b1c001e8988f000060801ebb00d1f4805a0801b25045b7081a0a617100348080051101edc0813814b910000a9c02f400f207e66800d608008f503050480f21a40c801b60800565543d94800408c4d21000024804e0800c5f005c5880320803299063ca480180eae6c001e1347b800a0100003d08000e507e049003014a498000c080586f0026108006171eac000e08149990007d880220800f7f000e64803607e768001e901bfc007e0e30a000b47bdb4800b008031d50540b8802208005ad01c17c80061df328004e1ed8e400300800071061c74821208023330054388250080044f023928802a08006d304cbfc8042537e10001808005ab0093c080e008017bf08c30080c00805a3b00398081b0155ce0029e082593700096c80200f8474001208033cb003f8080060815bed000254806a05ac60003c080028308004bd005dd900540804ce100dc80800c,
  0x8013f3023cf0803608044650045048006826408005a08023dd000d7c8010080ae6b00039c806c07a7b40002080c3d1000478802e080074f0440ac800e08fd02b0000108018080220f0494608024080312d035fa8804202f4f4002808001a575c5c48020080cb53000164800a080bf6b004590800c0eb8a8008a0fe8ec00080815079000a3c80b2020e5000b4080ab4d002ec8801a083d27900004c8012080055d00475080ba1f1c5400180804d2f02c8cc808a080031300f89880e8080535d000948829a3ed3b4050008010c9004f6c800a55e6c0001a01d0bc00460800bcf011b80805601b5e40094080065301b0b48020080068301a48c80120bdb180040080062b12d398800830e87800120ec4d40010080c86b006bc4804a09511450000208048ac32d0000a0807b17002f94804a080b93b000178804c080051b007710803c091cf800360800d21011f4c8024361dac000e021328004e,
  0xbdfe400380fcf7c000a3033c00078081a6b900015080120dca04004408000ad08002a103585500be0432d8007a0881d400280800edb20ff4c80506ae6d4001c08008e9001be480360800373005a6080b408019ed0039d8803c047dc0002c081bc13000538802e01c074013210de98029c0801e25000d9084f2080018d3c9944c060084904003a37b3180096080033d0826ec8002080007108001a502b409004603a4940014080195b166a0c801e2f4d88002a0801625003cbc807e080010f0800185083349007208008710f8cecc05a080059f004ff0800a0a3cb6700000c804408696b500008c80040800287039c8480060299a000506f1a800030080038f25a920801016ce0000060800eb700eb8c800c080060d006864804481bc6c0004a4196c001808003f101056c801e08004bd03f4e08018042330008426e4e802220444e406480833b6300057c81e60928c8002c,
  0x4aa5800240800167080033d00e23100660803bad00e7f48016ba2dd800840800dff004d1080383c3200002808016e102dc30803608017630097ec801e0604f800240e484000800383c0002208002dd08004250139bd0006080103f002af0803e0805f090028dc80960626d8007208000df1099fc801e081f5cd000e48801070d028005c31fed001980800071080020906e32104b06e1f40002a136a5c027c0800a570b32e48016080127d008fe8802c08001df030530801008007510c2d308072080138701088480084a5b7c00484ddd24000408052db000e04805005cc5c00160800d2b3f1b788012dbd0d40056080521b003518801c290250004801abe000420800199805b9c806c0805ae501e0248086092d453000038800c080214f0264e0802430c938000a080010d0a39bc805408005cb03a65c803c0752ac0014032b240040081c0190004bc8014083898f00005c8022080f4df0005708006,
  0x1c4cac003c03f57c00b608bca000460800e7d19047c8006029fb8001208002ab7b37a4800e8d5c78006c08066f501211080160a536c00240821d67000a5c80020819a89000c08805201fb3c00a8080058100ec04803c0804db10070bc802a080128f007ed8803c080050900c0c080ba0832b930001ec80380801021001f348046100a10047c0b42e0500000880060801cb700e74c802e3d6e30001a04f9fc00520278e8003206a0e4016e080075108ca08803608035bd028234821002c09c00be08011ef002df080c008000ad71ba7080a808001eb028500802a982fd40026080a6030042e080181f1c30001201c5dc003015cb9c001e065950004608002e308f3f4805408149b70000fc80540801c5504c4f480607b23c4008c085985500019c809a0800f0d00361882120c46f401721e97800372024fcc002608001a30099d080ca0212640002,
  0x809e33000a44802c08003a900b35c802202a72000f630641401b208e7b81000010860c0800dbd05d908801608001eb080025700761500063d1400000e030d340058762c6c002c08016a90d1aac800a0801633070c08800e0aa77c000a073188001e2694b4005608150df00085080a008000ef2d9bd080440802a4f0a221880241f786000c408012b5230628808a17b5b40006080959f004fc8806616f7c400120800f290013c8803e2c5844001208012d1006398806a0806d0d0009848060080116900c2c480662be0180146077684000624fd70004c08037f1046a2885480e754800de05e6e4000a08018d100d5d880600800a8b293088805008002d7048418805a081227500067c80be109fc8000c0800c8900b550801a0800241058f7c82261123b00006aa0f7c003838cda4004008c83a1000054806c2c043c00060a49d0000209f1dc0034,
  0xcd290001e0800eb16444b4804e08003d7064038805a063e0401fa0800f7f054ad0800a0800065052fec83ba080072702dee880200811fb30007888006da37ac0012080e8a500032880de169ff4000a1f02480002081fcaf00013c801c15a9140014248efc000a080006d28c8f080440839aff00006880cc0576d002e003d710000c0805fd5004a88800814be680070083de1d000258801404cae002520eabec001c16e9fc006c08000172ee12c8044080138700194c832aca3430013c08008050201188008085055d000088805212c90c0018503fc4000c080808d00029480320813fcd000c58817a080096b15a19c80040208d400382c80fc0046086a77700018080020801da501a20c80300410e400165ef0b000680c2720002e5e7f04000c01d6c400300801529001284802648000028f2ea0c00a0806b9f002a0c807808001b72ac51c8060,
  0x30cf8000a0800f0700243c80020808edb00023080840461c801b609e7ae3000014828c080127d320e5c809c080210d034d7c8036080003d2c5200800c0808153014b98800e080968f00dff480180800c5f015ae4809c0886ae500001c8160100009d941f4c80262d61780072023284005808011c30099848002080031d0c26c0806a080415900039c800651dda00014867218001c080015108001f701038100920801d4108f54c8046080100f071af080680800053080020912380140e4081a7af000118831e07d75c000a0813e910003a880c002b72800181748880078d1b21800060800481006fcc801295d9a8001408076550099b0808e080008952ce84802a08298000560813e8f002f5480ba08176a70004a0812005ec60010205828c0040080101f007284804210c548001e2ebf6c00ae080cd0900138080080515f0001e0a66f4008e5b85e8004208007796878c48014bf4154005e,
  0xc3d6b0007808021c70012c080540204a800ea08392b700006c80ce0803c4300eac881681aa5f8005a343e14013c080084101145480a8080e08f00296480380803a15017734810c0804b4903113482be5cc1480090584a480050081c4bd000dd8803c1c83e00016ab5ff4003e0806a8d00027880460801e3d020e74803203fce8004c08001c90207f08014055ec800660802d650038cc80c6036eb0009c7156b8015ca8c100026209e7b3100000c80200804261010b64805e0882ae90000c08020021700007c08003cb0083e8802601d1ec00160800b8d006570801e0803001002d248008080b8c70005cc802e0809311001008808c080a7b1000970800a080015b83463c80540800185aad8c480e60800b3f159bc880d0080035f9f99a8828208035c300141c817c01f5ac0034080f1fd00303c804408dc22f0000748016080091d2036d0800e0875cb30000a4801677512800440f6940003c,
  0x80275f0009c080b0126ce0003a1ade040054681bac0138071454029008007d3379de48058024ce400d2685e6001f4a493780022087dec003ed7ea48001e0806d930009f4803a080092f32c2f880441e6b8000180827575000110803a08034e103b25c804e08003731d22c0807a13f15c001208045c700089880dec99f4c003008025f7015784807808314db00062c80160800e3b0010b0802408008ef004bd880740338c001d40399f8002a0807e7900709c80780874d8b0000f480dca81f5c029c1623740288039bfc00460226c80078182fb800660819891000f2480500803eef005ca48034080507100222c80060800a5715ff188008080716900e8b88010985f38002405eb00000e0802263000d94800408011ab0c221480384a68c4005e269970005c04125800520805d550002c48002082c23f0004d0800442c618000c,
  0x3642c001408059f5000cdc80069c4bb0000408025f900d1e880381b6d880018080107b2ecda8805884c588020c0dbf8000040811ca50000d880360bbb54000c085c48f00011480620c4750007608472a300003c8044abff5c000c3abd6c009608018b3000a7880124a7ebc002aa6a900000a080038f014514802a080156b00af08803e09129cd00004480c6080036d0a25b0860088a290007e0800925004b948010080108500209480120811ff90023d08006080033700480c8030ad0574001e080006b594588803e2981cc00240807aa500079480d00c4b9c00680806fb5016a14819236de70004c08123dd000618808a0803a3100192c800208007e1008660801c45a3380074080045501418080540320380016080025704d1fc80126661f8004210001750b0fac803008005a7006654802a5ec110008009b7d4d000010800a0761ac02a6022a100018,
  0x19cec40058080018d08e83c810440bdac001e1328d8003a080e5a30011648096271d8800ba08004550800727003a1501b81591340112080f751000150800c8c04d801026bc2ec04346fd3f400585667b4001208011450170e8808c08003f5009e20801208110c300052480700842e630001a48014043abc007810005f30068748018690d64001c0801241004a6480aa080986f002428800c0800c7315ca30801208013eb000de480340803775000c3c8006838f3800804419c800280800829001de880207b135800300803cdf00a048800c0801613029810805a08028d50154648018080135700111480225ceea80174613c80037e08001cd0101ac85d26a6ba00036ce65dc00180802ea3000e0c80300ac1fc000c1821d40042027fc8000a089ab4300002480189fe1cc0012080118d041460802099902000100800017080011545cd81002c08bb680082,
  0x8001df10f76481260800cb500ca2083fc080619d002ad880c2082b7ad00041c801608008bd020e9880140808c990001f08030109f300094c6559801ec092435b000030808a08ea54100003c8032025508005e080017b08001b70cd77d00384fcfcc001e08005d14230b0804808008712d01008060894d40001e08033cb009f048024080276d02938c8030479e54002a0831cdf00009880460fe5d4006c06438c00120804cf301248080140801bbf06fba880b20801e89072174805c080004f0557bc80ac080138b003a2c860e41d448004809ef080028082a1850001f880440807e0002a0808bd500155c802e7701f0002608000e3023bc4801602ed8800a2080004f1c90ec802a089fa0006209105eb00001c802e08000df15e580801a29b21c0028941f1c002c81e01400709e5d04002c0803e81000814806c685d24005a8663e0002e0e8974002a08000b50381308002,
  0x807a110007d8803608017b3018b0c80160ce97000068b89cc00140800eef008e94800405126400ba08001bb0d4ee0813e080103d0a377c827c11a96c00360803ad5000cc08086080335f005204800c151eec00100800ae5014eec8068080472f00b38c8042369b3800225f2c140006080008b01a478800c08000650887408020230e0000900355a0001066a2c0005a083e74003008000df1be4cc8038080bd6b0009648114a9222c0030080189d101ffc80660812d19000158801208012df00326c80fc0893ce500001c83a80891eb900006482b2080043f16884880f00800511008cc88022080b89300389480060800e5d1fcdb8804a15067c00247b8824001c02a78c000c0801b0502a3b4805a13abc8007808007b512f318803e1ccd8c00160502b0007204b5340018080276b00069c80320287c80042bdba7c0004080007f10503c807a21ef380046,
  0x81c2a1000168805a080003d08000890bb13502d85ca42401180800e570c054c8138080017b00b70c81b60806c91009018821618bea400020803eff000508803c243bc0001e167e4c0024293164000a080012513873880200495280006364d2400b408002ef474ea48024080063d007354801c8af0cc002008007c9005f9c8004500454005a0813c97002c5880600e3d480018080150b03d368803808000890255c8801208054a9010cdc801c080730d00864c806c080001713dfac803208047dd001c00800c08002330105b880900810e7f0029488012b58f2c005808001f305a744803e08021c702ed0881924ec38c0040040794010e081aa710021d880384aab9801ea08005fb01e864850008004490403b4806c08020690011fc804e058c00000a410eec0044080003b0c54ac8022080172306fa2080500a8080005808238210002d080840800e6b00c07880020802cad00127c80729453a0003c,
  0x801a7d1a00b0804e080018500a21c801644fda80080108998003a6990fc030887618400b2080246700f900805c08000f126364880067c43a400160802a130272108080080179b0057d0801c0c652800eac6405c009c1d8d94039e08002770d6390809c0801a230179a8801821b738002e070ecc000c08c43c00380825f450000bc80527805a000446f28a800162292b4005c21359c0010bc421c00020800af3253c30804606525c015659047800260805f57000ab480ae080dae700011080061fc7140096080010d080019907dfc900fa083e82100021c82d83c5fa400a6099018005609a114001e25a620000408039a704ce18800608009770206ac809e0800fa300715080d20b0b04018008000c703706c8016080003d0a800080121e2e7400443272ec00180800425080060d00416d002e08003b90062e8800e03dcf4006a,
  0x8003fd00c634802a081ad07000a60800c090b08000408044510090c080500807b1d0009a0808e0808143003f8480360800409009cd8801e941b5c00620804e530004a8807808381910007288030080aa8d005ed881060e9784001a1a30f800660811f7d00445c801203d1d8000644e6e40046080875b0004808056083f95900053c80b4bc78840166597f6001640f13a8027a08002b30f4794806e081e1f3000158801008001b100a4b8801e08002ab015714808608011d7174220804801f810004838738000dc080f3d7000b888014080293f005420801c041e38001e8d14f40032080bd710005c880b408001fd025120801e0800b3f00a924801e1c31a8008241d174005a0fcd50034a08f277100005c804e08067df003700807808013f908f6b080720804ccd01d0d4803a9a72f8000808020a1016be8803a0f2424000c0800cb506093c800e0bce00009a0806ca1002f04800e,
  0x8002770f0aa0800a080009d08000a73f24250048949974000208016ed01ce888058055cc80026085cb4009673ea100004081a91b00118880300807a15005868802001dd2800183b7538007c0c3840003c0879ba70000a880060805bfd01f59c8218080178d1834b4831e08038e300db5080e408762b3000118823a0802897001004819808007b502503480b80804bbf00660c80020800db702ab508010080014b07ef90802624f0ac00421afa8000581098900030080254b02d690802a08567d3000144803015be2c003008008712d81e480560a70a45000010802e15db3c0026067e68000c01d510003617211400100ba144000c08018f50009fc801208023ef025b4880b4080015d03bc408030087da79000060800208008e92cd0448016080017b025b90821009c270040808003d1062d0082fa04a274005a037248002408001afca66b0805008000df076430800c080360501b8988012,
  0x8a90c70000648160080b23f0011c480c00800101023bec806e08059570007b8807c080224f031e3080420800139016a7c801805daa400184b171c008008016bd15502c803a08012b900154882ac0801115124b0080020bf8dc008aac7ae8012a08011390b4654807a0800655005da08006080146f0c850c803c062d5c005e0d7220014605d47c017208000ad080010f0ae4b100860800059080033b05bbad002404562c000a65bde80002273724001e0804f87008b8880460803ee7011f94802c080085d00cac4821003b1a4001c034bfc00660f5ac0005a0801b2f003e4c80027be99800284c2fa80030188b68006c1800003d5480080e008065f300efc082762b031c00e408001e73062ec819c080128f011214801e084bfef0001c8803808011814987488076080187f001d9480600808353000a5c8080086c4a900019c82c8084b7130001ec802c08107cb00037480b808002950152c48060080881b0039248002,
  0x837f7f000040803008005cf00bae080b40800c6101376880160a70db100000c802415527400860801139162298804c08004d50062a0832a080602f000aa48056080cc4d000160801e0807b010002148018afae6c00d208001b136e270800417b1b80026159e9c005a08004810ebca881920bebaf3000004825e06753801a80802a6d024a38803c081267f00036080082e6df0002203c81c004e08017f3052fb08026080035508578c803a08005a706b790803808010851be6008004c81d080018b894b80096080109d006c2480120802e5b021a98805c01aec0006a080014b080040703d9a500381b028c036008002d70e7de480a0080a699001854803208b62d5000038801008002c53ae0488114080ec7b0002d0801494e78800220800c8300e244800e03e018008e080097100c8dc804ec0ca50000e08052ab0005bc81f0080025f04adcc800e153dd8010201f144000a029d6000980803c01000a9081b6,
  0x80001d08001e71afdc5008a0210d0003c0800d2d036f68803c08003371a2180800614a2540010080758b00d05c801408005150151e480402a6bf40026a94ea000580811299002df080124a5404000e080152500c5908010080051b777c308032102bbc0090080266900198480240813d0b000484801e0800a7508a74880100eb278003c0807eb900fcf0805a08005ab23559c8008061e6401060835bf7000060809c082aa9d000078807808107530001688030c42ac8002a0803821022efc80180800aab0068ac803c08008c3015cb4801a080060701ba58802a08013570255c4804201e7f0004c096ddd700001881b808034d300d97882867e45b400e608002ab16aad0808a4a8034002a08c09cd000028803c080069d0b58b0834c75d908006808013bb000e988040080003508000657671d900a2081a35d0001448054027bac000609e730001432fea80010080016706c8b880a81e6e8800061bea0c0026,
  0x80023b6cef20835a02f8c400942316e4017c08025bd01f234828e1363d000f00808acd000c708004080266500358880240800943005700802c081bded000ba8802801be58002a080a8c100047480ae080085d107178802c0800191080052900ecf100180800d010072a080340b2ab8006c0856a0d000060800c0601c80008731258003a08004c105dd2c8054080010d080016f03bb2d034e15db0002c60801d410f3d04816c08227d50011ac80444af4dc002e67cc9800140942f5b00001080220a2fb400c6080d069004740800e08083e700674c80942bf9ec0002082a20900081880b802b9c800180804c670007688012089c06b00003c8002031030004c080c691002ad8800206ddbc00160d8678001a07dc5c00d857afb4007e080404302064880640648c000200805c29016a008048080010f1a5a3080b80800455067800803e082a19700079480761b76f803660842d7b0000cc83a4,
  0x8023c51204a8813e02a49400160804d51013290804e08003b939eb2c805667c8f80004472aa0003e080291102bd2c8028080044504dd3c8014080f9a30024048120080c3ef000fa4800a096468900001880420800443039294801208002e305e050804e085f6ad00003c801e08000c5312c488012080281b03c2ac801e0898a3d0000d8802a0804e0b0003fc801e081d08002c0805a110002908036d2c374012c081395d0007ac8466a0f38001b6080075100d08c8032080275f0622d0801cd1d64800a8080010700e5f8803c0800067225090804a080c8d5002174804e08010390a6180801e08026cb0410b4803008016970236bc8172080028700840080480c477000ae3a92b4001a3210e0001c08013d900cb5880020801229006e14800408000890eca248014083f9bf00013c806c09e434001c08003df0244148030120dd4007839192c002c080051700610480060819817000830805408011a1003a588088080083f00c3a880ec,
  0x80807700162080020801b4f014efc800a08000df08002830149e90090040008008602864c015c48bcb4004660790800484bb118002a080007108002a5042a15001a2137c001900800bcf4745a0800e0805d5b000944800a247470003c1727b800600800347006a6880bc080033b617b408142080041b5c99dc81ac080055103dad4824408059e9010fd4803808028d9016e3480220831a750000d8810401bca0007241d3ec011808077f300f11480fc3dc2840012025f50000c08002cf01780880060814ee5001824801404fa24003c0800ddb0bad9c805e0800ed10b78d0800808001cf521620802895f8b0005602827c000c082051f00053c805a0eb348005a1560bc0012084b5090000408034080689f00043880800804e2b00aa3880163b31fc0108056f340128080099b009a9c820a050098000a0827c7900006c80f00800b1b1f66148044080085f0898b481ce1939a002c4,
  0xac9b40001e08016eb000a0c803008005932a6e2c80340800d030585e4804a08005fb0e4568800607472c0018082662f000194803608202c3000100802a0815b470006c4801e073bb00040028ef004dc08009770024e880ca080099b13a37c80360810ec5001f38800c6e7c60010843e33001500b42d0001401d1c80076080017522674c803208038410010e8805a042adc0048080016f009efc80764447f800380805d410048c8801c14cbe000300800a7b23ab408026233bfc0060080295d0389a4813221f25000707b9930004e08005b3055e248014047a7c000c095ff2b00001c804608002ef478b4880b60810639001c1c83be35e320013e08006414ddfb481f408b40c0030080b38100045480480802e0300be648004080098901bd7480140800b151144fc800a087408001e0cfc3c0030bc3e2c004403d05400781248640072080079f002a708058,
  0x6cdb400a00382ec00424264380230080ce4700693880a80808f2d000ff8802a1f1984002203e46001324b89ac007e19e60001ac0802063001d98816208443c016e035a58001608000830c6ffc8032a74388003408010b1014e50807e024aec0066d6ee58006206c42400240817cad0002848006081352b0013108058482b80004247fc1c005a083ac630005b880b01dd418000a1504140036070ab80006080010d01101c800c2addc4008008000bf029a0480780dc6cc01b60883b570000f880a6080011b08ac54829c08002230800241081f1500760800e27038a1884381b451800de8be0e4003008002a50553d48002173c1800100800515030858801e08001d33122648020080d91b0015a48018080028d3a09dc802e061bc000362f1d44000e2a666800460800c83002964817601a5c000880801c9900e2b08038,
  0x8009c00060800449004430800c01a6f8000c0804135005cc08052080098501425c8006889f5000264858cc0018090290100002c803c080026b11450c805a08047fb0055a8801208001cd037a3c80180808da700085480180802821006e0c808e08001eb10e70880d20815daf00012c806c068db4012230d4480222080ceed001a8c800608000e9022e988016d243a40092073b980168463e9804b60801ec500190c8058080049d0174fc80060b3f70001e0cfc0c003e05e0d80018c29cf8005808043390292c8800ca96440003c4568b8002425bc00001202c9940050099f69700001c80348d9a14003e0800ceb004028803408b77001440ea288001408003350046c082dc08005d100def88096080232701106c81060b99d0009c080017b00c4f8801808004fd94fde8803e0823671000bfc8118080074b1b878480440800cf1166094800a2e6b60001a,
  0x801f490f537480240800fd325588c8250624834007e02595004320803413001c14801e0800aa9002610801a01c6f4001e478b80002208159c1000204801a2bd278005408017630016a08006303a0c00ca0c5940000e0800e7d0aaca480040468cc001a082793d00045880360c3cec00160800a7f176b5080540b383801220ff22c00a6080204d010e78825209525c00187ee82c008c132c1c000c08024f7000d0c8016a8a008006007ab68002a080089f00201c800e03fad8001208003b9d5f0c48006080341b01f7d8802408000bf3ea340843c0805f7b01774882b20801cb702778c802c2dfdb4000c0804c6700124c80220800a97021810802054335000120909c8100002c8004205f74010a0801da5004750802a08909b300008c800a0802b9707e2e880544cbea000140801337000bd8809608020b9037b948010080033d02466c806e216970002a,
  0x44cd000f60800b6f052bcc801808054370006e4801208005cf00735080680800301999a4081c20801db300244c845a0820c210006a881683647e80048083c355000078800808018d71a4068800c0801ae301ce80801e07600c0012080097100a4e0800a0801a170048fc8020080013901b10c802a16223800b40801625001570806c3ea8c8008208000df08002810994bd00120201f0000e0808f8300a04c801c080051500515480020becb8000a0809a1b0081e4803c080017501f14c808a08a25d700007881400914b4500002880400807b8b00f82881260800dcd6cf99c8234080009d02279482b4080045d00f56c805aaddfc8006a080006d03bd6c802a0784e0006203343c0012040f7800480811ea3003ea8806401ffe00002080008309799480880c0cfc001a01da6800940801edd02a3308026104b04000408005fb0094bc802c08d4cc500005c806a080021d202950804a0800c6d0034c4808e2d7bc00266,
  0x9296001120810001000b64809804770400580805633001254805c0837751000284802e400e48002a08014a10bed4c81d608007b510956880be076f1400f62602e0001a0484b4004e080b58d002b90800a08010f1001614802608b018b000050808a0805a0d00bc24801009699b700000c804488a7f4003a1ba0800066080363b06162c81f208018671ae7d08180108bd000180800f59008be0807e1465ec005408001bb07304480140804205002fa480881c2e7c00380801445006bbc80b408021b3018d1c8030080064d00d5a48024056ee4019603eb9802520800c95019c5c800e2ad73800460806ee900825c80420800a7b027e888056080289f0036c480126cc03800d81aa68801440801c27095bc080c0080098909fec0804863fcb0001005cc7000141535c8006016ae5800d00eec3800660801d9501cbcc815e0cf100000a081fbeb000114804e,
  0x25ae8001e0800a5700b67c800808b3acd000014803625fdb00078029fc000465e047c0006080223903fa988026941c5c005e0800ddb005d60800c034de8001a080081504009c80040825541000b348032080023302e918800a0800b230cecf4819410969c00100b57c400441e352c00ca3c8850039803ba40002e080175d000a1480120801c09011640803c405e2800480800a637246388032080035f0aa9748058086a6eb00009c800208d4a000b4029018001c0800e870c3d8080380807267002d708018083a0df0000e08060080017b39886082f808021410246f081b208037d50141ec80100ece74000608006232833e080020801b5502350c80520800df310048880500df978001205ab7400f006fd1c024002c584006408023dd0115a480c2081a43d000968802e047574000608525410000608026080c9eb0001b4800c080123100154c809a080c7cf000be88014,
  0x80012507992080480a827000b4105b880140080430f0417b882c40413600016080570b006e948042080002f08f9d080c8080010f08004d501c2a100e40310b800647c491000ec080666100f0e880060800c730023b4801203ff8800ae083d34f00022c83340808a79007524801e01bc7800560802c9f006b24808e08007571a220080120808771005b74800241aed8002201a5d400380803ba50145dc801c0803f7901698c800c05f604017408030d10005f480f8040de40246027130001c08004bd023118802a08153d100039c8002021aa0001089cc4000540800c310198a8811602fe2400882181b4002c08005cb007d74800a080099b71271080064ee1b400387b670c001808017090010dc80240d3bc400dc022be40168080cf8900494481947b37f400dc09f96c0296080017f080024100f899009414454000b608d3ee500001481ce0803a63065c788028,
  0xa71fd8005408001331075b0803c09b111d00001880660800c25047d9c810e080045514feb0800c0800a3d00d0c8802a08002cf0148a4802402b32c008c0801763004cf480be4e397802840802e19059080810001ba8000cc080136d01000880440780e0028c5791c800241b8a00008401f3c8001a053fbc00a2080085f02698080b208051c100321c805c08139c9001cfc801801d4bc0004080023301380c80060815a51000720800808011a7003e90801208012790118dc808a08077f300290880340803367011850812e0bc5b6900000482e008047fb01f8fc808c05deb40258121a1401b0038cfc016608001cf00c960800c08806800620800acf00b224800a025bf00036071424003c080050b76a6dc8002c12a88002e080178d04383c806e041870001c08010e7000eb8800e02a0040016157d100132d28afc001463e71400044a0e44004e,
  0x306fc05be022440000636548400140827abd00044c801e08001f7020d50803408244810005b8802008011c3000c988006080a3b70011e4811a0805db902b1488060080092505d8c8808e0801a1100b96480304a0e740018436a1c0008097a439000014803c0aca44004608000299834d880500800805006ec8801804356800220800745014c04802c08a9ac300001c806c81a6b4005a0800067108970803c080569b001478809009ecb45000008809a03a7f400324837400024786698003a0800cb502562c802008150b900034c871808004ff0d7064804815a67400200884bb700011c8040af9a1c007a0806751000b908096080004f0cb49481920d1000001e080084109f694800a080022d09acb0800609f647500000c802a08001e7061530801401fb58001e08000ad1df704800c0c153e100000480de01dfc80018146a08002e087e9bb000114800e080d943000130804003c630000c,
  0x8003f5ad27c481fa08642830000b0817808000b5104a0081e202c5ac0058026304004a0800859014f0880100263b800080b4cc8007c0800fef0462f081a008029a10638f080840801c0903c7a8804008008710098e8809e0cc5b400640800dcd00156c806e08000a7015db8804216c8dc00100428dc001e0800c6d003768802496ff0000780e1a5000180800047080018d1ca5e100a474de7801800800bb9091958804c0803a13003300802401b408004e053f6400aa08179db0029c8809c080e2d9001a3081180f4aa001e00801517186ae08024085ddd50000a880a4080276b0015d0808e03f9e402d802374c001ecda428000a08006ad45e9c480540804291003c6c802a0810e4d002838808c0373600006020cec00040800b6f018edc806c08026cb0010ec80020800ae700b87080240d17b8006608146c50002cc803408018d100575480720800935015930816a09d4540040,
  0x800ed5107ab480143171ec007e5b5f8000600800c950e4d4080181addf0000a080013d012ccc80063941d0000e0802f45088d54801c27f71400380802e0d00073480b808008db00caa48078431b5c001a08015650d6468807808019a31479588460a0b7c800322618740004080095f4779248024b76774000e08000f146f238801c0203a0001208091db000c24801a0800e4b01647880a80377d8004e080e0b90019dc80040341f400322a5e7000220821523000234805408001b71b7fd4808c05246c035203c2280042080283100627c80481150bc007202bfb0006202020c0028094848700000c81be080024b5c6780800a085d59500006c810808000c7013c748084080021d0ff9cc82c61ed50800460bdffc001a040b280012108aac00480801c8100328c801808000e3775d3c80229ca920002a08004eb0202ec8110083843500004c80c4,
  0x8fd544004e305c48000a56c3c4001e08002c50271f8801e2dd5e4005a14a2b80078080297500a6f8808008000ad6abe18808208001b100a6a4811a05c550000808032f905afa0801808070ab00d0d08012080089b0109fc80340b5d94001e08025b102f7a88050083b2c90003b8801c136530002a080008908000df04f195006216821801fe01a4ac02a60890c5b000050809a5ec9ec00fe1b430000d80a714f50000108006080064700c3dc80220800779054300801a080d18700017c804052c7ac009e083537100007080ee080013d020b5c803c0804369032514800c4babfc0080427cdc007008137530007748030080031328a064803c03710400140294dc007ca573d4008c5f8d6c004004e5dc000c43b8f40168b6c9ac041004abdc003c0807a0f000c9480de0806295003398806a02b86c028208049030054608104184958003a,
  0xccb6c01500802d1f06d66480582bef2400de08002330097688174086850f0000308264080029302e458801e28ea2c000e081460f0037108006a0e4dc00900b639c000ca0060400040bd2ac004402c6d4001e26f4a000100aca40000c0800acf256cc8803208002b30800425006cad006608003fd008c38806c0d75a000180811b0d0000d080b2cc47ac04809660b400440810cd5002e9c81783fcfcc030e0812fa300011880040801fe1001dd0801a08003470800649007bd5003471e17c0062080024b711dd0803a02634c00141c20a400180802d61000a84804e3915e800180a6288001206aa9c0016039c48000891dbb8001205da34000c53e25c002888053c003876b4c400406ce2bc00060804a5d0470708032082223d0000f48070080982f00056481040f51a400ea0932e75000010833408029bf00aff8828a,
  0x80244100cde0807e4c8b6400860a8e341000008804e0ce1c990000048010083786700011480c008ab52d00003c8080080648d006854801822637c002a1de178001864d2e800161f9e240014bd2aa40094122664007e0adeb000d8080001310e00080e024a4c0004c0803095000ac880c60883b6d0000cc8048080003b068ed4847681c52002082d88b0000808002bd0800355018381005808001f702d5d0803e080025101688c800c0807703001364802a08244e70001a8802208002f50309b480fe080099b1cad3880060e559400480880cc00b208000b508001df16b919001a08000f10f33ac8088080eb09000bf4804e0802cef011da8812e89ff6c0030d9a2b400540c269c001c0801da701f6bc8018283cd4005a0800e8f00ef28807e0801b7f00201c803e08002f541953080d2080074f05b3b482c208007d331282880020811ba900260c80160860bed0001f8806c080259d001c2080080b2f300006,
  0x2f48c001ae148b54009c09b55c000e08483170001f080640d567800b60800989b908ac802a080052f0dcc28800c0e45b000044b712800de0805ddd00120c804a080033b077e88803a0800ffb0157ec859c0805e8b00bf14801008036f7026724803c0af7f4000808011d100537480d803dab400041a8b8400080833c010001cc802a0840165000178806a17682c000c08000b308001e708091d005c05275c000c08038a7072154801e0800209041b10802801f620005008038d70005c08060142d00004608029830011948048065c9400125a9240001808012b3002310805a0878f40056b1e770005208001b708002a501e7a50006944e800188056ef000ae029b54003c08019b10e316480287e582c00420b0fb8001808176d70004c8807e08000c509699c808439720c006008016f9005c3482ca080ed2f000540805608121a50042ec82dc095ff43000014805e,
  0xa345c00ee089b20000c03b388001a0800b8901b13c802e08012df0012d8804e8407bc005608001d30282b0840c080063d0127f880441ef6700012166f84001207d4b8001608001b10cf3b4801e0ed8a000440862f7d0000388018059f6800100a6bd8002a0490d4001214d6f0001e377fdc00063059b800aa21d19c012c1db0e4006c08006850967048186080025f00b1388172080130d37fe0c804808034d3013b6c80060802029002148801412971000940807589006be88014121040001090bee0000621fbc400300cfb4c00aa032a2000780803bb700077080ca0800e355503d485300592ac00180800fa30528ec803a087bb800540801e25000f3080267fd434000c1be434001c08011050020f4801e089c84d0000d881b022e67800e05aafe800040b2170000c0a2498002c,
  0x8efea500002081365a34a401fa0456800172080025f01143c807e6fa0e0003008000d3889bc080066d8114003c05c43c001a03108800ae08006a32f4eec805a14ebe8003a0838b7300060c80080801ca500d64c804e08005511c2e9880461719cc002a080ff1d003138800208013c30021c4801208055630028f080660812b3f00078480c608e9f870000288406080002b5b87a4804e12279000140800e1d010058802e0800407004d348008080043f42017c80a013a36400060452d0007e0801a231b513c806008000650c3f3c80503f7384000a080089b019500802a335ab4005001de6c00b208000a308000df22ae99031405d580000a505644001a080158f00720880221840ec001a517dc00006040ed400a215b8300012402004007008c13c009c0800a81c41e5c83fe5bbff800040849cf9000090807ea34274001822314c0044,
  0x1ecd8001808005fb53c238805c080079d04bd70804008004b10ee0508032124cb4005e081030007e22dfc4016e080c0f10001688032080069d009934803a080035900dc80821604fe3c001a08124970000e0807e0800b6f02fb54805a0db9d0002e0b430c005a08002810781e080b4080856d00c198855408030b9009c708040030f90001a031d24000608006f77476b0801c119988001a081ae400120800841462b00808a08005bf111764803a60e478007e08046cf00483c813a08020ff0586b880a2080091d003c6480ac2eda3c00320805a3b000c9880d808095e90004b8803c080041900b1a08022080013900f2ac8008080026b00d804802a054968004c083166300006080184102b0002a080181d002dcc803808001c101d36c800408072110104c4800821a48400c407143c003c0d3f5c00a2080006d02cf10c0a20802ba501fbfc8386081d479000100804c08002c53165788044,
  0x8007ed003b948026040880001c0800a1fc3df68802c08068d70103f080a653ea04001a05147000780803835009e80802208d1b130000248014d94b340018080031303b03c801207a440006c08db1f700003880220212f40098080f079003a3c807c09319f300000c82a8080092b01c204800a02c8680068081f4cb0000e8802a0801ac9003d6c8010080002f0a97f4804a080061100734080e25652fc0266032bf0006ad3cb9c0014032adc0064080e2c1000474804e08012cd00261080f220e6e4005e82fa70006c431da8004811df480164080b54b002f808028080017f041550800e0801163009644801208001a3008a1080a2081a69f000bb4815c0812469000304801003ce34005007714c0034080abc5000b0481ee080062300df108012146e340210096f2a900001481f808bb04001c0892d4f0000248008081969700141480281a61fc0018080089f57fd2c801e,
  0x80142f004e8480360d7688000808150e90005d8801c0800e8f0aa910802005a0700034244278001a7a9fcc0004080055722538480544d02bc000c080eae50013ec803205822800181209380018114728001e0802b99022b4c80360d3fa004446d89e803a020b608009e0800761004de4807012fb7c00120841c510005288050031718002208027e3001fec80242317d4000817806400540f2344001020280c007208092bf00a77080320800f310c6adc80ca080fbc30013c88068955528004808004eb3ca8988028080202d005988802a080008b02c10c80ce0802807000b78800407e0300038080003b06fb208222080321d00199c833456dbac00ae01f9680020081e8d50007a8801e0800409b573cc80361b3e30004c0604c801560800443d4f96481fe0319b0000801a36000280800377008bb0805cc0d6480046,
  0xcf38980036dd710c001e8f6930003a0800f4f07d52c803c08000a3121fd4801e048c1800203876b800040800737003f0080140801eef1873a8818c0800ed10089c0813cbbad7800e60c225400220800161080025100b629004e08003a107fbcc802633941000b208014e3032d24820008056150089bc81ec080260b0021f4822208061e1000830803c08003e500e7f8800c0580c00070032b2000380800bdd0019d0800609173c002e0800abd010f688032080010d4f953480540805fa1001774802810baa400360e4b40004808001d3031470801208043070129cc80500875a4013c0800119080049d01d21500240801639003ad4801e0817bbd0011d0800c14ff8800620801ead02f31481060817afd000dc880f02a02e80042975ec4003e05acf8003a08003d710590c80ea04bc6001c408001c908003fd02aa1901fe08226250000bc804608006df7929f08074460ca8003a08251dd00009c8048,
  0x776590001e080183b058d8c80580800a932c97b48002085af01000040843e1734ec005e5e5258005042855800f626f28403ac080016705fa84805408029bf066cb4800c023de400600b75ac00360d1418001408204e90000d0800409bcc43000018807e080538f03423c803803073c001608000df016650804408150f10004d8801e08049e5001acc807008eb9fd00005480c0080099b004404800e080014b05c5f08046080071f08df84802c0800b8d00d2ac803a08000490351d8803c080b4c10005a08008061ab000840800251b18fc881120800101080015b01b57d00383cf71c004801dbe400123bdd000094085bfc10002b880e608084af010ffc83ee08003970069308224c3ad0800d808004c7017dc880220e0904000c0d91dc0054038de400480329c4001e0802ecd034f08802c029290006a1fded400449e78cc010030651c0036c4b9480098,
  0x125878003c455030003c080051b0031b8802a080078b06fcac801208044bd0130a08082081636d000ad48020766fc4014802742c021e0802d610b9d7081cc08009770198488002080303704e4cc80580801d5d000ce4800808083650010348016d16b68004e05b704005c0b8bdc0064157b9c002c080127d09aeec8018020b24001008007ed00ec1c80c2038a800022d052ac002a0807a7d005148804403cb200028046b300060080002f080010f0a8bd1000e22549c0426080f595005288801c020b500056080010d6190fc802a080556700181082160808ba900180482f88b6c5c0038083539300067c800a08008bf015630802a494574005c98eccc000a08019cf016dd0801208008291ce894803c08a9a5300005480d81c52f4000c041d8400304da414007a0800a1f00165880160801c3300207c8026080052f002e40802a054e6c001c90126c0002,
  0x802e8500fcb4802a08002cf00c6a8806208009a35e1aa48060086ff7300005c802e2e627802360801b4f0280dc835e100f500060110e5000d401dd580018082603b00107881da0d76bc002e0f95b80014080004f16b2608004052f98000624687c007e080812f0046508014152048003a0810d1100039c80e60801efd109a08803c3ed290004c5ec0c8008a5cd86400620828ec70008c080540805b870016888064080008908004cd048cf1004a097f9c00180804f91006524800a0900c450000488030086973900007880440800bb7001df080100dcb300060080015d08003d102373100de080062300bc0480f002b794015c080003d066d8c81a40839f130004ec80b46593ac004e08000df0219f080380800f252471e080126c4b44007008005810056ac83660810e2b000990817008060f5000530802e080134f1c3d64801a081fb65000860808a0802141010b7c80160800ceb0163e08008080281f077a508024,
  0x5ca2400012080032b01455c80560259d000180800a974dffc0802a08382eb0001b4800a081f7bf0003d8803208d3faf000034801208010510080f0804608018350009e48002080041baac8c0802e033e6405580800119116ba48014081c427000824800603ab800054081c03d0003c8801e0801b730011cc800c08e3fb1000064800a0800e5904e9308020080ef95001bb08012080275f00071c801808001af00860c80400a7c14b00000c805a099b125000018801e08016eb1b51cc80e003d7e40078080a10f00163c801608000c108000e9065cd1007e1290e4003608cb0800440804283009320800676928c00ea52c7c0004e080112d00ab7c80902b8bfc003c02638400429c1918000403870000620ee0540034101e74003c536a0c00263c35b0003008000e508005bf012c51000c0801aa70b71488006035f2400222bd4d8017c08047170004d08006080c24b0001b4803c07049c0040,
  0x16ae5000080827cd30000e08010445380003201e86c00040376ec001e0800cf100b6e880321488bc0082083c94d000150806e068fd4011e0801c2700d6c882de0801ef7000d7c802e132240002a080001f1813d48002080038b00b2d88064080002f08003f50930610026b13c94012a08024cd00408081a60a41dc029e30577800182808a8007e08001cd0291e4802a0801c551286b88006080013901182c800e08004256d2d3080601bfd90000c30d888001c080020900b4c0801a07cb1c001828b6c4001e080050b188360800408015290033a8801a23f66c00227b0360007a02273c00120801181012d78817858d4d80318505488008008000fb5d4ca8800a08009490028a4804a08000d32bf640802a03d924001e082ec310008f08058080001d08000650c600100440807e290032c8800c0801ac912a2208028080015b0721b0811607c13c02da80679001f8,
  0x1a984002285da00001408002c59a2bd88022037d0400120636f0007808000470800071044e81000c0637c800740800d8105cd808066436174002a08024f5000c208034096f180060080c5db00241880120200ac003e080048b00cd28801208004430040dc80066d7a280030080016100e788801008212d500049880600802c8706c798809c08070c300069080d208003cb01881c804a0800335030518802408027af083270803c08090950025a880de03599c000c56947c0024080045507cbdc80362017700046080016f73674c805608aa4af00002885f44144d0014a0b6cbc01aa230708001808012310011488004039c9000180237000014c38fa800283cd938000c0b8f5000240800bcf0036d88048080e9ef001758800c06f78000061712f4004e080143b136f68802a15dca400660802c93000888803e02bfb4002e08023b1009f608018,
  0xfa368001250feec003008004cf00609c800c080b82b000b7c801819962c004a08130ff000ab880040404a0005601a81c005a0c1dc00022080009701ddfc802a01d478000802ca9800c6080585b0002bc801e083fd85000050804eb230fc0042080103d001b508258086cf9100008082d6080505301c96c83182c878c00e8080c6eb00018c8018080014b960fe48054085d82f0000fc805a08000710c12a880788bad1800480805f27000f48800e0807a930002748048080e43b000514801608046450005d080240651d8004202f94c0038171394004808050c9033574804208045bb0232a080b4087ff8007c0810e4700024080a21bc08400260a5bb0004608003f108004cd00a075008a0800a390d11f0800808115eb002e00817e080e1c1002e2c80021f750006880800083080009710c951001a5950c40016080010f08006a301d9110020080e16d004750812602618c000c08020b10007948054,
  0x9486d90000148130641afc00ccc0b2ec004a0db640008432a05800189cfa280060019f5800041800007080002f2c37c1000cb8ada80014080011501a18080460eb71c005a08050030003c080d2080775900ce7c8018029d6c00e0080017501af3c805a01abe8065808030bf0045a88008133aa8000a0807f39003da4808c0806b230056548046206e80001e180984005c0e188c000668e2800070085bab90001e080c208018d10017e480280498fc001e92bb30003c022f080006080a0b50008ac807208008bd03196880540827e09000a8080060800fb31198a4809008003cba25e14803e08004070ec608801286ac7400fc0802acd02ae2c801208001a50108f880720805d4f0027d481f2110f3006247be258000a0800c7301df7cc006080494500faf8803c0c9d50003608000f10151a4808a164e50003601db5c00380800d3f0135c48106,
  0x714fc007a29e5700046026b8c008008052db02145480060801e4d0351f8804001b9a80006080ec690007ec8054bcc72400602a096c0036080006508002930364f90044080782b000af0801e08002d73498c4803608014991ddbc880d004a598005c08001d3009e50803c43eea803ca08003b323d75c81080801f1b00698481260800f533cb628804e0447b4001408003cb91f9c4803602321801b43c3390025804a8800008080025102c050803408011ab22981880180b2068006813ec38002a7bf32c00580a104c003c06be74000e082a5e30001d0801208002ab068f74801e08004d5005f50800a0716c4001208001c900c498800229cf0c00300800c0b06365c801e0ad65cf000008800c08007c38f1560803c316078003c0800709010a90806c0801d9502c72881622ee434037c080178d001a9480560800301080041901199100461bbebc0026080004708001af0361190066,
  0x81a3b90013f881aa080a1fb005334804a04f6400022d06ddc006608668350000f080a4554248019e104584043e0801115005c508114080042dc3cf58808e41c57400120c65e8001e03260400020804f2d008b48802a0d46cc019e080004308000490a94c900280446b8001a0803f3b052f3c80040b4144003608003ad0bbe00802a08001d307f4348008cc901c004c58c1c4001e08ac18000209ebec700001480347c0374004ecd44c000540802ae30791b88024080020b08a390801e0804c9900218480b417b7f400020c6d5800100c5ad80024080047f10a4c08092080021d0419ec80dc080050900b96480fe617e28064e3aa15c000a080420501efd8803c069240005419d08800060804a450019d4803631b6600008081fcd50007d0801e149eac0058081f8b900009c815862aa0400100380ac00149387640004,
  0x8006a1003818804602e3740020082fd5b0001ac80a00805ba300d0bc800663e88001140804e37000dc881be0835c1d000244819c10e09c000c0800bc34c452c800e0375b0007c0801a051572d880a808015250072d880020800d1300a31c801201e500000c0e4698004c04143001280801a2d01160080d0080a34900822083bc08014590ab36880480232a80040080020b008628801e0792b4000e0802b4f007880801008018b90e9220801808001b103909080141c25f8000401cb00008c0804357001cd8800c11a4700040081b7c7000f30803e0cb2b4000a0802cff0189c0844408020ab14d6a8812c030ea00020c2116000128a7d2400060802c2f023ef080060812b99001b14801e2be17800d2081972700032c802808026f508481c804408058c702a0f4801603dc80001a08007e100251c806408001bb0da55c80080802cef006b7480060860037000098808808013d5094ae88018,
  0x81037f003c60802c0db8480010080a6990002e880240801f01011b20802a080138b14205c816e074bb000d8081aad3000180809e03593c001e080313901929880b40804d59000560800608802a300004c80160800c89064ed880300801aa70b4ee8800c0800239080028300cb710096080260b0eb974802a0800551038790827e08006df08a82c81de1f23a80176878b3c006a0884880006d1d4bc0008080496d0040b48016080163300963080560638e40028acb96c005c136594003a080224b0e0268801e0800f43001cd4802c0807af500163c80360808641000958802e49b21c0102090b0070000188020047318002e080013701046482422dc928017e081451f0004ec808c08034d302236c8048073db400120800241085ac0802208039290077348308738a3401de08365c3000270801a0884545000034804e0556a0000c077c98000408008597fc8c0801a0801da70023e4803a1e44580080,
  0x80069d027b8c80540800cf700278c8012a15e40001274570c00300dd8ac000c080122b18b26c80340866a0f0000e480120800fd3001068804808013190a7f8880ce0808f1500098c8066026f20006610a1c4002e0800a7b015168805607294400a00cea240024dd589c002c209ee4007e08001330ac67083ba087702d00004480040800a9f05a5c4802a1645e000300957c0000e080330702b2c48016063f78006e080296901ba3c828e31ce8000485bc75000ea0817407002da4801c08367e70005c48084042b04003608bcde3000030803608001d300b4cc802a55dc70007210a484001e087e2770000308072082d09d000264800601e120001a08471c006c362a94000a08003c7010380801e0803eef00a19480420c294000360805803001f8c803008018670706d4805c0800e2f00262480100800089053484802a0807aa50137b88048085d8cb0002b8800c,
  0x2d118003608007c3077444803608008710144e08028025d7000aa0e9dbc000425dc4c0048080316102607c805408000c101a81480fe1316c0002e080a0db000aec80320ba880000608008690acd9c809008954a900001c805a0800119015a6081120b019c002a080004307e9d88276080349d0094a4810808023b100237c800e027c70004e075f9400360805a170002c880544804a0000c08009718b9e08801608024cd01aea4802a08195ef001578818c0800ce518051080c859ff60016008026350a45e081ac084b1b100011880ea44372c007608247850009188024083807b0003008032091214001e080012501f060800a4d8dc40078048eac00388cfd4400f008003a935cda481660890d390000c0806602b92c001278edf00012080106929da7480020800371297a188084080b53f0001608036080006703c64483400851c4024608053ef014e988006080004703f3248188,
  0x8003a901525c809408000b3080025103a9ed0018089ffb9000054800608000e90db18080200801eef028b40804816c6d00016080047f005f34805a0800833002eb0807e080351d000d5c8002769070002808774b90001808098805b70006cbd42680076035fac004808005db03219c8002080b7ef001be880eeb559fc007a119cd800a008003a10dc7e88060125ef800d2280cbc00360802e010671288090080098f0042788420080356f000678804a044924002e25c158005a584fac002608041f9000c88803c65a25000060a74ec002a415eb000480800d4f02e76080ee08442670000b4807807acc40008080064717b4bc802a08030590347b08030078c10011a04b3ac01fc0813b1f00018c806e08008a5005858800408023bf03b1c080749d383801a8080004f18e38880440bea00001676bce4002002733400887bf5ac02a60820c7d000c488020,
  0x804969001be480140673f400a008070c70018248036353d780008050228006c080011901180080f4af31e8009618ef1c001e080c811007a7080140810e070011c8805e1492d40054191814032a0810519000b1082e41f87e8004e080615b0003ac80165151c0006c0801741020328801808014210103c880ce05c83c0012580d38000a6167f4002a0803509005cd08020406150012c0821bad001558803c0802c0f001000802e165a5c007401cfdc0012dca1380024056870002808002ef04da00803e01ccdc00d008003fb0931a481280ba64d1000004804208198fd002210802212e55c001408047ed006124801008002950d4634800e020348004c092c70008008b870007801aa2001320b1f4c046e0801a0500796080040801307003a38803c0a7be0000c2fe878003001ed38003008005930061f88032,
  0x801367087c8880426395bc000aafbed000540802dc708c0e88020080052901856880464c06a400240804f7b0004ec80540800e2f00ee8c804a0810ec1000b488078024958003c08027ef01e2b08034080401b0019c880080d335800166afaf4009808005b30ccfa4804c0802669001dac8078080993100042c802a08052c3001680800804a110014208000c70ac56c803e3ac790003052b7f000b808001af03c4e0803808007ed018b508028080004903b6a080440800371051c68800c080543b0008c0801e0818e7100076c806409789c002c065254005406135400360221b00016080425b004d7c801a1fde70011a081aa11000d1c80581189740518025a84003020bc7c004e080006747432080e80802bbd001c5080140835d5f00083880100808fd50002e88098080300d01f978805a0803d0300c5e4800408015c1000ad48006080003d03c0f0803625cb9c00fe083f2830000688016,
  0x802287000c1c828e2922e0005e08006116ed4d48018080154900471c806008005bf568eb4807a08042d303b240804e0293a400100800e0900d2cc801208001330a7460800ccffc78000e10afec000a08004430728e8800608003b38a09b480545602a4000c685bb40032080004988e028803608002e700675480d808000ef015a048142068478033602580c03560791f0001608022730058d480140800f5317951c801e0804f4900046080580dad30000e01f6640172ad84d0000608863cf000024807a1510d0000408021b5002b088042080aea7000f3c801e04a0880030a8cd38001408006ad00c6e08060080224b00076080042f6e98000e080022d046f34801e08034ff0893808028080121f13be7080620800e3534d294802803bb8c004a080218513589880120916b1b00004481420800df303df208594080a987000fd8801a08003a112ac24800c2c74dc0078034b34002a,
  0x220948001808012cd002338800608e1359000014804e0807217002680804208aae6100002c801c367bcc0066075ac8040e02ffac022e080001308000df2e2481004a0817e8b0009a4803008048ef000c8c80160823c6b000c60801a04629400540800841010e5c801808024bb03a234807e0801de10015c8801e14b664001c403374001210000a34ffec0806808014e308bf30801e080b04001c1ff8b4001e080006b4d6040807e4330a4000236e8400018080b11f0002b080120801f3900082c802a1000067c64118801e0801b3b029d1c801c2f9034000803f8cc000c3aeac400940804b3b00198c80b60800611051f98800a0800bfb02f64c805a0800c11021ba0807a080329f0005bc804e22fdb0002403a018000c080b10000a04e4bc00200800593100eec803c08001cd08001d301cf1d033a080d4c500027081b88a0b00009c1078d8004c0386d000200eab30017a,
  0x800527a4715080380801183001640803408719b3000078803ca1b62000f00800011080008935ca010008080040f02d6d080420b876c0028083635b00005480c8082090f00023c81440ffe44011e0800dfd001a88815e08006790363dc81da086c3170000e88276694e7401740801025007544801c080249b001f74805a0daad8002a08001d30151bc8066276b2800027eec8c00105dc924002a080075100de0080140800a3d0163a8802a0a719400060800df35ab6a88036183ac400822422f80024080010118984080140419d8007606996c001e0810f0000c08000d321fe5880020c0ab4008208004ff0379508038354fa0002e0e3f4c02ac09cadb500000c81d6080108701528080400800067099300801208043ed003f0c817a1e8da8008426502003d80800a6305e2308018029700000c08001071e502880200800d7903a5088060033ef800427a2c3c0006,
  0x8006d904a760800e03aab40024082d14900086c800a080246b005e088014d3d48000663b93540034081279f000b1c800c3645cc001e080c5a7000378803c08002bd07cc80800608096c1000384803c02969400020f0cc8004e022114000ca64ddc001207b5200054080c9df000f888042080035500841c800408002abcee05c80500d687c000a087bce90000d880bc10f340000c01e2d800d8d60498005e08033730073a480560801a0300253080540800bcf01da08815a0d28ac006826cccc03603278a401ce0801945000a78808408018f5041900803a080010766f06c80180800a1f00171c8038808a5400040809a61000c0c80780801b91000c24801e08006477f18f880362f4ccc002a080008308001750fe80900360360e4007408007cfb6ef0480280298740012080191500117080480802b7b003de08014080477d04224880124209bc00c408021f50bd4a4804e,
  0x78a714000c068164000cd7a874001e08000b507e520803408004ff36d038805a081727f0003e480686f42c400042903ac002a030ee8001208000c1080017b33111d00260805363022cb8802808021c1000ca8801e0800295009bdc805a08001910324d88018080032b041cb88038062a98001e08001af080042501ea3d0076081c8c50008a081dc08009ad0032988030db40a8001c293010002a080016f02c24480081421d400300814ea3000254800c1ff39c04ba0800617031740809e56333c026e082009f001338802c2a2e3000b80804c550077a0801a11d644000679ac20001612a7ac00620836d69000190806408000ad016b48808c0819be90004108004080026501c4b880f809ff681000008804c0800a3d1cd940804a71860c001008001376710648038080562f00059c802406bb0c002a08000ad09f20080ee209c34004a0800fd1001a50809a25cb540042319a88075c,
  0x8a4c2900004080281c72b0000e0829f4b0004f48010a62414004a3dfc600046097a4d900000c802c03b53400700802a4f06ed3c80361bc2d001640803fe9000ae880b208001c905f4848128080953900040c81500808cad00028480121338d0004cc7f51800140a9670000a5712540014053c7400fa0800653075fc0802008001a507f580800a20b1c40012080ec4d00019880b45ab6a0040a1544fc000a0843a0f000198806e9e9804003012a8a400520809e47000888801208000d302925c80c2080078b004e1080be02d024009008129d9000ccc800c01dcf40008086ac8d00005c800c080048b06098c806c0856aa700032c80a601cb90002408007d389965880c80801af3060608800401eed0002c0af48c300000880704e56880002081cc4900038c80600800d790905fc808e1891380122080122307556c820a646de0030408001330fb2f88266,
  0x9a56f900001c8052022c9800060525e4008a08015650135a880540411000066aa98d400961016b800ba56d984009005712c0518080698300b65c80240b788c011e066e40000c081d9e1000558809c0800b6f00e370803c080066526f328801e0803e11004b6c801e61998000683554b000240a3254100000880040803bcb02dba080200296600030082d30b000340802e0cafec004a08006f7007af0800c08017091252b88108465f5800186f11f800520802405000abc800e0801d4b02b2b8800c5bf3600034b52948007803eef8001a0800e591e478c809a08000b307d760800608003a9034764807a08021b3009560805e0800517006dd4827e656c78069a0800371d665fc8014083c8e900052c80840802029006bb480100800f4d6348cc80b408023f30023648018080016f313af48014080079f004dcc8004080766f0002dc80ae08015d7000d80801a73219c0006,
  0x30f3003ea080051108d23481c2080003d088608833c080296f013bc08048771c3000140801fd300c508803c0fbb300018749860001e0800e710024ec8006d83a8800340800427056df080200e377000725de6cc0004080f83500023480565a0788000608679930001b4804c081e5cb001914803e08025f90022e8800a99bbd4006208003550d93a0803c0800dbd015478800a1a061c001e0800737095e98802a080128f1611548014080121f00296c810e75548000100803167000c6081a40804bdd0040c880f20801e3d0040c480ea01e620039c066b1801260800eef3df3f481d40801e2b0027c4802202ff70000608018fd21e5bc800e088444300006880120800557032b4c8066b1ecf8000a0825c8100009c8024080028103cce4804827fa2c0012080098f9a53a8809807ee48001c0809f7d0009608018080009502d0908006080a28b0030fc8032080017f00c940801e0800c2f0c67dc800c,
  0xd8e40007a43e3740276080233500e920815605b6cc012acd8660000e0802c0900dc2480cc1a5e4c000419839c000608028bb00064880c0080065b2bc0c880444944d000460449640060081c441000264803801b5bc0094080016fc59a6c802c26b99400840805035016dec802808bdb9500009c8032192b08001cbb97a00066d162d4013e08001af8e2fa884580800d8d00215882a41bfc60000e10627c003c08292010003a480ae78fb300024c6f9c8000a0b991c00260801517004ac880480c5e88004018f8b8009c080023b08006a3008dc100261eea2c0024bac34c0028080661d0054e4800c080a4ed0004ec8080080c6cb003ca4800a080004f92df9080240801bef003ca8803808024f700e7b8804629e6a400124d20f80002478c5400fc080c2d5001f34803a08000353d7c2880300343f8003c0bf8800078,
  0x410f002e808005d100626081f8143db0016e65537c003a50076000083f5b10005a080811d0001f480344fdcac002408028c100105c802a02a8280018080010708001fd07eee9006c08001f300ea9080120802bbd00486c8174080080f24ac1480260802dc501ba5880ee7368e40084092298700003c804a080690d0037408010216f6000482d5310003e01e52c003a0800301039960827801e67000100800cf700e3d0806804cdc00046095fb6300000c83120bd8d000207df2f0001007a970002a08019b12288dc806210275800520f1734005c0804705013b94803c0800db700b3448006080a3790026c8800a08017a50310a480200e446c0012019f40000a0800025080025127e965007808038b70019ec806874788c00060805aa101d4a080d208019ab0064ac825c08034f100342c807e08001e7080051100b3290050171f58007208008ef1b4d848076237198006c,
  0x8018ad000d4080ca0800a9f646e9c80ce0800b57004d3080a808016131880c0807808040f700793080521e6dec009e229630001e080044513271c800c05d0d40052080018d017e9880140869b0005a0800139011d7c802e0801da51313408018080067f0046b0800653510400ae08001b100b4188134080ecc300014080229c34bc0072080c103001758800c080051b003c00801e2cf22c00180801273047b7480540823a5900024c8542080067900b18882081dbff8004eb75a54007e0561c0000e0807591006fbc8048084243100055c80180815d45000554802e080025f01b708809e083a7ed0001ac804e081b0d700091080047565b8001e3a95cc00420800bb70b7228800e0ca3340010088c5c00080805a4d0015148082b854f80020222fb8001603c95400da08001338a3ba880282d4b78000c2f919000c608028df08d0548018080c09b0029ac80e6225788018c,
  0x80a97f00053c84bc080161900895c821a080009d23dfc0808a080327b070d34802a0803b2101f9c880080397a8003c0800133296050800a080f871000b94803801cabc003aaf5cd800480807057002d488006a2510c005a0a48f80002042dcc00060800bfb0d62c8803c569b00006608284c30006048012080121f309470805e0800d2b01ef24809603b50800a202fc6400bc52453400660201a00004080055701519883f62dc0cc03a24cefd8008008003131f5ba8801803d6d800421c5214004816bb6c00d808005fb045d04801608056d5000f788014084347b000320801e10000670b98ac801208296a10007c0803c0800185021f28802e0d269c001e102e10002601fb8c000a0802605001dd0800c08001c178082880240577b00072086af990001d4803604d2200050080010d04e50080f0088d6cd000020802e088369b0000cc833e0812eb30009c882c4,
  0x3784bc0012725e80006edb512c00520800f431be4008014159c080084084a6530000d0802a083210d00007c80100470f4000e0803b2d00754080300801a87004ea0802e080015d7f5bc481260809e53004488803c02eec000ce5666bc019c08004b10038f481866590a0000e0e318c0030065b0c000607628800364a6f24001007e51c0032080b4c1000c9880e80800043069348820608018770092e4832a084ca710000688046080143b004464801a081a8e1000248809679726c00120440680046a26e0400203a383400280800e4b19e294808a2fd828004208001eb3ee044801849812c00660a54c800140801597052bd080cc080402102b1a8800a082384500051c8018084ab7900006c81a608087470006c8803c080083f5201b080a8082192f0001608028025890004e068de40066080647500892880060800c9d005ff480541906ec0044,
  0x478bc000c770d0c00e008078d9000e14801608000b501aa18800c0802543082b0080060cf2f40042080220f006d5080aa23e24c010e0d73000220080e97b0015c080561c821400100da5d4006cc8124c004a4a2aa8002e779d0c00aa081f07f0001a8804c0801c8b000cc08080023740001c080033d15d038802608002ef00a264800c1bfa6c003a37bab000a450cc4803dc24f810002a0802be7007e0c80260802b990005508040080ecc90049b0804e08049e70370d4806c08009ef2b67f4813408dd6c0082747c9000ecd3214800040b6010011c08000c74500f880a208b924002408f764003a068f58001e080cf7d0006b48018080164500ec1c800c01ad3c0008070a7400dc894fb40056080177b1ec3208046a74e94001a22246000a80f5cb00370047eb0003c08085ff0086b8808a,
  0x171bf8004634c38c00ae0687300012080038f6bf2ec803e02b2100046080a459000bdc801a064c1000240800971004298809c081127f003d90816208b87c002e080009508001b7018331026c080045500534880b2080043f0094a483f60802acd003a08802403b3a000181006b0003208025cf006344804808110410020cc809a0814dc70004c880060806e3b0006b480600300fc00a802a3fc008409bd0c00440f3064002a023578009a0800641042ffc80305a2b14004408016ed00292c800a0803e41003138800eadd23c00220800dc70ede88803c08000bf080020b02c281002c2ff428001202a0bc005408026cb0010dc80f058f2a4021c080422f00467c802e096348000c08005ad03ba308006088e835000024800c08013873a8a2c8048,
]

theorem S0 : RSFrame.seg 52999683000000 52999683997856 0x410400000110500115041114100441414450014450504105051040151044451455145011554455440455510451551555155551555551451414551554555514555555551555555514455515554555555555154551515555555555555454515515555555555555551555555551515555515555455554554554555555555455555555551555554555555515554551555555555455554555555555555555555555555515555555555515555555555555555555450515555555555555154555555555555555515515455555555555554555555555555555551554555555555555555555555555455415555555555555555555555555555455555555455555555555554555555555555555555555555555515555555555555555555555555555555555555555555455555555555455555555555455555555455555555555555515555555555555555515555555555555555515554555555555555555455555555555555555555455555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999682991808 0x0 D0 7588 = true := by decide +kernel

theorem F : RSFrame.finOK 52999683000000 52999684000000 52999683997856 0x410400000110500115041114100441414450014450504105051040151044451455145011554455440455510451551555155551555551451414551554555514555555551555555514455515554555555555154551515555555555555454515515555555555555551555555551515555515555455554554554555555555455555555551555554555555515554551555555555455554555555555555555555555555515555555555515555555555555555555450515555555555555154555555555555555515515455555555555554555555555555555551554555555555555555555555555455415555555555555555555555555555455555555455555555555554555555555555555555555555555515555555555555555555555555555555555555555555455555555555455555555555455555555455555555555555515555555555555555515555555555555555515554555555555555555455555555555555555555455555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999683 * 1000000 ≤ n → n < 52999684 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999683000000 52999682991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999683 <= b) (hhi : b < 52999684) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999683 52999684 RSData.cov b hb hlo hhi
