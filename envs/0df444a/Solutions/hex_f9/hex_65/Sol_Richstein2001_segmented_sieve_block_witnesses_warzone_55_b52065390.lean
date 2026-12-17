-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065390
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:03:38.413211+00:00
-- url     : https://prove2.me/submissions/b33d709b-3319-4342-964e-637da6b2a84e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065390. Every even n in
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
  0x6b45dc005017a784016e0800593a94bd88018080035f02c9a880a823277800120874a8f00008c807c0801241002b748060080404501ef3c801402185400ea1a1a70000608001c933467c803404cadc0006080358105c250803c60eaa8003c080096b00594080d40803b1b00edf8808a549c4c00820806c8f01080080140800de5001208802e080004f07fe8480180a1904d00000c80180800de70a881c803e6729a000a00be0e0028e0d6fbc01bc097ba450000248032022ce80340080015d1b070880265b0c7c0046594a50005008701510000d0801c22bbb8004a08180cb000cc480120800281006080807608c937f00003c8012089145d00003080240455b800540800517506e8080200802203007940806c6441b80118080006105b968c0022fdf1400122957f0005a080658d00091c807211e238006467323000082aa120005e08080f50007ec95f6,
  0x800dcd03429c8054b82b6400240800c6116b714802a08002c5080048b0137a1003e2c625400909d86dc002edac2380032082beb90008bc80400a6867f00000c802a0808923001d1080020805c75000b4480340805d0500402c80c804fa54001e0801da508f888802e085cd2500021c809068442c003c080b249008394801404645c000a01ff080086080d951001bf4816034eb1c003c08005e7167d6c81580800c73193e0482a4080002b08001992ebd15002008044c9003d6c800a080127100e3b880564871fc00409cb7cc0024085a3fb000114808c0801345012a9c80e20821487000318810204a49c014a080ce510081908014029b88000c138e30003c2b1138000a080cc890001ec8014197b1c004e04480000e2080300d0032ac810404f66c03704d2794000c0800acf024a2c801203e568000c0801093019500807a0800aed08f57c821008013ff0d65ec803410c9a400c0,
  0x80a29b000498800c08005bfcc9d20807e080799300173480140801639001f7c809a0801085341a78800602754c002a0800851002fb88050021998002a0800259016edc8030022e7c01360800f530225488030c69be8004a0801ead0010b4801c107e5c000208061c90010e8801c080153d0033c080300800db70dce608026086ffcd00013480b410a8ac007201a58804860827c9b000e9c80401d828400060802417000c308062080aa150015dc81e4080802100addc80de0800fd9221538818cc21e10000805e6400018080115f00d4b0804804f4800006083ea4d0003ac800a08000fb00f960803601c6d400ba080002508000296a4281002c4f9d780076844f1400420803cdd0018a880380843777000058802408020fb01ea00801810e470005a1b0a34001802773c029e2fc6100078080634100e04083560801d89000a54816808009e3016084827c08b01f50000ac801628a820001e,
  0x8012df00c3f0800208118cf000a34804e06f31000300819f43001a508084080d94f005578808a080a0db0001b482aa08009230d6b008008848e30004c021b28003208d639d00003480580812c250022a480200804819009124801c0da7840002d490a80024199880004e17dfdc008e08021b3003a988012080621700087c800e0807fb5010f8880e8028f080248245b28046008006850662b880020802f0b01b5448018080044f02e274802e174288006608030d7007f5c809e03fc500022088326d00002480b48b3f2c008c080075700282480420806485026188802ab215b4005a3c6e800082080111524bff48012080000d31d9b8809e08961cf00001c800408a284d00006c8006088278000e08011d700391480460811cf90001208084281778007e0800b511fd0c4802602ed5002d02cb09002700800a6103fe5082ee08046a900b25480700806727002dfc8036080076d17f3888018,
  0x80015b080027701b889023c08004ff240a9084360821b9b000144801801b6b4008a025f8000300802ff50059a0802a0701ac008c0800ae710ecbc8102055e7000840801357010478801c0800821057a5080420800e17342c9c80325dee280022080138722eaa480200801bef01cb748012080134f0076a0804c0809151000a988024080003504b0008044064318001605a30c008a08021f510d50880020a27479000014801688ca580044083d381000280802a1ac92c01f208a7e690000288144080094f002140808235984400300803a2b00072c802a08007790022f8806c0800355056c1083ae1ded4c0006080069d0260e880020801b05038bc4800a08016a91d3a908050080123710a390806c0802f5103a778805808052810003a8810e28abbc02be9b7210000826032000180e8ed0004eaf204400d6080018d080022d00c889024c59abd000145eede80006080100300756480100469a40006,
  0x80121f06859c8072079bb0012608000e5052dcc837e0800a3903acd8803a08c2bab00003c8086059318000a095555b00000c801a080066500320080160808f1d0022bc803c0808b910010d480325cca9800580258780012080253d020cf480362c1fd8001208a4bc002a046d4000062fe95c0048086ee370001a48012080095512648080b41608180018080a0b7000318803008040f9000bb8802c0800a990030b082380bf4c0002608b6dc002a080233501b5e08010080016f66c3008024080161b1dc3e880ba01cb9c00b604fa7800760800233014b2c801208001cd00fd68801408199450003a0806a0bf8a4019a080899b00d92881c204ae3c00301360c400520800a310015f0801a055c1c002a7c25f8000a080aefd00696c804808269ed0000e480ae08000c708002591588390018080166d004788801414f2f0001208005a700501480160e69a00056080070918a5448046,
  0xc521b00006080469d00305c8016098cafd000018800627834c0066080007f01d100805008003775ada208048081dcad001390803a08000f11b02c480a2080009501d3e880120800301005c94811008046450005fc80821b915000a8080014b4a7180802c8e3fd800400264d8003c080326b0257d0802c0573e800426b06ec004808016930019b480280806e3b00ec7c802a14e7a0000c0800139010cc880e60877b450000a480b8080010d02b794801a0ef91804000800e87036af882ae081d7bf000f7c80180800e1d00cb54801e08002a50dfaf0802e08016bd118d7c80060800859004218800e080a7950004dc8006c1cdc0011a080161900137c825e035530001e080478300034c806408003ad2d6d14801a08044db00a4188004199b9000420221c40030019c14000cd5d23c004a08386db00008080220801471001fbc80120800cb3002f58803c081be5d000960801208121a50034ec805a05f058016a,
  0x8075b5008f9c807033f7d400620a65f801004d09580008087817b00017880160800955004f448012080052900640882c6080832d006bec81cc0312fc0026080033d011288801c020bb00038074ec0000a0ef34c0032759c28000608d9dc00780966c97000014802809b7e4021e4b9340007808f569300001080300800313755530800c0800679016f28817e080481d0147cc8128080018500bbe480361c9ae00004027468005c080139d000fa0801c08005fb0a8018800c0800047baf9f080e00803d1902fc30800408001191054f8801e0800cc704439480720805411007cf88030080431f001ba880e4080017b13ef00812277ff5400f006febc024608000df08001a501595100220835d050000cc80b40807e4300540c80da0801db3004bd0805223d06c001a08001b100b24880c616ccdc0342ce83e8004616a0c40006698310001808020290ebbc0807808026650033f08020,
  0xef06400745d8f2c000c08086f500d2ec800c0800c911f504c803c114cbc012008002d70149fc8012216880003444f088006008575470000488110084b48012602f65401660800277080045d0070210078076710009252fb64006608008f90427c0803a08011ef00126c809808002930583f4812021d37c002a080044917dab88046080107b1ca55c806c13ccbc000c20dbf4000e080035b00473080ae4e1e940004080051703e13c8006c3bd0001da09cf2b300000c805c03869c002e0807ded0081d8803c0657c0003c1f5978003208009ebb4b5f4821a080933d0023d081d6080680300b7648024630c5c001c08d8dc00120801d9906a4a0805c09f688f000008809c0cceb00016080058102f88c802a0801cf3001bf0804402f968030004f3e800361a99cc0034080012503495c80180800259015bf480b40884a31000084801e04c5c00032,
  0x800985003f408048061850004e13b6ac000a080011900d800803c08000b3518568800608004270056dc80140642f4017a0369e000060800a85001604803608073810053d8806c05627000b408005ad00e0d883f40806db10024c0808a53fb7401da080031d033c1881b8080055d0f0a58801008003296a6968802a0800aed00600c806208003f56d82b080a808001c900ad00802a08005db46e59c80364cb74000600802ce3026480807c0595c800381382d8003ab4669c002a0213900026081214300011c8010082bec500006c8008087279300002c8006480f38004c08028db000ab080300b337001f402c6a80256080143301629c803208000a708000df0293d9013005b728006e0909a400ee080d27f00324081ec2012880006284d6c00360805ced0005d0801e08001cf08001f70a5a5d0086080094f0037a8806a0887dc7000054800e100558005a08005e70046f4804c42fb34003c,
  0x800acf001f148030080585d00111c808a083a8eb0000a8800e08000534e8704801208003d71744b8818032f888001208056710242ec80dc08017e101b90c807ebf6e800014080024b1734f8808e08201b300164480960800115940a7082ac5d4038004a685354075c212f7400060800071080011b14e72100160802b4f033b1c80088b4a7c001673543800020899efb00001c802864a8ec001e03a33800020825aef000ea4802408001fd2b8e14801e069be0002a080076d0040cc802e0802b6f00d230806e01e7b40004082a1370002ac8026080020b392600802a88a354004c0b1ce4000c0801247071cdc804e08002a501d3a08024080083328e168801806c3a8003c87a1d0003e05533403ca0803a27003a208206bef36c011808000c10800853015c9d000c08000b5080015d0d9e550356080408700cbe0800413cf08001e7b522c0018081351d002ab4803c02751c00080800c070047a48012,
  0x800175024bfc806c8ec2c4003c0878b4d000044828c080115f00531c8024080305900378c806e26ae3000120a874c02a00829dfd00010480785c3294000a0817071001e7880300800101119fe880240eba4000b00800e09005960801682cb240002080177b18bbf0803a01d994002a0800a6300187880361a55fc020c2246cc000c080792b00112480242338f400220800641164dc080a8080038b00e61080c0080055700bbb0802608084950093f482880801169006cd4802208001cd00c9308024080021d0bc0e8803c6bdff000180800c83007b608012080e6e90006b480501d3924000a08013d50190988006080138b0036e48024170b44003c080654d01284c807e080004708000c50c9cc10138d37fd001c80806415020dc080020800f5329485c806cb54c3c000ac006f000180940e00032080052f015394806a0cf9a800500800d038d80c8800c08002a1220790801608004cd0b6f4c803c,
  0x8011ef00210080200800a61005cc0801e08012cd002b3c810c0800b2d15afbc80081986ec0076378c900024470b98004e08256e100051c803202db480070080023b03325880ba73968c037232d1500032080059300805480300b85ec000c025aa4001208012bf03dc70804e2227c400060da7380004080364f001ec083d8080015d4dfc7081e0022110005c1f1e780024080009708002950886d100126111a4002e7411b00044080078b004e0880120800b2357731c800422e3240042080002b080017f4b8d19006e08003a90e7fa480280c158400720800f0d017028801412e0600006041014005a080051b61efe0801e020e04004e0800bf5012f6881600808441000ca880c20803d8500086c805408028d500dd0c80186151040070120c84004208000a3080065b02320900123f0e04002a080356f002a30804a080139d00c6f4802e020ee000b4309af8000e,
  0x802063002544802c12985c006a080006112e4908012b06ff400781c218c0038027b0c0006570da000520d5324002a08bea03000018803808002775635888064495570015e080043f06f284806406fd7400121fd65800660800cfb00747c804a02e268003a937d6400261439f800348e2780000c17fa18004a08038b700b45c80849dbfac00ca08003d701b258802008012c1003f8881e4cd2ed0007e52530c046a819fa00022080010f02becc8060080169f0b369480080804df90014fc80420803f7901c88880040633c000024bed2c00060f46f00066080ae5900b2cc801e2c187802d0080c6eb0010288012081619f002b3480460800053166ae8803c03fde0000e6363ec003a0800137dc21b080080813aed003d40800a08003ad0574a4801e08031c3006db0801208006410f168c804263d15801b8bef92802ec,
  0x1227e8000ab107a40020b049040028080bd9b000d148008023c2c00ba0800b5100ca90800408001070156d88008080083f3ee018810c51d6200048da7a5003200804c330005508264080059500899880060a5b44005208004cd1a47f8804408004ff00c590807204c85c01485a8a84001808020290023ac8036082c8910000c08014080235903d268807208026150fd72480d2080010101df30802e0803f3d0003cc807e0868a2300004880780813b6b0013c8801206dbcc00420751e00050081c76300008080420597dc000a08003fd1d5638806805bbe8005a9e3ec4018aaedf5000f00800017080038f17cb51004808007cf0159608012037a94003808033ad001b34802888b93c001434fd8401ea080010105520080201070c001560836cc100019c801c080018d26ebfc805c05176c030c4fcc640076727fe0019a080156503ee04801808b53610000348010,
  0x8000c10280b4800a327198001243bc0c00b408026650c99cc8054080be2500063c810a08040f9005b7080043d1a78004e08000bf01782c808c0581240054080159b00146c80d80800a8b0056a4819c230acc01a6078bf800361361d4010e0384d00168080f84700092080a20836499000244805e0800043167ca080060801505001284800e09d978004608082fd00069c80d232a3d8005a0800d213215ac803008078d300ed5480da080026b029540803c235118004003a8a800080800acf00477880100800047584e38800c03fc0000c0840780004219280401a60800049080015104961104b40dd148001a08136490001cc806c0800ceb0290fc8052080068300e538800c080005308003fb0ab781001a0819f4f000e548042080844f0059f880120800cb971e70c804608004c18488c8813e081bded0013748072080207703b748817008001a304667880340b985000063a54bc003208001a504ab008084,
  0x2e5c34001c08000c54d526c80020801c550b2c008040024d8000e00800c5f01514080540803ab7008738801608003370aa31c803801b0940066047ad0005a080110b00515c860a080011b016608807807012800540800a81b822d0802408183bb0002b8800c17fbb0008008011a50349f0801075e190006e080254b000fc48096b728d800600f71480046809274008a0808d29000588802c020ed00024080931f000ae880340295e0004a6bc02c004e18aed0001c0807d630010688072080732b00234c8012080071f32b4d08038080024b00d78084b04b7d600066889a8c01c6116568005a08014cb00912c801e080a1e30079f880320ade640096373dc800406f61f800420990cc00180e169c004808013d5000d5c801e08000df09d4b880620809311000284800a080132d010dd0802c0525c8004c0800ddb22f08080de080279d0606e4808c,
  0x8000e52620a0803c08005091a4848801c088df35000030801408001bb4145f8803c27d3100006080142120d03480540803aeb0024ac8028080009708002330571bd00d4080093500b20c823e0d7fe800f806179801d208001b705b50c80ec0ff29c001814d0a4000a1257180104080112d0b8870806408133bd0019f88270080035b36c7688026080388f0010cc8034080cee70067ec8014080160f0029bc803c0800bc318af7c800a08013273323a08002080074b0d0b8c80460802089050f70832a08000c51ba104811c0802cad00a63c800c0c137c002808002f9026214802cb553bc000611541800340800107024c90804408002e37b180880460802359029874805a08007610063d880a2a1fcc40296533f38004c08000d304ca40800e080138724b0a48012080281b000e00812a02718c00083e432c0006034130001008003a101d010805c0386c8001c080035903e58080aa08062db0002e4805208004fd74d1f88026,
  0x807b1d00060080200803b4500b0c080067b3e3c00a0099354002c10c07c007619a430005a0800923011e1484ca0816d27001c58831c1723b0012808072550078a080120801a0300172c80720801d5d001cb8801c0736e0003e0829b550002cc800c08028c100992c801c98de64006c26f73c001442ae14008e3ae85800200801ef7001558802e08000e9034cec801e19c6200048080051510f050800c08008f909e1a8801808020270f6528800e0286fc000c01de3c0010080094f027ccc811c190a740040080384101d0dc86b4080b08700014481d6080004f08000650d84a9004e35638c00940800b2d0d875c80841fdbd4004e168f0000307d322000e608941400060831c790000b880365fb6cc000a08001f3022908800e080058f00ec1480124845b800040800043080016763f001001a08192e5000104800a0b85d8003c0210c0002c8a53c80024,
  0xaf276c01780845ff7000294842e08044f90007d081420802e5b000f8480560aac00001808004cf359bf080580800101079860800c0801b59000a9880080800a7b3ca2588004080bf870003f080aa13feec009a080e893000b8880248661600026a53b8c000a3e31c0001264b93c00320800d79008458806c08008ad8c3f60806408103a300136880840802d65002670804e080232f09e54480684593bc031205cf0000900800f5b039aa0856a080048b932c8c8024352bbc0094080a58b0019d48002080e095001378800a06dadc0038039a6c00167513c8004807966800384ba168000408005d5091020803c8dc9d8001a0239ec002a080074b0058a0802a0803ec900713c803c08001bb4d6be4800408108cd000f2480b40801c2d035b448002080022304be60803414f2c800a20804ccd00741c80242a55bc0018050a8400500b915c00d8ad1e5c0016,
  0x800d85020e748020080010f45f92cc03a03f588001a45f85c000408021c101f974801a08010af0657088034080007f03f2a080980800b6f1d6950802e02ae4c002a08008cb00ca80805409dad31000018802404af10003c0801f67150888803008007f70a93c8803e08abec00c60800cfb16d3b08034080602f0015188138153288064a08051b9000bec80f0375afc008e294f4800180828b0b00088880020800ed15a391c802a0235c000880809b8d001f50800c22dd7800140804a1d0014f08036143e4c00060894c090000c880040800cbb28977080060fa01400082f2cb400963f9ab8007c080d4ab007650801e0a1db400920ab9b0017205a3cc000c01bc24000c08000c53747b4803008000a771631c8020080766f000a54801e0802fe7003220804c392aa8005c0208f0001e96b11c005a08003d70be1e080403f17a000fe0801aad18643c8114,
  0x80015d5138e48016080388f0453788042ce42dc006833a81400120800305011bc0801208002e70371e480602c37a40054a92a64002a0800e271163e08070080066500768080b0080103d14c5a080de0800af100466480be0adc28017c0802fdb0036b084aa494f14004e08025bd000b0080de08017950049e480941a94e40024048c0c00240804bf102154c801208040db002868803c080039700ae90801a0eab740084224da4004817f11400160800b474b9198801452c99000049fdd88002408000a308000ad075481000608007e1c07704801e02f8c8001e259cd400180804cfd000a44800602b5c00012082ea930008c480ae080059f02e8c0822406cc28012c5514a00168080032b00497083a001fd7000923a1d740036080011b0178008010020ca0003608056230010d48014080dc61004244802a0800a13003ea8809a0223ec0008080004308000b505aefd0064,
  0x80008b02420080280803ea10092d08014101c080036080211300a0ac804c0803b71001b848054100b84014a0294d8020a01e774001a0805d5b00050081680800f0b0019f08040191790006e5538bc0010081f89100099c800e08008bd0b372880280908e8005008005fb03bbb8807e080181300143c80220809ce90002e8801408026b303604080066efe4c00a80800c310e5fac80160802b97000528803ca0884000260801a2d002504804003749400200802417001ea48012083470001c5b2b8800620800a1f0be3cc802808103990002348068085161d00004c8034a7271c038a02e60803a206bf1c0036057a6800140804f670002e0801225d174001219c8c8003c0800fa7086060801611d32400380800d0f059264809a08004bd01503080080800d8530bb0080120800d130ecda4802224028800560806da5001204801e080d2470029f0805430a2880012,
  0x800223029610802a033504003c3cb1e40012080052f05010080900c74a0005c08034190549088006080018d011a1c807808003d101fbbc808208004693ecda8822a2d5ecc0316080edd9000648806e080183b025a548006080227f004c408018023e900064080315d0153788036233d84003c0513e400427e8160004a0445b4000a2df768001e023d6c002404899c0024080300100288c81580800b8d6622dc823e08005150453c0800e2ab5e400121b878000be025b8400aa081b9fd001810841806fd80000608002650097d48026084d15b0001888006085fa0d0001b480843493c400540221fc0076139680000608016af009fe4801e081101d0028688020080048179d588807c080033b030900801e08002831ab1f480448e0c040012080a3af0081888016037d1c0084082a755000a5c80080d89bc010c08038d700506481560802ab90006f08308,
  0x837c630001e080360802e190011ac804e0814e670003a88008a8ef08000a080017f08002ab00e5ed000e0ea388004213aaec005a088de770000a08034080991f0069a8800603aa7c00600800ad900f00c804465464c00121c19c0009a790f8c002408008ef002f94805a5b4af000260804067007d6c800a0800139023670802c080141b1117a8801c28000077aefe08030080454900cb4081da0800bf5014e44803007a274008401cecc001a0800359087a70804ca649e802a80805761002108834608002330359ac809208006bb0122a880240bfe10002e2ab46c00200812547000124802e0800e27056148800208221a1000104803c0800b6519292c8018080430f0084648046080055100e16080b408007510a12088086091327f00003480360808329005f8080ba08030290335b4807e0917ed5000010802e0330540072080008b08001cf0642f1000e925e2c00d2040b70011208031ed08fb5c804208030670006d8803c,
  0x300f48002a0766d400080801d711b952c801808245d50011fc80c609e0a8004208056e7012c04809a083b83900015081100809acf0004908028080013303cd80802c082378003408031670021c080b6d1b324040c07bd5c00182b251c0140080018d2a06bc80340800161080036d012ef5000e0ae3c8004c080008908001f714883100e0149870009a0f3aa40044cd245400040bb4c4000e080006b0800265083e11000c0800da3004268803036050800ca100003d30689480140cd92400820800239417cd880680a64980010080112749b678800e33538c00100835c0300012c80c0080096b004fd4801208043ed0005288086080019101dd5c804e08006f7002f6082e2082989d00008c83b4b51d340004080088301aa3c800c08004cd00417c808a187bc000968d50640032081912d00085080581330800044080023b08003d1013fa9002843d3b8001e082a2590001d4801e08000b561b3f08048,
  0x3e056c000a0800557005820806851b890000a080081508294480806ff104002808005e7a01454804408017f5002d1480642c9124009e46b6a0016e080346d00264481f0080001f144aec81d40b073c002c0830d4300009480a6085a5890000d8800e0800779025f5480520801f5105bff880380801d390070a880580800e5902be7882000d0138022025f218000e08005170714dc80400807b550181d480026a46f8002408000e302b9d080280800ab5013740800e030d9c0010080050bdc21d48080038d64005208000e9029d60800e08053630061ac80220800565025c80807e6d065c0008b5f564002e02d7680194980ff000b4123b7803360d6a3c011e080031d010c2080260802fed0006648016038b080014080358f00f140800401a178001275cd8c003c0856c63000234806208003fb00c0f880ca0800a6f006594803c0802f2700c9e4806603f600009c,
  0x4e8cc00012082fc4000a08233b70011e88018092f427000018803c050a60005c0803e2f008d88822e6ba6f4005803e5bc001e080a9c10023a08026196a9c0046765a680068624608004c50c2e00386577fc402e20b08f000100ebb30006016125000121606a40006310bc0001808006f7096d508050080b8af000a3080340bd3a8001208031a900057c802c0843fdb0000bc80480da6440060038414004009914c500000c8006080e42b006630803208009f500256c8040095bcad000024806c0800097071cac807e081bfa90004c881d0bf6248000a08e7f43000054800c08059d1001dac80321c66d8005a084321d000304807e05a1b8001208018fd0014a4809a08356f90000c082be6ec484013e0800bfb031968818c0804723000f3080b0080002f08000ad1021f1005a08461c50000ac80182b4cd4007c5a0ccc003203ae10004e,
  0x8001a50fdc08814c0c70100054af93d80180872338001e0806ca1009ba4805e03cb70003cd594c8000608006b90299ac807816c5cc000eafb28000760255e40036080260b0140888044080366b01d4e0801607b54c00060552a8003c08083d7008610813e080204d024f0c8090080a10f00018c82f4026c04002419acac0026099838001c10000252b1a60802c08002412e8ab8802e54603c000eb41250006039e450005403f428004608005ab054054804a06057800d20800a130224cc80ae080065b0065f8832208043a5008244804408055b100079c807e080045d7d1e80802a0800029123c5c80ae08008ad0084b0801e080007f080051b0341cd002808fcc4008020ea840106081cf37000408817c0800f5903ae4080b26461c4001a022228000c08001510ca990801c08005b308007bb003af9003c08035a1001ce0805601f19c0094160e240026,
  0x214f3800061624d4000c0819ee5000dec8134082171b000b2c8118080015d011db481ee08005d1502dc082bc06da28005444cb20000e60d2ac002808233830007ec807e104328003c08002b301d1c0800e1476c401f20800853058840805a08095b7000424806c21296c001eb60d58000a13bc5400240a0430d00000c800e080091d184780804604eb7c008c08062e90122448052083e2f9000078802a08005ad09be8c80662e9bd800f6080943f0032dc808407b27c00060801bef08929880140289d0002a02416c006c4b40fc000408039dd003f9c80de080715d000900802c09c249f000008800a08017950d2d74806e5a36e8018a07c17c02184ede9400160a336800083e5348000a080157d00d4c4809808483c100008c802a082ba450000e0800a08000651117a48038080293f00059c80909155fc00a808026ad001324807026f4b40042,
  0x2991900080700e70004608a709f0000548060256194000e0802531000958809a0805dd30003cc8048080003d05e8fc81801c4a24021e5461b8006c0833df3000490841403e588003c0802b8d0010708030b437f000ac080409103a60880120805e57002f1c803c06813c0048093b64000c26cb5c00421bb4300020080033b07fff0804c0949b99000018804223f1e4008608062ff001318804613443c000629c370001808002810092a08038080003dd9219080640825baf0001f881f8b2a41801b80a6f80d000008803408003f1080041900b5e1004807b51001b80802d7101a56082ec73c698010403bb000022025b9c001a03261800720804ac500d384800ad2ef7000b0535ed0001818ee0000104444e0003008005f3795a80800e0597140010080173301e954801a0800577a251b0803c054188003c02f5600064,
  0x80011903e10c82c6080138b008a98801c08000ef036a80800201c78c002a1c4d3800465281bc003c089e0c30000e4803815cfbc000c338bb4000403849c00960806ff5013458807808003ad009e8880080800ddb692de8806a08000674fbc3c801a0800d0f0a29a08196080cdfd000b04812e080031d08004cf00e079022c01c380012808003cb3df190803a080031309c3e48182080010d018b18804808005bf1c03b88018080047f07cf1880420cea7c003c045e0c003a0807e2f0008b880060804bb30009e4803806cd5400640800293031ca4801414e31c00520801a6b017d78809c08000e3080024b028d410002108fec001e052d00025801c070001c08011c31110a8803c077fa00054100002541bb78803e08291c700014c800408a294000c061a1c0048080166900decc800201b338000a430b6c003608003d100484880480801e9503c8e88098080b14d00180880160888cb70000cc80f6,
  0x80016f226ec08066080503f036b648044083997300038c814e0608d000264bf85c00be08000e908004270139990372080118d08a2348192081b08b000a808056080e48f00076c80120a5df0007c0803853003b5880240800ad902343080aa094a24004208009e3019b288024080142f001a90813001fbf000ae0803e77002c1c80a40ca161f000004803408201e90013bc803c10c91400320800b113791a8800604897c000c0821d51000de480d09cc1ec00806402d4002a080045d004c90803a080015d02ddec8054080177b009bc4812216e19001c802890000de54e5ac016606a72801621f11e400240803ca70405cc80020801159003d18801c080e81900141080060287dc006271c260000a0805107016f2c8002082db2d000148801006f01800e608000e503d0f480580f6da40236270940013c02659800680502b800040d74f0010411c9180052,
  0x803f0b033990819408042190005a88084080595d003d00804c080019900f70881d6080384b039bd48228b7ef3c001c082b96900021c800e103c48000a0807dfb00aefc808a0859e9f0001b080080800bcb748420802a0803341005044809c06f8e40022091de030000308092080016f4f44f4801e3a19b0002208000a70297548006086bf1b000060802a080438b0047f4808c08063eb00a5148094319a7c000c0636b40174580a64003008035dd026afc802608051e30010a080720810f750003448042080166f0043b8804046666800082d6518034686519403866239f0001c01ff98003e0801aad15b2c48030080671f0027a4801e08003730070c0804c0837e25000048802c08001a3019030803608b679d000034801c01cdf400661287600014080020b01f3a88060080024b00c0888040821c58001e03297c00020805f650004b8804e08000b5015fd4801c0690b4000e258c680004,
  0x804e5f0014348132452658002a080059310d7e48020082c49700007c80420809053000460800c01e96800fa0897e401a6555148027008001bb0416d880042137e0005601b1c4001e08005f301ac1880700801f9100e8f8803001c60800f20277f400a208021c101c630814808005cf0043808012080038b171f0c80928e9bb800600816f7f0011a88040080092308944880d808018f50c9b58800c104bb0001a082e8af000b0c808406b29c000a080040700e6a0804808003df40d370821208064f701d1a483d604698000140801d75003878809c08012df157ca0803608028070358ac80040800a6300207c803608000df019bc080241a49780018080d7150010c88024080006b031f80801e3d614c00920bbd200076080444b00807c8074682c94025e4d88d00046022f5c001a080077306e050800a1735a400200835f8f0001b480340a5ce1f00000c803206cf100040,
  0x8039290081e4804a080022d0800251035dc9002a05cecc010884bb3401c0a61cac016e06e41801a0082076b0004b88012080963d0016c480960802f4503021880765af5dc001e0800d0f001b30803021f7b0000c08001190a1838803c0dff2000684de1f0005808001c9466ce080140800611020c68808e7ace74008c0801543184ff4804e08013c303b2288070083474500079881d65c1b140060080325d000d84801cd90374005a17a63000508b02d001f808004190dff6083aed0ad5c01140818c9b000cbc800a070878007a3b34940064080047f007d0480440811507001b44800c027acc004c0b61b4008c08009ef0861448004080166f00edfc802a51a320000606fa2c001408000b30547cc8016080009708006fb025a41008a0c498c00ea674bc800300801169079cc88044080514702bf7080040800bcf002d488038024fb8025c080041b0093c080d2,
  0x8004bd0b691c80020800cc70f192880ae080014b423a94800a0527b8000613ea5c000c155c6400780a6f14005a0801b370033008080080004308001c904ba01007611c5a4007408255ef00045480940a6b24002608042d300e0d88084080079f1a13b080b40cc42800d80800ac10b997880e2b0e7f4001808217750010bc80542a9894001e083f28f0000c0801a080267b00365c805e05ed100042137f9400aea3edb000301e771000142f1b38005454d0c004ae080188f008d2481ce20e7280086080127d002d0480600eb75c002e0801e710ba360803e08317ab00046c806008009fd0021bc80060a8084f000008801008003df00895880c2051d7c00100802b2700254481a6080010108001751334d90046080ae050053048020080130708827480600a2592900001480408e5d5c001e0800107095400802408008530361c8800e082c30b000afc804e0800ad9088f00800c08594490003088046,
  0x80001d094890802a0a8fa1500000c80a808013bb09225c80201a3f5c00240f563c00720800dbd0935008028bc0fd0001e02ad2c0008be7c2400464cccc800020c4f2c90000048006935138001608001bb0251ac808c71c5b4001c08007375a9534800e0803079014930804e3596840028080004f080008303366d00260379a801601e5c5806440802fed000d3080d8080035b098800809008010730dc16081500818581000140805a01dc2c007008003b301410c8014a9fd54000a525ff00020bc5c30006c0803481003ad8800602f50400040dd04c001e0635280012080075704b564800cae37bc00122c323800960800c5b0b7da48018080013708001f300d35d001e44d870007e08021c10021fc81e20538300114080505300042881d266711c02060b40523000008800a08002810143dc801e081af8000c0847af100015080a8a526400042,
  0x10003e5007f34800a080142f0c45c080240564780048107388007a0f307c002814709c003608027d10567d88014420610005e08032f308e4dc803e080bea90001e8804e19a14c0010210aa400020901d0700002880be0440ac00c81e4bdc038e080139d341bb0863e0800119134ce4801608008db556158801450cc60000c0846da10000b880520800425046c5c80140caf513000004802e77f2e0001201d19c000e103ee000105d3f0000180461100006055914005c0f9ca40022688638002676a474000a0800a3904b91880080322a8002a929cd4001e0af648003c486650006c0800ce309bc0880767b5cc400ae080004f1f7670805c091a1807c6399c3c0056080009d08000ad036741001e080844700076c801c2882940006080031301fec0802406df38000e01f6ac005a0807a4b008668804c,
  0x810bf5000770827c172378002e3d1a6c004808023b10bd4a4804808006df010ac480423b9a4800120804729012d8c801e8ff718000e080464300056c8066023ad00028cde5a00018080179b0028b080500801d7d00d0908016081d5db000d5c801e245a180036087b3110001748018ccb13c001e0800b9b0194d08020082c4350000508004238d28003c08000670800359076dd1003008016f90cf570806e08027b900398c803a46bae000300805d1300e640800e08974bf000044803008010fd48812c80a208000a7040b80802805a450001e0428ac002a08059b30064e080120d25340048080064901f10480bc080013308001f301747500160803c530229c88092080029303e0bc851c7710ec03c408d594f00005480060801ba70738d880383aa84800060c358c004608001cd8e8c30802a082503900117c800608002e3090db0801e0800af3001704801487493c008408033ad011b0c800c52da7c000c,
  0x8006cd02e2c0808c0808f830003e880760261b400d4080128f0010f480a80800eef0adbfc816e61cbf8004e08001f7232c548082080746b000888802a08001e7da229c803c080e035004df4802403dc5c002a0800da3015f60800c054a98007e080e0170022ec80180662940044080a3c7007a8480b40818a910001e48042022658004c08008e9118ad0805408507910000d882300813b8f003aa8809a01c59c006e08004a93a9e3881600812dcd000c48813a0814017003ba4812604df9801740836f0d000590804e7114540028080052f00f15c80260803cbf01ae78800a080134f265f5c81260807d9f012d0880242cdf300008058960000a0800c6d0017f480061648800012b5a73c00265bcbb0017a17699c00040802b55018834804208080a50048f080360800751004584800c0331a40012080119b0f2298802004254800540ab50000220802bf90019d4812e460a2003d8,
  0xb835c00120800e1702f448804408000710c1ac0800a08000c7179a6c809029148c01a0080016f080019102b4e5000c100ad4001c261c54008404733400020648100058080035b46494080f00802ac50019208030080006d03c78081768078bc0010080240b009dbc80442049940028052b3c0006102b7000540812d2d000d0880180801b230340c8801409b9d63000010806c0802a2500084881ec0c7ee002940780380226584c94014601e760001e04a26c006a35ce50005a437db4005401a334002c08292e5000344800a571038000c1b72f0005a026d9c002c080f97100347c8028200a9c0038080e8a900688c809a0800dfd05e9b080840800f0d13d148803c0800b03b498d0802009867ed00001080060801609008eac800aa23f300036ce95a4003808008150132c482faca01c000f005bea0016c0800e09002d188024,
  0x80006d32d5008348080010f00f1f081980a4bc001b60800dd50015a4801601f0c8001e9da154001e0463b00008080cc4d000be0800408071c900547880b402ae7000060804efb0004748012080152b001980804808078ad007710802a08000ad03d05c802a022ba8001e09864c001e07e3300054080017f165f78802a0800425433974805c08049e5019a8480b20806f8f01b64880200841ff90001a8822209029b9000044800a081013b003ae080320858c1500013480de0807ed300280080280b397000141e20f800487c1c6800160802803015aec800e575ed0002e080f8c90006248056080c763000668801628b90c000c0801f9105f5a480189e9f64002a083476b0001e0801205f5440096080024b010230800c08012d1010e7881d611597c03900416d400100824ac00b4080011b012504800208032ed00082080640b87b800020801145080e2480060802593017248802e,
  0x80003d043aa880040864381000180800e03469c002a04a330001208013ed0109e4800a1d8ae8012c080127d0445808056092092300002c800608002e7061e6880720804ea100097c80309f2adc00a00802e5700ab24805c027d3c010c080505300041481160662d80028187d88004808000e3060be8857e0841f1100004c817208009230058f880360831553000054800201c9e8001e2af94c001e292e2000040800b470016388048080059500c648800c080094f039e1080aa08030ef0005bc80fa0800c6d241ea880e4080025101cb608012415f74002a6d7ec8006c080122920f610800e0bc25400825cfd90000858cfa0001e781694001208f9000006044e4c0042375f50000a0801de1001644808cdbd4a400900802db3005584804608000bf08001e7049ed90006080151f00c51c80300b7d5c002ca596ec01aa080058140408081c20809a91003544807e,
  0x800c0b008d888046ce220c007a08064f90010b880fc080089f35cda0802e080737f000c24802a08002a145e7f080b697870c0006080004308001af2976e906960801069298c94810808012af0140bc801078ec9400780bf37c0054080bdcd002c94800c82ad84004876fbe4003c08016d318546c8092182d80002a08002590c484c800a0800727122d4880020801c3302d9dc8034080e6e3006684806c0800b65003fb4803c0a0d46d00000c802a0802dc701d238807838ef6800bc08089b30002e0805a0801b3b0da7ec8010080e76b0037bc800c0845a43000474800e0801ab9059608801c085f6ed00006080120cac74004408003ad007cf480ae0c5fc80078089218002a0867a2100003480be983748003601a3f4002408018e507556480304c461c00960800c7302a9a8803006d5d8057c080044504e600806215724400d008005e721134481f80800d694d0c94807408004d51a4f64800c03746c0012,
  0x497cf0000a081131d0023f4803255c9a80016080060d0164f4801e0800a7500d890801203930c001e23d690000c08000ef0c4ba880183cd0380030597f48003c431850001e3de35400063c0678000202149400b4082830f000e74803a08047cb00514880660310ec017c780334000433b76c00240a9ac4003e08973cf0000e88016080092302c8ec80380801d4101331c8070080202900138c801208000df142ff880500804bdd02316880480a90a8001c080029504d2b0801e0802e33024cfc807a08dbe0f000020801608002ab966894846e047e3802ac0669c0008a080030501f7ac80260807f13000f2080347646e80062085b77d00005c80fa44f4c0002c7fabd8003008002bd0800959005ca9001608024f70eb6ec803802f324000608001337a1320802e080037304077c800801e7340024209264005a0800ddb227098801c08004bd290dc08074,
  0x379c94001e1d3e78003a08015c101ab74802433c6fc0108106f74003801bbcc006607f6c0000418709800183101880146085903f000124801ea95dc0000a134f6400720800b11003df880060800b3f03d7c4802609026250000108060086c5e100013080280800a6300f4e0814008003b3006820807e0e732c032e252a9803200801f0d1570b88034080063d012de080c80c76f0003a03f2ac005a081023d001fc880549684000020a480c0005e08013df162dd480320801bd916aaa08052214a940036399d5000120815583000f9c801435b6c400767d6bf8000202dae400280801f39000b1c8042081bb51000a80800c0804783038928802a08016db044c04806e0b2738003c0813b3d0001c081b00c2720004c0802291043b4880020b9f72d000004825e6b4698006627536c05f40aa9a4001008000e5080013d0ec25d0062,
  0x9d58c0028080096b006c9c80d4080085d002cd4802408a287b0000dc80340d592400920802fdd01f9a88048080481d000578801e06c5d4001c080222500087c803808003ad0096448094390d7400026c6158002e082693300030c82240808fb300043480d208010511556908160021cf000320804a8900f9ec828e09399c700001080460592bc01ac0c63a5f00000480e23f56b8000645cbf400360f4a7000501fa710007e0807a930015ac80ba080040712b9c0803499913800060801763005e14801e080a1fb001650802a080d757003ffc803608bd311000090802c0863a6d000038815408009eb1b123081f44afdb800de0807a65004d6c804601fc20002c0801d710e5198804608021dd00453c803608005ad0f26d0802a203154008c05eb1404b4080018d136074801e08002598e9740801408029f30ace288040081106b0005e88054056370002a39dddc00266b9c300066,
  0x800dab7c1b248006c5d118007c02a48000320808dd300d51c80b8080019100e9f483600822aed00009c80840c612c00cc0800025074fdc8018c8a23400b095e45c00223d5e580014660bf0001008003d7027210801e0a3cd9d00000c806e08259d900050880de08002e358f5d4800c08529ed00004c80120801af301dce0801808014bd011b30802208002690800283053545004a08001df08006cd00fc99000a14b47c00980813531003314800a0801f0f04df408030136f20002008137c30026e080a80800f31037bd080a808069a30089808030035560002e08007bb01121480c60899f1f0000d8801e080015b07a304807ed66800004a08473f900004480f6058d80078a0aff5c000c0800161b4b7fc8012080103d001ad080544414c8003001cae8002c0800fa3006670806a081412f0000b4800e0b40e0002408089d10021e880580884e8002a094674004408a40a70000748016080058f00d020803e,
  0xcce44005ab5a258001c08001af88002080bc08000a70800269042d8901ec080314300089083780801a890082a0803406de78003c08002f5080035f00e581005a0cbe14001a082cbcf000428801e0d8bfc001808005990131bc801c04d4cc002c08021e902b6dc8010100002f06363c804808080cb00051c802a0819f15000108800e080061f0484c48034080118d00120c800e05609800108b93680032080c82900067c80122ac7f0027a0a176c00f68a2b5000060919be1000024806e082e547000418817808002bd59044881ca0808e690023cc8034080191b07524c829c08024d7003bb48060266c6c0076094634d0000188026081631500053c80de0af310002a09335b300001c800408080d700228c801e1406e8000e082ddeb0003448042025ca800881bb44800fe866bac0010084990700033c8108080594d000594802a0800fb30444a880684025a800540802e01000590802208033cb011ab480d4,
  0x4f9e005d00801ae30e5f8080082d27b0006627226c009c08094e700145c8054d53c6400643c4944000c0805c87001d6480320dad8000220afb9c001835bd34003e32f7b000c4676218001e01c854000e0817321001330810e03a064001208369df0005b0804c198ac8005408052430016b08020101650001208075e500334c80660810763000d0081300d51e00048080006b08000b30edd5100440804025000ff8806004c50800a0143a1800ea02148c0020199984023a08000710299008058081d34b000b708374080032b03822881c00994f8000ea56a3c000408031910768b4800e0800175080050b014789000a08034af0004d4801208000893c39308032080058f04e7dc80280800607c9df74804e2a0420003803a0900162087f55500001c81440801f49000b84808e2c8de8008a081538f0001bc804208001c108002d703af51003c07a7180056,
  0x800047080011b52fa4d001a0a7698001e08005ab00add4808e6d27b00008086f60004808008cb2c1d30802838cc40004e0d094400c0080008b08001af064c5d0020080ac6100408480360800509005d888052080033b06f1bc801e2a136800b48d6b70000e0813adb0000bc81c00584dc01c23058b0006008005a70b5a1080601191f0000e0311a400600bbfcdd00000480f408025f700ac5c848202760800301c1a38005202427c00620800f0701b580807c0800371061c08804ad3affc000c0801039003a84808a08000831a03a8807c0800d01149a3080309bc0d0003c1047a8003208003ad00fc1c803c0802cff0281548028804d8c00620804c7f000dd8801045e4d8001e080235904982481aa080366d0035e8804a65e934003a027810016a0800469017fa480461e135000125002ec00320809d9f00042880ca14736c00260800089080015b028a090034,
  0x5c9bc0042086934900005880400801d750035b8801840960800080770d8003c080009524acc080ca9bd5dc0102068178002001b838001c1ef2d000080800b3f00f020807e080496d0107bc801205390000100807e9d0007208054084147d000048813204089c00180800b5d02b3ec80aa281b100010082ccc9000150801a0468ec002e20e0e00170080033d0800425008e410126080a51100055480ac02e2b401d00800fad003eb4800c0296bc008e0803b9b01654880320812bd10013b480520840c750000c0800812bf300010080003b08000433d13d100200851f35000050801608f9c0100002480d8081fd7700033c80680253e400760802a6d00061880081ea80800c00804a81000de880eab712140184080d89100177c804e080044379a8b080440865c71000238823208015670489cc804a8b733000d808000473bab00828c24292801383d3548001210d52c000c,
  0x6400c001e08018e50b0e88809608020ff0243bc804c084a78900003c80360800e592190188036024474001801c2fc0020080560b00052480420bcd68004807f1a8002841e428003229824c03b2034590001a08016e50030dc8072082242d000608804c2785200030283f80003c08000e9098f2880601d07a800021e5a8c00a00800b29003174825a0800185025e7081740808eff004a98825604ed74002002d73c003003ab7c000a075528004408074a7007a80805808020c50ce2b0801e02c7fc001401c6cc0046080032901476080061763dc000807ce1c001c08007f7005ba4800c5c151c001e0b4d0800d20898fff00009c804408010870012d48064cce28c018e75f51806fa575e8c001e10c87800260512240010080218501470c8048060b1c001401dd9400181df9440054,
  0x35c88c001250e1d000140802dc503b7f8801630989400120800e8f05ddc8805c080f0000280815913001cb0802608061790065fc800c080597b00f2fc800404242c0006080065b0301088006123f54001e080263b000690808c32e1780012080035f006f9480401d85cc000c0800cb500b88c803001ab5c002a0802273004b488036080099b0099e48020a63bdc00340a920c00200809041005efc8018032f2c007c080881f00bed48008083313300035c80466b841000ae080047f00435c80382cf344003a0875973000150802a0a80fc00183c89dc006c04740c0066acecd80038278e18027607d2e40478044724000e0801b83040580804c0804e1700370880120a4e0e700000c801e0801949152148804ed05264004ec60d50017408008bf03b4488026080016f07d14c8078063b5c0042233c98003a087f1770001448098,
  0x800871001aa8829e08f3f650000548192c616c800180855f4900010880da5cc134003008009eb01ce94802204e15000060800293168dd4806e17ee68000a080094302c6dc803c080238f0014dc80b622b010000c89936800d8c1563803000801eef029828800a027f84000c01ba44005c798f14000a08002e3999c308002097c24000609de4005a4082890300037880240800257010950801808003a157d980801259ee8400080358f40052118728004408003f10641e0803a0abf5df00000c80660800b1b006ea0801207b38400328213a8001e8f88f4005e08000830800425027721001e080013701e4a480600a31dc00cc0804b1300669c805c08407c50000c4816204a4d00010080038f0a9c508026080213500077c802e17fa780014127ee0003603f224013e08006170657e88450080008b04d8a88006080246b00206c83f0086665f0000ac804c,
  0x804bf700a3a4800c08006a1145074802609400570000108024080028704407880340bb080000c1150680044080062f22cea080b25aafbc00de08058f9002940803e3aa6cc00dc08000671be21480ba03ea48005611770c007c08372110004bc80f2080058f36c3b080ee08028f70010bc80c2271c900190080023b07af10835a0800209206ebc80260923efb00001080060802fd10011cc8010082cda10004ec802608024af0630e880340805123033db08078838ec0002612bd5c00c00800b5d04575480d201b17000e80800493017a00801e0814c8d000234805c0830efb0002ec801802c3cc007c081e0d30018e4800298b5e000240800043080038b0683f900040271b0000608034ff012e1c80a47a320c00120800035052868810c080014b080016103fc01008a0804ea100dd9480aa0a7fae100000880701270c8003608005510122ac80300804d9b0274a4803c080b50f000144802008017b30032ec8040082d1210009e4806e,
  0x1046a8000a080286700addc808608009250096388016280b240050080472f01643c803a4095a80050ae0d18010205477c0034b95c7400420804c0f023628812e080174117341480b4081ab7900010480460bcc28000e0815cb90007dc801e09483fd000020801c1fe79800240802b13007fe08006080c0d30007748038080002f1dc0cc825c080609d028734819a081800d0016788324080184d000c50803c27b788002e080125f000f9c80120a28b8001e19278c004e08000c10800373060ae10012080006d0768e48006080da23002970806008000490604508078081d7890007808008080dccf0041b0800408009718f70d88032a21ff400480804c210333ac8088080139309a59c804808f10c003e080c4d30001e881621b29140114080d531006bd480720808f650001d8802208001e7025df4803208150c10003a0802a080af33001774808208c4b0700001880423d935c007807bd2c00b47857e4000c,
  0x625e9002a608001f30597cc802608001e70800335049ad9001008006bb003198800e05d98c0018165d6c000608008c39a4c80806a04afac005608089090023008054d33f280004aa6b50001a080767300128c8040031644000208083510002f8800cb019800024dbfdb8007e0801807002d4c80b20802851002bf8800208028bd00bbc48036080080f007a48800a080006b08002b319047d002c0805945014cfc8010080056508793c801e08171bb000120802a0801fe11359fc819e260550030872ce0000dc080016f08009a3009d0901ac993dd00028080089b281ee0800608040b100953480ae08d3d69000018800e414d54000c19c4bc00060801d4b0078c8800c0800cfb0014e080dc19d65800fc09ced000ae048ec4012e04b668007008000fb0a67b880020800ffb002fa4802e0816f1b00025882eec6f534000e0269c00058041c700272552a7c000a08cf59f0000188050,
  0x800251007f08807a085de570000ac8052488f70009c0802e970005288014080064d00aeb0801e080510d0048bc804608022e50d72088014081942f0000a0801c3ada4800600800bdd018af8800e0800115742324802808000b501fa9480d408301fd0000648040080392300d80c80240802e9303a5fc800c081bf40048080958900314480ba08001df00d6b081800800a855cdf3082cc0c1a4802521abff40004080349101f704803c08011d1049434809c023a84001a0d04f8003a08000bf3288248018079314004e0800755021c788002385b7c00100800f95002cf480142ea744002a0808bff00f9388040026ad8002c0806dc3000430800c0dec88000c08152e1000160808e08002332e72448038c34bdc00540805273001084805a31002800120800359beb9948006031fe8003c0805a1300e710802a07a38c0016aeb61000660806ccb001f448036080018d00b7788138b4778803cc,
  0x8017d5003744805c08002cf099db4807e01ea000300080004f08005a708540102340800295008e4881900800f31002bc88012080340f0025bc8030888954001a0800089071740801e08b45c500007480040809103001e2480060383d000cc66d8a8004808000830a6338802c1100b00046080025703219c809c080013d00e31c8270061ee40032219ab80078052268001e08170ab0000c4802e080025916026080260800161019a44802a080003d08000670eefc101da785ac4001203a44800340837469000480801a08030df00076c8040085051500006c802c11a8fc043c083bee5000084801e080143b34464080120801d9f000a14802a08003b9003d3880080800a570020f880660364b4036c08043eb002174800a15ac800084331698005a644cf40032080425301e460800408013ff0041b8808a0ecae4002008012b53ba41c8078251984003a352560000c0826c800388018a80028,
  0x1199cc01060800139da2938804e08002f500c4d4803e080157d246440804e0801ec504133c800c0803bb9006374803008227990006ec81901c9a4c003e080244d035e30801e01af54012a08001cd015c00802a083b3d700003c8012082ff7d0004688050068db8005208088fd00819c802027a4ec00060802a5f079df880780800151080015b00b43900d20805fc500353c81960800f5b01e9788498080010d126588800806d05800600801543004c88801c0800167037e0080e45ff02800120802bf90144fc803827036400dc27e43c001a480508005803e958000e4dc9a400c601e6e000300849f81000100809a08059e300093c804208015cd088548805c080263f0d10b0801c0804fb701d298801a4291b40004b08e5400024eefa8001e025e04000c0800b9b001c9c80300801f9d005cbc805a0800a21002350802a080052f06f9ac800c1f5ab400123b94a0009cb22c28009a,
  0x8004070050808010175b6000540825fc90002e8803208040f90016248018cb4a0400048459c40024080063d003edc808c0808d37000af4800c081e9250000dc801c0cf5c40018081db150004d4807831f1c40042367a88007a08004cf047824802a08011450044808016080032bb4636c8044ceddb4040601df4000da0800dfd00b37481a208001bb00a5d8800c08001cf00a05082e80801acf017ee080320806a67003c1c801e080253d00c5c0803c08021a10092788018081267f00081880900800761013738801c0800e1774f0408026033514001055278c003632bbd8001e304d340002080273508135880761385c400240800239019224802caad17c007e08010b1002a20804c04a17801260a4304300000c809c1bef7c009e0f9a48013c08027b3010bf080382072e0016008008410503a0815202e43c01363a5390006804f94000a0057d80000e,
  0x80095f0206e0800c05417800a0080243d03c708800cb0de100048025f20000e89e91c004c0800313008ea4804e0a3e9000140800e1d005a88801c08007eb66369080c0038b5000500246b0000a51671400022945d800061f949c007c904a94001a081f3690002808012052d9c00221f7ad800301018c8003e0802fab001274802ab012680114087eb7d000140875a0394bc00060802afb004e008032080013701384c8036160c70005808007db1e2580802608000df0800107078fad002217a870005008003c709d750801c08003f50a3bd88012080139119d454807e080415903cd688050bbdbd80030186598000698abe4000a080085d624f18804208007c3017fdc804a347d4000542d2498006a074ab4001408036f7002794805207c8a80098080380500041881de0955ec021e08021b303de10833a08521b30000fc82ae,
  0x64338c000812c7ac0012080ae230055008004091c345000018807808004270c39a88018080fa07001818801401f2d000524ba44c00720808a85000468800e11e1d40054656c3c047a080d17700865082820800251080042701606d00580801079003fe4800cbfef1400664f7f58002a0803d73000dec80600801f4b1302cc8002080696b001240801c080047f00421880180801a7b00d00880060804d410059c4804453671400220802d070064808008da0390002808b92000786184b0001205034c0020241a44000c6206fc00281e213c00025acbe0001c080363b012288804807cdb8001a08098cf0002448034ce07b400560b9090001e03a4ec00340ccaec003608011fb001ec080546ea2e8051608012cd02e98c829c0801b2501b11c8070080121f06075c804e0533880038054ea800040810ec100084080420bb02c000e,
  0x80114700984c803608006fd0de97880028918540004080063d00606c805002999c000a08001fd0207a8805608004c100d28c80660805435002ce08096080271700a2a482fa042ac0010809812d9000010802a08004c761fc4c806c10a13400288bd784001e0e5278000202f954009a080aa8d0006c0803608001df0ae0cc800c7c8e7c015e08006f751770081720808be100030c8018077c9400309074f4007808018c7053d0c801201a838003e07da1c03e807c194004e177690001808004eb05eb60800e1ff09c002812813c003843fd6c002403aebc00ee080074f00336081108d7340001c6a9d580104080b915008e00807891a770001608005b36f7aac804a1241500022080652f004f44803ea836d000c62e1f8c012c08001cf18710c802e08003fb08c070806c0800509a05b88802a0803565003414804208049e1003de08036,
  0x800c41007ad080300d45b0012e2f5ea4000a11c880003261010c001c080028311e44c801a684710010e09da8c006409e43c012632838000c0180000d080003b29d601003e08062170006148118080023902a90c802608005096c987880120800b3f001ae480ae08018f50033988016081b76100045c80260806f4d003490808a0800049181b7c80ca142f6800e408002ef076020820c0317d802b0088f4310000d880500896a8001c08000e3080011b183991005008006c53b0c9080121cede40066080001d080015b07e2c100300800f0b006a60802ea5b4fc000e08021dd0080688054080004308000471abfc1006408000ad0d5ca8803c0804205043200800801cd90002a080026b00e834808a080009d01e93880a80800cb55e217880040816b490002708138080004f060e40829008045c7007760805404b3f80046080232701fe9c801e03a3b0002604cbac001c0800af100ae24802a080004f06ae18800c0829209000540801e,
  0x80161305a5c4807e08113b700016880e4080ce650001808384080082901bc48803e08017b305dd548450650704002808313c9000084800e9fcf7000040c6fa8008c080020b0603d0800a08cf3490000248008c800b4001e08fa47d000050801c0afb48003802211800905ae1f8008e0802c69000564805c080035b0083e4801cd69a340012080f805003e8880660a2774000c08050470009e4801e080e68300010880921966cc007e08253f30009c8801c080085f00a200800808000ad014d70803c080153d003b38800ad19d54003e82be9800c60800971008a5c81020c5db800420d4b9400880800295022074800c11985c00422828b800140869c2900010080cc0aee829000008817a01e334014e03ca6800080892edf00008882e60802d4004e080009508001b706e221003e2c3264011e02acd800c6080756b00080480320800095080062b023889000a0800b99001704802a,
  0x12a9a0001608002590116ac814c08001511d0684800a6667f802cc08093730006108160080067900429080a497ed58005e080a9c1001c44800c080015111835c82ca33c3c0005008002090809e0803c040af800120ec80c005a0805dd3002bf080341c6f08001802ede8003e0875e150000dc80ca0802635019158803202a35c0166080de61000258800c2e6560009e2a45040028080036d00963c803e080119b0913b8804e0a29f4002208023ad0051d882ba034c940154083a49b0001148066062190029a0c5bd400440802a970509b4802403d5ec00420802c23003f9880a2ce0254002808005cb2c3004800208015c503c2f080280802bfd0151e080a80802351012450800c0b0ef8002c0817c8f0015a0803c760328005498674000462fb074001a082fe4b000380803cca1738007215a6f4004608009ef00346880200804f07000f58800a,
  0x8008efad62c883a811c1a800e402019000321ebbc40066059cc0002e100000b080002922994502460330a8027c0806719001aa08002050294000c01f03400420803cbf001340809608055b100034c800403912c006c08001f7028f1480140806139001cac80129e3818001608003b30ed2c4800209fcc800420803ae100230c802e02cb9801408bc6e802a40808ef7000c3081020d7bec003e080d7090054b080180775a00094aa4cd800320814707001394803a080035f0f67208098519e9000460802d1f03687c8038080bdef00315480040e3514003033462c0002081cd990005f88064080001308003b956a00100ba8288ac004208305030001f8801a7c714401540800ceb0e9994808a1c4718000e0801ddb00388c802e08001f721132080140801369031648801e0907f9b000034803c0672bc007e08002b308006d9008e7900183fc1d8001e080020b007fdc801e,
  0x3e96c01ae080010d00ff9080a26f6d8c02c0081248b0003dc816c0803571002a0c802ca283cc021c56ed54001e080555b02612880120806c35000884800a080076d005370803202d0dc000a0fecb8005008285bf000398805809d9eb1000018810808018ad00ce288204116190002408d266b00001880ba100002f14beb480120801a050a85d080324454cc006016ca44002208007136b1d08800208f5f63000014807c08017270011048306080197902e5608108426690012008014990276f0803e08040df0559cc800647d66800428603ec00240804d95004e34805e156f000026080697100265480240800b5700962c807287632800420bd924300000480840e5aec001e08000d32e7fc0805208a751900006c803216bda8000c080acd90004a08046080050b00735c80620db67000a80801b7f0e9c00801e080202d005d5c80d608021f5023778802408008411cc41080c03d3cb00024,
  0xe7c4c0004080336b011694800c0308dc00140836c0500019c802208003350800611009721005408ef98100001880020801ca300109480900844f7d0000bc80fa0809a130002a0804a02026c0118080110b1131fc801e080081539c1208014080051502a2c8801208038a70004c4801e0d9cd8000a08001cd01a25c80720805aa10065a080126cc14400080800f4300422c806c0800463046bc4800a08002cf009f0080142df1e802940827ee9000310802e08039bf01961480561f09280688159288001421ee10004c08038e100a4e8800608018c100717c80260800d4f4539808012080748d0147bc80041fee7c003c0800c732a39cc80380802ec306e65480720802e0100167880220800af1002154803e027ad8000408002b31baa4080380800a9f2cebb08012080e9ef00076480280800d2d1f122c8066081cbc5001770803c08006f702df78800205052400760805cbd00133880320330a400d20800a4901ca2080763578c40014,
  0x802b33087028801c0800089021630803601ba14001a08006790666b0800a51c32400321eadc80096123f1c00540803e2f00ab5c80fc3757b400be0804771002bb0808008009eb0e9090800c0ce6380028029f88005408002a100e94086ec080159710718880160800e8f00165c800c3e78ac002c059cfc00460807d45000240800e7837c4000a0802395012210808a0800b9903b484800c0800edb3c8f64805c9262fc00780856e010001fc815408a2abd00009c804a021e00013c02b308001e369b9400260800833b43100801208000b343e6948018080036d006cf4801008113890004ec800208131cb0000e8806cb0d5b0003008006f7013090807c8f6a48000868a628003402af60001201b4a4003c080002521933cc1c2080443b0003c085cc082860f0004a88040be24f8000e13f0f400b275ffa8001408013d5028a008052074cdc0038,
  0x26950000c2024f8002201976400860404a8000c0800e87001330800608006f7aec4b48094080445300051c802008006490030ac8046080017501905082280806ac1016fe081d40812ed1002328801e08078d301746c800e0803ad5000b60803030ed4000f60808bdb00028480ac08025190048e4823c08004ff8eadd480ee08002ef6d0a88805c0743900042080337900a78c8016080001d08001b1215341001208015f700132c803208004450063c8807c080018d2e9740800808010870311f0801c08001910dc3c880180427c8000208001370abae48114080fd9f0004c483dc081a81b0007a4806e3353c800063af5ec002e0800053117ba080120804e1700654c801816b2c4009631f3200062080366d0411a480160860d55000090803e080b1f5002a7480100928bbd00003c80440198c4000a0801e2f0066d8813808215d1000ca880cc08012af00ae30813e0e2f5c002608003050800419007649012008000ef08001010293a9005274fe8c006e,
  0xcea8400bc3a7974000a0800043080006127dd29005008143cb001ec88090212408019e0801a690033448604543fcc0056248dc80010081b14b000348802c26bd50001e02617c01021aeed00070080183502895080680800b2901dbc080160ff12c001e1232e8002c1e2200002808006d900e7f080060800cf7005eec8048119b2c004408011150021ac801608004c7034860805c0803a13006cf880040a36e000022778c400b848ffb4005a11629800240804b3101833080483635a0006208006c500602c801c20e38c002c0bf0bc500000480100b5854000601b1e0000808079cd002e308156770b940208362e2c001e01c3c8001e0f438c0036083329f0000908218025c40033a08017e90069b4809e080d4dd000e90800422c368002a08033cb01b024801408005ab027f4480060813dc5000500804607b0fc0002,
  0xadf4a000f008001cf0112c08004079818001a0800a630157dc811a08003d71dafb082a62a6be400880800c41001d9480140852cc3000044803a0800fa3206658805608018c002a08007cf33c9088028080026b0251e88030081485d00067880366459cc001a42df58002a096884000a08430c30001e080de0901a40030090dd1300003c800266e000000a029094007a0abfa2d000008806a080037103314480440820cb70000d4802a0808ab300eee8808208069e3006b9482d024fe6402345a020402a208138730027688006081f97b00046c80542f080400180beb17d0000048076081eb0f000078811a0803707000c24806c0800f2524b9f4805c1fd15c0010c4d6f400140220ac009c02b324001e274bf8000a08170870004d4800814a824004608289ff0002288032069d3c00840801d69001304800a54f738001a0436fc000c0802851032b1c8064,
  0x825a63000144803808006531a086c80a810d3ec002ab3853800180800727002ae8805a43e5b40048080611300427c802a0800e27001d20803c0800e9b001678807808013df060c3881780800293007f3880980467a80036080377f0083bc804e0800b6517c770800608183f500009480280197c4008408001b70095c4800252a578001008003d700e388803808008e909d5e8806c061640002e0805db900ee4480c208a96cf00002082226ad9a400ae080d8d70010c0801c080085302c628801264c974001a080221b001210807208019ed22a404800408018eb00849c8006686e6800b6032384003a455a480054656bb00060080729500033080063a75bc002c0800de7311bdc801808208310006ac808e105e40000e0800fe90e0944800a0573900036080058f024f0c8012080002921d68080302d37e0003ed131ac00f40824ba7000204801808db04003c67a1b4037a,
  0x8016c3003af0800608017bf05303c80521dd6c00012023d540042080044f3d7ad8806e0800139012d9c80f407d6ac01fa18166003a808005d5154550800a08007ed007134800c89ecec0002080048b0b67e0803a0800029888dd4801e53ed700042080050b00f27c805a05c74800740d9db0017a08071330002b481e6dac5d000a20285dc00520782b8000c3f8f70001208038c5005994800c66a9ec0072080121f2058908018077b80004260639c00240800a9f003a14801274cf10001405b948001c577290003e1eda3c0042082faf7000290802208005574a6afc80300390e4003c01a8ec002ac56dc0000601dd3c006e632eb80036253c6401ae02397002220822967000d8c81b008040a304241480a20804c2d000fa8813e08089c30001a4812c0801a2f00567c80120857c55000090804a32d0f40010,
  0x9569e8004e08016130ea39c808002d4c40016080004f060d208062a7623c001809f1e4001208052e5002368801c0801f0f019b9080082be680003c080569b005c48811e065664001e080130d001350810208010a30089f4800808116dd002ef48022ccab48007e08b1f8b00003c808a06e1780038035f7801980ca978007826936801d40800fa301f9f0804e443774025e28f678001202e95400161ffd5800420800277050eec809e08077b90079d88036080082700569c8016247ef000a8089a307000060800c08de9df00001880cc4a95b0002a13068c002a027618000238461c0064080203302445c802609ddb3b00001080160800e351c7ff4801408000531a73948010080044530fe948054080097110ceb48054080063d008784816e0800e713bc01080600800641006f9082120a147990000148016080062bae0180800808034ff012bb08012080cec90042ac80ae,
  0x8001a509b20880083d8a78000a1c8204001a071810005abb8aac00400800293005f7c803608024fb023790809208009a9035a048108080145900263c83820801d99001ba881d419ca7000204bf91000360cb11ef00000480100800e17027e3480967849980026082762b0001ac80220eb9c8010a08038dd003be4825208013f9026f30800c0800371197c188028082dd03000888805408000d3020fa08048080002f08000650748b1003c0e0178003008002a1042498805c275600001235755c001008002cf0129fc8056056450002280439c0030cb6a84002a080e09f000a9880680871c59000148804207445c002e18fdf807f8080005307447880900800277007ed8804421fd10000c0fef78009008283a3000068800c7e8380000a080e8a900099c80480800b4700804c800c6535a4001408106c700019c8018080e32300013480284ccb84005665dfd00064,
  0x378eac023c081bb5d000db482d608026290013d8800c0800a6f1030008064636498002612343c00940bcf7c006616eb58002c0805d4f0005208006063614003408029a70051b4800c0801c3d001134800e080253d006ff880fc080030500aa00807608059990002ac80180800685247a1c80060802485003948800c080024108002dd00ce41003290ead4004e33cec0000688ca9c004e119638001287d19c000408748af000054809c0803b7100a104806e08010690b4cf880b42288f006367a461c0246c99908000c0323e0001c176c88004e080013300bc34803608002bd0074a08060080107318f4208008080017f04aa50808e0c4d4c000c0a345e900000c803c080026b00d98c80201821f4003a08012311415d080120e7cfc004a4081a8000a0800d850056ac804208016f7204360803cb835a8001408008a50104008004080969d001c68804e081fdb900039c808a,
  0x8010c900393c8042081a57f000d6881d642e0d402b8040874000408027e300a8cc826c0c00813000004800695cf30000a083a58f0002ac801e08028610292e080060800a2112cb7c806620c928005039b34800280801d630066d8800649476c000208000a75da4a8803c080c24b00041080180800a9f003b2080cc0a83f3f00000880043fee8000480800469070bf0801a1656d400d2080007104daf8804e0801f39021554800a067ba8006e08ef66b00004c811808260290002c48162080a74500a0688204080010d011f7081ce65f16c00e00805a1300a0ac820203573001140289f800960d8e04000808071f5006c7480240803ca70003bc800648e00800120802c9301647480a0080035900d704800802e964001c2a27b4001a081387d0011d880729e1cbc001801e64c0034938a54000608000b50800119185971003c3150d8002612825400ae08008e9028e5082da,
  0x3a4bc00b408017cb0b505481bc01fd840012d7dec000ac08000ef20e458806e081481300038c80100800ac169434480c65999a0001a0802fdd03101c808a039668001608043bd020fac814a080279b000c78820608356050001dc81b0d19e3c00d8067a5c00281185b40012cfe8c80006080055717670c808a04d988003c0800035053eb08012080062b29b7c4806c08003a9039c5480204d4a540072143fb0029a16d47400700800337008e14803827d754000a61a4a8003208257d500091c801606d3f80012080be0900014480020ed1c000a008003d71ae500802632d2d4004c03f15c001e028da0003608000b5058eb4800e080035502cc38803a080019931158c801209144000180800593003db0807e14d6fc002a080003d080028707e54100685158f0000416d74800d80807835004c08809c08009e30f7f808258080232900b8b0802a,
  0x804a8901049c802208018d101dfa080d40805ced001948827c080599f00988080120582a4005e08a1ffb000060801a080c93d003ea480044ffe9c005a045e100030080080f009510808076ab90002808044db01bc00803c0ce178002c08002cf0a48f080760337d40084740db400b40800167080026508ecbd018c03bd8402a2086c1b70000b8803408092e7000210802608010210e9f548058080935500236480f2080176303f6d08046297474035008088850003d480c017ed44002e080983b0001f88020039c88001e36b03c001891bd34000a080399b033498801ab109a4003a0801f99026f4080722d8e8c00a8080970d001f2c801e080017b04b4b080a80810e4d000600800e08002f936136c800c3ac46c000408141af000b94807e080011b19ddd8800e08613c100002c80540803feb001e7c802a0800bc303005080302f7710004e46909c003408002ef01284c802a081a4f10000a8801a,
  0x801aad0134548042315db800545048f0001e0800a310f9e54801e02ebe80006157cc4004c3a86e4008003baf400b8033bc400203eae9c008208003f50042c08198080028701deb0803066ea90002c1db68800be08005b385ac7c803c080ef9b004cec862a0803d2d008f10801aa0ad94002808000fb01431c800603c900008a0809fc1002eec800208022b701b60880720ee1b4001e3d1308000c080011b1360f080180801229002d8080121a0264001c6da9ac0032d9db40001e080007102b3cc8054022f3c00540800de523b45c800abc1c6000385caeb0000a01b2f4004402ce9400d0bfd54c004408274c9000a9c808209e894d00001880383537c803960309a4019808006f10103c48052b40eb80030082aab5000078801e0806b75004f7480260d201000100801b6508ec50801a0258dc006c,
  0x8004cd042ef881cc04b4e00038081e3050012d0800408016090c3eb880e008157c3002d38809c47cd70002e08000e52019b480cc06fef400140bb6b4005e080293f003558806008003b908003f10105490038043bf800f405d9c001e00800a93031e0080b6080006108000e906278d00d201c070001c0811731001848802a08003fb0053ac817608018d9000a18801ca7e8c0003c080094305a9a8801208000ef080018d1c3d4d000208118b50001608024673318005e08000531267ec80141a6edc014a081d0930018a081d40811ae50000c882e23dc2c400060cd2880094744540005a235a340030085990300003c8014117844000a08016db00a230803c76d0b8003c0802135010e0080181397700054130db8002408075d1001320804e1509e4001e080018d0589c881f40802a650c28a08028c1d07000a8037c8000180699f0003808006fb1bbde08004083cffd0001f8800e,
  0x802c17009ec0834c081ef13000498801407e5000006080664d00e72c801c0806b9f0090cc80920801877001a388042080445901651c802a080005908000711118c100a808000e30800397014a510058080078b1d28c0801acc1ef4005e080564b007410802c0802db5069818800c0800ae70141a0801c08526510000488014248500004217603c00525c23f80032d76d4c00b4080009d033a04800a250e1800621c1f2c004608001cf0087d8801e2d525c002404ea8c00720800095055ec08032080519702423c803c3d50dc01c60804e3d01882884441d16f000240804b0b02d708802001b628004610833c00026fe678001e080107900172c805e8e23c0005408007cfa4881880c808001fd080038f014969000c171230001e080056501973c80960a97d80030080003d080006b2ee9f90096080098558efc4806c3026cc004608003290085988054084a97100045080b00800b3f7559908004080065b0edd388068,
  0x80004f08000c5a4ef99001e0d643400369d0d7000441092b8003c7e1330001c08070bb0077888036080098900a1dc80c605c4000008037a50001203439c000a0800e57009f7880721a94cc000c0800773d4b6a4808a08008ef035dd880242f5860007e082dc190000cc801805ec14000e094198003c0800f0d0050608030080c3cb0001408028080158f27d350806c1585f8011c0800bf590dfa0804e0b8754001608022e1002da8808c08000e301820081a240d09404fa080457702117880065293c4001e08000df78c580801c09f59e3000018800203fa34000408002650077ac80f88c807c0070160e84001208002a1899778803008ab7670000788002081d8bd0004f480c6080011b00d138805e0800761055fbc81da0895c80002146054001209a3c00016131dfc005a08043e70169e080863079cc0028087eac021608006110105d8814c,
  0x3225180024ccf060004e1d58b4000c0800515267fb4801e0b60d0002a0800aed0621cc800c02c28c003c080e02d0041f480500807b1d00065c80787181d400d808002a500dffc82144ba614002408022f7002694802a3ea918006cbd5a90002a556f2c018e202280017e31acf400688e5b2c00c4080051b0a7e2c831e0935c110000308038080025702de80800a032a9c002408031c7016bfc803eb9aff8001208003e5003e6c8036081cd9b0006588004082947700009080240aff980068a149e8003408003550519f080620801a3f0105bc802a080314b002cd88096290b94003c080353304162c813608000e57b70c8801845289800380800f07005ed8801ec7c61c0022202ae801400801a03024988819e0803145002af482861294800332080340100190480660802719096490800401a208009208008e1089b3c807c381dec002a,
  0x8001fd012c9c80487ce2dc000c2ae2a4039e08001eb7978308126080118d0f8d5c8046061158007e08186290000fc80360e15100084050da8000809e938001c022380003c5c8cf8002a5f817c000c160eb40006080036d0186f080300866b7b000030802046da700016088e63d00009c80480800209011784801e08007cd074da8805a02d51c0006080312d0135d880022daa54000a0800773589c20802014b060001803aeb000ae19b72400e86af0bc008c08011a513f4b4805a29372802f408007f76f7750801c04d47802e40833cad000070802808003cb07de8080ba0285540026080c98f002cc0800c0481b8004c080065b00e3d0802018a070008262d00c003c025cbc00420805dd7026fd080060880015000084805408275ef00006c80a2383e98003e100002f34e68c802a074128009433af2000fc,
  0x5ac98005808057230004388012080669b0103bc8048080011908002b30155050066435e5800c8076ca800ac08001a5023520801e26acfc006e4b60880024080008b316a0080de0800b6f07b52c80c008529ab00005c806a080c4330002d080124eed6c00ea15b0b802969caf1c002220c2f802480800c9d7839388010080101f0040f880060800455003ec480e608317210008008004080099b0b9ef88054761af0000ca7e668003c1056c0000608005adbcd57c804e8b61280014283db0000a94560c006e43450000480817a8b000730802a08051cb006c44800ac364f8000c057db000420804eb50254048078080c29300585c806c0800eb10af9148048080060d1479548062102290000408f56110000488030135678003e08020fb000c7c804608000953941a0806c0800b110109c880180805bf1020f28800e17705c00100800829007e2480320361180022,
  0xb523400782286d4003a08006f10207908054081cfd300175880bc05bf90004e09ce8400b808010f11eae54803c080298f004a9480083141c4003008275f3000614801e080041900b6c0804008007ed0024c0807e0803e33002d9c806808006d31858ac80a2b969b0011e9d847400120b5bf0001808024c501c6e0803c080017b08007eb0098b9001e16c83c01e808001eb12dff480f008001df12da54810c080007f080009760ae2500140805ebb00a19c8066080189b03af70802a089d9210000348046676590001208019db00ac4480ea08006830d4ad8808c0800a210c7f40827c0801b3b003fe8803608825ef00001c8058080058100a77c805a0415f8003008277f300061880260805d5b000bbc802808017b90229ec8068880e74000a080733d001b18805c03b8a0000408076c30002e880320800a7501ef0480220800fe930681080e4080049d00a7588050080003b0d3ce8814a2e81dc00c604b448000a0800fd305ba34800e,
  0xa0af80034003f300001205595c002047984c000608003fd9b04b0804e080161505600c802a080b791000460800c17a298005238a15c008008455bd00003480e8080410b00237c803608002a102e8a881a4080033b00a62082f05afc80000a0801cc90123cc802c0836b830001ac80100804d29001f2c806e08002d705778880461c3dc4003c080b327000f3c802c081952b0001fc801c040e2400b6080413300c4888010026e08004a13c924002e10d448006208ea72500001c8036760088002a0b43dc00101edb9c0018083695900009c802c04f00401a80801d2303e58c808c04dac402fe047208003208005db00ca0c80402435dc0012051090005a080044f44118c80140800ac102edec803c081152d0001f480280801343005e74807a08112e5000268803c0800053035ba081a2080059903a0d4830e1489000076527484003c080033b140dfc8014,
  0x800125097080876e0802b7b0015fc800e0801181022af8800c082a673000b90803c0cfaa80012080136d00199c80180802f4500100c8048085829700014c80060814def000208803c0805d41002530802213371c001a0801e1700a3e88016097ab5d000024802a73f278001a19a71c003a08366d30001b0801e08e974000610e678001208001eb00b19c809608ab28004e2cfb8c004a081c9af000478818a0805e0700035481be49466800c6b35a54009403e3dc002a08000e508002f50203d1006e086b94100007c80700a6af7d00000c80bc0ce35c0084080015108004a3010335006adaef800026080006b0553248046080004f1f6e48800e05e624008a08b7835000028802a080267b019b4c8016d9405800960806b2d0002dc809c080023902592c800c0801a1700a95c803c0811d1100045c829aa1547002be087bf4002a080009710ec00805c329288003008008334945e880a86934a8000c,
  0x3354c00120bd8d0001e1ad7a4003e0807efb000c28803a080001733c00c8036080003b0800377067d2900380fb8d8000c0801931000950803c35eca801fc08000832565c0808a0803cbf00483c829a08b0bd300001880180812f05003a38800e080424300363480420800d8502b4388036080281300be3480120aaac800220a5774002408005d5002e2c8008a572dc00f6887e10002208002810800761005a550138089a25b00003c80c8061bd40156086e87b00002083ea08005b30ffd3c802803c39c000e090da0003401b46800bc02180001a805907000380d10c00006559e8c006409d02c00180824f8500063c800608070a5000990801a08019b100161c800c0803e65008224800a2b58d000304e0750006279dfd4002a0800101080013909dc8900ae0801843055e34803a2412480030081dd13000078805a2695bc00c608cecf900001882300801ca5003a588004,
  0x80020b0eaf6c800208eb980012ce3b0c00160803b1b001ab880a4080222b0019408196083fbed00047480080951e1900001c8160080214100774c837207de200330080358f00ea00802408004552be798802c08153af0027e0802a128af4000a08026810064c8808008021a103968880060802cff0026148028ce5254001a080102105214880360a69cc00183f3164005a0802f29020d088024197bd0001c9f4698002008001d301a198801cd8e16000140b7ff800520e208c00bc036e14012003fc1400dc08001613fa85480203dbe6c001c05c5bc004408c1819000094852e0816bd300045881b60800c0b09baa480120800a39099c288018080422900a3288094025ce0005a0572f4004808094450006b480184b0234000608036f7000de0804e0800517008784814c67c844018a08008c300325880200d1b78002808000bf0c92e880200800f6b0026f8800a,
  0xccc14007e149f38010201a6ec042404ff8c002c108df4002808048e5022e3c801a1716800006029d940004026acc006608001eb08003cb00b5e1004808389f3000270800270bdfc0046259c8000421dda440026080503500059080840800407007f588016037d4c006cacff44001e080035568b668802a73ed74005a08c1600096105d140026144bc8007c0801343033ed080501331b001fc0800373008298806008f118001a080015d080061100babd00541be24c00b8116c94003e1591f000d21008940450025144009066a43c005208023c50b5968804208000e9088e3c803002253c0018080735700a6ec804e1f5b5800aa02dc1c001e0803a51007dc8805e0800097278de48006065f4000540e3e3800500800fb5009988802208011c30c98f4805a93138000240806fcb0029e880ae,
  0x8008e1567084800e3521c0003c022ca800460ab458b00000c8042026b38000c08000430784e0806208067cd004de48018082f8cf00016c807c0803cdf00d0bc832c4edb94008e08009353c50408066080d4e10056dc80180800277029b14801a080017f01ae90802e80a8f4002c080a9fd000494800a0815a1f0000a8801208055b102a384800ccd5504001a080004703d748810208029d70d2494802807cf14001e080946d003b58804a0cdedc004608734e100004880bc263770002a1e84f405a60800cb5002c5083ae081de4000406bafc004208012fd11f5f8801e0801d95010914801208245890000d8801e0807fcf00147c8002034468008abf24fc00181ec1940034122d54003008049b5046e0c801e08019a30be44080a20809bc500984c8036024cf0005c0800fa1017bd880ae7c20dc005803c45c00d8080535d01ce24801a15692801e4080010d08001a50c2b2101be,
  0x80031d00d054805e0804e9b000be8805412fff0004e08013ed044fac800e03b5b8000a11a444004e3ab378005a08111ad00018c8014bd07b4002a0819b970021c880040803aa50054908032039574000a0800b3f030018801adbfddc0064033c24007e0410a0001818a5f00056136b2c00ca07c4d001d608712a300010c82ec080096b003e94802a06c46800240899e09000030805c081f55f0003e88076080e383000c3c802408024bb00096c80382016c4009a02de400306336b1c00540801ce114eee4802003304c005408011d7001d1480ba0803e63035350800a0d7784000e20f200000c92c4f8000a02af6c00020800c2f00187080280801633001f8080fc0800b99142038802c2447900028080004f05fa60801a080427d002114803c033cdc000a5a1e60000ec43b1c003c045f64010e0800251008090848a,
  0x34d6c00de01e73000280241800018080076d04cad080060d050c000c0801e490151a48048080006b0217ec80626598d8010e14e39c01c0080a3490010a480200801f670828dc801c04e264002a6e25900030067a7000180801b4108226080380801cb5016df0802a0800ec31c85e480a003d4f4006208009232b2ed88142080544900249c80da080246b008de0810c08003ad018288838008029d501e728804c082f4a70004b0800806dfa0003625c34c002a080922f0061a080104608c00018045630004a080026b009514800c02ce8400527413c00012363c9c0072080011b08001eb0216490050080c99d0001e880101498f8001208013870019a481640271c4014808079d900048c804e01e960000e0a18b4004202cec0005eb53a1c010a080b7050045108174080357d07eb48c1380851acd00003881e604f484014408033790004e48078,
  0x174420004202790c005c02d86c002a084d78b0000d080a01eb790006803df0000344e8dd800080e0378000c08000c7059dd080300804423002bf080a0433d10002c08a6b8003a080177b0f6054803208001cf53a7a081bc55d78800b21ef9fc009e4e9008018408000a311fe808038b84290002e6ca85400f2108710001c2800003d67298803e644854000a2f467803980811069001eb880160271d4000603606000ae681bdc001e01bd3800420800841011ae4804a080274d0067d0805a04238c004e023660004281899c001608002b30834f0803c08007730065b8807aca45b4001c08016af00198c80ae083268d00033081822b9274001c0a5a2c002a08279a1000960801408008270359f88040080083f011a7880bc0808461001640804e02509400786759bc02b6080046300b7d882de,
  0x1ebf34000605d8b8008a08afc4b00006c80140c6c7c002408047710023e4802e038658006207e7c40054080457d00055c84e408018c70300b4803827c43c004008006fd83535c800e0861a89000038815a080102b4fb1bc801e5e0f68004e08000d30f7d7c80f2019fb8000a180834010a1f1b70006c40f468002408182350000b0807801ce200010051540003008002f500912080020800259065c0c8052080da0f000228817004bb18000a08f5d40020080ba610004648016904248000e8ea05c00be08006a3002ac0801e3823d401da080004f0374d080062ee9fc0336080f5b10047b881ce0996fc001a0816e17000148801e1d717c002a080047f00a9d880905834d8002e547914002a057bb8001a72181c001e080035b005a5880180804ea1001988801204c75c0004066da40120390b1c02be,
  0x722fa8003c08018f50295f080281bbe20001408ec46500006880640800a970090f08020080230b0d34f08232080386f004854818c080096b2adb9c82fc03355c025e08052eb005cc0807215083c000c2170e4000a3776d00008061de00084068528001e0a98c4003a08000c1281328802a5122a400360db618002a0808fe10008ac806e08006df00363880640800bfb023cd0800208035bf000efc807608004c708007eb003841002a0ab68400440800e6b04bc44804817849c00160aafe800960800c0b01ebac801808ec747000024804a0800eef0010a882320802f810089c4805a0bfee000a4026288009a08c75401020800e09001fe0800c062c58030e3fb7d4029262ec98015034903800022b492c001c0887c230000e4800601a0a000080804a890062308024082db05000058801e0800b8d001e4c800c08000ef080029301a8250012080534500f6b0802e,
  0x81ac9900185c800653030000b202ae4c0020080166f00a4a4803a34b168001a040834000c08000650688e4817a46a7c800340800b3f01d4c080a40800805279a2885c8080121f1b7ed8801a172334000c08057b500c55480f036e074004c0bee6c003608b69a500001880260803161001cfc801e143a7000160afa340024023a6c003215dc28002806a188000645206400a4084cac0022080028d0c3150801ec9decc012008168430025bc80f20800b5d0620f084f205089c0162affbc802220806e15015e54801e0800d8757add88016822a4400720479e8005a0800e2700123c803615aae8001e0806dcf00ad7c8054b15b7400261dae48001e06b954000405361c001a0f6ef000be0a7bd4003c082a4c100030c803c081b101000474800c08a8535000084804208007610040f880420b23ec000e,
  0x6603c008608012712b3010806c08009f7002288804008051c10003188056078b2c0012081ac1500017880dc0802501021ff0800c0800b7b005d48822a1b833c00600804b3100116c83b408003130160cc824608016452ccd10800c081c8c50017a8802e23c70c000e0800295006e80800a0e3eec00020470d8007c0800cfb027a50800c0801ac9077cb88048177cd80008768518005201be34006c2d15cc00bc08019b50122248016080253d02dbb8806e0805eaf001b44803a08002091fa9588072081b0310006b480f00801f01012e4c80c008007ed23835c80380433b4003a080044904c7a081e69e8c44027c0803e0f00486c80360800f170065d081da14550c0014080ea7d000194800c080056511aa6c812c084667f0003ac80f0080055d19bbbc80580c62f4000c083b0810001a4800207aac800120b728c003401e5c4001a080723b0003b88036535a8c004e089b1830000508012,
  0x469a801c80800a49029e8881560800f5900fb5481fe0802cff0469608054343888016c0802905003ba0801e27bd6c002c38ea2c00285deb74001e08029bf006e40800c91cdb801b80809c2b00036880ee1574c4000c0808e7500096c803608042f10129488020080064d3ae238800a08001a59f74648030080068506c21c80180b8c8c001e4b7098007a0800209082114803a063990000808035ef0125c080120800aa916dda480105163cc001a0e9db800de08016750140ec8016d129e006fc03aff8011a08904c0014100040f0293e4802e08016eb0089d0800e92423c008a276880006008017e101eac080040ad9e80066c2abc4000e074a10001e08016db2c4b1480660800e590043588018080010108001eb01878900420807f33004c7c80663a2aa8002e1b9c3c00063e0d6000541eba48000c03a3e00036081460f000d2c80cc,
  0x8002ef032d2480b6080008305a8988016121cd4001a0802e3f00aa088024080411500bba080a6087c56100003c801ec9eb68006246010c005419ac0c00300800683003214801608024170028e0801a08115eb00329c80220695b800240eca600020067160003a045c0c00600803ab70051b482a6080a3c70004e085520800bcf030e34804208000b3046938801208240e900006c8050097de4005427ddfc0030047b9400040b9cf4003608001993baf7880b60804d9b00871480480391240042082f5450000f880d8082ec2d0001a88030080036d329ca8808e0306e4000608001b108001cf015901000e080049d0041d48036024b68001e02134c000c37e164000a0c5a3000fc8e8738004e7a6a84003204c5b800840811ce90007f0804e0804bf7001acc80dc08006f10051548030ac5a14010484d7d400ac32e434002c3d5db400c6,
  0x74408400320808353003478801e080160700173c800608010bb0a6dc0800c175f48001c0f4d100024028d88001a08003f10755bc80400806785000edc803808005270035d4803a080050b2d489080c208118fd004684803c08609c700016c82d097103c015a080020b3a89c082a8058370004c5ae8680038080277f0031d8800408429df00006080122c22e400800800167458ef480d00806899000e04819a03e9a8000408003f52ad260801a0801a890ea81481300802f7501d7b48008110d8c000a08019a9008fe8804e080010104bc54802a09751800320ef09c00280803b0300074480a40812931002a34801c08b4463000024807808023290a2b4c803e125c3800060335a4009a8cc4d8005608120d700026c85165000002d399d6c3300804393022ee0800a081e85900084c80200801bbf0015f48004080023b1de77c8054084284500005480540804be3005454801a08e9a3b000040802817cc70001e,
  0x84ef350001b48076080079d02baa080da08001613669ec807c2134a400c20f761000ca307adc003e086fc6500002084f808498470000d08004c2c7d8005a76b054002a894ae0004e08001b7019c74800208006530305c080640801997007008801e1887240078c12a14000e08e568d00007080760223d4005002dbbc0094080025900b1e480260800761003f5081860802e970071e480f60a9aa800220800bcb53f40c80380853beb00007c80460800623016ab880080801d89012128811808001332ffb3880f208000e5080011902625500d00860475000054801a08058f1003880806a0803b5300681c803208071f500042880100803139003b88802023e648001c08031ed0011d0801211570400728f5c9800a80801a2f00115880c608012b90021cc834a11b04800fa080020b5efefc80265a311800e8080119b04d418815821f3e8012c08022f711056081de172d040032080003508001250c5501000a,
  0x2e94400304386e400060b4420001e020e14000608007c3020298801a08007e100de4480a81cf0b4017e080005908001c11b5d79043a1913a401ce080052f00500880f40800d1f010560808c05738800460801c8100162c801e08021b50082808020081406f00154080662e3b740006668698002208038e301788c804e3ed61800480800191013cf8803c36648000980cbd5000466108e4003c08001c11893fc80187aa50400020804261000398801e08477c1000064801830db7c009408005fbab0f848474080030101e9cc8398507f2c00600801b2300f5448016080096b080e80801e0801ae30012848020080144d183e5c817408052930135f480301e3314003408205330000e4801814331c0066037c08002a081c871000114805c081402f00028480102a63cc000e3a7db00010080510b001590802a06ea6c00080800e57004a24804817b1d40138,
  0x800607102d14800e1044980052080095518e5d480500804417009f74800a575490001408ee9cd00002880a2acbc0403520806df7000300802a02640c009c404bec000e083575b000308801008058ff012e58800c080742d000420827807aa100252021e5c011807cd6400aa080167514a14880064e322c003005a044001e0800a49056060801c0801b4f0530e880360802e57005904801e080009508001f70bc581005a2d61a400321c328800060982501000014808208133f700016880321a92e40034b2c14c00840858e6100006c827e0803c4f0645688058080020b16cb78803009029fb0000488024080bd6b0001b0808608006d300a43c800608085cd006db8800a08000bf19d94c8056b12e480300083f0eb0000388004080c775000cf08026217154020a082feaf0003b0804e0aac6c00a20647b0002e0806da5000e3480a2d973d0002a0801741000c5480026950d80046,
  0x4c74000c6080385f005ebc84ca080085900296082e60802c2f00cc9c8032080015b080022305f0f100340806a930007388006080ce21000804802a08014bd1334b880180804ded0002e8800808012bf004f488006636a7c002808002f90095f4802ca4332c001008000d30dc2cc80c224dcd0002e080028106b9dc804208493d90001b08044083fe59000188802a080055102ba24803a28d0a0004406e668000c6988c00012080fcfb000104800c0801163025d2c801e22419800160a4e34500000c8092289268003c0800097144380803c0800649b3733881440826d530009808010164d6000e00800fd300ac60815c080e7e9000e7885fa080914f0001fc801608007130035b8801e0a746c001a080fb9300278880040802f0504d310803008b4fdf00009080260800b5d00706c8058093e4c002a0800907046e60801808005cbcf327080440800805105958803001f568005a8e4b9400ca2cab4000ce0800aed4c97548010,
  0x8005930da6f88088037c6802d008079f30007988104080160700aa208016080158f002724802605a00800100801aff0bd37880320d87f4006a0ad9d000680802c9300220080b808027b9009570800e0805149015a94800604380800100802069005ef8808c0f7d30002406d7180054080729500364080040817041001f38807205534400380808dcb000ac48130085e369000084806e083313d000268803a0800ddb00e4fc85b20800977023a9080fc4baa2800fc0800137087420803008013d91cae80805c081cd2d000548806c089f30005e2d948c000e1ae0d8005a082aec300020c808808009adc0930c80c20801a2f001910803c08e0f770000388034080037700cd508002080085d026aa4804e2e5e500004b0a3480056080570501de3480520800b9b007b788012080055d0e705480620802519028fd0800a094e40f000024802a0800a491b3f78800ea85edc01622d2ed8005408015d70423a08070,
  0xac0d4004e034a4000065a8574002c08005652b2fec807e9094a00040080004f0d7160809808018ad0bcbd0803607f1bc00420626c000040800a7b008388809c08000c1080041b065d01044614596c0312080145900d69080540805e57006218800c08002694e6f10804608004eb0787bc808c08023450a1fa48004734dfc0072080007f08003d10cb10100060c3f9c001a0858ff9000140803c08002ab0b2c28805a08159e3000884802250c07000060800e2f0016bc800c0802b7b0025d4800811289400941f5f2400422902b0003833d10001920804193002a5c8102080157d03392880040876259000030802408004c7551ec8802a0802fb3002ba48006088d6bb00004880380800e3b214bf8801208e493d0000348016b5906800242c9160028a29460400780803cbf0256ac8004080310900dbfc801e71395800300804b25009fa88024080015100a7708056148054017a0800d85186a70821c,
  0x800a85004248803808b1ae1000038852e0800a1f00b75c84bc080296900d9dc801e1ad00800300a0348003a1107cc00421e33c0004e0ccdd400061af3b800240808861012450805408003b3247f6880180802c7701d148801a080bbed00091c8016080002f080003b1c18f900122b5f9c004229439000140808e15000cc88108041c48003408005d5027ab080080801b05000c40805216b69c000eaf04000040081a8d900018080420ddfac009c080026902f97c80360808df7001878810a043274008208000df0102c0800e08004a300ac3c801208080e1005600801c08070750038b880b6080047f13305481c0080009d080065502001d01b20802b33000808802e080008b01ac348390081d42b0008f480081633fc003008152f30002b4800c080016f00ba7c80b401c2dc003a08004a302c02880d80805e45001f08801a6b9c5c0016378b58009808059db001d68801c0800025067e60803e0801f670009348064,
  0x80007173df2880ba0ab24c0006083af8700025886f80421780094080146f01440080e42a83e800d4358750001c0255a8007a28bc7400160849780026080563300ad148042087225d0000588006080064d0213148010083456d0007bc802007789c00580a7db40026080076d064100801008088a5001b60803c08004459fb238801202fe4400080fff8c00960801387002d28801c08a0a0b000030802c031778002e08006d3003a4480660807d1b000e1080500596f00198080058f02858087d21ce7740018080314b001ddc8044463aa40010080bc3b00338480140801b5500467c802e0800a9f0055808024081a3b900070880145d755000185ddca00042080110b002c7480780802291022f9c80307f79bc00040db564002636cec800040dfd7000121aa27c0012080032b017fe880361c7cf4001208016ed04f1588044094570001c,
  0x7b444000e59fc00000637657c003408324a7000534801a04a2780118266ef8003802b6a800940806aa3010f50806c09d4b800360807ebb00384c802c0800ae50229c4802809411d300002480c2081544f0002e0800a080044394908c8032087ffe100003880840fe6e0004e080143b096074803a080025915423080320800a8101d6b48058080280d0a791c8006083c7d9000090805a080100300c474805a0fd48801d616d56c00ae08038e103d600856a08012230ec494804c080028101f3ec805a080010102ca6080960800ab51f7b7480140801843153e0c801607db2000a812cc30000e0c9f5c002829c07c00300801279007704807e080556f00d518800208088030029a4805e0800269921858800e080202d12521c802e0800c0b019d108018080010f08001cf02c22100963996b400023aa1b0000c081a245000b38803c0adda00006a3add4000a080c56f001200803608001a507df04807e,
  0x801b7f001de8801209c4ec0336083025700058880360802fc3094ddc80b6080015bd7c6c0804808032cf0293f0800a08000a701bb1c80620814a95000b1881ec0356000208173c1001a60608cc001008002dd0388ec80300e60ac000608000a3067338800e0a499c004250e0e8000608002e3057ddc808408061cd00268c802408005d50073ac806a08010c902af18806003b8f800540fcea000ec0807a69001dd88126b13e6c01b4200d3c0170080048b0042ac807037107c00320c6bb000940b3b98006ec59c5400fc08001c100fadc80d608016db0033488122080098511296c81500803d7500f67c801c080170f004374800208016970033b8802a0800b650117f480340805083036d14801e080058f0082b080600801183006270800c0800d0f005e68801a0803a270005fc805e080026b026c5880b00726b8006408155b1000180802c080028d0486888460033558029408008835486408012,
  0x225d38006007c998003e0db41c0136080071f40fda082220801f670153b4800ebbd6c0001e77092c00821a8f8000320801597006b9c80420870a83000038800a10c7f4006608000bf08001a507a05900361b525c00083f482c00160bd690003c085e74700010880ec040240021608064c90004fc80189519940028083c079000144806808526810001b480a808024cb000c1c82520800d2b002630819e897c3400cc0800a3100a39c81d4571e94003a04b42000840805e13008868801408007ed085f7080162daaf4000c05169c007e0800a3d02247080120800125432ffc80180800d03442254803c0ec64c00300833e6300012c804e0800359010f08806008582c70000d880240745e00014082ab2d000668801632514c000c0804efb00b58c80140808cad00057480120801273001a78801c08003fb080047f011a310026080040f1285dc8004080134500303c806c08008690cfbac80ae,
  0x80161502f34c805a04968000301f4820003e7c5fa40016080044318d428802679fc24003408003c70364bc80380801ee300904c80480800edb0175c483de08000f1058c58801c08008713f4ad0802c9fe738005e1f51d4004803744c004aac9c88004008001b102ab5880560802d1f0031fc800404a0f4001e0c439800240b69a0004a080222b007ff4804208007bb024ed8801c080064709c1b0802a080071369cbc4809c08005d1961af4801e080008308004a901ed99006c08045af000bd0802a0801a5102817c800e3a3a80002801e390000608188b9000474806c055a94000608002e30180c080bc5adfa8000c0800ae5093e30802208001c11250048090080023322fbfc8096c8052001ca0800223057a1c809a22cf98001208018770092dc80200804c0700064480ea5b22600066045cf4004008011f5003abc80e404f88400245d3b4c004a08017410352308034,
  0x8015170108248054034704003808006170aa3fc8004458e4400060808f2d00124880840800107015120804e0800bb729d02480da13223000ae8eac3c03c602fdb8004c08004d50154b0801208015d7002b148012080035b01c458805c1a50f0006c08025d9093ff880180801b41001598801c080fe1d00039080260af3fc005201c3200024073308030219f6e401900800a5745156c8066080172305296880720803bd104e56480128e04a000740805d670019a880180800565009a588088a2ac08009009b8f8001a44e81c0022080062f00ace08206080321d01bc4c81808038b400ae08009fd0392f8807c4ed38000200806c7d0014c0801c08000e501e9788014080028114b66080120803f6504405c80044a0c6400900800df3048f54806808016450058e48012718ea0025808001e7030c5081ec080fc950057c880d008007db20c9e8802a0803419025ca4802408045f50091748054,
  0x65ade0005c07d39800acd8beb000305d2370000c0805d470007388050033238003a08019ed1cf3a4800e0801f1b00e4b880400804165000378800e080037300b704804c57884400067ccd58002c4dc69000ac08045c7000528802008004c103b0c880486b85980004080dee3001f20804a0803a6700491c8010080160700438c80600802e2d04eabc81ca1ab83806428ccf2c001008000c502504481f4080474b01c5d480225718a800180800f07010578801405b7b0008808000430800049570661002c05ecd800040800347004d4080420234cc002a1852680002080335f000c04802a39bdb0001008006f7005cd080363287f40062292040001c0dfae80098083a31b00027880160f687c00260b42e000167d0cdc003001d5bc003217e13000100c6e70001e0914e3f000024803e1857b8003a73ae8c0048,
  0x80116905751c808627fcf800060ae9d4007c08031a900464480180801a030c4e24801a080f87b00086080062d2cec0058080201d00ad94801a080076d003ad082b6021ec40060080a11100069c801a0800841009f10800c5e96180012042acc00400ecdcc00cc0833bb300018c8020080bb4b00076c804e043a20001e080118d0027ac80ae084ad8000c0800c07001cf083a00815835000e7082dc6ea0d80030328ff80006080c5db00036c800c0801915222a2c804a080026b027b60801c0800a7f3ec478808a0800d7905b6bc80480f266400620805189038180804808026ef02cb1080c408005fb0033a88018210858001a08001010800557032da500060836481000218807808002091a3468803c726fb000420dda7c0022170b9800ec42527001f20b2ce403d6080080f96fd20819a0804b430107d480a0081a80d0004748002080955f000e68803cc999700064080016f080055700e1a90024,
  0x800de75262c0803c08061390025c8801808154b50000d880546368d0001e08bb50b000054804208014b70334b0800246f03c007c037854002408000a7080025101c85500720806be10002b880420802cdb000924804e08008710716b8801e0829b8700041480021cf688006417a66000a20806ddb000eac835a08008db0072d8815e080cabb001e14802a0801933029d28800ad5cc540026095178700002880280f6e2800320d6d6c00360581a801d4080121f037c70801c080247902ff58803c0800241080067f00d981000808008e100a5d0800a08203cf00042c801e08000b53bc6a0803e08388070000648034c9ed2400d20801a690b983881b01c01b8006e0808a7700de8c806402a714003008013bb06ac14807a08005fb00284080420ccde4001c023cdc002c0800469049dfc80106bf8440006080003b08000e3098a0100920c83fc003c08fae0d000014805453c3b4006482cc5c037808007130032948198,
  0x3304380050081eaf70000f8801c70e51000b608072d900329c800408038dd00eeec801e0800679050b20802a09ae84003e0805395006bb0801603bfac002c02475400361c28e000166fecac001408ceb61000074801c0800053144ad480c00ceb2c002ccd00cc00e239a8a8046aae8c2c028e0849b1100030880fc28dcf000ae081f9ed0001b4800408053830009cc803c08dafd700002480788275d4001a0807825012b308082095787d00000c80082b2f4c001c08008e964f80c8014d4e1e4001818007c000a0800fd300d8a88006080064913dbd480cc080058f19b9e4802c08000df080023b05677d000601cab0006ab4f654002c08023ef002a7480402d73ec0006080035b006e888054081d50f000210803602fb8c006c08e8a6500003c803209e2280096080010d080021d0843dd001c496764007e08034c901c968804a0522bc005e07b168000c,
  0x807591001658803c080359b000550804035e5f00008080019108007c9009f8100b40849de30000688372103e44000408000c70800115504abd05ca0802afb0008e8803e03967c00284251cc002a08001b7038bc8801208d8ac00500800d8700208c80e407a59400220800ffd002da88008080136d005138801c080c6a900726080207740a00030080046301fcc0801e08025cd00b57c801e0800851004e9880360807fc300045480280614ac003608000c510d8e080060800e090624fc800e080063d015f28804008001512dbc2881380a78f8001e4f6fa4000e080283d0025f080840812f77001a1880300800c31023e78800c2e2c5000ee51f02400244a8524002608007cd009640801c08005a700b748803212f23c000429a1a403c096d40402d8ca073c01781fa424003808079ff0007cc8006080040701ec80800cc40508000c091130007c0805d79000a98800e0803565000c2c80ca,
  0x80143b00589c801c616b54003c019a34001a08022310067788054bbbe00000a17ca6c003c080024b08003fd02283d00300739740012081d64d00021080f2080009502236c80a808024d9032c8c800a19c3980048080280d009ee88012041e8c000e0e6b58001c028e60000208000c5acbe24800601e310008e02e55400aa0800d1f063ce0800c079ac800e80800ac100e6888060a55c5800680804855002608809c0d1150068a08001a50480c480040802581000aa48032277250000a080047f0051b4800c08017630cf59480aa080003b0d985080640800199008c288078082b883000078803c11f1c00018080f2b100063080080800373041800806a08094e10020ac80066e58600006080011bb2ed14805c080169306120480e80225b4003608000e508001c11ef7e1005c08018ad037438802aa110a400060b221c9000008802e0801ec500d2fc80260ee2e000640808d71002b088008,
  0x80018571ff0c81c60800223013f08839e0807f19000c948036080f3d7000250801c08e218005608002232d4f5480102cc58c001e082cca500099080440583880028080085f01f218806001f2d8000c02ae400072098f4af00000c8068bb342c009a32a7380062043ae4002a01ea4000280800f4d001ad080261a02ac007205aac0008808030b9003750826008006fd002590801e080b6470072948606080022301722880ae080c6b300971c80040804e9500075c8018042594002a5fdb40003c08005c900262880080b3828003c080026b017140803a0804d0f0029f48020c64bc4002e08006d905d210802c0802d61001ee8806408000490bcc10800209406c001221146800240261e000822ca5ac00963d2630000e73e724002e12190800360804d3300690c806c080122b05616c807808019990083f480e60db8f8008208001d3025ddc8734,
  0x23b938016e080477d0032c4801e9861c001d60ac2d4009608005a7002ab8835e08083dd002db48008080048b0d22b480900b8dec000c08011690679cc8012ac3cc000882b5690011008002512270908052078e1c00b43f3bf400780240240048063fe4000809aa8c004c08008e90044f483800812f83000724808208082b5002b3880240815583000a508054080dbcd000588803805e858000a08001070109148018309924001810000a314a4a48002080ce2100460080045e9fc8001e08012bf00390c80320d70480028162a08001a09c644001259629000480ecc2000160800047306a14802a0fbbe00128080926b00041080520a6722d00000c835c57396400947a0d3c005408063e9012c0c806867498c000c080064d0162ec801201c4c800240812bed002bd0802201e954009c2d6a44001409359c0024,
  0x8009fd051658834c08004fd0158d0815ea5dd14008808009856adde480f2067fa0000a08001c10ffd74803e08009230175f0802208270a7000d44800202e38800280803c4f000618801808107f90000d880140800dd3185b60801e0228740054a7b5f400600880b8500004c804c080033b014dfc801ece2908009608003a9005ab4821e08030910004c081d417c708006c020ec00070100c2000180801efd00f7b0804208001df079374802608008f9009b60803c0a868c700000880c42089e00332022eec00464f4d3000300852f000140804b7700426880ac080137b365c70810e6f213c0044046ce4004e058730001808001a386906080ca48c5dc0086080026517050080400800067025680806608001253f927c80260801e6d0117588012abf07c000c0639940058042054003601b81000aa08006a365cbdc801c080092328cd4c806c16b9e4002a,
  0x8002ab058294801c1c0224000808003ad008d2c809a080401b0252a8804e0811abb00072c80060283b000600800d81061d1082300803d03000e5080a808000b50a972083dc27d788004804c4e800064e4b3c000608021c7004d4080080801fa5000d10801008f0d0007a12beac0004d4cfac00244c002c005005ac44004e081410d0014b08016081c59100021c800877c42c00b4a21b1c006a1aa28800380805c3300723881240802573000ba080c00801a35006de08030080003b080003d069c01007801ad9001d6080003b12dccc809c0800f431ad874809a0807655001368802612d5f400ca0816b1d000e28805608003d700416c804005424c01dc094acc00fa0800061080056507a34100ec0802519005e588004080002f080018d172f21003813b4d000100800e17014cd0804e080014b03c18c80e60802db50086c880280800599005dd8804808008230054d8801e09e46c002602e600000c,
  0x803865014db4803804d9bc00acd5f96c001e08000290ec928807ab459840016080f035001668814602696c0148100082100ea3c800c01e384004e04bdf8009008026810038e8800c080085d00405080420939cc0012080176300199880a4752ea0002a151dfc003c080006b080023b06d965001e6fe63800180b54253000008802e081f62500048c8078090d1401e608001f315ced0802a02f43c024c08b695d0000b4819208003fd0054c0800808008bfd71c70802a0802159018ff4802a042b980042212a8c000c11cb4c001601dac000140819fab001138807e080dd15007e7c808408013eb056e6c80d86a8274020236db60002a02d0cc001a08143c90000c8805e0800cb305a69c80f80801a7d000e6c806004b64c00ae0801981000d3080700806d990021308036080c1c3000534801a08004c71337f081da080558500182c80dc08003fb60d4f48006b722380032,
  0x8000f1163f408006080015b06edac80288d714c004a08002830800445008ff100120f9274000c067b5c002808080a5010c14800e0a2bc8003c1b9290000a0a098c004208001cf011c58802c090ed97000040804604503c01826a87f001d20802635105b94804a17feb8024c082b0db0000e0802801a2500038080037300e1e080401f332000ba0ffd14029a080040f03f2e88152080150b002b04800a080b9d10002408038097060f000010801608027c107adb4803e0800577008678803475b94000060802a5500308480260800dd500aad8802e0800b9300465c802c01f4a4003c080067f047a74802a07d1b8011802b9080054080bb43002d908086080277300397480a667a358006c1f8720000c2195e800bc05fcb0013e080018d00c88c8084080090701bc1c82100800dc902e2d480f0a942b402100802dc500a2d480822daf38002408001c908002770274e10012,
  0x800d0300351080d22ada7c00922c6698011a0290a40226080022341a2588080afc9480178080103d008718803051b8080080080055703941880180802795063ae88028056f580072083a6fd00005480420493b00018c3e820000e08ac547000074800a080a05b0009f0800c0800e75001458800e080050b24a68480520803bff02f6e880aa08029e30a2ddc8034081f82500033c801415bf3c0070080abb900426c8026c4af780304022c8000bc08117df0001e880600eea08003417886002f60801df5008c4481a4080257300068c808809681b7000024804e0808923000600807e080194900090c8038a5716c00120cd330002408009f70063c8803408002a17c2cc08044080a89700263880f40800e71006ab080080800cfb549d408004080063d004428806219e37c000a06eb2001b88568100136062d9c023c08004931486dc81ea080317f00457880c602a5ac00b6,
  0x8003b90164b8812c08003377a4ae083140822b4f0008f8823204635c0212080051b038bd08058080603702280080960801ae306a01480740ea62c000608001cf077420803a0802ea30015848036071100002a080594d005c04805408003a9005b44800e0802c0f00143880420819e89000394800402df6c00140400cc0024080dd890008ec80c408844c00140734cc0024080223102be4480040801229049c44802c080addb0011b4806a080194501a1c0804e2c23bc00960800d3d0019988114080bdd100147083f6132f2400d4ce1a34012c0811641003f0480040811d4f000a2c80fe0f2d20006021136000f4d894080008080041b013588806408001cd0800529012661007808004431fb21080320800821081cf4800a04b4380068080b2ff0011d880244966a0001808001fd08002dd02bb510046080010d08002f5010fbd0092080009708000e9069a01001c08050d5000798801a08021130046c48006080094f00584880187d95280184,
  0x80a8d70026d08002080d7bd000c148006415000003417d67800e4b402d0004808001c11844408024080017f08001b1025099000e38b84c0012143138005209cacef00000c80380801b3b07d9cc809029d32c00b22be8a00032c99c1c001e08062db00028080289a3cb0006202de0c00709fb67c002c08001b1b2a08c818c0800bf59f46c484180802443007674801a031af8004c08003d108004930097e1008c08001c9012ea881fe080513500062c80a802fad4000408005511978d480500800509006c4c80240dca0c001e080022d13459080280801bd90dc5c080140800065080013902b6b9009a08035ef0377648006080042d021468800c0800b470468c0806c080015b50ffe88006083d8eb00018c8032080118d006e68801e4e1f64001c0801349004f2c801208001e71690e080f00800dfd017700800c080062f02026880d22ab9dc000c0809d5b0019ec801e0800133b48790804e97635c00140800a7516a9ec803a,
  0x373f4001608000c113fb00803c02a918002a080074f16ae8c8066080003b080003d4bf2b90018c08448000208318c500010480e8046ac40062080758b0065e0801c047b38002408033830007e08014848338003c052280001c066888000808dd32700002880d00803445032388807e0800083035f0480e4080003d080010f046bfd02ee080075100b9b882040800bf50014d080b0043370002e080028308002c5010cd5001409ed7c023e0812af90009f0800808008ad074f808012051964003001f94c00465235900006080106905c004808008039eb007604800c080cb350003f4807c1eddac001e080006708001af110d49001a019ffc0018083cda50003ec80280211bc011402f3ac008a0800af3006cd880060800be92475cc802a080028708bb7880305bb858002c241810007e0801d8700ef14805221831000b60800cfb0268dc82fe06ee6800b007b08802a6085e47d0000ac8226,
  0x36239c0318064594001c080055d005ba4802a01f9b0000c08141290001c8804e201b64005608000ef11bcd08028080143b0012008048080007f080009520d69100e608008dd02d6a481061d686800260803d2d00085c806608006110036808010068b2000a40804115033fe8803c01b6a0003a080013700c51c8066080f227001da08012c9ca5c000c0a4db4000246b6e0003c80daa80022086175d000084802a01ee1000300e1b100054080134f001cf88002080510d01c48c807e08088a50122c8805e025ac4015e13f4b0059402af8801fe0c74cc002e0800de70010508006a66074003208055b7015aa0800408005571a1e88800604547400180800b9b001bb48032052498004c08020ab007f20801e0ab56d100000c800e080247d016fe88034531ba000200ad2600046173fac000c0814539000dbc804a2b631801320800551005c0c80cc,
  0x800e1759bc108054080092f002ab880f00e2cd8000622636400284a235c001e0800397009ff0800c08000c108000c52618590008080ae59000e18801e03e36c00660dfde0002a0800c736f42c4800a43a1d8005008016192534f88016080230b05235c80300800493011de480263bee8000400afe0000c61faea4009c088e4750000e4801e100002f355500816836d890021c08011150167b8837275aa94005a4bea60000e08005935d036480181381640016080465d0007f8800e08000490341ec803c0801915000a6c804008d9d6b00006c8002070030002a081c267000b5c818609b5cb3000010800608019ed1218c4800608018f50015f88024080c1db009830806407cd5800a80810d110053b8802a081b3950000b48020080ac5b002fa4810e0800d0f00140880d808281ab000b0880102853780030090618005c08000c7080035f01fe210082080161b002574806208162d9003068803a08013f910f824835c,
  0x1de4c003a4359180002084f66d00007c802a642880001820ed50000a0801d35022224800695c5b00024080006725ad78802c08013ff00e6b0801008000c708000d307aa310012080427d013644801e024510003c08019c700db78804a3bc7a4003a076c5000480800827009c0080c6080017f0106bc804e0800c7303d6688398082ca43000478818c08233210004d083d018a0b00012080088312123c80062a5c400054083aef1000588804a0807a7d000e84803a0809199009e70803008010250c7e3080060800469014f4c802c083adc002a080490d00f11880220805fd501041c800e0807aed0004a8800c08335b900028080180808281000290807e080b52d0020e480280801537300c3c80180806d250005f480080221e4001e0807a1b00111880c650556400700803edb00138c80302ae0f404380921a4500003c82c001a9d40058080078d005784818e08003b303f200807007776000124e3c840026,
  0xeb2f0000608009e301ae8c801808a864004a208cc00016080049300a5b4801e073398009808000ef080020b04347900a6029e74000e080009708001d301ba41004c3c6e5800fe23930c01c008015c1007ecc80180800dcd002dfc802608002870be310827c0831ead00005882ca08000c7080038b0126dd016e08b9ced00009880660800241009fec801c08006a326e32c80200801529005294801209bc600064072348000c08001df027d80800c17ad98008a39015c000c0aaf3b300000c80060800199064ef0802408031030004c8804e0801105006f248026195500000a0801147037c44800e08000a708000d313d691008a0859f810002248030092bc47000014820a0b4a18002e26b0bc001e0803067027cf0803c080078b07f57880907691b8002a0f870c000608002cf444af8808c415460022e089d7ad000094841403158c000a084a3b10000a880480800101040e78801a0cac9c00d208001990803e0802a,
  0x8b4194004608002a10076c8802c08009a9026fb08064043fc8004208187c9000c248020080039709a66481260239f8038e0809a9100057c801e08075070094e080184315b00078080004f080c40807a022b64002a04bfe8003c081480100010080167d970c04f20a70d000080801b230022a08022081036d000144803c08608f5000054802a08003290ac5908044080032b1a360880521d83ec000853e1bc004e04292800040800883002c70801e465a2c001a059d80004067b900002c021f58000cbf6710000a08024850006cc800c080614b000804806c15a11c002c080057700db64804e01d54800e4080175d028550813e080442900bbb4807209835630000108136028df40410083486500019480103ad10c00540def3c003043d334002a082955b0000d88002084157b000214803601e998007e0c19b2500000480a608ecb00090,
  0x57874003408064a301a4b4803208000df0eb7f8801c0808ca70002a0800e080016f01671480e2070a40004808115f10002d0814c65f49802a60245a40018066484003c0fba6400066554c8008e080160700bc04801e080a6c100a5c0806657030c00180839a2d000174802a08008ef077b5080540a83a8002405dc000032080044300bbe4819c0801ff301131c81340800d8105869c8070080ecdd0018fc807a080035500f4e8804008007db013908816e8cc9ac0042048828000e864974004e2c28d0002e0806aa30002c480ce301aa8004c40fb000152080150b19249c800c080018509112c8040080395b001c7480f8080854b00ff5c8142080074f0978f08338081609f0006208004082177f000d388050117548002a02e184007c34bf9c006e0800c950059f080240d8c08003a080092509f1748006080d4a5003348800c0800209086790802c2834480072,
  0x35e680074c3e2600042080010d0d681c8034080fa99000354800c03030c000e05888000ca080312700f8348044080062305a52c829831d784003c08001990fcf0c8042837708008608006837d4cbc800c081413d0000d480a60800e4b0025f8811a080006b080032907b3e5003e080b413002d88807608881d10000e4826cce002400100822921000e7c802003497c000a34eae000260ae38c008e0aeee800367da87c0090023e5c00860570a000d208013af01b22c8012080047f01fec8800a0806b2d0034bc824e080129701862881740827d2d000080800c080362300ec3880760800a930020dc800608002f50054f0802acdf014008c3c916400960803c6501277880481228a8002808011e7001a58804408009a302deb080120800449026b6480dc8bf9bc015ebc48680118097c54f00001881e22f0a44008a08020ed0565308034229458001e080d03300099c8044,
  0x3414b400020800ed101cf488094080841300075080380800599018b20807e080337f00175c813008009fd0881dc8158080184d0012ec819c02862c028805e044001e560250002451ffd8000e03740c0016081553f001a40800e080194500b9d4801005d534002a082d3910002108044d68f0800ee08f93400d806015c0074039bd400a2080017502b8b0805a03720400120e4cc8005a0803871024824800a08000b30800295034ad1004a278d9400061e1bd00142027c0c01a66178600108080191504ab3082fa09680bf000014817ac904d80022263a24005a0b8230007e02de9400720785d000240819f7b000f488002062444001c7fe00c00066da400003ca69bd80012055164003c0802b55000f8480301becac0086047380001c0e7078000c08005ab01bb10801e08001af71bcbc8036,
  0x80062f17ad90825264d59c00ea080697100479881e0080014b019fa8806a256af40012080247f04d6a0801a080024b00d3e480040811f39000a5c80200805c0f0013548010080021d06f9b480540802e9d0019bc801e08000c508001b70224a100060800cbb00729c808c0a0bf2b00001480520800199080028d080ce9000c67f080001a080335f0103c480fa6666d80008080156b001d68801608134510004ec801e047d6000364365cc038c095b24002e0800b6500840080020801af300265c8034080085d003b64801289dff005161adf3c002a0804d33000330800805d2600030080010f010180800a04b5dc004a08e4343000068800a19296c00140804297000e148054080ca750001648078080ba1700182c808423689c00340805b9700a7dc802408007f7010ecc80060803199002c4080082d47f000300800cb500677082e202a59c00ca080124100124880b40800dff00195080720aa31e100000c80088e465c0010,
  0x16749c044a12433801e0425fe80012185cf4004401d80c001e080674501a5108024080220302df38800608002bd11ce84803c217a3c00760ac30800025c051c008408010850013f4805a7e9b9801de04d88c001413f39400840800b1500172c803a0800005337f9880620c9c65100000480e23ffc90018c08006b95e558881ca080023301c4a480220807877003b40800801c750001808003770111808094377f8800200c9358001e080290301289c8058622ecc018c125c4c0056083efef00008882b001a9e8002a0802527012a4480445e3c34001002b0bc00480800f4f003b4c8050080043f00431c80303d84c400c48b4814002c09a48c00060197b0001c0610c80014091850000c0808cdd000ae8803608003b92bfeac802203ce580078083f68b0004988056160e5c0042170c68009c,
  0xacca60000a38780400020930bc700003880766986c4005c080f8f90001dc800608004b100729880060836e8f000554802e0816c990000f0808004db10019608008291f9734801408001b10082f4807e0308e000040897ea10000a88072080067908008bd002f7d00540807d030026dc83c69e4f00004808008cb2190308062116f24002a08ff94100002880180800649ce7698801c080038b01cf5083a80806a7501ff2080203f6560003a039534008408048470115bc802c0800185010b5c808208001390202c8801a080566b000dac802ad7b000006608405fd00004480060800b65010f1880161600a400960800611249750801a08045af0003748022080021d0f0f4880140806d27003470806c083cbb10001b88004056d30006202494c0166080075503d2c081ce1509fc0026115be800183df3a8006408002e308007f7006061004ad5382c00280803533011c7c8084080448f03a32c8026080438d01fe88802e,
  0x42a3400100800595005304803c088964100002481be080026b1664088048250b6800340460e000060815f0b000bf48014080071301a194804e08000e301fc30810808008e13c47008328080003508002dd285ff1411c0800617021cb880ee08002233e235c806c0809095005d84801831670400cc086a3250000e48018545454002053370400181ca38400060801c8d07a81080420800529c5263c809474d354007ed9bd080288080042702a498802a0801ea102c85c801a045d30001c3a4cb8001a0841c4000601db78001804ac08002408003a9214120854a1bfeac001808032d1004d04802c0800a7b003e3c8012080026900fbe08034080006d080010f02c419000c01c4a00032028abc004e080554f0020608006081205b0001fc802a0800bb9488f00801809ce90001c080022d0bcce88048082b1050003a8802401e3c0005403b4780056080167500166c807008005db05348482f6,
  0x804c1b001fcc80167af4d8006e080cb9900023c804c08d44400960286f8002c080283f001f10800a080020b0103a480060800061062df08060080044f07dc108018080b40d0016e0801e08ac0c007808003fb1075148018080029338f544801208003ad004920806c080071f137268800c358d10007a6c2b84004c0cd0d401940214fc019208001f70be558838aa8fdf400341350b4001208039950334c880e008071d10017a881d40800119061610802a080e027002a7480be11b380002408011f50ee188802a080524301cc5c805021010c0012080a4270004608004123528001408001a30f4b70801c08018a70fff18804292f9ac0020035444002a0813a99000220821a0807d09000564804e357150001e0806c770089dc803c0b8dac006008003550f42fc805049b6a400127f38280042ae8c8401ba081b2170001e0800c367728007e0804c0f009ffc8050,
  0xaa100008a080016f23c99480380801807006ecc80049a620c001a0842a550004c08018b4553000460cc054000808004cd0045ec80a21312f0003090c3b0003c047f18001808106eb00117880baccf31c02ca091806d00002081800f2aa0025c0801633018ac8801e10b414000832bdec0034057ce400c884271c003017067401262e4728001c0a0440000c08003710142988018080be7f000498803e01ca5c006c08000fb07c51c801608001a5197058802a0828ea900095480200894c5d00001c805e08002938686688078080005908000830bdca90096080389900063c8074080d7d1000f44800a08245c50001508096080181d03666c802c7f41c40048080089f72833c810e08021f1004ba0863a0804253000fcc800801e914001e08a0c9f000020804e08102fd00033480ca0805b0f0128d0812e31943c001808245ff0000f480180c4024002e080100f001db88002,
  0xc71674008e080ce150018a8804a11d5cc00ca42b490039c0800509a82508827c08000d3d6fce0817a0805539001ca4803601e480000209a06c004e08f42000940800089080028304e7c9003210f144000401b7bc001808000c70800515018c0d0014083655d0007348052080035504ab5080260946d7100001c8018033f34001e2664b800120e473c00188bb8bc005aac4f5000180801471289be0801808004930209b0802a0bd764002408889bd00006480280801efd0a50b4812009bd83b00000c838aabe850049802634000080802e57001ff08042082d995000224800408011a73bcea4807a0800b9903e5d080720801a4d0038448006c079c0000c535eb800120800c9503c5b48028080009d02c2a4800208143230000d0800ab4ffe400740802f2901f864805e01ffc8005c08001e701fe408006080045501aaa4804e02d99800160801f3901629c800e0802e030278b08028,
  0x8024a104a268803022e4c80060086114b0001388018031008003608001852c1024804e080006508000fb10da61005a09fd44012e0800bdd1e36508030053ed0003a080e4170001ec800208013df035638801808059e900fad8802201ad0c001a0f8950002e92f34c005a08000830459c0803e0804859007e5c806a5229f001589f824003d008568030002a080540800af10055f880380836863000268805e08091c90027fc805a0949aeb000018803c096f60001207f38c004a0803d2d00065880a6029e8c004808001eb01e4a480561fbfa00124080016135aa98802c0380c0003a1ab50c001e08004817bf5d08164068f7800840861d77000140805e08001af0406a4801490100400120da0f8001008009fd0333488014089270002a080576d0032b4805e080058108c9a0809c08002a100cfa8805431458000120800935002cdc801a21e668002278779400c8,
  0x8029230015ec802a0ce7f800c697da0400d0082475500012c80969f9cf0030c08001cf00fe88801e080264b00ed6c8014083f48d0001048004350f64001402bfdc01020800419004e408016082c7710001bc805408005a7003b94803e080083f03241080d21ea0b40120080563900d894814a0800853003988804601d2ec000628dd6000240609780014038630000a08016b50949bc802602ba30006a0368c4000808004cd00548c8034382a7c000e08025b107db58811e38930400960531c000060800d2d12ef94803608003551e7db8801ea62984002c080079d0041d48034080048b0083f480a420dc8c049804dfe4003a08005e7911a6080380399d0008a0ca021f00000480640807e55000444803c080007108002ef092ebd008a083f613000078805410a6a000380803ff10444d0801608003d102c2d4803c08004b100357c802a331e48003c52e3000024,
  0x3e3dd00042103a24001603a920001e57cb4c001e578b0800bc5ffe10003408006a32b4538838013e658000408000fbd7f880826a080739300783c80660494a00056128f3c000a12cba000740804d650012388006080277f032cbc80901ec2e4000608156f5000a008076686f1c0084082de2f0000b4806e08dbe99000050801c08008511653a880cc1dd360007808007d30023d0806e08bebc00a6080004f085ff880ae18dbe4001408372610006bc800c085b0610002b480d2080b9510019a8808808018f510c9f88170adfc480072b4475c00fa0375c0004e7e390c012e08002ef0142b880520f5544000e08ab1b100005881a808111d30026b882185be1e80136083e02300009c800c08b22bb0000b4806e080413302b2c8801e23d50c0030b6afec0004080022304782c80960800bf5004f0880560356d40016080136705190080f2,
  0x676448006608ef0c00f602a95001aa080026910b124803a0832e390001088014051740004e0800fb3030d04800c6b715400109579cc000e0815907002ab0801c0bcfe800b408043cf00c5d0802a1998240042080040f02209880fc0342600162080cb9f004adc800e080040729f800800475e448004203111c004806686401b0149f7c01c21d400001640800fb515c7a8817808004a93acc988038819278001e077f9c004e080353b056b008004080062301186880020802e85005a5c80240801f75000ab480720804db301df48805a080cac3000f0483b40800bcfacd714801004b864000c08012bf003f848018087a0f5000024803602d3a8002c07bc8000c608000ef17d00480280804a5701fa0482002ea1dc00126182800040157800001a08060d900e59c809408000c102262c8014080096b2c9dbc8016080118d0064508014602b8800cc,
  0x81e58f00087881ba082ef3d0000b480440826dd900073480c00d654c007c080022300bbec8056,
]

theorem S0 : RSFrame.seg 52065390000000 52065390997256 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100001051410500545400450510550414415155550055544410514510500550414144110410005414514404515554515111111555554510555514555455454515101551554555154554551554515555554555514515555514514515415554545115515455454414550514555555514515514554555550454555555555451505545515414515555154514555114514555515555515554514554555515554554510515514555555554555555555555514555515555555555555555555554554555555555555555554555555551555555555555554555515555555554555555555555555555555555555555555515555555555555555554555555555555555555555555555555555555555555554555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065389991808 0x0 D0 7650 = true := by decide +kernel

theorem F : RSFrame.finOK 52065390000000 52065391000000 52065390997256 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100001051410500545400450510550414415155550055544410514510500550414144110410005414514404515554515111111555554510555514555455454515101551554555154554551554515555554555514515555514514515415554545115515455454414550514555555514515514554555550454555555555451505545515414515555154514555114514555515555515554514554555515554554510515514555555554555555555555514555515555555555555555555554554555555555555555554555555551555555555555554555515555555554555555555555555555555555555555555515555555555555555554555555555555555555555555555555555555555555554555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065390 * 1000000 ≤ n → n < 52065391 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065390000000 52065389991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065390 <= b) (hhi : b < 52065391) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065390 52065391 RSData.cov b hb hlo hhi
