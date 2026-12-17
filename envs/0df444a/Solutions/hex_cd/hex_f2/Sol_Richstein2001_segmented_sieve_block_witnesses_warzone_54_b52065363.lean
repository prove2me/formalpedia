-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065363
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:19.379183+00:00
-- url     : https://prove2.me/submissions/dfaf24b3-5d22-4872-8e85-8cd50aa1df92

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065363. Every even n in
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
  0x796c80020234088004893953800340800d016107d081700872f00226cf159c020a03c510009e08000e5010514807e08e1d630000388006080003d21ed04809608162c5000100804e545cbc005808010390e52cc804808250db00006c801e082742d000108801e081230b00042c80062754600006080047fb20e0c8038b9279c001c0801d7d0118a4802c0802f450017b480820800a8100d23080302fa03000da05a4e406068b6e100172608de40030063414000e1156f0001209c4dc0022025c0800ae224bd4005608000b51a3120800408022a300178880141a4170005e0a683c003c0807e47002e8c80260800af102585080521cad6c001a08038990137f8805402bcd0000c0805fe3001a08802e08005290edb348018189f9c006065eb5400120801d5d0125b880021e4c0400704fb0e400ec08e7fbf00002c94da,
  0x8037df0004f8808408018a703fb1080200501d0002808000c1080067f026101001a55e994001e7a05f000180800d03001de080160804e3502a66c808a08012df001320804808005bf0053d08018080032b05eaa080a40800b65004f48800603959c016e01b050014a09e6b400300aa9b40070b20fa400060838dcb0000f0805a04ac7c0072080046308887881d608459ad00004480d6033d2000480824be7000870803e0800233020e9480100dccd4006e0800fb50f2f98807008001c100949880b62ada240114080a5f7005134805e08246dd000d6881920999e7100000c8126b242c800200808e250032c880660800bdd01bd0480a008011e70038348008623edc00be443d60017c08000714418a880c0080685d000e188006080621d00f77c800a082123f0001f88042080227f049a1c8056080268100458880700809eb300a068805c08003a1038780830c085329900006880100803b2300bdd8802608004c702e8f4800a,
  0x8008bf271d448004087f88500015c808408226df0003fc8054080e02d003414801e054690001206c0240032080074f47cde880641b858000300637e0002a0800e21024594802608001a504a380812a08004bd698f7c809604170000021bd7bc000c08aaa130000a4801202ecc0004608012230a02e4805a0804a57001680803e7f42b402aa0800493750b108126afd13c00fe0245d8003408008db02f70080b4082aee30002e880a8085599d000288812208017330ec254801c082283b0013ec80540831fbd0007d480ec0808f7100026c800c5a980c00422dfa300036080096b03877c8042080069d008540802201ec3c00e408006f7004f748090080041b67509c800e080086904e6688028083c9a7000288806e025d5c006008009f539c6ac816208010a34fbba8834008002f90076988020080179b10e868800a0c291c005a82194000600e6580014c0da54802bc080049d0301b0806c,
  0x801a89110004801e08001d387b2e080140810b9b00465880640800565003810803237a2b400122c7268004e08bbc0f000064803008018a700120480ae080dda1001b5080ba97288c002a08090af0067e8812604621402d60872c41000050814e0984e4003c080006708000b302a2f500720805a29001d588038089f2110000888072afc82c001001ec54002408000c70800115023605001410430c007808000890800745029415005e21841801ca419144010008124690000e4805a080044922dc40803c0835a95000798801805fe9800080802897021fe8800408bc80005402b1b800380811a4d000ea880880800abd0701e8801237cee4000208004ff007d5080660a15ac00fa7ad7b00002049b7c0040136194000e1abaf0000c087e82f00008880407d7f48000e080112d014b3481000800f5300216c803c080241706d53c802a080018d01833081340a7e7801a4210e20016e,
  0x8002c504e0f4801e383548000c875c300084250318004202230c002460254c006a08178af0023288008067ca8000408030cb0020708038080004f080021d08a6e1005250f94c0122042ab801301abdb800680ae418036cbff89002f42cffd800820800af100ce04804a080078d0044b0802201e984004287dd280012088b0a30000848008035e6c00280805e39000f3c802a030c900008080094929f18080400812fa3001500804412710800600802987000f3880541ac35000421ff4d400a6224c40003252436c00c408997c002a0801391017d00801e066ce4000613d358003c025740002436aae80060080d09900016887083247680066080130d0138b4800608000c5033ff08020080055d01a4508018931a60003005c68000060800bcf1a50dc801808000bf0152bc80108c9e8c0024,
  0x5387c00d20d679002e60800ed1054edc808a0800f0b000ff08062084d9cf0001b4800608002c504e9208004080acab0004688024080020b00c630801a080d7bd00015480360800083080028d01ae7100400ce910002cc445b8002a0d778c00280800b15016344802410b594005c29161c000a08001b71444e080ce058b0400720802ce3000620806006e2a000be080078b002a9c802404d94c01da02c898041c08000bf043670827a203ae4000608004cd02a990800808000ad06f8e08096791a740010081ec9b001074803208001b1021830805409cb6970000088022080210d0824dc8008080a4b900053c801e0468e8000c0804bb300db20801cc22f680030298098002c080629b00e110801c0801537003b88805004ab780018081c7ef0005988082636a5c000608380ad000258800c08000df02d0c0804e040704000882b08c00066a8068005a02f4ac0018,
  0x34aa78001e7f080c022208881e1000108832a08526fd000174808a03a290005a080de3b000114803e08000c708002ef012381003cb72ee8004ec8482c00580802581110724800e080050b01d26080063c044c001c0d53fc007a18869800661880cc00120800815019208800a080277700524480440800269048854803608002390d0310804e5363bc005801bbf4000608008f50060a880ba080041b03c47480e6080595d0057f8819208a724003a080007fd3f2c0c13a08001a3080032b00d895008a084bf9d00030880240e92d0012608082cf002e9c801e505b080030080ae590087288004080004308000ef06df810006036c54008075ba7c00960805689000ce882a008016f90d4648809ab6060400300800a8b03c4bc807806f8ac00060811d0d0002b880060822aed0005ac808a0800805150948800802c2b800469bd444006c392d54001803b094001208000df28aeb0806e,
  0x800821c7d334802408003a105a56480480841291000174802a08083d70002888116080043f03286480ca2bcf080014080035b1a34d0802402244800400801d7d0055f8813402f32001d223d5c400b6086828d00005081120800c11007ee480620804ab1002a98813608009ef598dc4820602acb00012294fbc002a0807c8b0113c8804e32147c000408010930011dc801e291108002a08001af0eee9c800808062dd00076480107658c400360801ee3093168801a0801a1703464c8040080094d08a24c806c0800d1301e0b480a40800259080037101c5c50018080610f014f2481d20800685015c0084be0806fd700041c80040801c130103a480021013f8003a46d1e400060800151337c38800c08163990001e08086044e3400125727b000784f43c00138022eb000fa0b240400740897ce70000dc801e0800dab002dc8800a03f444006608006550dab688008294208004808b384f0000388010,
  0x154164004a5a62000028080e4310011108002080283101d00c8028ad3724005a080116f02e75880cc08000bf1a5e30804a08000a301cdec81ec0804d650245bc801c02247c000c08001b100c78c800605fa78001e0896ac003041c55c00428d55080030169008001408001f30bdfe0802808004e1072630807e080006b08001cd03c0fd01380800be100155480b4081ccc004a08021fb0014d880360805c470037e4800a4fe91800480800139038bf880660806899000dec801e08012293413708038080661d00086080420803161000f3480040805491012bdc80425bdc10001a08ca1ad00001481f602e410009c4fa5f800322835dc0360080195b17c36c80a20801a870af1f0803c130918012a0daff400020397c0004c3299e8000802de78007e0803c010010ac819e1af8a0005e0e7f840008bcfe6c000a080051521390080480881cd90000908066,
  0x583ecc008c12899c00dc0807e61002844801a088850000a083af67000324800608005b31cbab080846e1b88000208764c004008196970002f480b4080a56d0028a4820c561c640382091e6000260809793000494800a08003d1121a4080060801253021d8c8018080027708004c1016c8d00c808000c5078a4c8010191214003802cb3c0036089048008a256864000c1ebef4003a08245d5000798805652e40c004208001b1021128801008007cf018498801808001fd0857b8802c080055d58478080480803aeb016b70802846cda000d20e354400181ebe2c00b00806b87005a64805e2ea3d0009c81cc4805c0027fb8015c5a3ac00070080263f066d208002ab5704005a025498003c0ff790000407c5480006080016f0117548056080c9970001908054080364d014218802e08104290010a4801e080039707f170800e08061130008448040,
  0x80008b08cb98800c08059ed000390805608a142900008c800c53dafc00100a3434000caaa6540032c3edd0001603ce34001e01d0e80038082828000a0801e0703164480200802273003c8c80400800fb513fe9c806814d2fc01ae0dd118004a16b79c00700b8fbc008a0504f0002a04146c00720809a4b0010c8802c08021dd0076a0802401d2e800828bfb9c014a34a70001800804aed000c0080026b602c0024092e4cb0000148078082f2130009ec80400803b8104a0348012082218f000c60801a02cfd400420216f800283cca9800140801b2300469080280806e890002a082060802b330023fc837208002cf02aaf080108c50500002081c8c000cb27af4001008004bd080060d006a2d00a20801de1002910801a08003c7026884806605f4b0005e02fcf400322303900042db44e400dc08001fd0131dc8030,
  0x8002f9009a5c81e8059d1c01060857781000108801201e99c004e08001b103a5a880d427434000700801085050760800695ad5c00320800cb902d8f08006af91bc00120808e7f000ec080420801aab03e464802e08022210a9fe08024094ea800540800be100e730800e01b164006402625c01be0802f0b00211081960804855003444811c5eef740178036bdc00b408003d747762480c802cf2400ca3b865000380fbfc000403e9c40002a080215f03e7cc80560802ce100064081a40800f4d106dc8801608036530514ec8012080096b001d88800203ae3400100800bfb002424803208668710001a080f401c2a8003212ac5400ba0800829263d2080460801fd30a4fdc80180a4214009c0802851024a5c801e0802e25015c3080b4148a8800e6080079f1e581c816825434400a208015910577d8800a0800ce5021a5c804e0f916800560463f401a2,
  0x39c95400f80a2a9401444540dc001e01e448000656746c0040c29c0400300800e0920121c81140c585c000e0805ebb0007e8801661b15c00545967b400140801025268c6c802a39b9f80022082b81f0000e480360800f0d0051a880740803209008420805a043ec4004608004639970e08404283a7801660800b5d0013748032073bb8001c080366d00a950800e0800dcd00f97c80060e8408003c0801723001790806a03efc4002408004e1ae0d44801e080016708002d702e249002a0bde1c001a08055270028708010570510009608009ad0c68dc809e08000e93d7b48803c1cfc9002285844a000ea08013d5001564806019c93c004091de5c00200b767400160800c3101ff208024080056500e23880d8375d38000e08058c7007d5c823208020290054d8802c14af10021a08714400620800985011468804074b7b8008a,
  0x100002b25d754800c08a90d900005480384b1504007008014cb003d5c803e01d1e000040477a80050080f5fb0012c8805211036400082c7014002a24fa9000760800a97182c0480020800d0f01d7408070080025710a8e08044207218012c08038c500280080760800623004af480862e7758001208005ab007364803a08006c50085b0801e082ebd90001bc805039b414003608370b1000418812a0279fc058a1798400018606eb0000c08010c90051288022080085f00327c809207a8d00006081374d0002e4811208072cb00072080080a367eb000010802a243ee4004608000bf08000fb02ac3100142071d800040804fa90009c080180801273006ed08030113910000c080004f08000530f508900261750ac014808013eb0016d4808c0932cc00781b7eec0090276d54047208002e306d47081d60815e1b00094c8018080042d033b84801e7617f8001008b3f80066,
  0x210c3c00300804511000414801408770210000a4801008345bf00033c803275f27800100800259a47c48803c02a0300054125b0800240801d3910716080120709ec000c08001a538744480200800409004994801e0d9f78000a059e44005c620794000408009491d64e4806602a558000c080014b01b630801e09a610500000c808a0802ccf003a2080120800be10014c4803c02d86400cc0802a730c91a4804e085baab0000f08012081666d00011480720fda880042b59fa4007208370db0000608048080058f847050803008011ef05d87080bc08043e700066880160800e7d700e84801e0360300008080023b0800419024e010078093cb0000a088889b00012c8018083e5ff00036c81ac21209c00484deabc0012080058101814080348f74f80024080030501f3b0801874ffa00024080010706c13880620800985072d64810008001c10e754c804e2220d8026c08054eb0020e0838e,
  0xb019a8001808054e9000f18805408005fb1f1070804409702ed000028801c08b4e210000308032081e17b001a3c8006080069d05f7a08046080016104f02c8030062874007a080007f08002d709514106580d3b90013a1629c4005208016e1009468801a16c81c0012199120004c08077710095e8803c0805f110009f0801a08025e1081c7c80040801d7106414c8044029fb4002e0ac770002408031b101f8a8800603ca8c00140800443008c3c807c08076c002c1065a400548d1c3c00946b3d84000c08003971aef7480063e2530007a2df1f40036080bd710025f080640819f4f00196880180802c570563e880b60802ac5000b548016105b40015e02279c01ce0b4625b00000881aa2a6944030637abe8003c0812eb1001210804e4dee04001c08007c9b550cc802a1edf0800300801813002058802621c83c00400744cc007e08052930024c08066,
  0x30d4002c4080089b0ca138800402fd30003e07a2b4000421a68c001407d37400100261e40104082e5c007c080232706ff0c801e08044650056e8800c04641000020808d9b000e14804613ed80002008004c77539408120080a5fb005e00805a2128dc004e080048100979080120808cad00418480520817fdd0019c88030219e88002a08167d70003fc800c0800bb703a98c80b4080351d04eb0480600b95d40032aeb030008812b580009008ed8e7000060802408005bf0094f88062081af4002e098dc4b00001886f8cbd3c8006408074390008408014080194501dc98803008004ff1a9f78804605562c00c6080025906af20808c01c80800100800b1bc0850880680801a69008f68802e4c788c000e087234700002080040800029423cd88048080098900d968807808002810742f880081d8318002889aa3800080800a85005f78803c06ac700004,
  0x9277800f8080038f01445881a49be430006a3758dc016807c6bc0002080078b483938804049fc38005449e240001808003df03f870801a03833c002a08050ef000c58802208008ad050c4c801e08005650030d8802c08032e9049cd080360bd3340010081b11f000f6c80140473a400162000005b8c53081d4032388003e080080500268480300280540244083490d00008480a2080102b0142808018080017f08004cf01d731009208002a50bb97c80de326a50013e08015971f9f648126080062b005908805408013193185008028408390002c08014751dcff880d8080071f00ec9880780800d4f0263d880040800463061a708044c6bd580028080004f08000ef033e2900840800293033b1080260813f6100053c800a08002bd160e908012080050307ad0c800e0801c8100b2d0808e029994000e08010870045b8804c080075500306080f0080006d04ae808074086f39b000028811808012d10084a880b4020d000320,
  0x8401e300020c8016080085900acf880320800409007544802a08055e70331c0802408002870e22c8807c751680000208000b5080018d113c15005e080084100dbc0802408040bd001c088024059970002c080ed790028e8800608004a36d5efc8028085cab300003c8014080027708005e700b8c5003495a474005a080446f002928801e30000034dc4548062080f1b7000e388018955e58005808031c700424880d2080032b00a314862a080026b03e3a0805c0fd018001609e6c6500000c800604b2d00032b8eafc0012368f38002808000ad02bc38800e08b4b1b00001c80460802b130124b082400811861000210802c037aa800240803b2d06dc70801e200e84002a08044bf0373c0808acc1354000c1466bc000a11fd00003091f620003208003b31b7ad480baae89f800f044fac803b208051710030fc80a218000070800043412a414014502ad80012ca95a40022035eb0001808006a1002280809c,
  0x80069d014c4c804e127f5000320c0cec0022080403f0059b8801803e3b80072064404000c097e6f300000c808a649158000605d29400d80806ddb017ed4800e1ce8b00004027e58004408001a5018e20807c0800eb90742c8806e12274c01ea10ae68003c08001b13c2640801408015370839a8800608023950ecdc4800ccf53ec000a026b20006c4131d8001e080002908000836d0ac50068081cf0100133c803c080005908002e709443d01180801541055be481b60813381002cb8804e080d1c300198c82dc02828401140810a750018fc80200802c4100ad84802ab148f80096080052900922480120ad2280016080d661002d24804e0ed6c0002a08003a159a534803e0a16b0003c08105d9000a4880180820cd7000bd8803c11bdb0009a03801c003e2d8ea00036080172703ce0c804c08004ff2521a481b212a988002228d49c00960801549021d388092,
  0x3944400060802ce30643b0800e2cd6bc002e0803e230007388212081b7d900013c803c0846ccf000044802e08282f70009608008059390000a080170f0012cc8014987b540034080788b002bd486480d80fc0150ca0e0c006c64982400080800a7f016bac802208f670003208001b70a664c800408085a300084c800e08001df00aee8800c136c10002408125c9000d4880040604e000900801337238800803e0842a550000dc80468617f8002608897c001808001390128d4802801a1b4003e14cd70003609adb40072080bcd5000220800c31f88800f6086daef0000dc802a03312800f6630d7c012c08bab110000a480f029ccec04f822897c003a194e80000c355cc80066080015d01dd2480026e2c48001808001c101be78807e0fe744001c082f5eb0000fc803c080c3ef00087c802a0819cc90005b8804205c2ec000c,
  0xb83d0004616f38c0026352448000c0f71c0007204330c007e260f200028256c5000080801591109e8080160208140084051684015607722006aa08175db00080c801e078050003a08002c500621c80060803f910020708006026304005c1078ac002408161470006ac8022080015b080019901dac1008c08019ed194c7880300800e8f20c6c881180800233020f58800808000892821a8801808003b9024988800c080e3390001c08010080247f013ce0801e0800a63008bec800c0abe7b700000c802608001af027880802a0800595042f4480460871fab00012080141ff17800285f66b800500806e9f0042f880580801933002148815208006f70d89a481cc82afac0450043344003012d824015808004091ea78c80360878e3900008080160814cfb00012c80120804bd901c7d0802c081458001c086c2a10001e08020080348b001ee0806c089ac9d0000288048034448002e,
  0x8000e9080035b00fd8100067623cc001e12e86801440efe50013a5b439c00300800b933ec54c802801d664001e0801b7f01c11080180800c6d02dc608030060840003e080986f00320c80240803f0b003df4808a083389500021880360800f1702f8cc806608001c104055080040803a2b000768801808001330800161070ba9003008055f30007f880480800083045d98800647cbd400a208018d7070968800c38d720004e0803857004704800e0e3128068e0800a7f12462c8030080008908001611b15fd005c0b821400104f9b540024082748b00078c805008009f77f66548040020acc00500800e21000fa48048c12eec0046c8b590004e0856fe7000084800e3f0568001c0800a97011d00803c080071f0430f88012081fd87000144801a09ba3bb0000108018100005917f800801008016c3020520803c122b08001a080457700062c80900be3fa7000004802e0800f59191388806c08001eb08005fb00dfe1005a08004a3006abc803e,
  0x145ca4001208015b5095e988054080474b03bcd0802c0801039000f3880340870f0017a080013d08001f70d29e501a40800b23003024802c080606b00032c801cc52d1c001808bfbc3000024800808031ff0574e48034039da4001a08003fb06326880d008010af02ae2880f20804db1002b34804613297801980800bf501882880aa080136d00184480a248b6b0004e0855baf00007c802e082ecc90005b880680803c0101158880240800949036020807e08023a70fe36c8162080048b003fe081ea080080f1a2a048152259b38002408033d3004ee0808201fa4c003e08011a7037fa0800408006171375388018080028700b3e8803c0800a673d94d0801e0807d53003b04801a0800e71009a4080300916e3d00002081503715c0000c08064ab00822880900800ad901275880a0080051b004ff8801208006a1115bcc800c08000c5080035f045745001e2cddb0000655cecc00660801a1701d20880b6ca7a5c05040800959d59154800c3c9b140076,
  0x6881002ec7d3598004408133bb0000d08010080089f001f50801a3edd3400947e03cc003c08002ef00cc6c802a1000035974898817c080025902fd50835408024170010d880280803d9d02b2a8800617af240006080016100e7c080240800871025b488018085ab750000a8805608108eb0000dc801c082427b000c5481220801d5300086080063f8b340018019c040042081281500026082082c1210003838bee0001608029e3001314806c0805a01000744808608007518fdb5081723c3864001e082cf930000908068603ee000047eab4800607fcc38002a0805c0500936c804e080041b0a50a8807a081870700010480e8083158f00008480560c6f28039008049e500bf68801c081576d0002a0802c083426b0001d8800a022824006e08059b10014388048c5435800240800a990044c0808a084046300019c809608005ab006200807c080038f1cae68817008019b5001798800a5b2444000c,
  0x80011501cfc0805e45d434017a08038050094b081e03d875003e408018df1586b8800c080064d175a70805a083f57b00003c802a080fd7b000378803e0f1cf4001e080027700ebd0801808225bb000080800608005cf0ce22480129f77b000660bb31c004e080bd4f000e78808a0800829153ed4800a08007d3005640803e157e34001c08008dd073adc806e0806b8900451080cc0813b6d00107880d2089c04900002c80f4d3970400320803aa9005a8880100e854800240297c0000e08012c13fe72c80a60800bb70f9588803221ed64002a85e1a0001c0864123000078804a04eae401960c2e980080088ee7d0000588312b1043c011808007ed002604800802afdc00068a71080022084439300009c81040800f29005584804ca3044c000c0801f39001914801208001af503178801801abc8001404c6c000600800ffb16d1808022080042d009c6c806e1330600078,
  0x2dc4c00070146ee000720810df5000eac80ae8e13a002eaba394400780800617007cfc802208000c19f4de8800c25290000120ceb5c003e08198fd00022080ae0292b4009a080078b0090f0802a318f5400080800a9908c68480100602f4004a080145901f808801c0802e5709c18080480a2630008a0803841022a4c80b616eaf0003c0866ee700005882fa15c7fc003a0801433020130805a26153400060800cb30e6850801e08ba340018041ed400060806803011f88800c08002c547acc08018023b500006080e75300099c800208000a70ccd0080340800371013f9880605bbdc80278087728008208011a100497480ce49b4b800661348cc00300809da90011ec804208021c1009d88809a080721901d67c80a2028320002c0255980010076458008a81f48c0066080003d080057705476900a208033ad00579c80026af2800060,
  0x803517003a948028080096b4bcf9c80ce0fa4080024080052f005960804608005c90fc95480c601f908005c1ba4900054175bf8003c13fb1000780800af302150080a80800be1001970803a08074a70084e4802031bfec003a740dd80030ae7788001e0a382400180805d19019a4c804e77e7a00008026dd00024cca6b8016c0801f9100a8f080681fcae005b00831f390000c0803c080e7e9001d2880420803001001f448056080067906704880040879f0004208198e500227480360807b71003060804408b7d80058080332b0065b880b40800ce5002580809038a2a00032034fac007809986c00060faa00001630d4ac004e080003b17a0488008354ed8004203e4d4001e08056ad004738801e036f94003003d18c003c01b67400c60800ed10012e883ba080076102fd44804c08011c30218f4803008004bd0361bc800e,
  0x84de3d00022080ea0800fd301227480100800dcd36e7e48096115d4000066250bc0038087cff7000064805202442003da080037704fcdc82700816735000364800a081ed970004688078780b58001408030a3017fe0800a0824ecf000d4480200817b930022cc801c3cd7340026080214f037e88805a04ccac001616b2b8000c9f00300044156538002edb1644002a08019cf0a3458802a0802969009144800c080080505fcc4807808000b50800125016ac500600b5dc400180215640036950ca0003e081a82b001b44804609193800300811c03001e18803275ba4c0004a71bf4001236fdf80072080433701806c80620a9300003408038d7049d58802405edd00018054960007408686a10000288030080b6a50006f88010080003d081be880a401f79000642e3ba801f8080768500334883b661526c001e0801237002dd08058081215d0005a08026,
  0x80354100576c8066080ced70014d080021dbb34010802167c0042080634301b098803047912800100801d69119208801429e250004c080003508004cf06efb9001811524800fc08008db02cb50803c084752d000438801408000df09f5b080220800d4f0adc94803608005d536b9a0803c0818653000d0880540abfc000060800ceb307f748150080006d7b93fc815089718c005a02d3c0001818c510018e0c8e3c0048037c3c03a0080b1070010d480264a3288007819f6b800700804a810198d8802a08008f900f51c801a539800005a6a3cf4000c0800f47001204807e2167a8002a0811bc7000bcc802a080122b2c3650801e08006f10050a48006054d18004c0801a21006ff0807e08640c00200802c81026fec804c56c3dc002a09382800680806be100b82880220800fa30172d4803c047c1c00020804c330003e8801e093f1c00dc15f3240152,
  0x800821034218800c02cd30000c08002517993c880482c911800620801b41000fec80580800fb300b784806202a290001674f4b4004a01e8b0007608001df01d724801a08002b3220cd080180d26200096560b7c006ca3125400708a531c004408004a368e17484240801d7100b9648036080008b04ed8080300c5820005a912c3c0014542e24000a0e61f0002a54753c009e04a4e000de0800607004a44807c6f8a0c003e088f06f00005080f40547f8007e0811f3300092480c808004bd0061e4801e0409c0009008007eb0027a0801c1b0078005c080015100d27080060804787003214800a1e195000080802c23000b8080820800ddb0010bc80ae0809d61001020805a0800e8f006b3480200801d6300145c811450c684054008277eb0002b48054083cb9300004c801606b850000c1729980002047e9c0004080102b006d2c8048,
  0xf88d8008220378401441868f400ec08000e3012e3c809c080094f003b24800a700968003608002bd08002e700f8f5000e7c322000160802ba908163c8014080026b08005150098bd003008017cb0034cc80609bed3c001e7494d0009c08021b500719881a41231d0014e0804c6100287480364261c8000c080006708001b10ebd71000ecede2c001c02c2740006130b3000140523b8004c08002ef03951082040800ec300f348813e080392902ae9480060611a00026093604000c06aab4004602829000600808077000e10810e08001cf09180c828408009ef0023548046080007108001f311cd01002c08002e300dfd8803408040a300924080300802e2d00a920800e02128400101f344c00a40800a1f006754806c78b7ac012c032b7c011a0bb2c8022608000830212c480c008004690058bc8006080ea6d0001e0805408003134fcc08805a08d10f500002480c2076b4001cc,
  0x19144c0006080733d000398802a6b1f64001e0527f800820801a87003b7c801a08024dd002ed08054131cc800420846bfd00022480100a0496700000c80560cbea80064082705900087080720880a9500017480080839ceb00007480829305b800082457e800aecbb364001e03d0d000be0b42dc02840801b65006ca4827a6e19d8010a08011d10021ec805e1fb4c8003808002f5061f28800608020ab0251bc80722e0648002a46990c005808003c7005bbc807e08006f700a3088042080003d080011b0438b5003c170e4401a6080cf5f0070c08012080063d74df4c809a033ee8006e040ebc0076081397b000a20812089a8a0007a0800bc301fc1c804208029e900054880dc1a8f50043208010c9002c64800608002cf080065b00b9410002080e7df00286480a2080173304f648801c08002a54ccd40804a0800301030c7c8018083cd8d0000c480180804d5900217c806408045050137dc80b6,
  0xcdeaf400584bfc5400f20458f00054027d28012c07ceb000360801a17000efc80a0cae3cc001a04fcf00028080032b065d008024083b3f9000048805408000e3012030803c08024f701de68802c080d39300464080120923ec9000014802201996800120803eb90346bc811a080637f0109808350080258d009b208322c645cc004e0369000006080673100df8c800e08004c7032038800c75df400090089e47d000020800a080d26100024c8054080bae3001e84801a1c7cf000a20a5b2c005208002f505bc68802408021dd010080802a080e5a3001dc48110080012554560c8060080263b0083d4800a080179502e45880b4086b2cd00003080500809d97001fd08066235fdc0030082402f0002cc80160817153000618800202216c00240199dc00460800a7b0021008200387700019c080564d00307883000801fe1001ba881021ce654007e03fe88002c7637900006,
  0x93ea51000020806408db1c1000018819408133c7001b5081daad0a4c002a227ac8005808003fd0061388048085c687000108801a01bcc4006c08009eb0c280c800c0800a3d012afc801c08019cf0b5524800c08002b3740e8c802a43bc60005a0803f8b01c17c80480802ea5000aec800e080002b08003ad1519c10022109824009c080089b36d7f48072080055d07e7e0804402a14802ee83755c012c354724026208019a3001c208030081c187000300807e080082708dec4801a080025f045a108064b42f58016a18f45400640462fc00060800d810158a0803802123000065bed8400040461dc000608003351d2770802008009e300755080160805aa900123c800808029bf00389c80240800e57004474807e0802947051cd080fa08011fb00876c824e080015b018580814a13d74400764a550001200808dcb001a40801408001bb0478d880040802afb086430802402aa08002602af34009c,
  0x3c7e500054c66f68000c0821649000cd0802808000c5715d4080440800a39017a3880ae02da1c003c0803fe90005e4800a028d1000ce0809fc100a3c48036764798003a0800d03010a04809e554c38007008011ab02e158808c04e8e0001608016bd010e0c8012143250000208004270127f48016080008b02fbe0800e14f2fc00dc068124046208393790006188008080f72d0001e8803c0ac900000602387c009a460ec000020803b5f01924480180811c3f003c7c803a0800185080079d00a96900560800c770073ac80184a942c007e080565f0119c080d80802dc5016150801c0816fd90002e880080802821025aa8800401b240004e062d6c0014024b14007008027a70006b48032082d5e7000778809415a5f0002402c418002017ad18002a08001af07254480be0804a7d0006d880fc48e940008008013c300c5c0806020f600029408d5b4d000038809c,
  0xc6b94c004a9b7550026408008db0c6548801c0ce97000420b2b0c00180801aad000cb4800e567ee0005808003fd2dd2f0801808000a3080014b43158100aa080006708000952cccbd00b437052c009c051cac0256082a66500006082b84363b000680938c410000208016080125f3d9e2480140bb51c0052080c8930004c8801408005cb006880803408a918001e204534006e08045af00170080400801bbf00918081ee08007cf005d1c805815c1ec0018382f8c003208074e701916080880800139040650805002b1b0007270908400ae0e5870001808154d30001c0801c468228003008053150079f88032087e7d300001c800630f928001208003290160c4802a09086e900004080f41ba0c8021204c9c4011808329b7000054809608012290014b881746d9e300008080b3a50003e080040800d21007b7880120d1664003e03030800c60800af300422c80ae,
  0x9933003803c16d000406e9eb002f406925800a41e90a0001c080089f078b88803c0881fe3000030804e0800c417a5fbc80120f3f3000060816bb90007ec80240807277000294804408040250016f4802a080003b22dbc0800a08017231962fc804828a7cc005a07b3d8001a1bedd4007e01b928007209dd84002e0380280018022488008608018b31d20dc80c608009ad02413081380846f9300004084f281b534002808011e749e81c806608008ad001a4080bc084f6bd000088800a32e1c400021ed9d0001c0802e0102b3c880b0064d0800a608000950845948012082de7d0000a880181daaf800746e7f7000106bbad000c6091d03d000024804208007cd144ae080380812e6b0027d0804c08075070017e880fc0800d2b0118208038091bf7b00001080060405a400460808c27000858800e1398ac00c402dfe4003c0473ac003c,
  0xd7808003c51849000060800083089f1c800e0802e2d00ab38804c0800065023550805008170ef000af0805808026c30172e0810a343c3c01c80b534c002832c79c002008d2d1500001c801c02ac2400305e37f400140c45740028080187d0320948024a9eb1c001e2991d8000608b2cc001208024190762d880023316ac01f2b81680002e088cab3000084801e0253f8004e08009e33df434806004cb2400240834dad000204826608015b5004c4880f608020650187b480cc080042d080044f00d5150018b9227c00a8080006d080045d03a46d000a2608e0002a0806e89016644805660d360001e86c444000408002770c93548006080926b000390804208002dd00f63c807e080042703a2f0803006a17000060800c1100b97c801a7954f0000408006110030d8808a44f694000c080018508003e500a195003c0800eb94d73cc8012080002f0800089147ae10042080071f2042c48006,
  0x80051101728880b408002411cfa80828c0871e13000078809808009f7001d988058022a88005a080007f02dce48066081772b0006d880080800595002b4880221290840050959404004c084d55700030c80f2053108013208003a908006a3003fc5008208045ef0029108056056fe400f4080edf1005ebc80060800d79050970804e0800c61016f7480086ddddc002a080283107753080281db2c0001ea49de4004e0800035cfd57880500490e8003c416db0002208003710c0174804e08001eb05fbb0806c021a98004a080ab010001dc81140800083080028305ad35007008009f524b55c801253a8b80018223c980030080bfe100505880120808a1900029480660ae61800120800e170a6a0480bc085126f00002c80060802e5b05959080280800cb30052e08054037d88014c08000f116b160819e08019990040dc80ba03827002fa0802a4f006efc8010083a7470001d480360254d0003e25c4740046,
  0x8016f900233080a02cf430001a0eb2bc047e0810ca30023a083b0080059f00d940801808280150000708022080429700107480ce080005377ef10807c0803b5f0055f8808008000df141478800c080064d01d7a080300251c00030cc4d2000101409400018210f90005a0803b8102985c802a4cbbe8000205ba140052080127d004e6080366c80c400060682f800da08060e9018af4800c01decc001cd56f84002a08008f900f7b0803c081a7fd001f38809c08003fb0100e080180800685005a90800e080649f003cec833a0800eb1002220809e0818dcd0010fc83362687380058104d7800081729d8009a074a3c004a09f17000460c0ce4009001aebc006005c1b4004804491c000c08155f500234c809c08000e90e30f48014025c1c00283ef2a4000e0800a1301cdb080062c89b4007c080001f319d64800608047dd000600808c,
  0x86789d000028813073951802cc085779d000190828273db3c000c384c04002e08000fb08001910cd8490050081db210001188022080afd500672c8018033f3c00904c3e5400080286f400300e62ac000408001610528848006060d80001802865000480342c0002c080076d002438813008827800aa0801d7b083fb4800a080080f0086a0802060f1a000a808002b327527080a603e514019e096dedb000018803e0802da9000ea480fa17dac8043e080024143c7f4804e213600002008005e7005b40800c08073ab000a48801c026f70002c08bf78007e08012fd0011bc8036064df000d010d190003232f56c00245b8e140006080c1cd005e1880b23bf544001e48f1c800083cc5f8001c080065300bc1080020800edb0379c4800c08038c902a4ac80280808c390133a4803008005d100837c800e34f1d80024080c56f0001408018,
  0x34005000240807b190007f88080080059900770880b40717e000ca08006111fac34813e08072f5000390823601a03c00a60800e4b1162c880ea04b6b40014066c140064977c1c000e032b58008e0800167034b84800c0800df32012ac80200800529003e14801c08329890000cc800c0775d40008196184002a08155570000b080ba080686b00071c803408008e90134f48062080cf07004e70802a045c5c004e0800a850e6780801c44bc3804827e01c40106080063d0bd7c880680805083024f08806a080160f161664806e03398801081abe08000a0813e6d002d0c801e08022630048d8806608024df0189fc80140556f4009406441c0086067c70001614a1ec000e020d680040080f7730011b88026081dda1000154801608012530017d08050080026b9ba2b0808204aa54003e0800b290255b0803a33daac0008080307100b194800a080265900061880c8,
  0x822ab7000204801e086defd000048800c083620b000060800e22f07c0004080060d1a12dc801a08003590159588070d922b80050080146b003368803408014590d40a0800208016b50470b480640804c7f0073d4802c080031db6480c811208004092a30d8803e02ad1c000a6ff288001a01f84c011808000e90cf60c801e08001c901a65880021e2d7c00061b46e8007c21726000424267d4005a01aef800066e469c009c08008ef01d04c806604354804ac29648000160807e9b012f0c805c08019b5004a6c802a2aa5b8007e0350fc012408019b1000c54801e0815cd700247880d20801aab02a87c80140cc3a41000004800c081fc970002cc802e08027170048a8800e6e5d54004c67d964004a3a42400054080015d040f7880a6075e64005408002b319acac80ec080c8db00041c8024694a2400be4bfe8800f20800a7b43ec14805208011d10037808078,
  0xa146100148680460004208bbf6f00006c86c60351900002646aec002e080b165000870802c7f70c80004c15d50002a055e9c008c0802c870065a4802a080018552aa70800c021358004c08004c10d34a0805c13c618008a023924000c080cee3000d6c803009565c500001480040800b2d005d5480240800097080018d030b4d003e0806b41000290800c050f98005a0803a130009a480a8dbea04000620af380016080018502b584800e17c2a000240801e71004f8880b2087d2f90000fc800606a3680008222118007e06947c000c12ce9c001608bdcdd0000188030080163d00caf8805c08027c5001ac08070080035f1274a080742b2d48006c0c7be00018080130d191a10808a0804a8700a6cc8022ba76980104696c100088080003506810081b808bd7f100005081c20806f1f0003ac83c00800061064fdc804e08010f10e513080040800b9b01f818805a,
  0x3f1120000604a02c000408083dd001e0c804408002831ebf2c803a0209d0001e08026f500072c802c08353c000605f570006a0800a810031d48006080283d0008708002080033b00a624806c113014003a080bc33001800800c15d8a80030050328001e7bd8fc000c0800acf015c0c803c08000c1026afc807a08dff8002e080913300216c8014080015b0d5adc808208005ad053f40800e0b607400781b091c03a0081157f0004ec857808008510cc4ac802a0800c41036710804c031368000608025f7001c2c801a08ce737000028801801b178000a080015b00e874801204593000ceb0a5ec00160d9f08000e08005ad1d44fc80180f35cc000c0862f4000a0806f7d0013b0803608003b3083514800e122c1800c40811eed0007208032865654000a02ebd800121752cc0042080011503120080b608000c10cdc6c80406c25ec0032,
  0x2fc0a4000a080022d0f1bf08020542270000c082ae890004488052086579b000054801e080014bdb6228804a03ab64004037f59c00f8603c7c001608035b700f3d8801e7b85d400bc082528b000424803a3983a000180591900084068c880032245f8c000a08000a3019950807808000110dc80080a80803821003db0818e090b8c01740fad14003a0809e87000258806224e20c010035e25400120800097080009d0396910056080b4e5003dfc806a0800925c7377082a808001cdc73d8081a2d3c53c00300800095d86594800808049ab0072348046080264b0bbd40800608013f3008e2c800608045a3009d08800208033fd002414801e080184300fc38808a08b3c6b000014801c080166f025f8c80720e0b9800965332a401a619b640027608829a500002c8036091148002aaa7a1c002a0803c4301c4c08210080a729000be081c6ab38dc004e08000b5080022d082969008c,
  0x137f8c002a08008050e0a108390080214908b4b080f0097c9c500001080d0036510000e080d0ab0082f4800a0801087043aa080320814c2300076481300809f3b007254806e08002330982408034d005480018023ec80014080010d08005cf015a01002e080300d0011948026180000ba522e8800408004451efed08020097ab7d000010802823a0c0000608001eb029784802ad805a000620a1cef5000014807608206590007508074080093500393881ae045a8c01e60b90a004b212c25c001619f3500018080071f03ae608014bd6bc80028089cb80038b0ed6800640809e470002708008cd832000340800c4100f7388024080002b067890801e0633e4000c11cb74004804887c001a4773b8000a03017400142222fc0012032d58000408001075ecd7080441353f800a80800c91006b1881c202272400ae08023c50007d881ce080433300dc3482ac,
  0x80010103e58080680807d3b0030508060082f38f000050815644120c01a411971c03ea921928001808009ef0d44f8801071e188001a0800e2705a67c809a080cc41000bd0812859b5a0000403e538001a080006b080014b1db0dd00707e5a9c006c080005308003590be35d007a0a54f21000008802e08000ef080023b0499a5003608115ff000330801e08015290319bc8006060408003c08019db010c50803c08000bf08128880180809b9f0013c88024082148d0000c080380857863000110800a08032b30071dc82124cf1d802b008004fd60760880b4352e3000de71fae4002c08070190125a48016027e7000080801aad00a100803402d8e8003e0f1664002a0c42f80162059a6400225370c001ce08003fd00cda4c030080977f004284801a08f5903000010800cc33688003c48000029b010ec064b9ce68004a0800fd100425c8006080823100e588803c0812e000220800455919e54802c,
  0x51ec5c005a08000df04bbc0c0100e556000180817c17000150803808002f902cd80800c0445780390585a8800100800191781e788012090ec400f60656e800f019bbb8043e48e694002a0938a8b000018808001bff80040080096b0e67188018020e980038b21a280036080009505cf9c800c08001b1198d04802a02eed00006080d3690009a4800c08000d301471c801ec253d0000c0808a0b0013a88064b75f10001e080654b006984804408009d9cf87bc80345f04e4002a08000c5bb7cd08018080051500fa80802408c9c6d000018800e08004c70333ac80167db950004408074ab00f718803c0891e4d000070800a080106900b28c804a027ef800060197fc001608014b12087d080de0800137037554802010f3cc00b8b2296c002c0c055c002e02d9f00020d85db0005408ee9800820800d69005a6c80080801df90015bc803a,
  0x29e1640020bf122402522a1000019ed8ccec00de08025ab001108801c080a5c10010b080060800161066084801808000976a02e480c00e775c004808112b70004a4801a627c100360cca4f00024080127107d158800403fcc0004e42d25400b40806fcb0074048008080021d23fcd4804c3fdf5c003205d6d000220878d3300017480420800095024678807e08001b70c06fc802a08000c557d968808408002ab0800373007d11007e09225c000e087e71f000088801c0804b43003cc080ba0cd554003c0889bdf0001148024245604003c080030500555c800608178a30002588014157a2002ee0809929000f8c8072cbcc200144080025f00806882942a7670016c088acdd00013880620345940004080163902efec8030080024b03d854801a0800fef004c78800a14ecec000608037a9001128801201a40c007e564a380050080013706b398807008000c71b8e3880c2,
  0xe2b6c003608022ed003c3080124fe60c00960256e00008166430009408001b708004c1021589000c0800fad0276f0806e093e371000014800a4e20a0000e0807db70034cc801c6b190c000c0564e400a408001a501865c805e6b0a9000b6080823f000a54800a2bac7000f808000a303efc083000eccc001b0bfd62002f401a6c80022080d7cb001b9c809608003d7074c58800c080065b0dd250801240a1e4003c6a916400260802db503a4a8800a200db4000802cfbc005a6f8db0001008d030003c0807255012348805010ac080058082ea390007c8800608033eb0021e4806626bbf000020f7b8c004804ca3c00220804ac3001218806802a0b8002808023bf000b28803011dd9800840800c5b008a30801a080d2350001b4800a08003e5129ac8808408044fb0102c0810e044dcc005c080043f0bae4480760800e87462a80804e,
  0x416694003c080077905dc3c801408204eb00026c80580800e2f02a1a4801e08005c90cf1808020080e8db005b4080160800d210015fc805601bc08007c08064c1000bd080b40801105001c6881860800dd518771c80fc08001f701fb0c81fa08000e908000fb1ad1f1001603dac4001a0819f25000df0801e41f0ec000c0800509051004806c08003b901996480100798e4008608009ad053588800603bfe40054513314005e02bf08003c08000c50d61d0802608000e346328c82c4090064f00004c807008001a500e574811009c2b4004c0801b4f1f1ab4800208001f302f300802208033ad0014948014d4c74c006c020bcc00829474780056082211b000ae4800404119c001e0800e95001e488164038300008843d85001be081fc63000104800c08000a702e67c8064080179b00624c800c02a894011c06ddfc007008001af08004a9026a85003e033ea8004204b1dc0100080acf100c2348024,
  0x2c7504009818061c004e080385f02cd5880ee2df15c05f480db4c01020802987004740806608142370010148056080011b08005150236d90042080854f00955c80122ffce0000c1b9a4800220c2214004a244fd0000a089062f00002480060802e190243908014508e68002a08003f102da3c80180800029080009d106c0d002217aea0000c0800b47028488803608008bd004eb480a4090be400de0800f0707e6f881c6096a56900000c80b40800b11157a6482ea20d5f0000a0607d400801c5ff40060092aa9b00001c801c4a409c002608091270002f8801208007f7d8e1ec80721ba630000a0802b270c33548024080796900da4c813abeec20006008002e3004ea080480b4eb0012a2af92400020802da90068d8801c08002510867c08024c041280012080e71f003b04801e0cd158009608017b916c5cc800c01fd34002c40571c034e0ae220006a,
  0x88624001e0802b130065a8807808006a30c6a7880483ea398007e9bd8cc00fc0800d01004bbc803a027600000e08ccb2900001c805801e0540026080280d00abb8803c0800e95002030800a01ea8c0066080006d08000e505a9f1005c063488036666536c02163f3be0002a08f0d8b000014802a0cd088001c08bb00004e08209290011dc80200800d7904dc2480340800623076554802a01fd58004e0801b31000aec805a038c88003e08007e102fa5c8024699a9c00220f1f50006c08475f700037880f605cba4005a0800a311a01d88002d0ba9c001e8d27c8001e080f3fb00044c8016080096b0cd59080620800c610db25480780800dfd00d7148040021fb4003608014a10012f0803e080d88f007d8c806466489c000c080017500a74c805008005ab007a9c802808025b106681c805a0801d7b00ba3080ec01f958000439c2d000420caf2c000c,
  0x120334009008021e9014f74808aa654000064080043f051d3880fe080139102c39c805803198c034e2cd270036c083fdf3000138803ca6a0a0003206d564000a080028d9d61288026070bdc002a40cc28001c027e1000e648cf7c006a085c9e90000908002080001f355bc4802a08080d70004e8801003a1e800181fac8800622b9c4c0018080566b0019c4802e080003b08001517ea519000808004a3005288802a1af5f4000c08026ad00dce48064086041300006c806208064c700e47080300aff3000960843f39000034806a07d6d0064e08005297fb33c8002080401b00c0d0805808041bf001b008014080a2c5006b78800cb138c0000a22cc5c0014080031d00503c804608008051c1da880489abc480006080004745fe7c80020805afb000398805208002e30efc4c8038080403100386c801e081124f003158800608279d10001e4800a057bb8004a0805d5b00025c8018,
  0x26158013ea0699c002e0808ac700081081940a4ab80082080c06500219c80b484e274000c08337c00a808001197d6c7c83e0302d740006cf5cd800764efaec00140800eb116c924801e0819def000e188084080042d004f108004081f10f000df88074022e20000408294890003a880680801003002428806a80103c002497377c03380801369001724803a0801087158f288008080028d0248d88058084c5190000d880baa3a43c001a07c420002a036cac006c08023c500071c802a08000e508002d7016961001e1036f4039a08084130018f08018036a80000e82cf34000645cfc8000a0800ac14bbb7480563e0c180022080d51f0027cc80d2080010d0ad850806808002f901ab60806008f62e1000020803c080029300e0a880520d18bc0030081862500009c80180800ef9017c4c80264bb6f800d662667c009c0800b8d33d2548002379f400006,
  0x80151f1afcac802605af8800240800c41306fe080540ae8be90000088078080038f4aa278803c08004b1275ad080820b63ac0014080163d03badc80061a2628000a0885b40050086e53f00002c805a080028d0eea9080180800125ac48008066080158f074414809a08005a7006600808606d294001026abf4010207bb70006ecd0544003c0801b9101621480160800223074910800e08007570a01e4801808001011086348006049568002a41a35c00340807b4f003fcc80140b7eb4000a08007d31f8000818e5da64c03721bce000150080007f8706a0810e7002dc00420804d2700ae40801c026b0800068517fc001408017e100278c80100804e8b003bf4800e08132650000e8804c655080004e08029e9000f24800c0c84e4001e080085900bb50801267d3f4006c0803c1100a53c805a0800bcf493c2080321c4e540138020104002a0804c670003288078,
  0x8023f304e084803c52ecfc00320914b15000050801203bf5c0018080080f013bbc80d00e3cc4006c06de54000e0800a851c3f7884986c1b38023a3715b4000a080cb17003030802c226088000672116c00160800125080018d080ca1001408000df040fd8807c0813931000180802c0804091001f78812cbf29900066acfef4000a0591f0002a2f696400aa080017f010178803008005d5056b58800a6032f400185496cc004448a93c000a029178006630f30c006c08002a500f2ac804e080030102794880901fa6e8001e8d1dac005402492400420f8f40001808003590049b0800e0820b69000c7480d008008bd2576dc81800801e8f014f94802431340400321ebc98001808a913f00003880c406cb1000485d8fa003ea906024003c114624000e0424b800fa0818c890004bc803ecb19e8000a,
  0x8824d7000054804208003b90ea600805c27bc38003a02ef2c006207aff0004001afd0003e0800b8d0013ac817208000a3080041b017011013208f55c0020610c6c003c0800dc913e3c480be080edfb00010882ee5e161c006e020ae000a004ff2000bc0800e3b02258880361f4234007c1dfc1c0002080026b4b17c0805820097000aa08039fb0042ac8042080353b0122f880dc12eb80000e08004190c4354800c0801b6b01deac80581ed5b40066278670000eb9023c004208002c50f86b080282bfb6000300ed18000360353c403de080cf37005658837a18b674004608ef3c300001880080800b990021e8801803ea38002408000a7080031d04dad100344f9698003e0800481006314805a7744d8001c080002f547f8080480809283000bd0809601c0a4007e0218b800621d06bc001808002b300e8cc807e0751b80016,
  0x8013930a482c80060802e01068610801808001bb3a2f6080360806493000324802608000490800095085a49002a17455400c408022ed1274ac813a96a1a800ee080184903161484be080017f026e0080180e1a7000100803be1011f70800608001fd01262480140828fb70001cc806608009f5019c1080100803037002d9080240810e070013f8801a01f39c0016031ae800140802f4501a0c080a808029a7006a90800a081907b00198c80da049058001804b4e80012080044900698c80ac059784009608000ef09171080380800577009e608034080025702d16880121771bc00181196c4002608000e57d165880be08024f504c98c802a08000c708001a305b969008008006796209a884f801d1b800a80800c910d211881c08d5e380002080035b0272cc8016080399504d958801e0cda4c00080869cd900006480ca0545280020080315d008d5880880800295245298804e5b4bec000c08014210571d4800e024c28000a,
  0x80337300317c8034080061741b50c802489bd7c00800626a400d80452b400940288e4004e160710005c0861181000038804811d38800b403536001c008025d9021f60827cd49898000c0803e2f052cb0801e3bc5a4000808c240500001c803c08085cd0019348052026688002005b4d800781fa488002e0801e8902217c80845da76400c008198fd0003cc8012042450002683f1340096040dc8004602e254047008208b700096480060f08c0001e0803d9d0029a4803602e508002e08000476fe064804402abcc005a8f8300007c3fc0d800d4d5f860006c080082301ad688058080207701fab8800802ff48004808018d1005438800403033000da967b440016080009506e430801435ee08005808001910af1e88002080119b00181c8024400aec0076081cc00032080049d11e99c80a0,
  0x801fe1002c3c82da08000a70800139015fc101a676ea6c001803d8f400240c71b40036082cea30004308006665f6c001c082227d00018c811a040d580002080010703982c800ab97000001e08024d900234c80020806ee3001dc0801e0845697000434800a08001b11697d0801e080092faf683c8014080087102c4ec80420cc628000c080063d4064908046447c0c00260493b8001c055020000649278c004e0ee5a8001e083635900015c808a08002dd0055c8805422854000d20802089000a5c802608273d300017081380802b99000b20815008001250148c0825c080033d02bd2883140893a81000020806a29d48c000608006c5b68800805408016e1007758802c100015d044300801e4588cc001c08043a5023c1c805409668400120800d810165c080300800f67003660800c083c6fb0000a880442f774000e801c71000060347dc00aa080074b00df908042a14ae4006c,
  0x800dab02703c8006080025191c9c8805a02922c007203738000d82b21b0002697003c000a0800241074d9080b40801ebb0061c8808c839c50003008039eb0437b0801608005770226448012055140000e129e8c00100808477000b04800eab31b80024068ba0000c4bf3f8000608020b10027f480160822c550000f0806817288002c20802441038964856c0bcdbfd0000048070081a35d00102c8008080f7730004e4800c0800a6f08186c800c0bf56c004206e480006a08001af3b621480080a3e7c001235d608000a02394c00680cba7b30000048018081830b00272c80660804efb0002f880343f1cb0006c08028d50d5228803008084af001a88802c080baa10047208012b2172c004073b30c00080801511043984801c0885540030080be790010ec80780ee9d4006016890c001e0204a8005408002e3007ec082040800d210635b882a2,
  0x8052ff0047ec809c0801b25013a74800c080009587f8a480060800b2900739081080800b990ddaa082bc0802f4d027cd8800c01a550001a6add94001e080006103aca080b208003351a5884806804e7340010080a6bb00276c800c2c6424004a05ba600058081ca3b000570803c1851d80012080701f004e84805c01d56c0010086c389000054801a12a7d8009c0800d4f025df0803a0800dff001a4c806e08004190254c080820c056402d6053f10001a01dc54005a080033d08003590083690028080008b080013d0473890294080006d08000b3075f31013e15da64007a080205f000dc0808a11fa04008e080051777ea7080de08003e50800445008ff5000208002f5061b10800617389c001833e3440064080024b20dfcc802c5d026c000c052e7c001605715000260800acf067174802a0830d970000b080128ab77c004809f27400480806cf50089ec857c0800b9300286c810824da540010,
  0x800f67070d1c803e080391d000dd8800a080355100e6f480140804ed701725480460a4670007ea22b8c003c08000a708000ef06e2450020109a0c00240800b1502d54481802ae86400e4080735b001a2c808e01bed0001e51918c00560800ffb0031e8802e0af2b400bc046f94001015843c00920aee900360080061700ccd0800c0800b5d9d73f880640800a6701e0f0800cc70698006c043f800020081651f002140800a3ea23400840210cc010a029630000c080139f00ce48803a0801a2d0015cc803c082b43900030c80860800e7529510080100803f7d006ea082c4c0f798000208c682300001480286f7e6c001e0803ae500bdd880022425040048081f745000254800a080013900b460802c081ef29000428800a1d4c6c0038386474003ac59fd00078342a2000140800dcd0d75b8802a0802329000b7480a60821c6d000bb8814408051cb039c908302,
  0x80b6870002c4806815c92c0006080e2bb000748807e080044f2178d48030092c440064080146f32c91c80de342b28021e02b89402463e7d1001a807be4000063e2764004e0800167a58928803016a23800480808af10001c880261000119071a5c80300802ea506c92c80c4080031d006294804a08066b9000760802e0802027043344809c080109353e83c800207b00800ca1a5974002608006bb002cf8800c080b015003cb080640802f7d0090488074080253d000aa0801c08002e704144880240800f4f48a560800608000c5080038f03b0c5004a080d2e300038080a8036a90008e509e74002c22e89c002a0804a8900039880a8080800b00252880dc0802d430152a0816e0882e230000848026a61b280030081e0970005c880180802a9d052dd880b40931ab50000408058b17b30054e080032b081fec8028080013d58e1d480ae06388800080800445023f18800a2aba6c002608143210003988052,
  0x3f300005008280450007a080104fb3c000780800935002c1081ce69249c002007c0dc007e0800ac1009538802808004a308ce38801e08032150021848020080d39700034c800c06d00401c20590500288080108502c500818c13886801723603b4000664ccf800368b69a400422c9bc8001a0803edb01c9e4803004d924005e09bcb8003e03764c002e29d060001e484194006208022870008e0802208004fd1f1f6480bc07c81c001208001eb00a90080be26e2fc006608019b500769880c6080122305c754801a081b3dd0004a8806408003970075f08260022f7001cc425f2801702d5a28001e3463f4007c058a7c00420802beb0792c080500e25e00078080096b8c7cb0801c0800565324af88036080041b05ff948048080222b0a47e48014080089b29a3dc800411f87400069675c0004a080065b026404804c,
  0x8004550b03d0803c4915f800a20800be10035ac81200925ec000c0801e1305a65480c617c250005688da0400ba080371b00f5f08192091424b00001c82800826e370009fc80080802ba9004d44803a202ba80050080729b008f088144081326700020080a20721540060080cce500305c80760800101028bf0805c08e16eb000028819825f7780016080009d074acc80140252c4000408026c3003e64801e08005810f56d0804e08007c3028ddc802a029a6000064b981c00263314a8004c0800f43000ed08024cf2ad8009008364c30002e880080811e1b000418802edab23c0042080028d8c61d8803c60636000fe080186703c84482e80800191013a5c80160800f4d0f7b18807202e9a4019e07ee880084080011b080065500ffc140080802875008950804802fe60006a24de0c003c0809505006c84802c0805cd70138d4803024946400100285cc0066028f500018,
  0xaf0014002a03b4d80002080074503770c800a0801a2f00ab6080aad6c96c005408007d301342c8084149f24030c09865c0082080ddab00078081100b26a0014a0800a7b1ace3480581c23fc0044c72eec0028080012508007eb00f2f5003812fea4007e08305450003e880220803103000624802405c79c00f201b3f800c408002a5030ba0801a0803cf1003244805a080077301c3d8807c0811851000300809c080103d003498808632cc8c010e080043f0044e080962c303c00461d8fc8001e123f840006080013308001a302a06100ea0a1794b00000c82840809a25009bfc816006581400144be30c0004065bd4000e0803a67004d3880581b3ac8000c080044303d83080320801c4500916c80a01f3a3400de08064490009308030080038f0060f080120800c41002724800e39f47000300802a97027df0801e080227503f5e4805a08008e9007a20800608010910c06ec8082,
  0x800199080092b009d0100e801bb700026529454004208083a7010b20803a6d8384006042519c010a17a6e801ae08007cd0056648158082c3c009c46fdbc005e5e1ec8003e080366100a9248040071dfc00aa08708d300018880d208000c703101c815a0801de1001590808608006f766cbec80185b72f400960800593014d6880700800e8f0017e8804e08043f1002b8c8024084de37000174802403cbf400c0080b393001fec809c08003a903ab5481a07d8414007e081d093000578801c080800f003090806865e400007eda3e8400280800f472652cc806001d25c004e3ea40800e60cf8440390080139f35c9b4804c0396840050172604002a01ee20000a08a03c001208008f52dead8809808a95b9000058804c01bde0007208041210003cc80440fb32400700805db900ee148114299ff400a20801b230010688090057f78007e,
  0x800ceb003528806c080020b082410808cc2d4b8004e2c368c0054080349d006f34801e04a488000a080025f122664801208008691cc8c0801808004a900c750807807dca0003c080006b02f0b880600800c11a165f881740804229026a00801a080033bb6710c813608000e5019620803e08001c1017ee48036281eb8001008009a303130880364750d400260806dc10002e08076080008b02dec4803608067e50196f8804e15392400980a03940220033dd4006ed2dbe000520839ae500030c800208426370001588052083e1fd00036c80bc01feec003c080c2e30013f480580809d270031ec81b2503d5001020801c270014a481ea0806e7b001e48804803db18009205c1ac003a0800419004770803208005a700dff4802e080cb63000c90805407fea80006080048b0037bc803c0800e75009c6c80083ec774006608097eb0001a88028080015102f7a88074064550011808003470621608170,
  0x99cffc002c08045110006ec806608001a300ebf0803c08006bb0074188022080159b00176480620800a310418f0802a0803ed7003104808a024458000c08130d90001f080100854d0000c12ac680044adcd70002a080205102a9ec80c415432c005008006170e98dc8004097d08300000c80260800727701a20801c2a9d0800ae080329f000bac805608000c561cc6081da0a66cc00640622bc00806a96cc010c08002a5832eb48032080d3c9008258811a08005cf0076ac82e201ab900040092dc0d000030810408004cd24626880e808014750890e88042080035f0c81cc800208030790064d08028100001115f00080240801fbb052638800e08260090001fc800a0438a8000c08000a30437708006080518900030c803263a100002201f08c02c02a7d74000423e824008002312c018001986400d80800cfb08cdd4835408b0e4300002c804202714800a2082a4cf0001048016,
  0x2bbf0001808011d72e488080180808a1900027080780800da3009120803c0800fe901a4a880380800ab517820880c01781a8002a0b9c3d7000004804c0807159003ec4800c0801183060144805a08007450288c080260225940072c71110004c0804c79001368811c0801bbf001340808808002c5022530807e098d0a900000c80ba19bcc0021e15586c00e4080016f08001df0dac8d02f80800eb10795cc800c0819d870003e4800c06630c002c08004cd3994848034103d1c00685d610c004e30bcf001540813a2d00019881400dd55800060801a1701267c800608084650007f0801c2abbf8003008001f30abd388002080141b0286e480c40cf2ac006e0800305855cb080160bee9c0044089fd4004003f36c00d42fe6dc008806f93c022e302a4801da08015b50f174c803e08000ef1cbc38803615dea400480800df359decc805e2a540002400859800036,
  0x8000b50ab5c4802614de080012057c64004610cc0800781841e8000208000471fd6b4803c3fafac008a0289e8022608009050020ac802c09a33c004e0800949011fa8817208003b3007cec8206040e3800cc12e7a00150080065b01d5008046050f1c002a080006d08aa208026080033d6f10c480660e742800762842d400060802ee7000db0803c0802359057b88806c08002a508003b9005f4100480803929000930801808004a30b6400800211560c0022080102b0049f880368ec764004208043ed00b41882700800dc92a5a1880141928c0001e5a507400060800161016258804cbf36a0000e080153d0021f480280abef7700000c803008011d13d94f4803207f5500058089d000030080166f000ba080e09ed160008201aa0c0278080595d00038c81c8044f84003c02a2240040233ff400140811659000194802e3a16a00018,
  0xd4324029a04cd60007008000e3032880801a11dfac006608003c7017980800a56f2d40072132198001e1589c4004408062410008a4801c3cc2c400360800ab50119a0802c08009fd00a28881a41cb28002b2080d28b00010c801608018130afd70801e27ad1c0020080024102e1248010083191f00033c807e0803f410032e881466db51400160801ec10ca560802a99e6940042892218001808002d70054788014a3db70001c024fd80078dbea180078081c26d000138824e0be74f1000004803402334c00c20db370005a080a5df003b5480d68576d000063dfe540024080024b01f8cc801e0272a000ae5fc2140002080020b04808081da22cec40036080010d0800293018f21009a5286e400ba026328000c080391d030a20801804b8d000420800ceb0d104c802c26fa7c001008000173d3c2c803c3164c4000c,
  0x8033b90035088006080013905529480040dbcb400d208000ef021db0801203231c001a995dc80088080004764135880740ba8600034161ec80042080008908000c569b21500840804f850005dc80084cabf4007843a2fc002a03c938031008003a9213ac88008081027d0004e8806608015b5006904801c05e82400c6060c4800180800e7d041aa88054080009708000b5cd6d41005403b1a80056080f5cf000f5c80cc080065312efb4809608006830682d88174024dc001c229c1bc00d00fe1cc001208015050211388018080037301c578803624420c003208007ed005878802a0911aab000014801c11291400060803feb00072080080801eef06d0908016083934d00005480560d0e08005808000e3080013702788900d8080007f24190881f8083791b0000d88384080045d03972080240820063000b88800e82ac5c0024027c44007808008ad01f36480123299e000580e3850000e,
  0x4ca8940006041c6000160650f40014a53aac007c0801f51003bac802c133c84006483c8d4002a08039a103a3e0806808005c9d8b230803c0a9cedb000008804e083cad900019c8006a92610008208009ef02ca54801e08d663300003080380804b6d00f200803c08062210032d882f808021950f70688012083f90b0002f480420800923307bf0807e563ebc00bc07bc9400100801aa70077ac800e080083f010fc0812c083eb1f00006881b404ea800068081bfa10001108006080015102ec1c8040aa40cc0008085b7400ae3244b8005a28b91c01300800853007854803e421e680022023c6400606ccb7c00c0080122900b49c80202f720c0072080006108001c116ac81005201b24c002a08002ef007cc8802a08028bb002fac8074080236b0939048078ad8edc000a3b6a78004e3f65f4012e0843bad000050830a0416ac0066080051b02049080a4,
  0x8010e701cd0480200883cf900005c80760d43a0004e08000ef11eb0c807804aa84017ca6ce140082030b5800b608cf0fb00001480841a63bc003408004e1003294803207184800062f734400300ef2ac0036a36fc0007608002f5005f6481a60a7518010601f0740026086f9000ac08006c505083880c2082cd3b00022480a208ed569000050817e0be5e40042080015d08c9708054072888005a080011904c5fc806ed9ba58005808002a50065b882069f24c4008e08001b719320080081364f000b80d7b80003e08018f500bb64804608ec8d50000188032019c240010080065b02187c808c0801147104d3480b20801039452c2880aa0502b40046084ef8b000048805c0801c2702d6e081a20bea3403a2c2fe3800381b404800420ba2fc000408005d50027848012141858007408066b5004a90804208000952062f48030,
  0x816e71000158800a089db5b00006c801823a024007420673400540357ec007008000df080010101187500085d6d24000ac1c560009c0805d3d00289880200970b73000028813802b438001c0807a7d00e100824203c934005408001a300bddc808208000df3e3f10818e080108528021c81f6050ce8013e08705370001a480660e1a800006080004f03b964804a080077920afa0808a08017cb0b7e448016054120001a4b824c00180801edd02d65c802a080630d0012288036080179b0009a4802e2f71200042805854005a0c8d48002602b7bc00d60806857000510811a08003fb0d935c80bc080034701a5e4819604285802040800fd9040f5080120801fb503caec80e40acbfc00480950940008080008908002a102236d001e052aa8001222bf2c000608009e3416308802412f4d0003c08016cf00d8b8806c080263500338080f608002dd03edec807e0800b2d0497c88046,
  0x80002b0800071170885003408135fd00092480682f8904001c02145c001e08009c700225080844bc678002608024d707050483a0080130d20001c805a0d73e800cc3b733000ba08001d30411cc81940801bbf002d1c807c080011b08c70c804a08005c9009bf88066048fc4007c0220d400500ecd0400480803127000604806c104e940046080017508004ff014fd1000e0224a4003a0800185031ec080ae72533400140b0aac00ae2f10a0019208922402702033cc004c0800107147774806602e848001e02d024006c09bf64001208000bf183fc0801e0a0f5f100000c80d808005b3002ab480d2080c487000330829a076fd4000803b65c00344dd29400306238a400020819ecb000e6080480db67000240800cb52b63e8804801cd18001e440a5c00160800b890109b08020757610007e080215915958c801e1305380030,
  0x800199044394802a08152030010e08044080026b149b888264081165100019083f0055a900004080004708001e703e6b90012029b44008a027e100014153398006402598000200800347007e40803a080018d08002ab00b4e5009208d52c500006880100801a03000d98803e080060700a1148010248c640024080031d12e0f4803c08013df35bb8480261071a0008808000256bf6d080060800a496ac014803208019930043a080060800bcb10aa0481cc05c2ec0098588f14000c082249b00011c86d00800e2100159c802a08000e900f780800e4188640042037820002808028130793b0800e0b267c001007cfec005a08028ed000960806c0802a65006258801820f838001405b61000a0795f3000560800d790035cc801608002090095888062080201b00136481060800b15004998802a08020330156fc800882396c004e0631e8000c08006d98d293080400800a1f0a2510801e0800089059afc802c,
  0xd028c00a2d1d578002808014d5003738801e0800be9040b248006080071f0113d08014021f380006a8e7ac0024084c9250001548156dc07d80082dadfe4003009087a500003c800208031a90828a080523862a4002c08ed9df00001c8066080f115000fc880f00801d090029688046bd405c02006d20ac001c4986e400ae0d05d8052e08015c10b6f1c81444433040026080775d0115288012090ea99000014801e081c0e1000f2880180800313018bd8804208002650a675c800cd2695c000608fdec70000108066321914002a080481d01f750800a08096d300d73480420800985b7d0c88074161c30001ea36ebc002408009f71b4144801c08001eb014ebc8002080007f46c2b0801839dba00004085e4230000a880d20eb34400020803a030007d080b20e4e040020347524001c0813fed00066c801811fa0c004403b25400906c935c0004,
  0x807dfb00075c806c09261f900003c801803d47c00321cee30003a070194022e08013430358e080026b576c005a0800f4f00e878804e08023bf003afc806408006df8b8c9c80141ac14c003c48079c001c08015b52302a48084080038f004e0c80360421380434080337900e470801e0806a37001e14800a1a8b00002012d1c0004c08005e7006a988084080024101f0e080320800db701a644800c96038c006c0506cc00c608043a90007c08282080383500a49c800c627afc003a05aa50002001c37000160613ec0068137e54000a080007f080013305a661000c08024290f90d880bc03a2700052080089f002e2c800c077e8c000603bf2800241e89400026080524500199480061773680028d6d11800de10c854000808382090001c4805208016f90a46288110084c93d0001e881f00800d872e7b68847a0805a110040a4806208042b500d2708012,
  0x1109b40004631134005c33404c0012135478004608001eb00f9cc805c6b4f4c004649cba80044081f633000260801608033a300051c80361ee2f8001a0802a130051ec80fa080004f03bd60815208b33400fc02618c002e0800199382f9880980816af90027c883fc0800a85009f4082a4080004908000650d77d90036087e8b70000248008086ee9f0000dc80580800a131065b480200801cb5008d2c801e045470000408571d5000318801208000ef018cb4800c080263b0ac20c800608014592f7600802c200e48002e4ebde4000885ff3c005e3bd780008008006a3926080808208001190308f480ae5383e000aa47d2ec007c08412f100057c806e206008001e0807aed0002b4863a6995e801200561a8000e083dbdd0005a4803608016d300538080287d7390000c080260502e7e88020080094933b9c8808a08096cb0019b4801e08002332955688004a25b800012,
  0x1ee64002428fd1c00060d1b80000e082def300013c80e80801b37004d1c8084076e5400c00800515003834836013035c0374065cb400061d17b8004608002810076ec807aa75738005408000fb024610806a080045d16092c8026080083f627ad08070087cfc30000f080140821fa10000c8800c08cb10001c08003771182a8800e0800edb43660c802e080001108002b3b7084140200802f6f001a0080704a47e0001e05b35c001208008dd33864080740802c0f00df5880ea0807e9b0045f4800a283590000c080014b00cd388060a6f608000209953c0030097dca900001480460800b93007f08801e08b79610000b4803e08034570235d08052080247f02ab94806004a5740098082197300023c80940d6ac4072e0253e8002a08000bf08000f106f25d0048081f79b000a54802a027d60003a080281b000ad48012178428004e0800cbb01761c8056b197400058bce590001a,
  0x8051a10023d4801608229f3000138801208005a702b80c801a1b6130003c0800647071fa88010080078d005538805ad1c37c003808008bdc94564800c0807e0100635c804c0801d350778ec81f8080048b0043a4836c3d4a0c00380800269014b34800a082061d000198804a75ffa4000408003a97ad144803067875c002008001bb04510c809c042ac4001e6698a8003c41f8f000240800dbd003248806a3097ec00260800e75001b288082080074510fc8c8032038380005e9ce13c002408003b93482c480aa4fbc68000409f960007414a5a800de020abc02e808055630060948022c3dc0800b0080010f080076d011f3900100800bcf241788803608012290036cc801408047390053ec806c10d86400162cfd90006808059ff02ac80802a08031b105fdac8012864bf8000c2488d000340801543167418801a03ced40016080006d1087688020080577d0008c8800a,
  0x1d555400360800c891b8d608038196850071e08000c7080024b0cd1f50188039d0c00420800ce5025de0804c08007bb004ae8800e08e3e4000a057678000e1f3f94004c080016f080022d026f95002401c71c000608428410002d0802a11837400148d5104004ccc25ec001a0801a51001fd8801c080f425000f908048080300100270080240967f800020fecbc002e08c5695000018802c08000e3011c00807008000df029fa0800e0483040034080072700693c80aa109028001ebbec5c00900801e95000bfc809a0f15a800f008001df02c0e880660802be7092004801e080043f1c8db080480803401001d40815c080008911f058828a03e42c00300e9254003603ee780046080005308000890ef245001a627aa8005208175a30000b480184b716400440800f0700bee4800c03844c00421bc010004e0296d40192080177b01f31080640800fd9304008825a,
  0x803e33000b5881a00a1d3870000088354080060d01aef0801e293bb4000a080009d123180801e3098dc000c36fe04003e088690000638f1440016081ba190006a8802426ae70000e3c7b1c0030221e9c01300713940042083bb8b0000f08020080a4ed00077080100800527002d9080200801a7b000d70804e01fb64002208002394c5b70800c0801d5d001de8801a08059db00ce54803c08003fb00544c8016044be0006c08001390b4e88829608027a70013cc85580803c35002fe48058380c94000c31d904000cc9411c003004bd5c000e0801efd0ef350800408e41af000018801814c268002a07e96c002c235c9c00c401d76c0044025cdc004e022240004e080d6d9001db4800a0800089080009d0b9a31000208019a3005bcc803608007ed01b2e0806c080233501b998800a067704001a0802fab013580809c635a28002e0804229000ce48030,
  0x7f151000120826db90005448012039c8800542304a000040804f2d002568802a0f00b4001802ccac004e080b599000948801a045a3c000a2a72f0000e0beb02b000004803c11c5b4022c294114009c081a91b00044482881492ec028208005e70800623005bc900080830e51000088802e1b573c003c164e7400b00b7eec00040278c400603fae3c001a040948002208002513c0c8480ea64f860008cc7ed28007e080116f002eb4809604a2a00024105fb80036080b6b10006dc803a0807b7100343880140553d00016080085d4eecdc804406e7ac001e7bd960005a28417c002e08168430003f081aa080591b001f8c813e08000c7080033506ce4101f41d7b3800600846a65000088802408000df025790800615834400180803c8900090480123b1b3000120801d63009e0c80580801fe100996c801808016d905fb5c805a,
  0x8008e9008b58805a03ddfc000a0800f311ee25080440800c07008ae88012080013760154c80cc38b1e4009c3517b4007c20e0ec004e08009c702ee00800e0801c2b003e2c808a08004bd03547081a4151d68024c333fb002ac9c0818006c080128f3946c08016aa7d740078080468b0006e4801e3ec4d8002c080055d01def0804008000b30800139254431001e08007090eca3c8026080262900e1c8801608512b700015c802a080161b000a6880240801e0100384080300802011062e20803e6e080c0016080017f14eb18805a080350901c59c803c0a1c94002650b540004008032a7000e40806208002bd00a274803a080022300fe88802008077e90046d8804e0800d0300aab4800a6aa748001e081415b000b04809e080232700dfa087840800e590011288014125f50000a195aa40038080009d0800761022bf500540208f4003a04605000860803db50010e480220802e6f04608080186d10700020,
  0x15d5480062154d54002a40c46000a608001c10a09ec801e2063b8003e14a4cc0052080059508006d3002ad906b608002950271848106080afcf0093c080d89c789000120d4a3c000c081a7ad00012c80080800bfba80a248052080025900cc6080120493bc002a08017d505728880260800f2507eab4801e082b6610002208060080033d093fa0804008002e301a0a08018083c419000150801a262894007e2cf2000036083b9230000d4802a080002982fb4080480804a8101bef0803c06e458000a144444000841dfac000c09d3cc006041f27c00880803161005694855e3ea2d001380800ceb002d0080028f218400120801d410355e880583b356800500ab8780064080002b08001612e80c101860801b6b0e2f4480cc04173c000208016bd007dd88046080006b167fdc8050035984004204e36800121378b400240b8e7b1000004801003e9f40002,
  0x2dd5c00306c863400060800f25002130806202584400061f03a000460801de10068dc805a0801f7500102080561175fc005a041e00001e317224003c0800cc70129dc802e0804c33014eb0803001f5f0000e3872d400960821419000098806c09138db00005080b8080013712f3008042148df4003e145c00002402c918000605720c004608033d3000720802c53fe88008808003137b7d88800602cd6c0032080163904e68880d03890b8004a080858700e104816e080ac8b004e3882da01d73c018808002a106b83c80660806e45000e68803408000bf080018d069cc100f8096da6b000010808a080023905e2a480dc029e140054869cf40096081c62100009080181f2780000203cb2c001c08011d119b444800208028610382c0800a190c44000e03d79000820800ae700237c803008000c708003a10198e5001202b9f800c80814bd30019788040,
  0x8005bf00bbcc804802fc54002e082926f000258804421fe2000060800df30bd98c80e205b1d000a8161a0000cc0804d8d0397f8815c08000c104f830859a02cd0c000e54f760001e01f3b4001e0801b73038ff88006a03a14003607a4b00040080103d0123f0801e0783cc00741285fc002208011c5001b48805008aad80024097520004808036b90234b0800c0835d890006c8802a0232f40036417128000407d010003201aa94003415330c001a6c40d0002a3f1f6c006a0800a7f033a08808c080545300c6d08036884f5c004e080016f01dd08803408020b9005e80802a08015cd122dcc806e1625f001c095e8f00066080143b005094800857a934002a0804223003320801808018d70541708138080152b2e5400805a11bd2c00a88207b4008e0801079001fe081560800a8102756483e408008050046bc8048,
  0xd2624002a0bacc0001408007dbaeafd880160802fd10009e4807a08007f701175880040801c9900f33080240800dd30057d8801a026944009a080417b001140801e0abf7fb00000c802c0824605000364826e08004cf0366f0828409d624f000008828e0593a40090019c64007e0817ae9001ed080360800a8b36e6a4802806b4b4002425b2c4004208006790026588032080064982d054802207a2200020046fa0003c1bf8c800642b2960000808013f3090d9080340dd9280036278fac00560800cb30c1390800a6716dc015c0800e572ea03481260c8ef801ca080b3f90006f484068905f800480800b0315b9e880080890f8003c3a93000036080020b06bf54805808008db00cccc80145945e4000c0a90ac00420768e0001208010250193948010b924dc00c8080cdf700018480123f94d8005852ab9800500800115024ec880a2,
  0x802c9f00585c804e0801c4f0019988002080224f000c1c816808026dd0146cc8064080161b01746c80540812503000444801a08014cb027dd080305a007000360800409080072700452d00340b5704009cd31f1c0036cb6bf80038032d98000c028210001c06f10800a8080022d0152888020133238003a05aef400fc08002e702f9048026083dfcd0004908126037934001001ae2c03740800233ce499481de172500002c05fb4801c806e668005a462e2c000a08045f5000e1080180804ab10170a080360b8cd40014187dfc006a0800b5d00172880300808465000c18801a08004a901353480040456e40048095517f00000c821805f924005408012df00142482c408023dd001a84813c5419d400b61b4978002a0802f83005624809408001fdd5096c805003c2e4004e0804ffd01a1108082080e9a100024c80180838e3d00041480123e7c180012,
  0x4e79f8037806a8d800ea082999500036c801a080041903a340803c081497b00011880541332e000104fa880002620f7bc00060801a3f0008788028123f7800500800745030718801e54bc3c002e628c200050023000006c0563080024521ae000061bcd6c005e27a06800ea088614019208009f5016620816a0800e6b000ff480e40807d450002bc80ae0c31a8002408000fb0208a08004b7bd1800380802b7b08d0b8804010aef8005a44916c01ac08026590b555c81fe0811d110001a0801c08068090062e880188c6628002c0800c5b0032e0802808001670fe0d0800636e61c00260578f8001e09a1fc0052254178007208016c30ec75480380800be100e2ac801e08000ef0153f8812608027b30010348112080337f0553088084043d1001080b59800282083efef000294802c3f505400061fda38000a,
  0x6e4cc007ecb68f800a202fa2400a80931d401e2021e9000d001b990000808017771456008036a831b4006423b50c005a0800e5702c598812801bb38007c080037754bd908012400e0c000e7c9d3001000803d03000a5080800966c97000010807808006a303c520800a080ba5f0035f4805c0bc444001c080958f0020f4802a0803a130167888026080af9900047c81501c545400540801b4f10538c809c2edb5400d60800c950ec790802008004eb2413f08148730e00003c8e1f5801dc08fc6df000010804608002650212c4801a81f3d00036080048b11f02480240800e750180c480943dc95c006001d094004408060bf000d04802814ff4c00060800af30034b08002080227300d3cc803001c1bc01f009f3b4009c06bd3c0156082fccb00091880f208084610027dc8010239a9c001407fae40030080055d2933d48112,
  0x80008908000a36f00a500360801bd9000c2080e208051b9009024806e080148d0ccc4080660800cc7014aa4805808123cb000f3c805a030930005c031d7800488a9d580042080181d0095ec81d80839f400c81a76dc024c0801319003494811205bdb8008c0806593000970800a0482f400060800335007710808a08013570197f4801e08026530ef1c080d46812a80256045a1400242e3cbc002c080082705a6dc803608020770b5be08010081862900024080600800859281a0080605b3ec000120800aa9001b54801a05aad8000a0230c400960800f310023b880743839c0007c1d5158017c0cb69002da089d5f1000024804a080246700b828809a0806ca101ac94803e0264380030080115f4fbc8880700805cdd00028880360c9864002a62e698000c2340c0006c0801d7b0166988026080c77300061480042cdc84000808009fd002cec80280bd8940018,
  0x29c6cc00b40800e210054648004080b54b00b88c80de08001a35e3530803005b11000c2050aac00a204c738002e0f0294002c01af14005e08022850946f88194080628d01c87080d25801a4010e0a418a70000108010271dd0004846e06002d20af21402b8080061100592c801807bba40016080090507acd0801a08009a3146194803070478c001008038d70698c4804a080139100b908800a08019a905fb74802408000df08003350297cd000e13dd1000340811539000258801202b0bc002a0801e4900483080360a51a6500000c8072080083f006e40805008000c114cf60800ad31bbc0014080151701c49c80ac080041b0039e480962a08a0001e08000fb24fc0c82ac1c317c00ccbaa254006608000e32b0368c0860801c270a40bc80760800709a4df908026082ca1d0002e48034080993d0004d48002a037f8004e080f485000f748028ba738c0008082b3eb00044c8078,
  0x11a990000c09ec7990000188006189894000c20853c00360989e8001208003476143648006080689f01165880a208008f96769d4803e0800277080035f00888900b2080061702ee3c814a0800013080009d56d9c1009801d77000fa08023590017dc807a2a4c280054080062b107080812c0a1233b000008846c080004907c0b0802c4b9c580024082f12b000050801808000e90800527018f8100280876a59000150803059517000500837327000170801008760df000030801a0807633000f4c80be0800d1f008e2080420801c731b17648036094a91d000030801e0806fe300852c801a0800755152c0080340eeab80050080024b031558800a21729c0012080019183784080cc1277e800720800e350066cc80ba0800c5b53e7d08008080fe09000f4082d608080e100bcbc80f00eecc4006408077e900f00c82c60801d950902208016086685d00003c80023885d000160800cb5357534806c080097105c34c804e0800cc7232e9080085a61000042,
  0xaa24fd000008801808004498d1318807808001f302d598800c08000c50677c0800608003734066cc801c080020b080029301502500060800757140d9080560823f63000d0c801e080010d08002f9034289005259bb9c0002082317f0000e08022080962f0002dc810e08114df000180802008011e70071c080220327cc0008037b1400101cd94c002c2dae8c00060906b800100802d1f000b58804a08023bf0007b4803c083ebd5000254806a08001750fa1288036561114012c032d24004208004c10922e0806806d6d000040818be30000d88002080e6cb0004fc80121c7f20001c0800c9104e9a8804408132970000e0804208055f302d134802205a55800020800175080042500dcb5005a08015830017208054bd119803120803dcf003e448072080a0df0005b0816e0913e07000014800a01af4000480625b0004408008cb005de881440642200198084f6e50000d0801e0801069004004809408048f700119480088e02bc0016,
  0x80092b0030e8801627db9c006e08138430004708028452460004203fe7c00c0080017504b6cc82e40800d8b013394804008057b500105c802cb832f4006008004ff16a35480461da93002a81ce4a00090080025900d78080100a9e600008080ece7000130804e08001c900d17480700802263004494807403c1340018076f3c00340a27aad00000c800608002ab019758806c02d57000066680c4001a0800abd034b708070080076d00297080b608225d9000e6c803a043e30000c0c71580038085c1d10000c880d2489b6c00dc02b584011a08003fb2357b885340b9fd00080080022d08002ab01dcb1000a080015d08001cd00ed3d001a080024108d038804c0800167025f50801808004e1049560800e08013d50057d4802e08006bb0b7108801a080135700979c80120801aa7018c50803c2ac098002e0800397067a04802a321a6800980801a7b00162880103267d8000e080008325730c8042,
  0x800fa10018e880d6db666c00c897a7040154080743900dcd4807e56548800060804fbb0005dc803e0d9040006a08f8d65000024803e0800043048ad0803a080006d02aec480020806d730002f88018a64408001caa6eb0001208006650a33a480c00802a83012e648044d517a4001808024cd000a0c80420801c09074d108058058500007a0797fc00400806c9b000e6480060800e7524f180804e08020ab0038ac803e0804be5003548803a080e4cd00023480aa0801e0b0018a08018c4cf300010080109331bcf080c20800ab55c071480b202ed8800fe0800dd500370481aa08010f100c5a88276095ca40162080178d02e498801c08003f10973508032080019119eff480340807e79004884801e0859f81000108804208009c71672a4806208004c700d5e08024080694700aa9880880e0358001212180c000c085838700003c80a8060b0400a44a35ac010608ce980006472aac0032,
  0x89cc73000040815a07b00c00b45fb194004e08001c9080038b00b419001a76a644000a1c04400006085106b00030c80321fd6500028082bb71000780801208870dd000054802c0803037016c84800a08004cf0062d0805c3af258010008008530239888048080040900b5f8803c1543b0002a7142640078080a3ff009aa4801e0805f4701c2908078046d40022a42a514000408015cd0089c4801e73ca88001a02ea7400520800067080f70800e0800db7002adc801c5c343c00382f1bb4001008015c1140544801a0801433072538803c1abe4000d00604200110080016f016d0082ca7aefb4019e089f7930000d08022ac4d540012080002f08003a119d3b9001808179db0000d8801403f4f0007c080006b023508801a080741b0012f480640e628c00360800c5f002010800208000b36d5254802808005adacf224802a07ad48000633b214000c036204000e,
  0x30f0c00c8080392300841c82da1442b8001805713800121dd7d40044081d8af00010481360d3680008408002390078a88410027a28002e5e008c0006080ab5b00ca5080805e1210005835c640001e08000ef051234802c08162490011cc80300800377006014803ac52b780050274d18000402d5d0001a148afc000c33416c0006c6cbc80046080a4e100015c803236a6e8000603a5c40018037b74002808028db00129c801e019f20003e03ab7401b029c55406fc080ae710002e4802808012bf001734800222d4c8000608006fb0292dc803403465c0020060ddc000a038af00050916cf0004c08099e50007688018bd73f80030083298001e0a800c00360494400024174648000c08071c300042080420800d850084848024029b14001e028068008c,
  0x39d708000a080019104707c802cd88adc00c473b57c0068057a6402980a553401c8089e69b00008480180a149c002a08004c71476c0800202a9740016080187d00aa10801e02ee6c0050080081512a9b4801e0246c800300865b93000068801008001df05143880061020b40068a46d440018080153d02603c800c0b11b400e20296d0006852d540000617744c03dc080589700f6b480328f0938001e080e6810001fc809c08072d70027bc800a08015970753908012041f34007e096450000208002f50202c48066019ae0031801f8d001140800779010bf880520801aff0f31d4803202f740003c0a7f6a90000088006065e0c005e080022d06570080060803b210005c480360801f8500526880380b0044f00000880161573a400180800af3090834800684e6d000680800fd92d8e60801c0860cdd000138801e080163d00219c8030,
  0x5da98000e10082c002408021f500350c800c0800d21002b64800c0810e170019ac80f6d5f688003a208bb4004209f720002c8e5e48001008006d9084b58804408006df0211a0801008005b31a514080740365080010d8394800120832def0003b480423e9f10001e0803df305e11c806c080024bbbacac805608000c51078d08022096390700000c80264838c000040800727007ae88050080045d0622d8801e08000610800301101ffd03ac0801fd3003e64815c080013d5025b4805608002ef20b8208136082cc4100011480380808acd001bd482d608127150003988022080560f00b3dc801408012b302771c80a608013191195e0806208002bd0140cc80460800013145bf0c01e080349d01f5848024a929cc004a08001f71285d8800a082f245000144803e3384e800780d8fb800640800e8f00c5d0803c4a4b880020050768002e08054eb000f24802a277428018e409394021c01ae240156,
  0x80259310f444802a08000c104fbe0808a036ecc00fcb54ee40006d7f7580072080013316a97480580a6836900000c801220b2f0004eb23ac40068080010703718c8030080071f228f94804608024410034f88054077a3000360800dbd01c6a48024080115f0aa25c8056080013d1d69b0828c0800a57052cf8829639adfc02400f940c00120801f97000c9880721840cc001c0800b1b00d8cc801258b5b8003208112390002248016080827b0054d8808a80888400aa1e427000be0e1d2c000e0803c0d00c0c8802e0807dbd00b4848054a0bd14004e0a84080014036f100018328a8000123ac40c0016081999300021080500597d00018979a20003c0373d800d6594c54010a94b83801900e4708000c19fb9000180802c8700aa40808a08002c5080041b00570d05b417b084002e23cd480042081a6e70014048006,
  0x325fc80008027f68009c08003df022ea080be16c6bc01520801cf301f88081420817e430007a4800e02686000fa0203c4004808010f300387c801e080058f0076208026080e2430027ac805e08016cf008b988030629b98003c2f4cc000200801525060200808409d77800300307b800880d5918003e0801069001cac803611bf600064066d68004e192cb403ae0871d6100006082120802c170009dc804637fcb000440800e8f0010d880c401a6a000e00f67a0004808014a1000f7080240802ea30854f8801c080055103ef10801e01e594006808020270a8c4c802a9175700018080258d004b4080c4080031d317b98806c06ea60002002752000580806f1f000f30804808000430517e080740594e801fe51be7c051408017e9000ec480260ccb1800166aaacc0002080108508960880465c6de40024090cb250000548068,
  0x313b000380dec400064080041b0070c88006080a715003e1c8002080002b08004a3092319002e14bd04002c0839f0700034c81eaabea60008a080028300b9dc801e0802a8900ef10806208003f1024e7480de127870015608003fb03441482320801e71072c008074124aa8000c08063d900070080280801b41076e90803c1d218800d2ad385c0066043de80006ae0eac001e1800005080003d52128100440806c5f017078818644a89c007e537950002e080015b0104dc801e0800d8d026b38804e08008e18d975c820c080033d03626c803c02804c01020b4fc80028208ed80054058bf000260ddc54000a0805a4d000810807a2888e4004c080065b004e84800c0831f3700006c804208002831fde08800208038e3000fdc8070092db4001e0b2e7802420800dd300678480b2080008b2afae0827215eb9c003c080bc830024ac80100800599005e74801808000e50800259021e650006,
  0x800013080003dac77414004aaf2c8008a0a584c00621063a00012080ace1004f54801810b35c00babad6a801301759c8015c0802737073500854e03be9400280abb80500000c802a080101f003840808086d040002e080296900179480aa225f500024080153d00318880701140a8007404db0000241150e8007e0de7240090080118101a764800a0800a8100d2d88032122534000a0b50b0007e572a240062080d10000a1fef2400180803b7b001344801a080121f2b81288042080365300b5ac805a59b0600042080de7d000154804e6cd580006405284802b40802fdb010270811a08001b108003a9026835013881992c03b208005ad75118880480804c99004158801a08001a3021e0c800c0805a1300463c8012100003db9e648800a0b0e2c001a19d0000046080051701785c801e6f4a880024080000d1dc13080300805999000f3080f0,
  0x2e98c01ca0800347120e1880be0800bcf004b24802006f5a40034080010f12ec1c8044026e1c000403f0b400120800c5b004260803e3fd6ac01f2cb828000e8080001d544d70808c08b562500003880eac6ecbc019008007ed06558c80326bbe4000823c2064014608019ed00b15080a0080056534239080148bb448001c0bc2b0004e080017f73e45c80487cfb24005a087429f0001b08044087c21700002880640800b5d03ba608078080047f98a7b0803e2491940030080052f03d00480e4081e3b900037c81260801003012500840eb373c4006c67d38c002e0806c3101a190808a080e61d0019748042028bd8000c08006bb247200804e04d34c00cc793794001a1d47a8000a0807d090003cc800c088272700003c803007629c002a035fe800fe0525040004082f04700089480560802ac5010e38800aae92f40012b505300008,
  0x80eee1000534802a08008db002f288042088e3c000c4e0dec0002080013d3f9b1880040801087000ea0800208004c1015554805208026f50036a8802a0807d5901871480b408006851174a480560801345155d1080cc081c3610000b8804c0800f431bc7e085b8395bb0001e0800b1b005c34803008c631700002480120800bb7007e90801803d200003203e2fc001205c8a8000a080021d0075cc801208050a10111c080140830c830001b880460800bfb00209480d408905d5000044804e08007eb002008805e06ad04003c1800013454b84809208001250a68108084276c28001008000fb0496f8801a0d3924004c0633e40054080059f004d348024080006d2e2da480140800251027bb4801e08038b7001f18801e0800f47019ce4815c024fbc01c8020b0400ba080a379000410805e14a53400ae7e62580218051e08003629986c007c0976c9300002480441e620c00dc08070ed00021c803c,
  0x800d210220c880140a9af000060481f400f06479e4006470143c0434080009703e594821608037f70740f88198080215f016fd88078080bafd002d68802a0801aff001804803a0801b91000ae0803c27ac380066083177d00035480125b5738002008039bf00bcc8801c08007c91aa3c0807e20cfac001408025cf002a748006080428300043080040ef568000e08020e70020cc800c01e46c000a08017e905f1c0805a067e8400860800aab73010080405f5080001a088cdaf000044806609218000403f6900004208009ad027f24808406c36c00080c90f4004e5e9a68007c0800fad001dd08048045540006008000ad1a298081520c0cbc02e008c63402180985e401680800d4f015d2480700328bc00d42f4674008a080139f015f80801e1750b4003008027c501d2048082080f8210005a0800e141544008808008e90283d4800c,
  0x8004cf003b2c802e080083f1ecc60804e0738cc003201c4e0008408337150006b880b40d2370050208002cf006ad4801407f6f4010202a94000163d20540006aa7d980036080e07b00044480140801297000dcc806608041bd0009f88042083d4530000dc809a065730003601f13400ec080135d003fdc8018454f6c002a081cbd90004d880280828337000528805ad743e4002a032250001a08000c12f734c8018591914000a0800f25073a58803202ac9400060800af1101098806a0801edd040c8c80c8441d3400dc080040900c92482d0080c11900075c82c40888b77000054800608062dd00e028800c080023301e00080089ba3100024047bd80022080eb610003cc802010679c000a0800761501db0802c0822bbf000428807e0a7c9c007608e0b7900003080540858a8005c080127100635080302635f000160c0a14002606c9b80010,
  0x1b5094000c24678c0066080179b017880802658db3c002a175ea000540812fc10001e8802a082a0e300024480160fe7a800140802263017090804250b6c4008e08021fb0183308068083431f0002e0804c05c6e80002080186700aeac8028077c4c001a299600007803943001600801aab01473082e423bf180046a316640008080005339c974803608049d3007880803008001d3008a20800c0564f8000a5e6ac4003808006fd11fb6c8006c488380064040950005408084250046f8801408063b3000fe081420800e7d006c0c832058b52400301ded240118168984000c06140400125ace700006368d2402360801f850ae8f8803059d6c8005a13d764008e0800b030f9ee8800c1587f0004e08003770047f480320910719000050801c08023dd0024a880021057340046029838003e01e4fc0048,
  0x9fb3c001808007ed011bf48022080ad45003300803631a67c00020801159007c30807e116b2400520808ee70039f0800602cbd400420743a0010a68d40400cc8436d4038e4da40800320809aeb001c54801c63965400029f74a800b810da780032404324000c2e331c0004080013d0be89c804408008bd002e1c803008001990365748018c815bc000608003f10a1fe0803c08a862300002881ba01a0ac001408057610271c48102080f403000a28801e7856cc001e0805a0d000730807c0807f3d00d668800edb3f8c001e37b80000042e0a2800320c62475000004800a080002f08004270bda81000c01d38800540809faf0006c080600803d9d00060080e408001a308003e500f22900020535c40018461aac00f408065ff0003cc805c08003770800599004005006a0800aa90a18b0808a2003f4049808000df1602fc80621978d8026208009072cb65c8030,
  0x80178d296e688014082241d0000a080042c1dc8005008014990036c88036058154005408019fd046c7c802e2b5498001408045f50232608024080191500519880060429140018080b56f0002ec801e08c18dd0000208042080006b080039704de55022004998c0054a9ae440056084e78002e09ccfc002c081092b0001fc80361429e802280801f7b0392d8816008019b500166880d20800829064a4c811608016070f435880a80240280004081aec90003f08020086a901000110801e080599900e9e4807e0363f800168fa0b40020080109d002b64809608006fd005f6080180801c4500d450802404a198001e08003cb003a7c802e8d8d3000ae08011e70036b4807e080127100994880320c484c009a07f920000601b9cc007808115ff003c3c80ae0810e47000948801808263330001c88024ba087000e66f69ac009477fa8401e840efac0076082266d00012080b6,
  0x81d9e1000a20802a62fcdc003064581c0048183fe400143929fc00400804f910025a48024080006704f77c8062080006d1301a880e2080d8d700108c81b20713c0011a063b140406080004708001bb1f6f81003608003d745771c8026080a6e7000a18804c0e91f00002061fe4000a08112b7003a98802c08181430007c0819001a460003008053830122408002091f53100001c801c08000b31dfbd4803c02a12c00080803635003c64802207beb8001a4c90640052084161b0002a080420805e8b01b7bc800e64b64000be263c9400b008030a90008748010b571b40006080013902893880b408024cb0f6bd080e60b965400a80dac9c040c08000a723ed4c8014080139f20801c800a093ae00056086f46700008c80123dd770000c2f73f8000a080102b00de6c802a0806b23003210808a08004252c8b84805a14458800fc08012fd00435080d20916740012,
  0xc4edc000c0807807006154812a08003f1465438804a50a18400ea08000c70800493027fa100a006b8200042221a0c0078080017f0265a48038284434003c08000b5080025f0eb65500342dbe2c00b00c3c8bf000004811431767404b6036308004e08556610001e480047f3ca400061d3bf8000c08000b506afe080360400d4000e2411f8005e2153c4004e0800709008e8080180800a3114c310800e12ab64004608016150029288078085f3350001c8800e0c700c001601da9000780800151027a80803801dc90001614ca24004e01dbc8003e03d21c002808114010007ec80c07f4fac0164080016100ec54857008001a5015f7480643cf8940020080025705d134804608167410000c08062ce4d64002a08004fd0b05e8800608001a38a6a248018243044002e056e50005408005950f745880bc080016f080023b025511001e16adc4006a,
  0x7e67380054104e8000262522b4001e41e1d8006c10e460001c502f98005a208134003c08029c30020048014030fec00f60800923c5e078808203012c00c6080130709ba488368080244d001bb882c41940c000100800b230029a0800608000c501a93480360800c730017288032074b7c00640800b7b004974800691317000ae241554000608153d1002ef88086d57f9c0018028c3c00b408113e3003bfc803408e7607000054800e0888e000100294c00008028bb000120b1f9400645931840062cb258000402bad00001208078e5002f9480800804b4900046c80640801f9700c474807ec1a058006e0831cd5000074808a55a828029e0ab7bc02ae3cb4100022843e34003e080875b000d10806c214c5800160a75d400060804cf1003840803c0804c93010ab88020b001e8008a,
  0x806fcd0025f4802a0fbc8000823dfb54000e40c420003639b7440198080a3af00607c8130279f54009608a660900004880923a6bdc02b208001c9080035904b91100780a7e40001c0805c87004f6880186a3ff8007e37b384005c0800463070d8c80b20800409143dc080380802f0500937080580801b2f002be0801e080169f001b54801aa2307000180808c9900038080340801933002268808609d8bc004c08002f90077ac8050292334000486000400420801bd914275880060d686c0012080084100b148801808002f57b9b288030080749b00b658802c0dc0300040080009508003c707b211000c083f6fd00007881b0159df800f205a13c029e08835c30000d8820c023b00015a325bb4009001c01400603d7f04011615214000121d9b9c000c0800493049d44804e0800e6b08e0a880180801b650009f8807c08000110e64c08002080004f08000e9088d75000a,
  0x802e2d000b40801e0800a6f29f8ec8002076880001298e964001c047cf4008c66fc640016477de0000c13dcb80048080113901c5a8805607f094001c081aa9b000234803208058c700b830804801aea00048a27e5000100802681025b908036066d74006e027118003c0dd410007009471003420832bfd0000fc80180802dc5019f2c803e797aa0004e0800c5f0547ac8048084dc4002e080033d074838802c08004250a580080282a3150001a12f46c006c081c92d000c7c80c024ec6c00820785a00032080c02f0075bc803a0b1ac804be07efac003499864c00540906840014087e56f00007c80160802615032b68803c080539501c2f0801813fbc0002c04c31800ba080063d00641c80be0813751000a68809c080001f08000352817c100141fa8d8007601b054000e1830700006080d23b0041748018,
  0x8001614023dc8028281ebc006008c701300002481444afb740156080019908001c102c629003e08080db0016ac80421452c8004859df08004608002e7037adc805a080172301c0988050087c2cb00002880181bed0800fa24e9f4004e080096b01897880080800a3d027358809a024a44009202710000360800cc70099dc801e087ad6b00006880360800e59070d9c8070080056500c15c80c6080280702838085d608004bd00ba0c80c6085f25b0001688018080001f08000c516e2890024080263f01c6b0806e0968bed00001480a00803805005b2c803e02696800648cc190001401c71800161c281c00e006cfbc006a08573ef000048801abc12cc000a080016108001a509ccc100081248d00022c8ec740008080065504a9d4803008c06cd0000448042080007f2bac6880a607d67c00de0801837087f90808c025988011807bf1800d4080438d000e0082860801acf006edc837467385c00a6,
  0x8001c103039c82ee0804a5d01db2081aa56247c00860e0a80005e331fd400f2086e5210000e0801808022b7027f50802242579c000c23bc74005008011ab027064805e05d7f8002a08016150d34dc800c7e648c002608003290b7340801e08016191ac87c803c08cb6e3000014802a02d158003408002870a3650807e08005db00a0148012080963b000d5082660615a4000a080064700a17081aa080098f012eac80ea02c32800f613c50c012c4b4ddc005c08a7e15000064800a080040f00cdc8803e4df0b4000c05c88400307fd764038219cda0003201bd3c000407068c003c01e14400060e7270008c08001f3080040700dd6900161094340014080e4230004cc806a0800049036870805008018c7006fd0800c080013701191880dc0800025080011b12c00100d4067b9803346001b0003204b8440012081edbd000a28808a0802b3106a994803c,
  0x8033d303f280810204e50c02ac082288300065c8078080210d004fb480300888940046788208001202d4ec00f808043f100e41c8048080871d005d5c801608000d304a3b8803c0800d1f051f00803c08036e30185588006080031d01410c800608038ff003f3080140803ab70021c8808236f8f40062080026b281980806436fd98008c0c4420002a238d2400642f9d6c00ea13be7002de030d3c017e08003d12cd49881f839c04800b0052718001008011a72e9398805cb27510003aa3d87400260800ad9049a50800c28bec8001e0810f0d0006f480640805df1001f2c805a05c94000440801a2f086fc8801008007bb073db8804e081c8c50004448026080006d059290801208061ff009a1c8006080348b0035808042080012500f7e480127cffa80298080939700991880144d1080000608228c002a0800e4b03dd60800a080398300164480320801f990142a88076,
  0x836cbb00011c80e40cbd0400b4080006b08004c7067805012c0802e7f02f0e480840802bbd017bfc800a884130000c08003730157c880ea561fb400ba1260300050080044f08005fb0088f1007e76fc64005e08005ad00d12880501bc51800760308c400026cea88003c2096500024154f28001608055510012e4808c4ca984015a46d85000a20b43fc005c08000bf08003b3058c9d00d83120bc032208000a3029d6082b2082af0100012c80a8080d2650003248084667614000801d504000c1718bc00280de9cc0026081b52900022080040ea528003c1607a0005008001f7d66fc0800c55cd18003c08001cd04d0b0803a15de54000682f59000020251d40036021f40002408001395f1ab880160a696dd00000c80020c2d6800ae080b8bd0023d4802e08017d50246f080a80801b4f09dec081280800fa121e4b081cc0806c83001128802c,
  0x8016330068f4803c0854f71000054802a0809e3b0009d88030080136d182c88802a0831805000654803e0804327004078805808011c5001338806c092f10004a4882ac00460462f0014608065f300034480660c45b8003a08142c90018fc8054055fbc003202106800520dece4008c0276bc008a0802b69000548803ab15f1c00ae080035b01c6688024085cca70000f080366439ec003c08000a701db2c80180801e13004464804208ad11d000048806808219f10006f880220804a7d00480c803224bb60017408026290017c88268080317f03cf7880540805b8700fe4080a80803d75009a50814608016e10b82dc802e08000c71730e88078080083f0a9068807e080079f51dbb4811c05a2b4007e0801c9905e768801e03dff40040c47b44009608002930e2b0080300810073000ae080e40800ad9018948800e080093508f3248012023098003412fa500014034a48001c167a30006e,
  0x81948900027c8026090ff87000010801c08001150d1178800c080fa2500030080300d7fa000124a8e3c00840804bbf00099c80365c1a38004e12eafc0006080006b03396080842d29b8002c0801dd710ab00813208054b3024f048016080555b006690802408009850036a8802c05cc50004c510ee8000608002f9489204807e0d1d30001e08001fd07e41480360800b57001b4880602fd07801520894a4b00002c82520800b6f23db8080a29d08a4005e08036e9000a8080481198b0001e0802203003e94806257e71000f0080132d0cdcf083cc080042d006d888004080ba530069308036080c487000ccc801a082e9bd0000d0802e080006d080016105cae5002a0800e7102cd6080120b241c002a08052430021a88006212bec007e0818e6300012080240800067080017f0f0bb900181b2778003820b1d800e4291770017408000c50669b880e408002231259c082fa08001af013d44800a0800fb303eb988012,
  0x800b9b00c420803c080038f15997883021333ac00ee0454980158100000d531388c0880806e3b0007f8803294ce4c003404a4240014026164004e3b77e8001c0800ce54cc800800260f8740034080010700d86c80800802e3300071c8004029a3c002602894003700825501000ae080080800c9d00f050805e2b7ff400421a4e10003e031bbc00300827e590000dc80e408b330b00001c808408007cf02e054802206d260001273bda4010e0802333002d608078080df2b00777081340805afd01d0d8811a080a10f00164c8046080787900082880247f51800032080194906ea94800c13a09c001c0800e570dbfb4805c14044c00160a33980060710ad8000c0800035986610807a08026f50054ac802a079f58003084b6a8015a0801c3d02d5f48020083d2410001cc80280800a67031524800c08030a3056fc480480808d3700db84807e08005ab009d808072,
  0x80067f02f93c84120800251012660805a0c768c000e0800b8d0595f0805a0800f7f0aeeb48012080008b0d4338808a08030cb00049c803a08019a90129f08020021d90002a0803a1301167480340800c6d01e4a480382734cc006c080061f00655c800601ee2000362213a4000c0409ac001c0943ce9000024805a33c3f00056080079d0c48f48022027e400006368a84000e0800d3d006688802809216d9000048809c0800d013c93f080500815d13001030800a308a24001408e9fc015c026e3c0204080254301726c8174100002b21279480701387bc004e08019b50013b08062081c8c100040c808808003b917d15c8012080189d001998800c74c280000608000e50d1d6c800c0828b5500015c802001a96c002207dda800de47e1f40062086d7c3000068816e7620ac004c0800737037cbc802c052c54012c0800089080015b03d8bd006a1564e00050093bc00070,
  0xa6471401ba0800907761d30806e932c2c00400820c3f000ffc80060801f5109e7788002080990d00f2548010a3f6bc001413c00c002a081d789000a28805213f3a4000235a62000060801de1008c1480d00800dcd07f6ec803c080069d02765480200d906c00640f0ec4006808003e508768c814e080051700673885280298c800684ac828002a0804a5d01f45c803c0c082d1000004804e08006fd00f4c080a201e704001e04edc00004080139100904880421385040012103d10006c08000bf029a188066393ad4007e0856321000210807e2212ec00360416e800200800655233318800a080189b000b04800c083ec99000054808a08000b3080020903748900080800a85003268800c0800373012b60805a736fcc001202d368009c162eb000606132d00046030e94001e0970680020060f88002a13921c013c080f15500506480bc,
  0x8000610800071069781003e082db1b0003448012080051103c6e0803008002c502d080807e084183700013c81c008551dd00006c80420800125080036d00cd81001e08018350cd854800c44118c008c080089fb3abb4816c0874249000024806008042e300f47482ba08152a1000478804808006b9086768803a08666ef00009c80320803565017ea08018080357b002ef080300802231006c708154d9c6c80036082a2f30002f480740801645013cf48052080da71005bb080ba08003df774984801a47c518001e8a06d40006080049d00a2808046080152900ed6c8036080adf5000be880420800aed0a72ec8086db93f8000a080766f000624801812b4e400c8084e44004806007c00b40806a93001e6480040805f570012b4810808003fb050f7c801a402ee00042083026500010480401aa36c046e080413300150081b209e6fc003a01bcd8002c092e100006080041908006790036c5001c1bc1ec007e0c7a7000561289b40030,
  0x8026dd06d8ac80426a97800052194064017a08008691a2f9881760837b6b0001fc81e408022e1011664c0fc080010f04070480de0800107019080806c0800e7d307a2880c2023254015a5787300086080add10040348022088194f000060802008363590000a08030027b80000c08000b31f40c8802a2d0d7c005a08000a3080013d0749e1007022f680001a06a93c00400800bc30949d4803c6702cc001a022ba000b408006a3012b3880540800dc70df9f0807208032150862b482c80c402c000e63e7800064110388003640695c00a29709c800f23c6cf4014aa7f1b0004c1f32480024082068f00045080860805903001c6c80040800d8d009a2c801e0800d797a4ba0806e0324640064080230312bcc4812e0b0de0001c0802c41002c2880300805a85000d98800e08598f9000094807c08004bd002ebc8018080279d00168c80b6025e88001e62f0bc002e,
  0x80089f085e68825802c0a80322080085300756c8032041c30002208000530305f4801a0809cc10004d88022080023308002e30163a5003009f39c004408000e90464ec8028080033d006d74801e080032b420900803e0801625006e2c8028080188f000f0c8060035e8c00740800e212857ac80a80801591001e34807e03b8c00022080470503fd1480087b523c000409f371100000c801208000a703384080aa081b3fb0001c48034080e6e90008048074027484004e080189d034e8080780a7ff005e008234e3000090812c086b98002a4f047c0036032928003e34a774009408002e706ab3c803e07f5f800220800679005bd4801e0823cf50000a8802c100c40007e2b3b74003a0801a6b042e10803e080020b006ee4800a0804445000e40801824c510001e08007db00243c80560803b8101f898800608002dd74ece4801c4569cc000c237ef4007a080035f08a4888012081f2e500067c8018,
  0x266c2c007603bd00000e0296140042080274d000b6080600807b370174a08012492bd4001c08051f502e8248012146b200068080153707a3908064080024100b3288084710580004e08001e7062a9c816808610c026c093348300001c81a20803d190054d8802a70df94001a0804bbf000f10800a45adac005c28000059c1c34c02a03d7f0001008000bf043bf0804808000c5080011b06216100627dee74007008000fb1e3ffc828e0801d3f0017a080ba08011ef000dd480680a129c005e080065325d5e08020380720001608016e1002a2480244a16b4000209ecc8005a0ff94c003c48b69c00721cb5f8012c173e40006c080018d2d4918803a159a14008a02a7e000e607a2e400520197d0001485ee68001202810c003ca5573400180800b9b01292c802e080129706ff60801e0802e7f0072e4805c080a493000fdc8012,
  0xa892c001c08037a3004164800e08001a50e43c8803008232510000f88028080b37d0002b880480800fe92cf028803c0431d00080c1d75001ba08a4161000084822a080243d040e58807c27a950005608002ab0f631c80840807edf00042480220309d8003003628800080800827006b08800c0800a85001e70801008b26c30000908006196b3c007438890c00760800bc31521f0835cd15618001e0368ec000645d1900004bd41e8002c0800251014810801263a90c008ece3af0003008005f30336308012054444000608181030015c080260806c6700c77c804e08421f1000488814208001c9019ddc800209c11430000108012b5736c004e08024f5000b9080a008000e30973b0801208069490007a48060080051500413480a83eec74024e0834b55000880828802cab001020804a1d0004ac8010080244d0092648006080151f0047408062080016f3276c4801008007557bfec48038,
  0x80063d008bac8010049b240078033414001e0800293047f40805c08005c91e1f488012080155f040cf4800a0aa550000e0fe3d4002201ffb0002a0800c950015cc80360800371011af0809c0f1248013a08001fd014bb480b20800ae71190a0806c080021d021228802c56fe7000fa08013d5004ddc806c99b76c000c1b6f3c0198080047f93c8f4815c080010101e47481560321d800ba071f64000208002e7042400804e04195c0006088c02f0000b88042080bd3500067c807608953800140800641003440802a08007b510e08c80a204d15800ee043cec01e805a57400a60c0090001e08859a5000024801a080bfdd0008c08066051074001001d07c005ad11f60000e080134f0d832c8012a61620000a08008a5952d4c8002879e0801380802947031598838252950c00300800eb702d99c80360804b3b0003d8800808018c7043cb8801e,
  0xb7d200002080009d08002bd0a25450058080bf710014948192048dc8000e080115900a21486f008006cd15a0cc8052021618002001c0d8000a08035770089dc808008028ed003d4c80100fbb74001408005cf0d1b04802245430800380a8071b0000088018080032b08003f10191d9002808010f3007b7880021da7640030076594000c1b0824001c0807991000264802a080ae2b00027080240803a2b02dac8802078aaa800100803bc30049f88036080018d9080ac806c08002ab1dc25c80200804aef003b8c800c9c7edc001c308db4006608019311b8e6880b4080009d0bb92080600804289024ea0800c0b2fc80014076ee0009407c03800c20800c1102e174807650c35801523b9d040040080446f01af1c802c0800fe909236c807c1a32d4027e255b48022e2cfb9401ae08019450d8ba080a416ea8800060806d99001a4480400806c5900b214800208004a3034ca8801e,
  0x80017b1020f0801208156f10033cc8050026084012c0830799000a3c80ca080036d0997e0812008003ad0880e0826a0839b5900005480d408024cd022c7c805e8c9208007e08000e308003c701dc7d004e0802f09053a9080420d698c001a56f2e8000c080084100c880800608068570054bc805e08001eb03c6a8803857b7580090b57a88000c08000d30704b0813e080832d00d84481ba08021c70e71e0800e0817849001604802e5dbc58016e350d540072312648009603f0e401820800515006ce8804e08017b900256480222be048000608a62d100009c80a4080013909f73481920802b97002c20803c0800f170010e8804c080156501f3b0801e03986400a8293e14001e080011576cea880660804219000744800808003df25b244802a4de658005808006d30047e880020a4f24001608019b10127f88056022e7c000a080244300a908800c08005e708e9e0809601d4fc00620490300028,
  0x68750000628643c001e1937c80078082208003c0803a2703f020800a32f51400444f6d44008e09184800780803229025f08802a08002390ee134830208004090141208006080160903e93c80660717c800720886b400220805d05000720803e06f5cc0030164fbc00f6080a141009a5881c6080003d26e17c814a080102502e6c880020800a6f001874800c020e24002a080036d00e6d88022080425300069c801a080079d080080f0022910022080016105340c8006ab0600003c3405780012080191b056d3c800808005b308ca648036080534b0346d88060080a6b500714880ca080628d01515c816acba2c000c45a17e801940f0cb0005a3a7aac0022080082900f67880840800b515dbd3080d408013492fccc88060047438000a0216e400240804633000f2480380800e9b497bcc80180284d400ea08002c5b080b88178080007108000a3514e19004a084c83700016c8022,
  0x8075a100625880560721cc0010080008308001a50281f5000816c3240010080577701f05c80240877b0700003c8078080b7cb00189c809008000ad46f77c821c06816c00e40800f67082d64801a31c5500100035df0011687db0400662f100800b20836ed100023480f0333504013408378cd00076c818a080214902b33880920cad14003a080103d000fc08002080028d013114801e0842bab000500800cbe10d8000c08ae21b000070800a04a1240012080120d038a48807e0626ac000e326f8000460c4bb402644f9efc0026080f4df005560804c37c42800d8118c3800fe0dc25c034c08005bf02937c80a80800ad999d98c80a822977c0068080183525bea480480802c3500159480c4080154909eafc8014080149f001cac803c080811900cbfc800c085640d00005c8012036e200078080002f080032904beb1012a04f9740054080009709c54c80ba0282c00038,
  0x8bc785000028804008003a10040c8803008008f900c5b8804828384800380805b87001478806404a970002a0800649009dec81a0080036d06e4d48204aa1b54008a0853947000100814a080210d00f52481c80805e2b002ac481500807b5f00430c803a08004432fb938802410308000021297c400400836eb30000e4804e0801aab034aa0802607dec400d63ce68800260800b2d07d69c804c391404000c08001850635c48018069c54004e662ca000063d803c00547e13bc00420b5b78006e0804c730034b483cc08004e13e7de480967ee1680016bc71440012d0b678001833a18800120807b35000324805a0635d00030080002b0800047088ef1004a083e8c70000f4803616525002ee7b8c440196080130d04aa188038082f280054080014b080016f0301f1009c080bae3001fb880186bde78001008000e903d158802a0819963000e04804e08004eb0167888030,
  0x80033b1ae9ec804e0800061080006505d6f10042080bd9b0003cc813e0809a4f0024f081500805cdd000270805490ef5801f208e38c03720814b0f0002a08002443bcc002808275630002f4802c270f7c005207ebd00002080509f00f32c800c080017f00a0048010623bbc000ed599c8006c1f7420000c0807d4d0066888090080035908004eb012479005e08943190000cc80485ff34c001e0800017b35f208026a0aeac004202d290002a0800469031fc4802201f9680092039e54001e0800dab026ea88096053aac000acd66f8001408002b300dbb080fc0813f27000c8880160261e4044608000835a8740813608014e300e3ac80f608091f900952880508df2c8000a0e40e4005003cf44001c0800251080028d060f9d0032d4c198003c46400000960801079002edc802e080006102b3f8805c8b93400048080025f1888708028080015b08a060801a08024670422e4802a,
  0x80a74d00cd38801e08201790004d4801212e05800021b127c002a0801ddb001250800408000ef11b2a8802408000c525c0e080184862d0000c2e204800300803e2300e2c88014082fa7900067080100802e1f00cdb0803021fe10002608474c5000064809a055bf0004e08003cb0c2cdc801208067790004b080320800b2901b1fc80280c9b940012043638000c3e2920003c160d2800c003c4f800480d20a800140801ba7000ef080540800b7b0024088078080017b096ec8802807a8f8000c081bc850000f080800803d91035b7080fc08000df08000f131db4905fa035b4c012608017cb0298188028082914d0001f880120800e2f1633ec807891962c00442e3c7c007208192800100801ad50010688020080078d00e788800c0b3c30004601cd1c0018080013301e95480140bb609f0000048010186a4400062cf2e00062080a2a900131c80480800455048a1c80a0,
  0x80298f00a5e480126cf5a000daab3e0c00c008123e90005bc804c0800e0904c8cc802009739c01ea09588001100801c3d009620811e0800115080036d02cdb5001808013430ab18c821836f0bc01960800f670018a8801409195390000108006080163d0016e4800c080222b012dfc8030080b1d300058c802204d38800060809299005f648008b4d25c0040085e0c70000cc800c08080db00f204807208013df003ff080786d6b60000c215fe800444ee38001e002f5c0030608004fd00ca0c81481721f40014b5417c0004785784000608001eb0aed08800c0642f0003c08012af00256880261a1044007812607400765edeb000480805bfd003a2080145a7af800521f4f7c002a06408000f0087a64500006080bc085323d000148803c08538b5000070805a09e794007e080103900790085160806e950181b4819e032ae8003a0800a81004af4801e,
  0x826fd1000120842008009491511a0809202920c001e08001990bae00803c2f8988006c6a0f30008e080883d00083480120808bd5000330800201a1bc007008003f10055ec80242139fc00141cccf400180800b5110b91c806a0801d5d00b5388038080040900a40880045f8920005608e3e7900004c80180856af700002c80060801091021d58801845f238009a2b25ac0026080273500557880a8105548008201f1c400a408001bb05a0c48024080470500061c807e0806a91001828804ca6ea500008080003d8da880800a080009d1c53e48066073e6000780906f0030e147554003a08009251b4fe0803218e6740016187890006603782402c6080db3b001e688018d23c0800240836c0004006ef40005a086447b000264801809f7d400301129d4007a0294e800a6080642700579c804a080079f3f8578801c0801a030838b08036,
  0x812a730006b48062023c20003a08053db001554815c0800449046464818c08007cd00501c80e4081f6ab00090c81740f000c01020800f7f00e058800608009070520a48002083613900011880180815079000e48804e0856beb0000f480420801a69044668808e080159b003084800c08111e500414c80b6080392302aea880180805cd10002c8802a07d8fc00481b07cc000c080023300cc5c80180800bf50058c480eaca8c8800240800397136d90843c0800ed553b5a880240800e5701f830808c0805419004f7880240801ce1001a3080466a09ec0036082d667000138816ac20d94008a5b1e70000c0803fe902a9b8801c08006b953b9e0806608003b90b97e4814c085ff4001608000970a443080181ce2a000140d78a800181aaff800520cbb4400b408022a300c7448056080d82b0002308052d06d4c01e2080009d59126880460b855400a443c72400d2080174100715080222e4b140006,
  0x1c51001c8088720008e604d6400320818739000b20804c0800a85008118804205100c004e081825300067880082316f80012086296900004480be0801a4d105ca8800e0800503004f6c80d82c68dc0048080030508003d7015f7d001804eed40040086d18f00008480060803a15016fe0803c08000710b92c880060801afb003804801e081fff7000d208036080170900b7e4801a094840001e08010e735fa3480be080a38700340880980801633002848804c654cc002b2082db4b000ad480de08003a10cb52082162cccf400aa080018d8dd46080fa5693dc001a01f388003c0800751064f00801c051a3800543beaa0004e13536c003008598870000cc800e080527300cb1880120800c951b11ec805a904b1000760bbb3c00140803f0b0142f480a20827f250000c8800ca89a40008e080122b113cc480626c33a0001e02827c002a08170630003b081a2080076d07449c8174,
  0x847be7000058806a08753cb0000cc80983acc9401020803b39000ef081da02512402260800c890012908128581d400078513050009008033eb00097080280800611387120800208335c005408078bf00aae4804818388c007c08001cd38982c8068080349d000ebc800a0801381003a08800c17f070008a05f784002408003ad008bd48006025b480078080187f251a4880aa080011b01f07c8066080fa5b000128820e4b437402ae0263c000a00806f61004c80808ab0db0400c601ad6002162fd39c006c08001bb0217d4806e080051b004400801e61f4bc00100800b7b0036b4803231e040001602fdb40030080003d08000c1a2cd15007808020c5000864806e0800859005138800c0801e2f002530802201eedc000e080020900b71080780bcc800018c1fc100012684afc00040e36f40056085b16300002880b4080146f0b36508106530454052a,
  0x80002b08005810738fd00480802db300183c809e8625e000280800f4d00861080020800dfd002924808a0877a7f00002880be08012b502010c81a41f494c003c080640300d2b480369d3fb00026086a9a90001e4804803b8ac00221d83b0005c3cf118009a4d3a9c008c02765c007c742bb4003c572acc02dc0800053080021d11c13d013a875ad000900802a2f022430809c35c5e8007e0e171c007c03470400c857d45c0022074f100018080010d080020b0283810084080d6c3000b58804a080bfe100014c801e0800e2709861880cc0800a576703d08082069b640210080045d0457a4805a080058f004d58802c08028d50192e0801c08097370042a880b03c332800c4bfba400042080c731000c6c81380819111000f6c8042c8bb1800740800f7f02dfe08010c141c0005408003010053b8801a06278c0012080356f079c40802a03f7dc000c0de71c001e,
  0x30994004e04a5400004050d180056080157f01731480423f8308001c1208100020a6e010001e02db24007608021e5001818817a05c09403c80801c7300171482049311a4004008000490f9354800e08060cd0172c080dc02a76800260e162c00640800e7d11a4a48090118d4c00680fd42c004c0806ca1012594802608016930011208060141620002e0801e490017f48006080012506001880309b6088001e0800a61170f4c8002080040f0686c8801602db94003c08108110036cc80121d9f700002b69d340006ce3c8000ba08018a70054dc802e026d9000660800137043e2480a2080affd000f6081e808013d900125084b0bb487001c882f66000a208001e721dc8480340800c0709f0cc803c08003d7863d84800c080222b01d604801a0800089080031d01d8d10004080141b0127f88026080281b028afc80341df9f400060802d9d034698801e,
  0x8d65bb00002080120c12d4002812cdbc01040806c7d00121c80249b91bc0042081a099000d8880049718b0000c027a3800440c69100034082bdc900007880200de1d800d8080eb9d0005a880160803707005334806619a52000140811ba9000338800c087bba700002080240800d2b1a51a8801e26974c008e080229f009e40801a03f3640034088b1f30000b4800208043ed000920802e08000ef0216b480723c8fa0000c0800c9d00490880261f1a7c0024084fb430000bc805e0800199013008808c0800269034de08052070efc00c20802881001328806a25cfa406a48b43ec002e22d940004808026830361b0800608036d1009a2c802c08044a50183ec80060bc2c00016080224f05175c801e08004e100ceb88068054aa8005a08aeebf000074802407eacc00220a16e800d8326ce8007a38ed7400a018fd8c002608007eb008ea8801e,
  0x801ecb06d000803402938800360800151b9ff7c80124e985800320f2e9c002e08022b70ba40880482af558009008019ab1fa778804445737001c2080071f00482c812a0300480030080ad8005408001eb0525f08042080011508008e100cfcd0060080dcf9004b848050080006107075c806a01a0b8003e082248700010c80ee01e960007855a550006808006d34cf0a08058034ef00074080035b01a43880903fd8080078082255f000068821a0344f400080800b9900162480040801f6700624c803c1e0d440020a1d20c0024080020b017e1c800a0423d8000c637d40005a08004ff003894804e82e8d0000e0be88c001e08000951f44b8801e093f7c006099fa340012080a76f001ef8801001dd480032029564004608035b7037d28806e0919ac0060080026900620c82560808bd9002a60851e08001cf080025f0087bd000408181f70019d4803e,
  0x80327b01370480080972ec00b808001e70d824c8026038f68003c08004c1010040805208033ad002c34801409db7c001008245d500009c800208002333f1f10800a21c384000e080243d00e860801003ed000008080023b97f7b0803408007790123188032080047f004c5480dc3f30cc00d2080016f034e188036081564d00143480060800125080019103fcf1003c080084158cfc880203c4bb80016b8212c001208007c300baa88074096658b00002084f80803c17003bb08054080052f12422882d69310ac000a08026ad0860888002081096300040c80880802fdb065ba4807e0d08d8001802ca18000e0e1fc400160de78000500800eb907ad2080100288c0003e0806ceb00046c805208005f3394020802406a7e8001e080016709b2bc8020153db4001008104e7003bac800c080260b01f4dc800239a960000c08045550008388058398cb8002a93a91400ba634a700008,
  0x80560b001248803c4056f0008a08012cd003c0c802c049ff400be080061f48d69880ba438354001a08028f7001b4080241daa88003402f1f0000808034e10005008004d806d8001e8b443c002608000ef6041b0805a06f7f4006c0804dc90055dc803c08000d302239480ca086c39d0001088188b6cb8804c842ec680100075b28005a0805c1d009a14804403e114001208000c508000c70da459002a08024b5006b14804203f40000160801a4d0321cc80aa058e8000940808b5d011c2880363f5bbc001e035e50001a080341b00083c804808009490045748004080136700243c8038a282e400300800161015a84800408006df003abc800c08031c7023b8c809c08022670049d480f20809fc1006ad886de0815faf0010cc8064080121d002904800c682b840006080035f13e4b08014080f5c90016e8806a081c03700009c80725e5810003c09ff7800208ee478000a,
  0x63d4402e86e667c0230081d7850000a480642e0d6400cc111a2c000e066398001e0800469004804800a175a58000809d8c80016038de400b413ce24008a08002e70e31c0824608009350059ac801e08023f3000e588026081016b00062c8054080024b08005c90122cd000437e39c0032231458009c0800445412e20801252c96400e41078cc003c080050b01214c80a008030fd02e6bc800e08011d70ff26080d69a0fd4000eb9f06800d80632a800b40b114001ea02bddc00ec085cbd300004c802802993400620801f4b050e008016b0169c004e08f0280006081829300036c8098080022d01facc803a05a6d8002a94fc8c00360800757017a18800808034ff06d89880300800977014e8880126f065c003c08003590192dc82b61ab11001e20802921021484806408048550375cc80543231840020080215b000884800a,
  0xb3ae80094080028700f5a080bc15c4d8002208021af01662c8062083057d0000a0800c48bed800846c484000ae090c57100004c801e07b398014408007270020e08106087c69700015c80060800bfb00223880486ca4280012081e313000fb4808c02644401ae0212a0005a08ac5d100003c80b60806d73003040804608670c004e08003a1180fd8804e081727f000ad4803e0800acf7a6980805808003f12811908248bf1f4000be047f6400f808032e900a58c80a80290ec002e0801f390abe5880f804755800300801369005578800a0d2ce4006208000e5137600801e02825c00220803c0d044580802008006cd009440800a0802b970242dc801a20190800280700f80044433a60004c08a3079000048808623a2a4006608023dd0507d080d07377900048105180006c02c568007e18dd4c002c0a215400600802e9d0068e48010,
  0x3abc000380884d1f000070803a32e47c0012080df87000168800e01c88c004c06fd74009e11f6680016081e8870000b4804e0247800248080006502465081de080031308d2ac80e00870a6500004480e4027e7400e40803fbf043b34807608015c5003cd880502263b8001e0800107d8f3dc80060340f0008801d100004a24b8f4007c0801d530103448006080067900e9b8802408262390005a080620e1574014a0803a15000ae880220805dc1028fa4807e0802c0f001f98800e08023630008b4802408095b70027ac80104b39fc003c09bc41300000c801e9bb290009608024dd0b745c813208000df0f474082ac08002e71a3868805a0836fd9000504800607bd68001e0800e575fd264802c0801aab04dc5c800614caf800760803299017b44802a0be2a801385e4748006e080033b080037301def5019c0807b77009ef4803c78bb8c003208770e30000e880280800b15083ad88008,
  0x8002ef015ab080320800493041f2480ea5b36a8003008000ef0aef88804e07e6c4013c080330700230481167752f800e40801ebb00361080588783a0002a028cbc001e072150001212d044010801e7ec002022e7fc03820801e89000f4880b60815aa5000cf4818c0801237003fd4800a08000d304f7408008080025706f190801808005ab1d8e808084989ea80046080011912189c803c27e4cc000608004a3180498800c021e7000120802d6500b2d480140800269029edc80a2080055d2ca8c0805a081198d00056c805808000b50182f4807a080179f0011188088047a4800fe080026b02fcb4801e08001c908003ad0081a1000a0803191027fb48024579abc0002080002b0800089264bc10154080ef93000708806e08017c90031c4800c388234014a082de7d0000b082040323f8027c080158f3079d080589ccae0000608390550005048042080469d0054f080380bb1200070080004f08000830648010060,
  0x80013d06e928807e48c1740024080df090008348020523274000c0fd2c400360800fbb018020800c091a9d7000028841408018071f3960829e908c7c00260259580006086d8af00007c8052080138b228648804808000fb08001750a85890012080050b94d70c8008080021d07700c805e0800949003bb88012041ab400540814ccf000fcc810a08000a701bff8806c039e30004604d94c00143760ac00160801d39121fb08030080017b076b90800e0800d3d60407c808813a12400200807c73003304803c08012df274cb4800a08036ad0071e883f0080005908001fd2b5af901ce0800d8d04cfa4804e08005651894208006100001733bf7c800e07e5a800a608038c501065c8056070e40000c255ce8000c320bf0038ece5764000818f154000608077ef019bc8800c080017b0143c080182d6530004c0832cef0001688080058bb8000611ca640022918c18002408005113fde608018,
  0x800a8524dfa4801a0800935018e008036080903100736c801008000f1118464808c02f5b400064d6110001e080017b38c174805a0800cb50289608054080002f59a8988078080202900dd4880640801bf70015008150080085f308d60800c08010fd000ee8809811d32800122a1634003013d4f4000a0800133026e80800288558400060cc19000a21f1fbc000a15d3f801a6081052f0029fc801e12d0f0000c0808717000ba880780805a0d0014088030080a8fd0026d882821d521402bc02b16400180807a69000c9c801e0801f67023f408014080100f00ad38804c08005570e5980801408a47800a6080005308f0ac803e08044d7003c108100763a1000020821acd000154801e0812f71000af0805208016d30669848006080e2af000720818812f2500016080189d01644c80aa0233f001cc313548017a0800593125cdc800234a6800034600408000e0804d6b000854800a,
  0x201bf0013c0805c0b019e48806e081d3b900016480100800dd500102c81b81a42440070080010f0d85dc80a8025bfc032a10aec8013e4479fc00380c4e44003608006f12bec70804c84b238005a08000c1065dfc80b00822940040022af4001a081eb51001130803602011400e20805c39015360800e04651c004e0800139080014b0fcb69002e08001370c395480740615ec0094080022d00a3748024,
]

theorem S0 : RSFrame.seg 52065363000000 52065363997436 0x410400000110500114000114100000414410014410104104000000110004010004104000504004041044510011450415410111414110451451415555555510454504551414515551550455554510514504551550454144511415101510014515555550011551515454554011501511555055554555414554414555555451551554551515554555454455545155450555545455550115555555455455450550515555554555555454555555551441455455450515555451414515555544515455555555555554551515051551515555555450454415155555555555555555555551555511051550555555411414555155555511545551555555555555450555555555555554451555555455455455555555455551555554555551451555451551455555455454455555555455555551455555555555555555555455555555555555555555455555555555555555555555555455451554555551555555555555555555555451555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065362991808 0x0 D0 8011 = true := by decide +kernel

theorem F : RSFrame.finOK 52065363000000 52065364000000 52065363997436 0x410400000110500114000114100000414410014410104104000000110004010004104000504004041044510011450415410111414110451451415555555510454504551414515551550455554510514504551550454144511415101510014515555550011551515454554011501511555055554555414554414555555451551554551515554555454455545155450555545455550115555555455455450550515555554555555454555555551441455455450515555451414515555544515455555555555554551515051551515555555450454415155555555555555555555551555511051550555555411414555155555511545551555555555555450555555555555554451555555455455455555555455551555554555551451555451551455555455454455555555455555551455555555555555555555455555555555555555555455555555555555555555555555455451554555551555555555555555555555451555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065363 * 1000000 ≤ n → n < 52065364 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065363000000 52065362991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065363 <= b) (hhi : b < 52065364) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065363 52065364 RSData.cov b hb hlo hhi
