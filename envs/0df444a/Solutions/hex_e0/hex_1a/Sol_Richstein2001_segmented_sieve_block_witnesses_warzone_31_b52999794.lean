-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999794
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:59:05.217953+00:00
-- url     : https://prove2.me/submissions/8795e64c-e546-482f-9fd5-22baf0910303

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999794. Every even n in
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
  0x1bfd40066286b58000a0fa35c00b41131cc000208004070e0f6880100298f800980815913000c588094081224d0001208018082bce50005708012080492b00030c80020800655011f688048182228002226ecbc002a18eca0000c080074f0742688038080132d001058800c0804be5000c808136080156500b52c80da0800427127a208016587d84012e08ee1ad0000388240630c3800780801ead04ad9885021673940084080dccf000114802a6cb68800140a426000280ed510001410719800300807f5b0005a8804ec830fc002801d13c003208005f301e208803a083e237000444802c080134f16996c800a0809ea100d5d880bca131a0000c3d74c8000a7612bc00326aa5700028083938f000180800c06f918006009c108002a0809b9500135c803008037a900576c807808116e7002274801407969400580e8f8c161a,
  0x803ca7008114800a08054f700f108806e11af34001c08609d900003c800e07f8580018080281b03dbe88004122ac000300800175469ce080780638d0004a06ef0c0012151028001e038794006c7519e4005e0800335b66e388024080102b0655e0800e0565ac00280a155c700000c80062811a800121bb1cc0014080013d4e7bc4805e0802a830034e082e408000430510f880480aff41900000881684cccb804d20805bd502ceec80ec0807a59002a2c80220806839015fa88048080968f00d9088018086657500004880240de5d0001e08008ad01638c803e0747b8002a08112390019fc801805460400460939d800061d5104006008007131053248002046fd8006c0233c0000401acb8001a082d0c50005b480520800abdcbcca080c00806e33015f6086c001ae20013e080003d0cbf348014b70854003008003fd00d10c801e0888bd30000e0801e,
  0x8002b300a0ac801c0800199009bdc809e51ec98009c08b570006c1151a8000c082457d00070080100800515019320802a080671900e9648066080143b001ec08018080cae5000210808c080005306b8b8802e080079f5dd01480120801795013638800215edbc001c0850c650001148006063090001e07aa9c00200ff064002a0808b93000220864608036f702fd2483080836f2b00004c8094155274001ab6c018000ab89b840018080166f00305480482e2a2c000e05a5d80010080204d000738801a0802cef01192c802208f4d15000060805a0534540006080da290005a0808c0803b1b000a2880122b369c004208000b301b320807e2c4ee4002a03f95000280800a850246c080980811fb3000170807608000e508003d1012a8d002a6d39b00038080062bd73de08040080059f0a9aa080a8080063d0096908008c3a78007a2649b84002c3b8a3c00400362340014,
  0x808717000ab080c810bb80001c08004a300a938807a0808957003b5480520801087045db0800e04336c003408018b30bf70c801e08021b300933080c60808675002fdc80e0080022d101b4c802a0810b61000170817808001d30b45a080980868f0004608000530d4ba48042080006b12396080062b3a4c004a08031a900e68080180ecb100016080cb29002784801e0803335046008810a21e24c04e60812b6b000d78805a10e3f4018c08129610011bc80fc092b0c000a43e750004e0800de7003354804402d22c007c080700f001254802001d6cc004c91fe240002080e9ef003ec8810c08000e9016620806e0800c5b017c148012037e200028085b30000c080260b0237a8801808071e10020e88054080017b0489608018577ad000301ccd70002c080493d03acd8802803e1d8000608020890cc81c80f00800959100af4806e0815d570006e0878408399af000048807208313970003e4802c,
  0x801b831ca53881040809ba70001a0804ccaaf880024173f4000b408021f10055c8805008005c904ddc8802208060e900dcbc800e2ed1380106b85c540032081a1c5001ec88012bd8714007e084425700003880060858dd500015480160f16b000ec0802b7b07fe08802e08003f168460c8044058b94001c080091d04c98c820a08040eb01d3b88320081390d000f5880160800313080061100b76d01ca080006d0aaf3880840800409013f008028085a571000150816408073bd00b7e88036057d04005421dcb4000a080027703f54080e0081d7bf0007008076399054006e032668002226d81c000e35bbf80022086ff400980800e5d00127c81a208034d303a4a080122558640002227a08001e68a65c008a6553d800282c134800fe056f84013c056bbc00e657e9c8021c065360000c68a9f8001e080236300322c807e09a97c70000108040,
  0x8011f516dc40809c080269f0c8c58801e08449bf00003c8018d9077c00120801df5000eb88050c106e8008e0800101053db480140ce27c003c0802159001d0c80ba082a227000118800c11321000120800a67003b74801c07bcfc005c08009e3266ccc800a1fafb80032080326b001e14803008021c10946e4801678e80800b60847df70000c4803008020ef01016c8084089dc6d0000a4816e08005f308008690031a900b40f2ea000520482c4003001b18c0074042afc008a080021d0372a082460800a990016f4804008c7e83000024800e080121f00a2e882a00804b07002518810808002f50061e8800c080bf0b000370801608017f500fd2c8012080000d690000c05a14d084000c68fcdc00380801459036214802a08035bf0009b080700415b0002408050d50004c8800c084f0730000f0804808317ed000060804808110c3000150814414d5b803fe08005cf005ce48034723564001e08050ed0050b88060,
  0xabcd5900000c803801b36400340331a4007e24f2a0000201d9d40054c51e8c00b20216300080d6aa10002a08020b90055ac809c08018a70024ac86ee08000131b9dc8803c080014b00e4908048047520001410e90800240800e8700113080180842dff0002008018082d8db0003d080060cdbbc00b808006410171e4806e08013eb02c048803408004fd00e5b0805a100002b36ab3c80209c6ab4001e08026830067608046080658f00afec800c082189300048c8006080035903d590801808252df000300816290717c000c193b24001e20a0a800260805c4b001de48006036d90007802f2a0013c0814bb7002e6883420800089055be484c208043f10133208014089031100009880301872e8001201e764000c12082c00660801a051109f080240557c80004643bc0001a0800709003544801011cf6400560dcdc0003a1b6b1c0006,
  0x8007ed18f1d0801e8d18d4002808019c703114c8138090b6400cc0803023041d9c808ab2e79801be08009056f988c80660800c6d018560803c0296a80274080149f009a80800c0800821004b78809007f2a8001e08002f9006bdc808c0803899002e348046080040901e948801a26c3fc008a17d6a00160246c6000143e7bc8000a9462540020080f79d000c7c81b416e51c002075169c0004080417b02762480a80800e35002d84802401a3ac002c0800853015d9480820800503bc69408020150100000a05c604000e02c350005a080075148358480060486500252080563900582484e46db0b400c208035bd0048a0801008026c3001e00800c7c5b58003c0868a17000030802608021f500b7348028180000bd59abc805a0801e2f011ee0805a1cb9fc00260e4ce000a60a092c007e01e078002c080a3fd0006808018039430002e,
  0x80678500447080804adcd002321b725404ce08314e10000f0800808034010005e080ca0800139080014b0bfff50030080055d08005cf003655001e231c900006080642b004374800e0800d2b004238801810cd48003408025810008d08024083e44d00007880c2420d8400120803a870324808028080d3550002708008080004f5e6460812aa0a57400b606a360001c08d0b610000188050025ac8000608c1ac003008016250658cc802a117398002208110870002ac8042064e00008c080078d0330888022081a9570000cc80322c3d40007e08024af01e50c8012080057700cce0802e08021af0055bc814608011ef0042f8828608005ab14f7e4841c07d4bc000602b1f8000a08000950395dc80380800557003e5c80242c9c3c001c08008dd017c94807e08033fd015b88802c080245f0008f0804c030f78004e080009d050364800808001910323fc80786b8c6c008208006fd0028c8800c08022db0332408038,
  0x8023bf00a49080ca08055f300566482ca07c1e8019a458c54003c0805083000b5c80065416f0007e08021b501f66c81da1e2320015003b380001201a56c00820770b80056027d3c005808005cb009c9c800853375c000a469c68001e100003b32319c80660800b296f06f0803008004272f96d0800c0b45e800080801e4f021098801c0800a63d9f1d0805608297d70001e4811208002410800409006e41035408136c9001c9882dc2903a00060080139100bfa0803608012292ad47c801e080075555a5f880e608000b50f32748082080102b0078a8824e08004d500b7ec80241376ec0024225bd40012085047d0001e8800c080332501bf40803a081093d0020f48044080130d0614a4803c01df2400183062840072080004908000df0549290010186f18001a080154102ce84802824354c001207de50002408002f500d6988036053544005607793000040800f7f000e58800c,
  0x8005cb029e80801e147c84016408214b50000dc82260802d890289b0803601e0840038080002f08003130504c5003a82bf60001ec6648c006e080016101f6e8808e03294c002a08022850236e8800808002870487d880a80808ee700044880420809d2d00642480ba080061f09bf0080dc08019b51de54880120a3f02100000c803e08000e3080046302726900360fb4bc03be6bf4c0007e080a7c900041480a4080d12d004fe4801e04f3c00006085d140010acdb74000808001518056b48096082aa9d0000b880ba085c93f00003481fe5fd7180060a979f8001c04af700024081e3d7000468801e7f4d6c00b008002a5008404801004cd4c018808063f50002ec80703e66ac001273981800145e891000a808173110000a0803608044d7000b9c802e08003b30416b8802c08000533e8240803a14b34400241977e4003c08173d7001b54801a087037f000188808a088ce6300004c814a,
  0x415d8c00180803df300abc483c0191bdc005251ea000030080020b02c9a080681086d0000a080059302ed6480200802777003c1c804c01c41c002c0806a910003ec805e7973d000202b42100106080092f00636c800608008c39d57988006245e2c002402fbd40020055804003c06ae4c006404553400d22a4b000002080330701352c80182d087400364b2ae004fe0804b3b001b1c801e0def08001648deb400843749f4006c080599900135c81b805e12401ce080ae8f0008308004033df800143315200042143e9c004008022ed00ef64808408a4e1300003c8002080009d08001d30a70b1000a0808bf7000a74802a26bcc800180800061080007f9934090084080b6ed00a230803c16393800544d8a700024b0d588007204c53c00440848af70001c48030081a62f000154820a045638001c033bd00018,
  0x8103f9000890822e93e84c002208022e1003f90807e08001070b886c802c27487401a20f40c8008a080afa3006dec800e080098f5da9d8802809be0800c608033830030e4801208005fb8d4b188032080009d0588048022647e80007202e0d401380a259401f808023dd0007a4815e283d8000060804c1b01642c80280800f2500da34806e0803be30023c8802201fb240060686244002601c8e8003c080022d080026500c38100e2033c6c0050131fbc0162080119b003e188156080274d0ed224809608001c900a280801c320fb800180810f79000138803808058bd009cc8807808058ff00330880787212c8000a0805d79006804801e090c95b0000488048080374f00acf881920800059080041902dcb5007402bfb403880800347006c24800618f6c0005c08001190800407043509000421c600001e0f3b34000820723c003a080001d08007270bff41011008002a1069b208016021b1c0050,
  0x819cb100024880160bec5c00680236ec001608000c7015270808c078f28000c08003e5017740805803ca5000320a22ec0034080002b0677ac83f20ec92000162c927400180954e4002409e66400f6056a9000440802ac502cca8800a57390c000c15f41400120802e2d000dc8800608bc0150000848146080092501e32080660987d4000c080076d1a87fc800608043eb001450804e4e4204004c08017f3000f24805a08002dd03d5a8809208001850855d4821001d92c053e0800dab026fe8802c08563390000b0801e23d794005820205c007e080007108003f102cdd9002a0808a5b00173480300803325006b34803813e3640022047e20000c0623b8000e08001670800269018465000608017bf0017208036080413b0005a4801803ac840018080249b081cac803a0800593486de08012080377f02ac54801a080015d0d131880b80801381359b08801814db58008c,
  0x801a4d00b75484200802bfd07433480060800a630070f8800e0c905c100000480360801c3d1247f080480802ba5002e408012233ce4008402fb340012080010f061610802a08003df03352c80120800e5d130b0880160800b3f01faf4800e123bb000dc0800e171155d88014080316d007430801ed8fa8400280800a9f1939ec801208002ef01c9e0800807da500034326178001403710000120ddb1c00220d2d380008080032b1bdaf880063d0b040006308cb00054ab8158001e7ec524007e08222d700071080060800c410059ec80220803bad001d4081aa2a7d1c01f431f54c0364080092b0018fc803e080bd8b000dc0803c0208780018215f680004080011b1c0350805408012790ea888802008000c74470b8804e2a4d8c006405745c0012080d1590001e08068081903d0018708004a2b26800980800acf008458801c14fd60005008000ad0313408054,
  0x804ce1000ba8803407cb000018080101f1620308068424400009a080e68f000774813208006830e4be8803c08001a308002510460b1002a0801807035afc80180814e9d0000fc801e08049b50063f0801a08a304003a080194910b6788038082ec49000298826208000d301329c81620804a57030f9080c00802add003390800e080e171000124800608d51800960b5d24000c25cd0c023a080db001d408077cf0179a8800408156f1000180810e08004c132b86c801a08016e10fb590805258650c001e0800209048690801a084653100038c805204c158009002c298004e08000610cfbc4809e0807f3d004d80801c0800167031ba8807a40beec01020802a830015b08136864c5401bc43e684003201f41800be08012fd002c1c805c08117310006c4803c041bb4008898727c000eae7d9000125a37ac0016075de00024641388001e080d4e3001b6c80620837ccf00032880fa,
  0x9eb9c0012080092f003f38801009bce8002c0521900070a1829000309364b000fc0801297003318805008009d90112d88022080e4af00057c81ac3dad9400f62bd2d003760878c4003227f280001c2b9a88000c08012470c82b08042aa3b74000c02c88c005c0804cf10230d4807c08013491365e4802c0817c5700029c80120800529110b48803c02431001ae08001cd080055d00a17d000808021dd000f7c81aa080615b00199080880824ecb0001e08012365f1c006e08064f900062080280800e7d023fd080601a9a3000cc5267e8004208007ed015594826644b108045a081949500177c8012b954100008088d42b000040802401da9800126d213400103cadf4005a0805bc9000600801808023ef001ad080260a6c84001e080163900200880720800fd1005b34802201a460001e5174ac00745fc65401320fb0680198,
  0x803a15004fec8018080e69500087c80301c7274001a0877a000b808001e7b48790803808020c309b840805a09e54c0034080043f088464805a0801319000e10803c4103e8003c0df20001ce08002b30054fc84267daa68016205d23401325331f0000e08009711aeeac803c08007ed0d354c80b411320c00361374b800a6888234004808203a1000834803e0822921000490804e0815647002d64800a0819579002580800e53b454001e084ca35000088803a057384000608137d5000468803e29bc9c0004080563300b04c802c7aa6c40072daf1e8004e0822da700071c859808325c10004a4808054f9ac00342ca7440062080055715923080462e791c0098028994008e096d4cb0000188032080b141000184807201f4b001360472ec00660801fe1019fc8802c2413400058363e70001ead0ff4003008018c100de6c8014,
  0x8002811f229880640802a1d017b80800867bd30006608000e303ea34808a080013d35e850836a16f494001422a62c00120800955001ab080100803217001dd0803c08001e7159978800c08018f5012fc0800e1979bc02bc945c540260029ddc00760800049306d8080482a9a50006c08002c5698d18802002d5f8004e0800047061904801281d4780078080f3770008d880722511a40012581560001808006a305269080581f14c0001a08016eb0174348036027760003a02bfd40002080738100a23880160a5533b00000c80a8237eac006203f4a8001c0dfb9000cc081b2c50004c8806e06851c06547cff1c017408116b900057480244323bc005e0e25a80026358e1c000a0802363000a38802408000131af10080e606ef84002a08c587f0000a0804835a8b0000c08184a9000128800a0807cd5009d5c802427c48c003c,
  0x92f3d8002a8f5acc01ea0800bb722c530809c08003290e77388002080478900035c80c06096c40120080028700dbc4801209d510045608001b10096d4811a0800be98303b0800401a77800300800277005da8801e081ed21001164807e0800fa1056b50804208000b50230348008035c2c00640a7f2ab00000c802ab6352000c2048ab40006055270000a73d4cc008c080188500331c8028084fc33000084806c2d7d7c000608065a10017d0803c080d7cb0004c8802a22f7f4002a19fb30008c03f2180094080015d00a9b083f208c3f65000014812603bde0010e1f6a0c022c04590c003608036cd00048080321eddfc004e119780005a110a04004608000972ef5c08030030a20000e08010a5001f1c804208003010724c0805250d30c001408047c300e4f480168d59580012080224f0f249c800c0a641c00180806a93000fe4804a,
  0x801da500afe880360801d090082f48048432fec00160801607003120804e08025e10cd9ec8044172684000c0aaadc00161b90780030023208000808125ad00051881d80803cf7000708815e0800065419bb4804601d7900044039838000a08006f1cc37d4802a37866001da08015b500108c8012022b1800020497ec002409734c004608012af0e493080083d20e000041afe9800060303b4002c7e7e5c007e080080503816880220807dbf00042c80da5878c00036192e9c025881c22c036460669c003e08ef3a10000208154033fd8010208716cb00006c805025940c0084ac4c2400302e85a400100800d1f1cf95c801e029190002a080405d001554802c0b5dcc0024081b03b000f14811852b624002008271cf0001dc803c0807a6501a15c80102a3aec003801cfc40004089732d0000cc8002,
  0x8045ef010b3080260800f4f0035bc8016137b0800181eed1800240821713000d2080120813633000714801e08018b90022808014ca91c8005401b23003cca2efa80096080cfd10007fc800408001d35dc804802c100001fc5b48c8024080a6bb00055c80100801ea10011dc800e36e5880034081381f0001e0805a080031d0800665007d65003608001c901a880806c080061f362e08801a080408700136c80be08009ef031a5880480800301010d8880086b0a98002201b4ec00300e6e7400720800985064a70815e081bd1b0000c480461feaf8004208000fb03591c801217c760002a1800007c420fc805408000b5013bfc801a08001bb030c50803a08008210029ac814631129000648239380006574a7c006601abb0002a0801f0f009e948038080e07b00051480780784c4035a080acbd000658811e0801de100a14c80389e32ac0076095a5c5000030803c0853cf900028880e0080045504b5d88048,
  0x16e798003c0800f4f0012c0804808007130082b083d439e0d803300832abf00030880160d4e2c001808058970045e4804a94eb38001021f25800501f4a880010080bf93002c88800c080005904a1c08038080191b06fdf0805e103ecc001e0800d7900a3688060080079f052218803e080008b06118480e81a55e400560802a5f01f3a0800a0800d0f09b4fc80240801b7f00084c803008018a7000bdc80200806887001f9c803c08050b700084481b482ca1c00a4185c5c03420806f8f004f188430519168003e080239503b6d4801e080102b47b720803a08002a59c435c803008457ab0001448024081b92b0000fc801a21dbd000489a1f80002865a690000225c904000410f2b40060081daeb000234801e08002ab1e01c8801a080006d02a56c800a067b6000360809d97000534802402a954013e642f90006808c3e0023a077bac02be075f700010,
  0x2f792400301a412c022e08000b302a9c083fe080004f080007f03172d000a08170410000f0802a080035f47280c8002099938001e080c68500014c80720805f7b0005f880dc12b400002a08000fb0128f4809e028f1000280801c8d04a8e080021f3a7400220487f8000e08000e302257c80423110f80018080be8d000b488010088bd8005a5996ac003255337001f80870ad100002080d80800359026b9082d008001611ac5108312080302300885480400802c5900b934801a2bd608000a08003a1db06b4803c15dca400482803a40030083d3bd000654802c080035f044194801c08043a900069c80200458d4005808002c5c6aa64804408000712bca3c8022090b70001a6292c40064594264000c0800d557644b480740806943003ba480400800e4b00342c804208006f700db9080ba080020b006d4480f808008230ca87c807e12f730005a08004d5008aa48034213edc001e,
  0x3a883c000a167df000ba2b3eb4007a03c868001208014210053d4800c10fb5c002e1000013100001d6484b1003845f70000220800ae500393c804a0827c65000128805808000491d8698803601cd64003208306730007d8801223940400702a78fc001a0800e2702d410800ad67ff4002c279a3c06cc0807fcd002b9c825829ed1400120800c311bba08804860db58002e08001250288fc801809867c0012098fe800483166c8000ecbdd540036badcc0004c0802ee7010998800c01c4d0003c084875d00007880180889de50000a880541d2440001832ae70008008171310025d080780455600016c314f400144d3a940076082a72b0001e080080804ab1001010804008001c10370b080124c550400369c1d4002180813241001f90802808006cd0111c0801e11394c0032080048b0053208028080006b1e7cb0802a,
  0x8077e900089c802e94fdb8007a08014a1014af4817a0806c5500e0b0812c0f6dd8014e0803581055674810408b4f0b00009480d21752700046082bde90003cc80fe080043f016318800608028df007a0c80540800397014f9c80520800f43001b30802a3c9174000613d3d0004808000df012c00800805ec3001860ba231d00000480162216b8001e9c075c000c08c2077000024804e0804739001428805c022c300348088a800210082a5b90003208036080d64004c0800c31003da4803e080263f0313a080160895a400300809eb30094ec80e4080051708005d100738d00620329a80004081be5d000cc0803c08398800060812e0b000bac801a085655d000038803c7bd5500096069284000a0800d85067b9081d0085c27f0000d082502d4dd0000e080014b08004490176fd00102c84f400680800e9500235c803c0807f33015d0480284607640120080021d00827482220802f75000858801a,
  0x3d080003883a5f0001808acd2f000020802a043684005e0800463081570803616d3f4014a080157d02c190800613d244000603775800c8897308001ca57e30002008027a701a77080840a404db00000881de0802327046c44803e026e70000a080067931cb54803008147dd00021c803e01ef8000660804b59005d94801c080a1ad0008c480500801ef70546bc800c084d3cb0001b4805a0802047000c50800408026150007988114080074b14e6208054083f66100004882540f3cb0003c080033d0e1998800408029f3042ed081b8080004705ab2080780ed6b00064080728f000228806608000a7080013901820500780804ac500279c81760808891000c40805408000c503a10880fa1646c4027011adec0032080007f0800449037121001c08010c9006c48800e08020ed017b6c80040801c8b065fac8002080077904100080040a80d800120800b1505c04c803e0277e8000608023d50024f480460800f0b4caf408086,
  0x42af800a4080b92f000400800c08000e301ffb8801c08005cb4eddd0801e37707c00ae0800dc90056288020083e497000128801e080737f00063480180800aed03904c800608032cf000520815a895044000e2a18700012081738300041c815c08006fd64607c81928718d004d40417c8008e280b5400868539c00004080f70f0005b88072080782500068480080801871059a74800a02ba700030d5321000ea08067370012e48024080078d2e2ce4800c080103d0173f480500d5a840004080147500ac5c8006080002b316398800208003fb330d64803a080092f03417080260372ac0018080357705872c8034085640d00009c807e0855d6f0000f0801e02709c016808059b301e0b4806625054800060ef37c003e08001f70bb490800a08002cf007a94800cd9f7040050cb6284001208024b50196408054a023880082080085d01b4bc8284080014b7faca480361de0a00010,
  0xa16d000260cabf4005208000c1122820800c03ade8012c543ab0012e0805e450004ac80f4b38df4051608000350d14c081340800209cdd34881cc3a62c000140baff800160800bb7066d8c800c875484002a4c7580003219224400041514640032080048b01fd50800c051838000c124780000c2fe1180010080187d003138806c0809535001a7080d466717800be080060d0041dc808a08a0f1500004880381d0a2800720803a130067c4805409f784002e307260002008001b108001e704f06100dc4f7a18004a080378d009ba4818c08bd2a500001481ae080183b0a82a08012026b44002c1a5fc400420800d8105dee0801063e640003008008ad0116a080480802cb30008d081c208000a3183bdc8062026608011834b67801c20802db301dc3481680800b1b003b0480200b83ac009a03fc30001a080078b005d4c800a,
  0x850bcf0001d4802408153e30032c48090080008b3d440c80e408000c1080012515e2450014bc91d402c40802065003734827c080038f128b0480c6080006508003a90274b900821f2894001e08008338b9f0880300803095058548801e02f1fc019802d42c004a080232700c598801018e08800b402e50000060800f47031fd48014080475100037480540800115017254800408027e30029dc807408032750011cc802a1454600072023734002808005c98d855c801403d99c0010225ccc008605b32803dc08060d9001aa081cec0eba4003208156250000e08012100002937ee5480526ce6b800080df828004e9d04a40034074f4c008409ac05d00000c8030080a5e3000894803208030910012f880bababf9c00100806dc101b69c800e14d75800068ff7d4007e080268100b2c080344a14f8003e01c2a400361c53b0001e01a0740016892f38003c,
  0x85755f00004c8288019fe4009c0803ca700347c8132270280003a7c4fc4002438466c000c2cd3b4005008013c3010874800421dddc0042c8b680000c690858004e0801bd100099c8048090d4c1000054801e08001eb8442008024080356f000c1880188e4b680044080654b00050080280a389000cc080260f000c488074080116900b9f0803c08005ad060d8880280802c93001e78808a080009501ad8480604a91e40008080040f00649c81000800139022cec8066080003b1fb918804a647c44000a214f5001b808022db02992080fa08075bb01422c80ec0504ec03b4080143b0039ec8036268d0001cec997ac006a08000531275f080084e0b8000220810dcb000504800c22fd4c0044143be4001e082839f000da0805208355f3000054801a055e88001208000c101550c803404338c00b458cdac003c080015b080028307047d0014030d040034,
  0x1a691c0096be2f9000560804ee9000cac803019a36c023a031eb0002e080087100926481881bfc74017209d440009833ef30003c080199715e3d88030080135d2a6188801e05ff3c0064b2aafc011c08015370113a4800604f010009a08006532c20ec807e08003df30f0c080184f6a700032669704001c0801e710047348014419654005a0fcb7800be3bb614000c25de5c006c5be0fc02300810747001f6480460a9a40003e08277d900030483a0031eb4002a0806d0001e08033410010ec802c1620dc000c17ff5c012a08030d700d590806630cb04005a080085f06f450800c081a47f00019880fc523260001408001a30236d880100887f9d0000788008281648002e082e4b100020480800809257000c3480247a40440010083b7d9000054802649a16801b6080051101870481ce080702700cef08282,
  0x8002dd08003550064c9001208003c7043344800208000ad08003470bd79100040316f800323f8b0400762e1a1800200e19f8001c0801ba7001f208038305990000a080184d18c384803e1d5e200052098bbb5000024813e080010d08002770133810126282c0c00c8300904005e08107c300019880180803daf01a8c88012440c6400140802ed3000ba48058080078b2239d48090061284024c080387d00b7fc837e03037800607663f800364a115c007408cab650000148018072f94003008001a310cb8c80241d459c000c0802beb00116c80401dc724000e08074ab0018e8803c09a49000420c8d14002408c71c00461c77a8011a0800607278f7c81b0080046300ec9480380800cbb79412c808a2a3680001ec912d4001808008f900281c8016031ae8000e0800c4104027480460800853004a40805a0802a83000b1c8074296edc00a8126fdc004c,
  0x800a9300284480262273500060080013916a6908022434ea4001e080ea11000b10808a08001eb04518c802018061c003c21e21c0408083a9af00007483b46f070400f60804a6b046d00800a02cb44002a0800b031ca868805004c97800162be1ec00080800517027704800a08000e3d21d8880140800cb32fb4808018080f755000130804241a0dc00360800e3b1aede080961109140046080034748efe880080800c07003838800a60a88400380800bf505e5dc805e01fd28008408c658f00003081863b5df400120800a97002220801208005930615e4800c080b6db000144803208003cb006280802e0800c73034af48084085ce4300003c8084609cb404d008001cf08004e10135d500a652bf4801760c6a9c001c420084006c080003b0673a4804880850c0038081ec9b000a84801e102d7000160800083035d54802a1086300030537c300018bde7600024,
  0x8026d5067a508034081e22f00088881dc2f1bb001180800053080035b041a01004a0806d4f004bd4804e08005171fae70803c05b258002e218f9400360802a4f0100b080020801795026b84812008015b5000bec80840cbf5c9000004802203180000720813eef003774807a09b7880022294114005404f7dc00980a9b7401aa08141af0000c881ce0810223002dac8082020988001e03828c00b608013d9009f50801222c8d4005208008512a463880368b2114000c080067f23643c806c080d3210034a4800c1c857c004e968a78000c07698000b602ac64034008000e30156cc807408320570007e480ae67153000402f8c50002a1478dc002a0859c80014080001d084400800c0360580058080326b000c78806609e97af00000c802608008ef00bde0800c08015050617c8801c38e110008c080015b08005fb00ef99001c08000ad0232808008030650015a,
  0x11d8b800121ae1f4004a080738d00173080065510a400b4086ed9100006480c0146e6c00a00802bfd000d2c800608004e1073c50800c080055d031308803c080001308001f31f6081002c02fae800d011aa380258d38c4800da086c0f100006483ae0da07801901d7f48002a08035bf001ca4804407aadc00100800e710029c4802c157d8c0042a74d30008e0828caf0000b480cc0809d27001764801e100013d00d4a0800636978c0050080020b1daf74801608007c9033a0880021a6b3c006a023550006808001fd040de08054080556f0009b8800608067bd007304804c11934c0068080d5b500880c83c40424d4000c052ecc000c0801c2700b82c801219b2e8000e082984900032c80d009753390000248020083df730000ec80100864e5300003c801e0469b0003c08004a905a8e8801408000b302b9308040053cd0023008003350069b0804c4bf25800d4,
  0x8005ab0feb808008935d1000c00804dd70078b08060082459b000230810c08000e9c7b5e880365cae64000602d6600078080015b080045d00d0b100d8084c00026c080cd9f00023884fc0800a4944b47080e001b07000540804e3701b358805a080a0bd004d748036075ae80028163518003c08013930c1da080600823e0005453fe6800745206f000400442b000501f0ff000100832e030007b08074080b7d30009e880040800161102f6080141087e8006001dd980022080076d045474801e862578009c081f04b0000c0800e08c534000609c508500000880221e4194001e08003d708004cd005569000c08000c189fd00801e0801f910039e4812616b8880170080091d003a2881b408002d70315f0811c166888015091bc6800480491d8001c08085d30090f0804808001cd2fb200801444f7c8007608028310eed64801a0823a80036080b3f90023fc8022,
  0x8006170b46fc808408016e5022a4c808a6f56e802fa1524e402482eea3401f806442c005e067c0800060801543000b9480365a5c7000020816a15002dbc801e0800bb900ae708012705f2c009c0884527000034807251b8d0002e0571bc0002081f7d5000b90805208005cb01c5e480080800133091dfc8036daf270005408a6c87000068817e080005319d214800c0800a67016cbc800c08009490fd8fc80080800acf04456480520414a8003208023c5001e448046670878009008007c300ee3880c06ebe7801f81715b800120807efb000c24812c16ccd403c603f6c0006e051ee4007c04524c0026070b2000541594a8008a1d93bc001215fa400064085d175000168800c08192290002a08020535760002407a008003cd7a6e00078adcc30001e0800f250de6ac8048080275300716c800c0cf44c0046,
  0x800851073fc480348ad3740050052ea4007c99120c005a08005cb0047d083c00800053059d9080240ad868002c0801ac9020750801e021fa400120802669011b90802408006fb700118808208003a90b874c80b0080770500030480600d3004003454d524002424b7cc00020801f49000cd080360802ce9003f1c809008052c700969481b40805903000624825e112380005408000b32abc8880260808ac100a27c801c3dfc5c006c081330100017480c81d9bdc008201de08046e0800a8b05affc800619bc00005c080e8af00020880040800e35011640802c01b45800480801bd7028ca8802a081904000c155e0c00540800833002854802408052b1000cf4801008001c1080036d021ffd0012060708005c01b8000120080c401006c40800c08b651900002880b8082e25b00010880ea340cd400e001f0ac00423954a0001808005d5dcf450800a2392ec0024,
  0xb44b0002a0658140050038744004c36c5340006080bbb10004c8802424a3b0004e034dc4003201edf000280800943001980800e02997400700803259009e1c804e0807c73001188805c080022d041d1080a60800053043a1c802c0800d4f161d5c83be02e23000c0084630001274b14c0062029b58001208036070037c4804208001cf017000806a141dec001226c05800a20805a6700f30c81b00355ec01980800c6111513480fe080004f13ca78804c040920000808003010116b08036b6f5b4002a08001d300d5d080100804c4b012750802c080049d26e25880240802bfd02d5f0805a3d0e8c004e080b705001e40801008002e7010b60800e04f3b400e8084f0cd00003c808c080363b00170c8046080008908000a30a6d1100bc02fee8038e08003a1008d9c8038066f0400a602cc4000540802d65007158800832aea80034080003b080006b2de821000e,
  0x80570700bd3880b4080037102008080700812eb100042080060801e8901131c811404c3a402669438a0004c0800101080017b021799001a07d35c003c080107b01924481b007648c00480805701001d0c81180818d3100015c80ce1aa220001808175e10001f0813286342c00180801ad700227c801c08008050379d4802608091f9002378808e08037450041c48116c807d000520236ac00260803d1b00c260803c080f47f000118800a267d5c00c629656800ae0abbf400240800167282edc803c57dd7c00de080015106f2708084080161301db08801a080406d000b8c80060aa13800462757e4009008001991594a4802a080031d0c7f3882780803139026ed8838a080a793008ce4802a0802bbd033e50800c0973e80082b5eb1c001a08016f92dc8c0804c1dee78005a0810c1f000174804e01c78800606cd218000c080001f1fc9808044080038b01f498809026c6d80094,
  0x5cc70001a0806c35002adc800c0800a311a3b64802a59693000120803df301c0fc800c0800ab501b34480060277a800dc080008b03d710807e027a44001e022de8002c18c580001608001c9080097100837d00540800aed00e5448014080f8b700073c80f008009232fae1480a80803a270018dc81d8a227e4002c08018e5174d9480160295e000b60800449254e94847a7ad040020a03235c000a080025111b5488018080007f11e4b8c0360800fbb002d24804808001e70813e480320800409694da880280800be10133f8802a080535d00143480125733c0013401d348001603ae6c00140800cf10363bc8016095ec800660888efb0000548092081b473000938804e0d84840084024cd40016080085d003fa8804404385000302e43f0006a08039910465fc806208003a108f06880c6054754000a08004810136c8804a084a39500013480040819bfb00204c805404abbc0026,
  0x81e9670018a880061ea494000e080769f000680805802d690007a0ce18190000048198080276d00116c80281f85c40002080106902de68801c0a9560001e0813c15000294823c0832c4046281f89800d0080ee63000d38807a0800c9d1669b480280800d55057dd4801a100000d4c5d1080580800907001ce0805a01b7a4000c03deb4004e0905ba7000018800c02bf2000180800db74b2370800e082b82f00007c809008855d700002c802a08000b308ea6080100800259006180803e160e8c00161e7c6800c29ce044000a0264c0004a080285d001dcc8046080008b5b1be0815208017cb0142e48048080092513524480585aa104003608114eb004f50808a48657c00b6080014b08002cf067a91019608085a900396c84a43be6d4003c0bb67400500803b21006974803662ed080030912b9800a8199e68003408066b900a8c0800c0802f11001d28802a0800ed521c72c8012,
  0x80094d00535084d408019b5025e388004100003d142980809e56f2fc005a0800a131ca570801608363250005c4800809656bf00001480162cd498001e0800347ad6904809cbcb284005c0dab24001222faf8002a080521f0062fc8004b95b9c00ceb29b20001c082f9ff0000a8800c08001e74efed0807208b9fb3000054800e53e390002a040c5400b8178a34005407782c00de080006d03ce88804a17d59c003a02b0e0006208000d30746bc8040081307f001164802c080c98900020c81600c1fd40156080031db5dc8885f60805d1900614c802208007272b47488032b3bf6c0012c5d0a0003402ab8800080800ed5006478800a080006108000a317a445003e080011b080018d016d39003401be100026103edc0006085563900015880c018dc8800660234140094080060d03078c802a080550d00ff90800c08013690372488006095de400442b8bd4005e,
  0x24f2bc004c08012c102592c8068032c14009c0a06a0b0000148004080a2230008f48008079ffc000609c0591000010800484a9f800300801b5506f108800c080146b00f5d080020800e2f001454801008000e519970480180842ab100009c802c0806fe300bd448028671274007808000b566aa3481aa080169f0e17b082a2091b3400220831dc9000228805a4e300c00960800a39008aa88020080092b024ea8804201a8c400463fcf780032080028799ada480220815e1b0001b08014069d1801800825817000b788202080089b06b9ac80060813ddb0002e8801a15720400940801aa7012fe480620804cf3012ae8801c1c24800020100002b8587c0803a0800e27002cdc80060465c0005631fe34004e08002a505a518800c8bd9e000340802ccf002568802008048590137788030080076d00339880165861f400180805c3302df54800236eea80096082dfc70002e4815c08014b100c7ac8072,
  0x800db70b38d480140653fc0004119d3c00440b539c004608006b9185880800c0800c5b8cd4c8807a080164500202c80782f010400960804b490017088120082a5db000298805a08048550008b4812407d09400360803dc901ec9080ae08024cb0007a48044463ebc008e08037070011708006083e69500023480420800d810125a0800e70821403c6080014b080023300b439001c07cbc001fe08029050aa34c80486a0584001208003e5080045d005251004e9bace4005a08151450003c08050080004908000c746df2100360800eb7000f2c8006080645d000398803008026cb0a6bb880845f3d4000ac08016552ce668802a237b94008c01fb8c001850e634000c0802db500f01480a060b184002620a51804980803a5b003668802e5756ac0066091e9000c89d2dc0001036b6a0024008007d300e0a081a0249fa0000c080024100894880101f4598001814cfe80002,
  0x2acccc005409439bd00000c80780800617bf85b4804e02a330002a08083410038648024080000d080006b1634c5001205d69000aed2522c007805cd0c002408006fd002c64802a08002dd08003590073c9009e899d2c00640ff35401820813625001e4080a8080b21500337081202a91d0031802450003123a0b3400360803d7b000d90800a92094c007e080055708006a30029a10056081e3ad0010ac80462f9958001a0800133080069d00e9d50012035ad0000a0800d2d00264c80240649d4001e08ac39300001880120943be100000c801e02dc180030080001d080016707e019006c0793e0016a0801e4f05a5b4802808000d30231cc803208198830002f880761bd0740006080013919b7e080240800a3d06ee3880180803c530135a88042084864000e08033670017788042080179500508c80be0cdfc801bc3fb2b002fc17f0080144080071300c190802a149774003c25775c0040,
  0x8002a5066abc80680bf4f40040080b999002d6c8068080107305833480d20496a8016e08011050043348066080ddcb000aa0805e0e0a0c002c080f9fd00016c801808026c300126480ca095dbad0000188024080909b0003c0800824bc300040080e7050003908006080d631002bbc801447b064000a095d577000018802a037c44003c080446f0051cc81920845fbb0003d8840408004ebae565083781a8400001008001f32525a0802428000034c8cb8c00e01c984002e10b4e0003e08005150d39e4803408027af041c6480120821d01000858802008004079a5cf8803c03ed20001e0803ec90003a480580a23cc100000c802aa1be6000300805527001ec0801e0ebecc00303be41c0078080007f070ddc806e08008ef0b0c98803c0800a975cd46080ac08001332f2f08800208146b90001ac809401bdd4002a080384702ae888006080002b08001378cccc5005a8c50c8001808015b50c904880b4394e300006,
  0x2a4374000c080dcdf000414801221ea30003c080a80b001158821e0753ac017a0808d23002648803a029814004ac2fa8000580813e1f001b3080d40801271001348825e304fb4013c080667300cf8480240840be9000564805a08009d9001c98808408001b101b8708048034ce0012221b91400220800059080008b2941c9005c107de0003c0800185032d9880941333800098081a7010003708180a398d000360800ad97b29a48010a012bc007208026ad00066080180803ed70003f080020802f7d00dff4823e0801cf313935080720802e25098f3480e60801511001a8080240800833848f4880520801d35091014804808057070003b4807e0811395000228814a080363b06a95c81464ffb68001c0d74900002080034701e9dc80ae08099c700025080100803b9b04d1f080121393ec0186080006d04ad00801a647b6c01ec0806f1f0006048018ad484400ae47f698002408061c900eae0806a,
  0xafc62c00420800a6300db9080a808000ad01cb0080382e20b0004208002ef04c3b480a6080016705c1c0801e08099fb00099c800e0648c800280816d390005888008815618003a08099ad0005648032080007f08001af02e9f101d8165180002602ddfc00160852d8001a080269b002264802a08007db002a8080640800047056bf88516084159700039c829608024790971e0803019f600003c0801c19001a78803a081600f0010a4806e080908b00192880040a4430003801cac0004e082ca8900005c804c156624001e6dee700060372d500008080085100338080222af2ac00020805345006c58802e0800907004254803e080d73f001a2080280809e0b007a1080989180a000d270be54006a080e275007a5880140800bb90044c0803c1f8ad8000408016970cc3c080060baa2c00623714b000160eaf24005a0b7cf0001e08403450001a4808c076c640028,
  0x3a6f0006c0800aab09d8288078098387b00002880180800515006698801c0800af100612080627f222c00540819cd3000f34803c0804423000a8480c41fdde400360801bbf00277880ce080074b0a463c807808023290181b485f4044dd4010827a2740010080d40f0011dc80720801021017400802a0ebd34003608145070000c0804e0698c40024080703300153c80540801669001e0c803c0801a690710dc804e0804a4100a6e080986956b0001e0803413006fc4803008018671762f4801c080b6b10076a4800208000c104b2a8802808002690233e8800e01ea0c0024080be15000adc816c0800373016a64808608017b90e0200801e0882f8d00016c802e0802405000a38802408034bb032be0806e06ab1c0096162cb8021a0804eb3032e5c848803e2ac003c0808d790017bc808ed3a7c0002605acdc007c0fe5a400382c14ac0024080089b0194d48022100008b1dee00805a080777100087c803c,
  0x8010bb0015b0811408008714872b880582ca4c8015056c9b800c60802821008b8c80242d5c0400180803071001b9c802616884800180800e21377cc8801e70c4b40018080560f0007c4802a0836dab0007a880280801511121e4880122c514c008602b2f800ee0e3d3c001408001990800595019b2d000a08000650b7840800809d7773000010800c18d1480018052208006c0801c2d19985080120800a992ab26480120725f801140800eb910282082bc08000b5041418857c08001eb01ecf0807808000b30867c0800e94108c000c1749dc00a818a06c0058080002b06dd1c803c080025960a11c802c2342b40060081649b000104800c34b1b4005832c184000c60015c000822d04400160731a00006080279501146c800e08086c300023880060802ba90015d4805e080031d9a1490800208036b902d784806c0827e510003c4803009671e3000014816c08010f301266c8026,
  0x2848a8003008009c711dff8802203cf0c0044086e53d00017c80340801a7b0ed11480320800359011e6080781d3ef000421e839c000667fba0000a08004d534bcfc8012a5fa6800080808cdd0103d8800461fb3000262c422c006a5874f000fc085512300007883b65b1c74008a025a38001823bac8002401da800064080044f005fe880420260f4015c0762fc02f00801b3b0041248054080158f015fac805a08dd88100004080369269d400123276700064b1e298001808004fdca09f880320802b13006d84802e0beed8005a0802479005dfc803e037678007006f168011c0800ddb02f870801008078e500b010803008007db93027080082261e0002808002c508ceb0804401f288003c5e2f500006b71b4400100b3a9c00a208003014058a0803209bb3c00ca0801cb7000cd8817a0537fc04b2,
  0x1dd2dc0024080c1db0017ac80720800713003978803608001b1011fac81580dfaec002a08e168006a22a484002c06ef44007670cd1000300801c190928b0802008001f7041b1080a6025c140098051d4c001c4a48ac000208064c7003368800402aff000620801b7f03eccc807608000ad080011902ca6100ea08034e1001d1c835c08000e508002b3015b8d02ce08016a90010f881ca0800e95003cdc802819044c00080502f4001e021d28000a1f42d4003608006410d5fa88014b1d4e000160808df700039c80141a00fc001808164e9002a74800a0809a1300454880c2235324003a080121d062bb0803208001190247fc80220642d800aa034d2400e401d0b40028080110550dbf48012132c48002a3168540060438bac02cc08008290dd9bc80be080635f00111080c6080238f002fc48344a7b1b40082080129700d338801e056c7c0002,
  0x1d06e800dad118840276720c680034035dc0003208031b100426480ca0692b800064bd6ec001e0800359709680800e01d12c006c06ebdc002e081390d000930801e1150ec008c0f9dcc01f808035a100e74483ee3c63f000900800e8f008a3080620802d1d022844801e2d703000280807e790032a080186098d000300801183137610803008001332df0f080123509ac00c20800827002798808e08023e3001f4481040800133017104805a080c5950002b0801208034bb024e7480160800c730017a080744b89f8000a08001af23a03c80260801db7002d8881600803ba70008e8818052fd5800240d31d000980804dc9004ca0801608333370007a48008084c10f000074801003a82400205e96c4005e3e11c8001a08003fb003e4481ce2b7f3800a057907802b8084892f0000a88296080023908005ab010c0d0018080033d970bac801e0396d00046,
  0x8014b7198bf480263111b8000c0f62e0002a080099b0893fc803c10f13c012008001fd00dcc4810c2800003080008b776a3d40aa14f93800900a63f99000008800a0807a9b0008dc81b6218058000207553c007e0e2f180082080b01b0002948020088384008408049df000dcc805e413940001e0241140006053838004a08dc73b00001c80e208001df016f208162088a0b30000e48018bada7c009e3939100334080683f001d88810e080007f08000c101f3ed0018080015db24154802c08c7e8b00002c80240808e1f000614801203ad48001002c0b80054082ad85000210805c1222e8005a080026b076d14803a1622d001c201ba7400bc0805341001504801208023ad0020f080420800fef00a5c48024083966d0001548016080050900b71881882e4eb80096742f24011e08022b70837c0800e080260b05236c807c0800053080052f0495b5002c8ec5dc00120804fb70031108034,
  0x8019930cb278800417d2a0001285bf8400aadcdfc8002e0d6764002406144c001a1445b0006408121c10009d880506e778800820800017182e1481340d29f4005e1803000050080458f0005e081d80c2d9001f40840d8d00014880040b13c0006e08006411651dc800410000592aa7f4800c0807ed300f3e48026026ac8020e55f644003e0b8e200058095aa8f000030802a084547900003c802c19586c0252080043f007de08034080004f07f008800c0801079053220800808002652147b0805a09c60450000148022143d78008c080028311bb40805e94740c00d83afac4018c3f096c000c01c524006208003c7006d60803c082746f0004d8803408000599e130080440f8458001c020dc00054034a88014a08c1c5b00008480ec081b7cd0000f48078a6d8dc01903c651c00e602eab00190080376100c8108036,
  0x1a62800923ee9b401422cff70027e02004404740857b4000a3947e80018060f78001e02636400805a08b400064613c000220bfbd4002014a79c003c08c1d9b00004480be3154380044080095901724080700801a230069608024145ed8001808023d5003078801808160a9000a68809003cf18000804995800660d025c00640872b830001148048080033700537c801a080004f080006b1c2af100be02a6fc007a6350c0004c08e5fc1000018807e1e801c0036080014b12834081fa080015d371d1c82524f0f78000c03a39000041a8428010408013af004d008004bbf218001808075d1000f1881280319a8002a080abf10009ec80de080249b000a4881b0080f6cb0043d8802e08084a9001824801207e4f8005ccd2c10003a08016b50ca1c480900800c251203b48102080007f080013709661900b6132ee401f2,
  0x5054880596079a54003405ae64000608001d3020388800c90fd8000a8080023901bcf0800e0803c1f00171480a0080112d3f3174806e08014b1008a688030b5f838000a01be7c007a2069500078091b93100002080420800f2500205c800601e590003c08036110023f880c620a2a40150091f3290000348072269318000c08000e5080016f17baf1001c0803f670004c8800c6d39200018080c6230001b0802c0805b4b0024f881b00800ddb004bb88040080024b009048801808000c510fdb880500804e350005d8803a080089f00dd7c81d00b8634035a0800709002960801c08000ad8e4ce880fc08000b308001eb044f11000c08003e5b5cf6880080817fdd0004188028249b280030393e88002001c7d8001608010bb03f6e48090080092b09c8f48024080d7fb000dec8128089ecad00008c80520800259033ff080201c3930001e08006a10227e4801e2cd4580022090d03b000024804a080184d027bc08034,
  0x50fb4005a0800bcb007c608066080240b003f648138080120d001ec4801e08008f501824884720811389003024806e8784380006a63ba40016080061f0089d080ae08049970012e480180800301426d5c8020346e1c00040837a9500018c8012080048b8f10a880140801d9f000970800a0995f7900000c8012080017f03e328800e080062b35b06c801208039bb01b9f880240801acf008ef0804808000e3032000807c0564d8014a0a8414003c08003970a84d480a4080e76700010c80227a75d0007a09109c0384080683900029c81f20800b7b0213b0801627b7fc00420802485001fe0808c02bc28004e133edc01384b607c000c10f444001608031a90012788030cef1d8009e08015c5045074807008004cf209f3480260801ddb00799080160801843006a5c8032a50ce0001008004e1182a00804202af8400080808fb30004fc800a0806ef90037f88062925e6401067716a800a8,
  0x552974001e0800a85180bd880420c7cfc01680d551400ca080011b0be2308020dcfcf000a608030ef0992c4801e1673e8002c49649000be08007cd0ee1f4801208083510002d0805c08326d7000058801208008bfc8461480180806c2b00082c80b208000ef4ff0208042086ea1100018c828ea80600005a080800f0024e4801a080023904d1088018135a280006195f7c004234ca9800060800095136334805a5ac41800520c8e8c0026732328005208001eb080064100753d00440d65c40016080002f080008b0abd51005c0803c1100b938805a0c2b9c00be08414950002e88026064d9c0046082ab2d0001508294666288006e080bc830001dc800c08005170dbb2c802e35d5b8006e080015b07e914807608000f1080050b03ef710084034f080126080c7bb00015c826a08019b51823e8805608085b70014d48036654f700058080648d024ae0800c080214907f818809c3a1a30003e,
  0x18da8000720800445080055d003fc5003c08017e900344c809a674c70007208003590379bc806e830a70001c5aef88001408021590b6e90801808979b500002080220800ec300114c806601b03002ba0800151712ff4800608016e50094d080064fa27c002208003b31218c080860b8aa400a20379100058080002b144cc0801808d21e1000030807408b449900005880240810187000ca080a8042af0000c080dd57000d88808a0801c4b05bccc803002860402aa080669b01a3d0813e08021f5016fbc80ae0800fef0158e880260894c6f00001c804c8db25c0114080363500168c80180801da502049c8020d57424008a40fbb8007c08c5af7000090829a0f708c001a080afcf000148804208000c5080042704513d00120800ad9001ac080be0809d2d0014c480de1413d800f00880f23000078803c0802851005910800c06751800260800db70017d480cc081be5d0017e48018080074b70f6dc80480801a7b02786c80c0,
  0x800067080047f039c39003a01c0a4001a080013d0a0040800a082cef90002c48062073088005a74672c000a0a1b200006082241d00081c80062d8c5800802115b800e40229c000b20f4fbc007e838020010408028bb03b438823e0933faf00002482de08037450151a081d22b1e8c004a0be858000c0800409004730801c02e1b8005008d7f09000038800a025b240030d0391400122bc56000b608002e3017e6c802801e03c001808008e100bea4807408001f700cb0c8052080011b07cde88056bb3c4c009660f050003c12c09800700801e8f0090d8805408001bb1de8f080260869c23000134813604912800f808a0bbf0000c88550080015d02104880485be198002402709000d802a3c0002c0801b55065638801008003d70209e880240800305006900802c02520800880804937004f38803c3526e0000cc816480044,
  0x81c8910000a480340805dd7003a14801a080143b0189e880ae08025310019cc8046080055d0127e0801808000a70800373026cd1000e083fbc500055c804c080c0d70027fc81a0187abc00ee90516003840800449004668814c08159110013c08058175650004e08002f5006aa482a205cdb0006a0545c400020800f7f006a28801e080075100613c80603ae23c0036080144d043150801208023ad00ebb4800a080010719561880022c2a5c001004acac003c0a254c003e0800989a12de0801e230d34002a07609000100801741007a1080c005edd00030080027708004250199510060081b775000e708054236cb800140802eb7008b00809008c23d1000020803c0806e8900026883042654a00144080127300664881ec1b3f0002fa72672c000878dfac000a69ab18000e1728bc00180671cc007e08000df0cd420807e3761440016080183b29dc48800696e85c0002,
  0x1b9e400262c369000100833407000570808c08002cf007ef882bc08012d10033c080ce4c964c00f617013800040800a670082b080420803ec5000d5c800e53a010001208116f3004dcc803a080139f0e0e98800c16b42000080803a8700145080a80811299000580801008003cb1dece080300800013132000808a08002e302ec5c80120809ebd00073880ba0803cf700180c80620f9ef00174081a2801a408004ff12d6a080820800115058c5c81a07bcf8c00b80803029001a9480c8080064903671c807c0802b6d007ac4801e51b2f8001a0bff0c000a03b9a000240d94b8000c04ddc000245b54f800c2024a640010080266f0a67048032080541900b890816808031730249e083ea8af854002a01e7d8003a08001b103c29480143bfac4001c0f162c001e0811c5d003558803606c3e40030082a64002a25b588000808014cb004ad8802a,
  0x8016eb18cb3481ac08036530023bc821a08020e7000bb880020bcfa4001c08000c16b94b4802a6a0b480008098a58001c0800815002220800cabdd580012792e4c018611d8280480090768004869c9a8003008306fd000258809e03ef24000c080125303f9bc803408775c001457ea64000c0710bc001ec62d50001c0800373069768806e14fd7c0012082a03d000208818a0ca53c00262f9098002808000e90277f8801a080071f5481a4805a1846a0000a080afb700a65c802008062950004c480341c5c6c010a1988b00022096d2c02120800d0f001858810608aab99000054804a8033f8004c0801085004b90822208000c70dd16c802a0805da3008328803cb4bee0002608004074162ac809604517800e408000590510a082280808843000730800c1167b8004808034970006f88010080001d11a3788122080013d024acc8004,
  0x14554c003a25509001be0e7c440156080003d03bee8809008053b9035558830c0810ed90041b080644388880008080052f006d48802e0809b6f007704801808007374350b48006033420003608040a900057c802a08070270008a0801e080043f01b2ac8012080156b053640803808034bb01b4f0800a080074b00204c807208005ab00c2e881e20802ab9018c8c8018080008b0ccb6c807017e4f400180800059080023b05e2e5000e6bd358009c01a08000fa0396b4001e0800de701ca10807261994401fa041e7801f2179524015c0d4bac01a409742d1000014803c04c41400280802cdb04f7f48008818a04000a080153d020b68803c091cb0d000030802a08011810264e480260800377060f7080c4025f68002408263cb0003c08018080048b004770801a506aa4001817b0f4004618b8e0001a092c68f000014807094d544001e08000e30800301073e91004201c6bc0024,
  0x80d7a1001dc4804e1641180006129894003808016550055b4803408005d516cfbc82c409160d500003c80620804e05004c488036202fb400244ab34c00600808eaf0004ac810208000df08002390b8e81010c0801c73036a38827008000df080037107813900f6080023943c68c805a080ab0b0018d8800208377b9000214800635b7c800780801e4f003988804608345401c20800ffb01bf18801e040b0c007a08000ef0284388036125a7c005a0f63f8006c082325100007080ac0800fbb00fc788038080223911c0d880e80c7ff801640802d3b01e1d08048080065b31a2408012080671f005be4811e0805917000720806208007b5008b34803a08059e3013f3880d408008bd02368081d8315930008a0800883005c34801a08001a500ddc8802e221a0c02d84d9bfc005806b88c001201e76800740800e5701a5c080060817b7f0007e4800c08022250f46ac804c8cc49c003c0800599497a6c803cbfb4640038,
  0x80016f01481c80b208000ef080014b1a731900121c0c74007406f1840024080c27b00035c800a080011925e9f08068080006508000b304502100060f670c003c1442540018080f107000d4c803a0283c800380814ea30013e880220dc28400600802e2d0018fc803609e29802046824d002b2bb316400a4080024103ef748150080a31f00a42c81561b78f8008a08062170003f4808408004a300f17c80ca08435d9000138803c0a1df0004408293ef0001b8801e0800841001c84806608015290011e0801608001af239bbc803008010fd0061a4806c22fe0c0014080777100157c80460862a0d00007880320800a630057bc80460804fdb0091c8800c080006b05874080987ba5d0007208013c31462cc800a5f35c80068c6eca801aa0800bb90091c48064083a28f00005481f408002577a8504811a79d0b00090087bf5f000130805808087350068408042056c04006e08000a301d26080220852681000084806c,
  0x2d774000608262c1000c00802606589400283458f4008404620c00060204900020124750005808092830005a0803608028670a87a4808a02dba003025cf62c0012080040712c1b880540801f5108a950804605b584005a138db0010413a488000408170d50008408014081d2970012f880100800611066318809602301c004208025f7006798809e08005ab00f0bc80ca08021350014288018080015b506598801a08003137b61dc80126858b00252080a55b00442c83a008016bd00bff4807218301800240349e0000243c384001003bd240014c2fd2c002e080b0510003a880da3db4ac00dc0802a1d0809048002c9cc680024081370f000500805a080020b0109dc803a0802803000fd8800c0800347a75bc0808a08000a728b98482280fd76402d8080178d00098c80060801025061ea08076dd3e44000c2ede74005008039230014fc8120,
  0x800fa301a4508072080040f00b83c807e08542ad000050800a080025f303c0c8054080004704c6148108080033b006b4c814408026c902ddec818c080147100374480320803c2900efc0801e08001510192f480360801f39015b9880304a08580004080217301c53080080800f4d052960804c081e92f000288805607d29c003604c15003880802cb300306081400807dbf0004a0803a73c56c009608001e704d1c080aa08014d50094fc8246083c9370005e080160a65f1900000c80147d03a4001006f84c0032080016719c64880400466c8003c081110b0007508036080bb4f00795c800208000a324c7a080ea0804c5700ce9c81fe0800e9b01d170805408038b7007978804c074f10008008048f7000d90802805c7c000120808e51001824801808031b100315c8024080090723b11c80320809f6d002bc0810e59773400b40800b6f001edc81b0082c3a500040c81a40f0ac4001c08013ff233a8480301cef540036080637100f3308042,
  0x802185012cf08068080556302c500802204fe54006005736c006e080fae700062080820800c3107af0480420800b2d1e6a688012080025701c53c805a07644000426282cc00420800e3b0054d8806c30efa000140800f430069f88060129e08006ab343cc009008004e1012114801a08354f5000730800c34ede8037c45ce40006e08057a9013e94800a0800a81266fd080ce080985100051480a00800a1302b58480440b870c001e1f2ef0007c080094f027558800c0800ffd235fe08006188f1c006803bc6c003a0800ab5002af0801208089cf01386c80a808004a308005b3005dcd000273ddb80036080230b0073f480640800e9512f3e4801abd7a90000a080298f006b1c80aa080017f017b8882267b64d402300849df50001cc80c00800eb100c6f4801c100001f4dec5c8026080c685003cf880220809e510036b4801a080060d0d3b2080ac080eb6f000438804e559f2c001e08000431ca7908020,
  0x8001150f0c8080301cd96000605496e000060802e57000d348012a3cf100004080283d019878806608006850054548018087c1cf000084805408008ef004dac809e6e9588005808283790003188006080157d0076bc803008046450047948060083e5bb00024c842e08007b500227083f4082f27300070880261a6a5c011e057420004e0858b730001ec807408008830c8e94807e8d3760000a0b8e6c003208008a5002b188090080194503beb8802406b5c0000408003fb007e78802a080029508003c7014605004a08000894c4590804097e030003e08000b321014c80044ced4400060a35c000200806fcd004700800c6fd928012c09218d10000108018080f827000160806617ffd4059a023ba003000516e0000617a59c0028119334002408001e708004c100b01d001e0800df3001f80800608001fd97d484805a08152030003c0803008018710068a08006031a340026080655f000928801c,
  0x80029505a0d481c0081172f001974814c022edc016c76281c00a209687000143166b8004001bd98007208001d30081e4800208107150001408016080015d080028101c38d015212c5f002e2083a5230001648016080006508001bb02fd0100260841b990000c4802a0800371039260805208019fd02f73c800c08004a307b7bc8038080dae90038cc8058080b7cb000e1c80de08008ad8b52b88002080431f00509c801e07f43800de080161300ea2c80880920f4004e0dc4a002fa080246700f74480180801541002fc48012597a98000208000c508001c902b81d004c794eec006808122d1002e3c8004560d540014b4c6f4002a084ee150001b8822e14807c035802f2bc002408433bd0004ec802608001d308007d3008b2900220807a0f00057c80440813fdb00166c803401b2dc00747cf814000a01de38005a080281f084fb4801e40c848007801be58002c08649570000e0802a080017b0170448006,
  0x80042d0052e080ec0802615013358846e0804fcf003f8c8172080082730ff7880087293f8000a08014450183b4807e0800c31688c088018138f48003c04e240000608002f50059dc800c0800c73010b6c8054080e94b000e1c801220d1b000301806f000081e2e60000a64280400020800727071cc8805208004eb0066b48056080121f0071c88042096f08d00002c814e1385e800f23d483400480803c11002bb4801e302ae800460801ad700afd480320df25800164253f4044a6d57c800bc0800f4703b60080de080395b000a6c810c7ce354005469237c001803c6fc005408079930016a48050080118d00172c802a01f5080022098fc7900000c800201eaf000a23975a400d80ba1a77000004803408001913ad34c800c0573cc00060803aa9004170800c07eb5800c8080332b062f988030100f280024027be000900800493192680807e,
  0xff1bc0006ad5b18001e080260f03a8e480320807f3d00b6188024081db570002308096081c6bb0002e4801c08001eb08002f9008fdd0014040994005408004b114b2448064036b4c002a0810f0d0016e0805642e1f400040a362a500000c80180cd83c00740820f75000634805e08163f1001698802a0800269032eec812c747bc40014080275f001e8c8016cda148003801a1e8003c08261fd00017081541acf2800420813621000264808a0800a490077708026978fc4007002dc3c0206080ca09008368825c080025106de008120080013d9ba840816a081507f0008ec8036080028d0117808010037fe000145bfac800220a12a8300000c800e08006a13245a88028087bd010000a8803808123710001888064041a30005408001c908004e1020d49012e01bcbc01c8081143500026c808edd0be0001a25fc0c000a025db8000c14a3c0002c081b0e3000188801e20b9540046,
  0x9632d700001081d40d61380010080614b0002b880540949200042077f34002a08003c7c1d65882b2080804b003f8480840702fc001e2735a0000808005a71db690802a0805d95004e048006080457f000830800c115378000a080010702709c806208010c902ea80800a09b3f400201034fc00589115440050080c8dd0009d4805a3fd14800040a27e0007a080282100061480e208035510116e8846e08010fd0cf504813e7ec330000838000020800061a966af40481ec1d0002408009a300956880100ffa08000806f418007808007b5142c18804c0800f310017d08050080ad000062c7dac00d621445800020b917c007c198654008608090e9008210804008001eb032e50803e08000c708000df021875004c1000013080007f0be80d006c01f6740476080089b209248837208e80cf00007480940ebbcc002c0802c4106604c804208070630131f0805839b3a0001e,
  0x85c5000080b998000cc08000c146bf28800a0800be1083574802a191880001e080630500048c8042080006b4c98c08014088e20d000028802243c3140078717d7400245465640030be20cc003e04ed40000c0800829003ba8801c080605f006810801e36162c00900813b8b0008c48158080007f04ad4c84f246900000ea05ad6c003622f0c0007607029c004808001f708003e5010ecd00060802cad006a0880180803b030258a880120816543002094801208013573f39c0801a1563ac004e0bee70013c080001f1b19388014080976f0033b0800a0285cc0038080a83b0043cc802873b384003c080060d021834804e0812409000b588008222568008a08007c301689480ca0ee6b0003008466ed0002108024080032908004cd00c9490024059c4000140800e170058e88046027eac006608000130800029a728c10006080044501757480b0048124035a01cbe00228,
  0x80005908000c71ff6f9002c32e2100004216e88008404ae2000b40800029182fb884ee154cf400a80803a7900940c803c2ead7400280808425003bc48032b9c12000c6086eaad00016c8022038190008c04f4a8006c080a74d0006e08018080dd870001d080460816ab1000174806e0408680004380c40001a02384c001e08005cf003e9080040236e80050887ee8008208005291062fc802a1059f0006e01ac5c005e08189c1000768809c080006708003e5048301000e21d664002e0801e0b03f9a8806c08009eb69a950800c0801a890bb2d8802c082204f0001c0841a08196d500021482ca0800e2100b78880540800ddb0a29d0800a083a0df00033c801e08012bf13c98080240800f5b0082088018149898002a0800355025b9c803c2297340026080b2f9000170809c17ce78002278c57c0026027cb8000a038d2400c6096f18005a08005d1015f2480a2,
  0xa01b2c001a38662001f6080044f0b558480ba080003b080051b04ecc1008605157401540801307001c148014cf0fac001edd66f8003c08002870071b0801c01e168004e080fd99001a34801e0800de75794e0800603b91c0056080074f00a168802202ee24026a930bd00060080afd5008550813291b7bc003808096310009ec80aeb128a00010084d6870003c0800edb9ddc00540806c67010a74801e29974000dc0806713000b88800e0800eef0b24fc802408009f508932c800a080028d051b708020613cd0006c08667430000b8802a080f413002abc81d40807ce500092c80f6020810003c9b68e80184082a5ed000630805c2a2f08000a0800ab501758c80180804c0f002fac80600808dc5001254800e083012b00014880cc0808ee70011e080a0080112d0457208132a60d04000208000df080045d010a19001e0947a750000148070080038b018534806217a098001c082d611000060800c,
  0x8c278900002080fa080501d0038dc80e07a6464002a0800557294848817a08b3fc0054081060100056c804e0800b2d2de0608246dca8b4008219731000500811fc9000670804e0800fa161cfc4800a0800f4d60a2c0802608bae6300002c80460b55a800740801915002e00809a01e234002a0802d1f000d98803c5064000012a3e0fc005a1442280084080022d080026b032461003c1a8d5800e42780a0002a0800a9f98196c817605b2e0001208001df080059500b4bd001c02d29400ea139b9001ee081a6a10015ac80ca1c1100002c35b4c800640803001000de08008080100300317080e4080184300c69880288ea8c800c2080fe4b003694818408009f703011480780803aeb0031d48008094143d000014807608021970017408014033b680024bf587001c80803b2d0125c081540800449013f38806221f08c0018b9092c004c080133721453c8006080efb30003008096,
  0x9c200d00001c84de167958001e08438bf0000e4800e08043b502e5d080120801d5300454c800402769c007ea3c2a800500b9618006cbd0c500034340b48000808489800040800557032a3080300804f67000e10801220d4bc000c03404400a8080509f001224800c0839c13000564800c080202701ec84807a0802395005d8080cc080009508003fd02ed9900ca08005e7013b3c827e0d9d08000c0801cb5051a40801c072dc800507d3758002a0800ddb00bd74802808000ad0933b480c608000650d339880602558b80054091775b000030840808009590765c0802679964c006626a638002a0962d0900002c806c8adedc0004080062f03182480180a20cc00381657cc0046040788003cb7f21000e6431144007e08093a7003188818a0806f61000594803008021c1006e1c805a07e120010a086555d00012480105098d4009e08fe700048,
  0x8000c7080017f13da0102600818af9001f4082e203298400362572f0001e0a9334002e08054f7000a98804a3b177c0016089f8800360800481066b7c802a032118000c0dcfe0002008002512f7ee0804c07f87800685708d8008202136c0060c24b4c01201af3f40056400b8800904191b8002408140530018208054080191b21ee2882980a168800c6080266f02664c803c08001df08eb0c802c82749400ee96963003c8080021d09c6808048098c28300001080460811a1f0039fc8020024f940006080006b285c08803c055460003610841c001008000fb03663c801208004e10042308006206a2400240858ea10000b480e4080156502361c803e10000bf0767c880400819b6b0004088152080032900ed3483161d22a80032084f3910003c4800cb0464c00ae0608f000160227040002080118300fd0080120800517005d5c800c,
  0x811c9b000f1c801896adcc000a080018501ad48801a166c54003c127f0c001601dd3000785ea1000008c93eb0001e116e54001806d24c00160843f79000048801808004a9139b18803c085cb4f000030803c67c3c800d40800335076250802a3772fc007008fdb4000ea28ec0000604f1840046080543700be9880180b70d8002a0800265079824803e08046df00c398806a0800c9508a68485b447c8fc019208018a721d798806680720c003408000ad08001fd138505001a080121f14f6e080460800a8b0f6fcc8008026594004c08002cf30486c803075a77c00080bcb9c0012080b807007958801014a2e8001a05396c004608001a503a278808001ea4800e808000c57dcb98803206e5b40016045d98009c0c3ea0008604742c004208e630018608004fd0040b480340800089062214805a080031302df788174,
  0x800853016c00818a080b579006ad480260805ba3006fe08090052d80001e0801ee3003c748024b51ddc002a082feeb00008880100800287011ad880360de4ec006608026ad004230803c096eab1000018826c11c800052e080113900107c800a0800ac100e010801843752000142c7a58000620ad640016080115f0411008060046a40001e0811813000114805408ace850000248042086d180036081f65b0013bc801a412978004208085a9003c5c80903bc8dc00ea08000df025fc0808808360e500033080489d94a000080800737002e7080400800829028cb080080803ae5001180803c080358f0006b8803408083cb0007e0800c08041150005b8803608045ad014574805c080036d87b2ac81ba08bd75d000030819a3b770400120458f802920800223739b9c802a08001af00d0208464044938007208000c13301dc80160804cf1002e68803011da6800480800cb349e468801e084058f00003c8008,
  0x800f3109f310804039f4b000020806929009f4c805a080098900dfe8801c08017270e7660804808000b32f4090819a0818ead00134c825608001f30ae21083b00804451000ef0809408006490173b8800c08003710a3d70802435f2f8003601b32400080abbe400b401e794001c209e5c019266d488004e0802875097014800e09b8d85000010802a36160c002ea4c9a00014481ef8002a01c6cc0016080166d000eb8806828ef98007008007370038b8804a08000ad01a4ac81c6080028d0800293006409001a0cf104000a08000ef0469e08032034a8400b403dd5c008a080099b6f8a80801208001bb041a8c81d4080340f0005fc82d00807e9100a00c807e0301b80028040f08002408004c70b1a8080a808097150002108048444c60018655116c0002490850000c7272c80028080b68300019880080806c730008d880769c5f7c000c0802a4f01a064810a,
  0x800eb701b274802a0803bb70008f0803a8b700401b8a571fc0228079ab401d40801837002f448144080508300ed4c801c080230900183c80480800a6f01e5c4801208013df021a808002cc0e140046315870000808f191b000020800a7297bc001a5a5a68001003e17800240287d0008c080088301eb688040081d85700031880501a8e8800060200e402826259d800763bf04c0048080059f0546fc8024078edc00180802479001b0c80240800ffb16b3248024080c659000b3480082e2634016008d98a7000054801e08001df007938803c0804a570283e084a00bc4a000c41b7a5800609f2658002a083005b0000e4800223bd00000408003050095e8805610cd3c0018159934006408002831312748042080170f0457b08006446d6c006e2840d80148080049d046d288066080162505c63480c8079b1c001c038124001a,
  0x46a1800060809007004a74800c0809e27000eb48078c01abc00e80803a7900072c8050080974300028480d628da1800b608044bd005654804008002bd1a0a0c803c080007f08003df023cdd000e01d428002e01ef9c0006080492b003de0805a080116f0095c4802a1baba800a8a8112800bc09ab80100001080ac180000bb5f158802a080398b0016a48044080006107a68480480800b150040dc800c01d05400060282f800d254471400160553f800f610a97c06184f9e0c00780800f95001b9c80e60800d8701c400804c08001f793826880565595c400046780e400243cb61c006e0824c790001908004123648001a01f0f4000a3fad40003e0805d1901e0c48030080c145000514804e0863d8002a08023f301453c801206ac10005a0804fbb027c1c81ec0a6d7400dc0802f090459fc800224c4b801ae0978fc00064fa820003e,
  0x80031300ec28801a08021490366148004080bbf700600c800e303550000608129fb003734803a04de500062084a37d00006480700874281000024805c080955700100c801203cc50001208050d500a7e480a8080017f0212cc80820803eb900c8b880a203d734004402c854061c2ae3ac00960806aa300097880560817c1500028c804208c162d000038801e080094f00670480460ff1500078080002f1ddd208006080041b01b24c8032080534501e4108012080011b255ac48064080f265002cdc806e0858789000268801007f248001a251f0c001846336c005a09afd7f00001081780800083032dc0801408000591e6b08802a0244c4000a0800a1304e7b0800826192000160ae2dc000c08027c5001dac8026a9eb90001e143164006009dc3c0022080442301c17080480802335005c40800808000670af5b080122879cc001c08067790002ac80e00803dab000454810c08001c11370f48482,
  0x26e7700008080086900e00080700801ae31d8fe080380822d0f000f5080ea08015971dd3ec81e008017f3000de480420801aff001a18803437335000305fcfd000360800a9950034c805a0d497000120801a35045b04804208000a30fb44880fc08008e10069f083740968c800220804717000f848038070c34001c08000e508f39480245b7274000e0809b63000518807808038e3001ad88010080094d318228801e0aba74000c0800017080003514175d006c1f99bc005402e56c0024080033703f66c802a0809deb0074b8802672fcdc003408003d102457cc05008001bb9c8eac8084c6a1bc001e080006108000b509a541001c02938803c86d5a580018082e87f000088800608083dd0001e4801e089dc1900008080340801445001ab8806e08004250ee8a480b20800a6f029e3882469d6b2402d2080d82b000d2880460f1224002a0801709000d08805408000b50b1a20815e07507c002217c160000c,
  0x275a5c004213b508002206f204000c081aa2f0000b48014081133b001a5480ac6b45c4001a080429700ca8880726d097c03d2080129700f050800463619803ba08001f783f124805062d794004c192f240044262e04000a04e42000141051b800120800bb99ba26c809406db54002a08001c900d09880bc08005c900b1e080640806d0d002ec8802c080001f080003d14e941407008001af1927208042080009731e1748008080555b00799480ae0ab2f000705e9e9000260800cf14077748016080038f00d3f880260800d4f077794802e050250003c080332b0097c880ec3bd920005e08001cd202b6c801a080993b000bf0800a081ee11000264804a080019900dbe880340ae060006e086adb10000dc823a87ec900378080080f00c52081da080bb4b006ab4800c080157d0043f48028080042d007fa48012080024b08002e30266a10030080229d03d2c08002082c8f70000ac80101587840006,
  0x51c2dc020c08e15404de080922f0036d88014080a6990014f0800a080008b03519c800e0803f91036b8080ae08028bb0011fc800c041e4c0016080015108007bb00cba1002408042e3055f98800e649c84000c0353fc007c1d1234000209cf6800940801e4f000cc08068b3cc5001d808068ff0036c0810a0808509000514814e126390009e4d14ac003a36d26000260801acf0066048022080023b1894b0801a0335e4000a0803daf011e98801e080025fc9933c802026a99402160800ddb0026e0835255653c003608011ef02bb90805a5d4bcc0054091e9b5000024802408007e12ea57480020803853008368803a080089f818cac808c0696c4007208048190074a8802808017f5008328806c0768900044080181300e938801008708670000a8803002eb4800202ee26800040207c0008c0a88f8004808009ef003b3880342f6190005a08012cd005bbc8038,
  0x54c28004e4b931c000a080045d00967880300511980048aede18003c39d7d00036080165500d6bc8032080645d0090a0809a08000e3080059502d5ad001e52f4100048080028301b120801406c7780148115ea801380801795171a38823a048f6c022a0800d3d826f10802805f5e0041668e87c00520818805001830800208007bb007d74800a085f911000198801e2ce4340008bd46b4001235c9d8004e103744000a0805da90004988018080006508000c7073429002a0f09cc000e0800175055cd8802a06abbc002a082b085000130801e0808b0901393c80100801f9706795c801e0808369000558802408003710ac4d0802c0b5618004c08013f302748080bc0800301036ec881baa701540008083861500019480101bf564004a0801d1b05dbf0803a080028d00db248018507714001e0308700054767d18006e6373f4007e2d847000e2,
  0x8089b3008db8803467851000a807d640004a08409d300023c8060080040700bb948438080096b36c00481da04ba5800760803dbb05129480840800d8100138c80360281880014087440700004080240805b67000d18800a080d493000354800808059f3002c1480661c0f280022080664100360c8024080002f06672c804208000ad0416b88020835d48001c0801279124f80804401aee8018a0802597005034805a080c15b0013508122080013700d5a480580ce16c000e0800805005ba0805e40e06c006805c08c001c080008905904c804808011ab4cc9a4810e0802285010dd0853c0802f4507ef88802a575c3c000403057c001a080597b006718803c080341b082a3080180863dc3000100808208005d5022374808408004b109d56c802002b6cc00a23b2610002e080062f041ba4800c049cbc001408193bd00014c8060080035501145c802a08002cf00b2c08034a7cd4800140c523000b4,
  0x82e3a300058080040800b5d0027188054032250006c0802a97001608800808016db026bb880340f8e8000500800b03005aa08004190008003808087850027888016080032904394480260825e49000230802208004c1007494804e300630009c89c2c80032031384011e0806571004a58801208001b1068a3c8074db733400400800eb10adf948056b0b4000060028e400270b0aa6004f00800449080051100c48100420823c8300027c80020800943007508805a080421900125c8022080102b00210080305cbaa0000c53a1f8004a0800329004ec48016080005308001b102ce990030080bc8000c2c9f70008c54ff38001885566800589938e80084033cf0003808027370d5f2080040c18d800180f2dd80054405f0000025884840058080326b0237b4806c01be7c02b4080075504a4f4802478119c0004080aabf00501c8026542090003c,
  0x1d6e8c0018aecb64000c092a54000e05efd00010080003b08001f723181100902c7ff0000e20888c002408011c300195480060f6f40005a080ae5900a5dc80180239fc00300ef26c00840822f9d000394801e083ed49000088805a0800c0b0023bc826a240610008e0800e3b0066cc802408000e508001e706f66d0078025c7400080cd91fb0000048072080421f005a58807009c8e800a8114fa801ca0846f330001cc81e00d1c2c0186080044556c6d8802a08005150241dc806a0801181000f3080200800f175214d080540800aa9124da8804062a768001e03bd0c000c55fbcc002a4d8fe0004808001fd1285b080300800f4d001d70807e080150b15efc4800608180a3000198801808252130005e8803c202980002c08bf1c7000058806a080013d13aa6c808c0f4db403e41f80f404c25461100016080ba7d00020480ba04137000660800b9b019fec8002,
  0x8039a10034ec80920800e5d555cf881c6080afa300122480140805243004da480ba08004190092908076080279b0028ec802003d054003c01c55c000c8ece8c00460802d0700b41882ae9d85a4040014d5040014083a15700007c80840800943080104801c080032b38b4648002317620003c0806cc70068f880180800971015a48802a0800481019dfc800a08277e10004b08014606d780028080035502adc8802a080038f005994800674953800b610e60400ca0d50d8004816e3a800180c7bd800480800551024a68810465c66000d6080044f00e64c80380e2e64000a0800049032190801208092ad001bfc80184700ac00265a93d00064080d013000f78826a62fb2c044c939e0c004808000f10d0034801c0869c370001448104034d84001008039bf0080dc8012083a06900010880440800029080013d2e360100466fd68c0044085817b00013c801608000bf0594c08036,
  0x3f7000070080023300fea080300800971038040806c08044db0005888182dd605c001e18ec080010080016f2a28088044080011536a30080521c409400ea08dc03900001880ec96127000523fe304001e08003d1006150807e080134336479482a20808a490035b0829e0800acf420eac80060802af100067880020800b6f172424802a4a087000282827e00074080e0170008f8800a3b0dfc0014080005308000c7421eed006603e8f0015c16c8380024081a4fd0004f08094080b01b0004c880d808ce5df000048802403825000a810aac000300800745006ae08012080011b03f1d4800c069ec4001201c08002540a6b9801441671b0005e08002930117b4813e6774d800bc0c6ce000ac20000059d0f6880b6020ffc0012048b480016081809b0000fc800c8a8c7c00bc22a5cc004c08125b90004bc80720869c8b000180808408079f30035b8801e,
  0x8001bb008634802a02c220003c3362e8006c080002f080028d05955100980c7660000449daa8010a01d49400c408007f705b98c802a0801ba7001398800208019b50223648024080023bdaaf34804e8ba20000a20303a4000c08011e700226c801208021fb012e8080180e16d000ae364a5400060bcf3800720c05fc0060085fadf00004c801c08001b101eb4c80660801223476dc080420801e8f00099c8062080ee09000538809c0c2440016e7b60c401eaa023f0012207321c001c080055d005004800e0a6f7fd000008806408001250be53082e40527f8016008158c30000d8802402bf20002607b4840042086b2810001708082021b94000e1d3ab000282854200048080269f0db330801208012c1002c94807e080031dbd77d0804a080ef930022fc80340f4a4c00a49686b400783be06400900804ad500036480364ce6d00198,
  0x2e8bb8001208002590190a4800244cf90004e093f8c001c080302300a3d4803e080022d03ec2082e251e884001e080015d023d20805408013370013e8805e0802b13046254807a0800191033f68805a1c3edc0022081c7b7000b708630081dd3700027080200837c07000190800a080018501d664800e08003ad025040806a08002390407f4802a4dd1c8000c080201b012180803c1e15780026080511701289c8010080268100303c802a167808003002dd3800740800c7701210080826e6124000e0800295057020800c0805d170002f88078081702d001978801208000ef0fd25c80342cf754006e080011b02d5508034214c0800740837b670002e081080991f8900001080121fe0140052080025704f2a8801a093b14008e080531d0087788018080004708000610b18e9002c080040f2f42b080e2081297d004674831a08002ef0326f88022be917c0060be163400240ad45e300000c830608005cf0077a08036,
  0x80124704a7b88190080015d0cd2a881940843beb000040812c080089b004138818c0949d002260801aff00729c800208007eb00d18080340800107020928801808007e1002da8802028f34800580846a8003c0808f2d001980805a43d394007a080076da773f8801609d958d00000c803c05496c004e08001f78fc02880080504c8001e080491f0039348042080009508000d30edd5900042c7b40000c08b79250000788072415584003602a978003208001a527e8fc803667e4580034080061f0a48e08042080d7110006cc80303daab4029424bcf401a008026ad00b45c81c60860a8500004881d60804b31039a2480c4139374002c14c95c005e0800469003300801e97ecfc017a04cb30006808001cd303d00801c080047f18c528802a0804fbb00045c80120c48f000080827293000140801c055f08005008001674b12b8801893c6e8001208003f50127dc800c0322c40052,
  0x15d250004607efb40192d916400032080027702a08c80d008253390001d4863e08005c924be40805a0925a670000148054080f04700081480360d09d800541adc10005a080d6ed000e2c80b210b198005404a31000300805e8b0009f0805c097cb8002e0800ad96e49fc80300807039000e04803813055c000408010910024b4800c0db09c000c4b8724001a080566b0010a080100804879017940800e023d140028080089b03c50480146eadc4011e08000f112c390808008008a502393081d84a10c000ce202e34005433d16c00a816307c023a0800d030ad878817a0812f4f000154800a080078d011df0800c0800481004008805c03d2e0004e08018a700133c80a2a69580008808243af0000f0800c0800565047bc88044080ad5300a370800408016ed001098807e02a0e40072021768000608000d32298cc804ece9ac0004201ca64001a,
  0x19064c008a1572a00058080ae71002250809c080db73002e08811607b80c03404b273c0030080019902507480440826a17000fdc80525d1bc00012213fcc00363ed75000388b13c000040805441000378800e08008bd02990c804c08017a5000c9c81b6080031d09502881288a4c180016081b4330004748020084c640060080493700d2bc80a2080e287001f18800a1ad5c400c208005770277c0801c0826380060036ca8000c186a5000c8aa8160001e01c5ac00b2591d8000b008083510003e0824c0d416801ce0800be90016ac8006021020008e07a154004808000d308001df014ebd007208638e70000908108082f3a10000c080500800065080009d07522100ca0800b6502889c804208016f900ceb8800c062c70000c11a9d800681b5038001608008f90cebbc802608016b5000f10805a0851d6d0002b4800408018491f727480123d43700020,
  0x800167029608804818014800f0080020b0204e8820a1eb92c003a080012500fae0800cb88228000e0c503d1000004800a080a1ed009b888060862998004a08004d51cb8fc80281b5d240140080ba410037f4819e0a95b803340800025080017b362011000c0894373000108807e08016552e386c803c299ba4002008072fd01c52c804c080a37300026480aa07dbd80046080098f00318c8090080166900147c801e080373f004d1080380800d3f002a4080240800c830094888010080161301a478809e0802ce1000ae480460803d1f01a970800c080010f00d3688030080c979000ee880502e683800c4080387100a5908042876fcc000e02ecf0003c0806b2d000368802403f4d0000a08007ed003ad481c209b118017074e28800342b845001949fd168019009ce0b900001881a403cf60006e08063c100c254801c66dbfc001a0800713b2a878801e0814bd30029fc803608001330186b0801e,
  0x10c4e4001c06c60c000e065f80006ab1a67400060d7a60004e0804a0f01c134805a0807c49002190818e25579c02da08001cd13128080440a0a0d70000088022046b6c008008008c3278ecc800c0b9775f000004800608007790066b0800a080116f005b74804214d82800080801763278978803a16e234002a0800da300132080440841cd70002a880583e43a8000cb16750004e560c64019a08c90002a0080029501f04080640800e591631b88014035a700016078e64000c34782c007e079950002030cbf001ce69190c012c06310400043524ac0048080553d000474801e0808c6f0010688054080815f0095a0805a0867759000024806c1d882400440800083626d44800c529084003a080ad45001a40800c2e95a800b43c414000060b4f24006008008271dcde4809c0c303c000c081273900063c8026,
  0xc350e00184080011515292880240b8890002cacb398003008023ad04eef8816808007cd007dc88426090d45b00004c804e052ee000400801dc50046e080060802b6d02de4c803c080ece90008ac80cc0414fc003003c234002408011150046a480ea080276b01ecd881e80806731001748800c2f5a60002e08005771473e4802cd63e9400109af44c002408121a50007a48032080ebb7002560805408032b70055488034057f3000980801a030010a0802e676fa40158dd8c3c01b40815d37002e448180080003d057474816408016130aa5cc801e0c101800101522980012080f89f0013a4802a100004711a8d0800e93670c00a20826555000230801c0802335027e88804a0800f530030948060080be27006cdc80421b33a0012a08014b703b79c802408071d1001614815808001e702ce9c81c04946ac00cc85c5cc004404b19c002a08088930005e0806a0d2bf4017c,
  0xd3ae4001e0800d8b032f80802808023dd11c850801e05e1c400600808f6500045c805a0bb98002520804e9b03228c800206c2c801860836bd10002448076080015d013f2082e4080082304b5f880040349b000020801c270085e4801208006d308ffd8800a081073f00081c802a08001af0dc98080140455a8003c0800ed50d5d608004080e1610001088024071c70006ecd4f44001e7bc7e8002e04446c002c03ac040096081169f000a1880100802c2301f6f880626c7d8c00160bdc18003c080069d16a67082300815997000b9080dc029ce802701dff28006802705800e202316c00120800905002a60804e13106400f008019a3009f2480020d8a6000c436d938001e0800abd005a24802c080283100128c822801c3c400369ff4a8002e0800b47320904804a08000ad0800251033089000c04c400004008013d50eec80802429d1c8002c,
  0x27dc00006b192e40010126384000605cb980048080009719b7c880480801e3d05fda88026088c30b00004c800609079e300001080160803ae50096b480180801c8b000dec80300b90f4009c0800259080031d032ebd0018080016f01be6480140efa1c002e0805209000378803e1f9bf40064080005308000c7091b5500e4080123700c8ac800c08002a10059c483b417bb54001a080074f9f2c688018080166f0245f8802e9a2f84000815aa9c0294080357b00490482dc080143b005c5480b20800d3d001668805a15f78c004808001a502d0e480382b276c001c50529c0002bf592800660802027096cd4800c7734dc003a080432700b700804e01a25c000c364ecc018e080003d4e3310803a247efc0032080120d004a9880280800a7f1864988084b7cf0000307b37e0001e67b2dc0032080039706260080a2062e1c0280053e4400723ab6a8000e,
  0x805227001c34800403fdec006c080550700651c801208000df08003ad0740410018081f7d7000b70800608000a7341e44805a089d5c50000f0804808006850048c0800c0803d03005448802608001392cb084801e4a87e000d0172c8000f80804fff027e9081f885f0600012209c0c0022080a3f10006d880420808a49001fa483ec0800ce332bf84811e080251902562080360806809009624803201f150003a08315cb0000cc800608001bb8ed67080420805a85001014804a101938000a0e84ac00ae05f14800981762d800281e9798000e0800565008ac4800c080bdd100652c803c080019913ae84800a5a0438003c0802ccb0152708054080224b000948806c080253d000bd081c4080045d273d88815c081278b000170809c3141f8001e080094d01120480ae080062b002980815c094d8e100002881722f0b5c00fe0801d99000d28802808005cbbfb608801e08034130009cc8036094af6700003081081acb200050,
  0x80009508000c535721d000e1b4c78000a028d0400cc06761400183790a4004808d2f07000024800608000494175d080960bc28c001e0232f804ce05c2ec0018796e2400380994e4000a080044f02cad8800e0807f150009d4813021795c005416b5dc0032080319f000e90804898ab000030080e02d0008608024080908500038880be92be6c022a08f1393000038801e16f754003c080453103482c808a080210d000dc0804001c440000607092c001808db4eb000054801484d0ac004005d4a4000e08017e10a9dc08058185b50008c08166370003e880cc2837e0002832e950002c080123145a4a8807008018550336a8804a3f89fc043e09fbc8001208006f7002204800c0bb954008e080125f030f908030026070005c062d5800c408007ed0067b0800e05cc5400b408068390009dc8174020fb40150,
  0x803a27000da8802a02de84000a312510003c080004f051ee88018081c637000108801808000c70347b880660804e3d005f1c807e74487001b204747c02e0bece5401a608086a5000d0080340800923006528800617280c002c080854f00095c806a100000dceaae0c0c00805d31000c6080080800aa9016670804e1e6e84002e0800905079e188056032fb4009a08060f5005b9881024cc554009225f5700016280e2400960a3cc80014080016f0ff7308078d7d520004008006470def608054d23a6800740800fd103247081c8100009d3abec08138080a079001cf084da54943c003a08001a501d29880060649d400204962f4003c08001611b0224802a3b8070001c18000117d0898805a0863ead00003c8020088fb4007e01c918005408089f5000a4080940800b99063ee880083002f8001e061024000404d22c00240805243004bfc800c,
  0x800f594a971880020801615006e3c801e024298001e083fdf300017c80580221c4002408013af0441b4801a080160f087c808048263c3000e408004c730dc4881de11175c003c08067e500080485601bdcac001c21ac2c004808ce9f30000248024080127300308480140800e3b019d84800a0802a89058f9880b40800869958f808048388170000608001a30124148032083c5ef000080800401c7e8007e17f3640038082c5eb000a9480360804df9007460801e080052900baac80662d4c1800960ce39c007008b82402ba08011ef0e0038802a032554000a0e33d0002a08001a508005ab00f2dd001e21ed60000663d04400320f8cf00004080051100d3388026727e1c012a0ffca801040805c0900050082a6080cb650003f4806095e45c002809a4dc000e707d3800240b26c000825330c400120849b490000a88044d642f0000c,
  0x803aeb001a9085208343f0029c0805a95002468800408194950001508012081ddeb0004bc800c54b8a4001e080049d0059b88054080e70d000270800c0801625001338807808006a3083bf8806201ab34002208000e308001610324c1000c099af8001408044c9002b008024080011b0edf58800425eab001440800959449cb8800e0804d0500fc3480660879dbd0000408018080b50f003ef08024020a98005408006555598a0800a080005909465c806808125d1003cd4812408005a703b73c80064222c8005a082711f00012c854e0d00d8000c0828b7f00028080900800ec3002ae0804c08212d500043880860800e2f08fe04806c0cd0f9b00000480ca080013d023130812808018b3005000801801dff000308bb490001201d8940004a4d1ec0030080008308000f103e3c5005a178a10004e0802afb002724806e05741800764bb3f4004a0343d8000c0587e0002208001cd08002ef0146dd001e280f20003c,
  0x4c4e8004808000530a87388014726cb000b215243c00b40668f40020080019901bc0480240806a9100d444801e0808699001180801802bc10001cb0cad8005c08012534189a0801827e8f001060801a230013ec81a4be0bcc00e01a61f400d60800a9f2ac63082ae044e640042039170003016429000100804b3b0016b0801a080016100cddc801c03a5b4003618ca98000608038dd00066c8018a8f984007e080001112900080200800265017fc080900800d870011e080309ac3c003f403ba1800182c2f080042045144001a0800359080044f004791001c094d42d000018803840cbe80024080005308000a32fc381000ca84ad800420ba23c0040080759101a3948042089d60009008934000120818af700056480c8171ed40046080010d0b4780803e0801a11004d5c802a3dd5d000060226dc001e4f2158003c,
  0x6056bc00300215cc0052085b97b0001688068067c48002e0801f9d001824801408010a502687c800402052c001e08000e90386a08044059b18009405efb0009608008410194c4820a0843c870003308038087ab8d000040806402aa68005c037dc000120889240006080156b001ed0802e0800dd501638c800c1b729c00620c0788001c0800eed002be0803608000e9080010f04ca6500020803d7501db10807e0878d19000104802a0801b4710a060809408065b9008fe8802a08001c100872481460805c4d0160b880b42859d002be04f18c00182c49740222241580006408002810072d8813a081fe4f0000bc80284fd91c0006080dd87004308804a1084540022419fd000b40821ab70002288014a7368000ba28ba9c007c0810b890017dc80060815e0b0003a8805a080170f27ab84801405b5bc006405766c002c08002f900c7f48006080e61b000d00801c,
  0x800d2b05fc9081320287bc00b402d71c005e0289f801e80d175800060702ac002e0800e1704a1308060080006d02a7b080480804115000a8080620d898c012a05e908002a06c5ac0018021c6c00a408004d525101482b8c554fc02b80830a9900080c80167f8cf0004e08007eb4434b480025480900034080121f0df668802403a5c000140801a6901e208800c04b400001c0800805085188800e73c61c015c080534b003bbc8102080020908f57080360803a2b00ba8c806008000531030c4809a0e7e7000d8039c6000180800a49101730803ccdcf380030a6666800840803277089af0803608000df08004ff02780500c2080003b080006103eba1024a030384001e1ef8d001e02c6d30001808000110800071102121001a080109106bffc802a08024b5011198820a080ba53003a0480341e5454000e0559000024844f28006a645dd40014,
  0x8065a10014a080020800d8d003704801208000e351c1d8800a71a534000e0814e8b0002688030080263f035c18802a8a451400d2081a099000490815008098b1000cd082ac08053470007e8806c08085a9014f20802e3b5bfc00ae0800dff654858801e080065b5cb56c802a9435d80086080092b00208c80160db060004412a3e803220802b4b000564800c03d17c008c08023a701eb6c800605a368026208001910302c48066da24880002098b7c001609d608004202196c0048bc74440056080033b006238802e24abb400446663ec00340800b1518a98c801404dd34007c69230400182a8f340030080042d011904803e0455e0001e4928a400be150858005cc054b004ea1aa4a400bc080040f00c094800a205350003e0800989001f1c802aa8298000040374b8003c0800761049800802a08001331aaaa4800e,
  0x80ba1700142880180802b6f002c288032080078b00322c80cc0801169000e548354d3a3ec033c080b82d00040c807c082467f00108c80067c1178000602067c001808016cf003ef4802a0d2ca8005008043a5004448800a3519fc000208003fb003e20800a39122400081d9d7c0018119a94000a3d6ae8003008011f5062298802a5e15a4007e034c3801160893ec01e6046670033c084ff370000588016080253d01bcfc808a14ce08009c0800b8d03f720803808008db001f70802808001a500efa0806c08000b508000c526bc99005a05f70c0006169218004a0d004c00660801807009008804c168ff001b0080d8230005d080d89b7540006e031f34001e1342a8000c20765000040b9d18002408000671647c0801e08000ef09603c806e0800c410092188016027bc4005a080334103d308855a08004c101f82c80346d7dcc0006,
  0x80b86700047080963b7044044e0800277008238804408040df004160803001d60000480828d0003008000df0d7a50807808042d301a0e080ae080465d03993480d660d33800020830cfb000974801e044e58007c57282000ec1931d8001c08000ad0521d080181e65a000246d9788005c03ec60000c080a53b0040b8804608005930177fc8012080014b01a0b8801e05229c0096200850001e080008308001e705fdfd002041843c002a08090c10007a080a00f3960007408005bf01e6b880640809cbb00177080b6b9e474033008005fb01973c840c8325540026080098f004480800a4d6d8400121324c8004a3b0eb40042088bcf1000050809a080204d0017948036080ddcb000150800c0802f05026958808008003590087688052042a2c00020800d3d6e0b10804c01db98004a2076040058080178d01bfe4800c0532ec000802524c000a,
  0x33298004808001b104f32880a8bda5380036512f9c001e06ebc0004ecda66c000a082cea300009080020848c1d000044802207dce8003208045770007248040080015d03e9dc8002574e2000122c596c0028032f94004e080024110725080201a28d0002a0881e7d00001c804c13c98c00120ab78000960805f27012c54800c08004eb08217c805a080947b00214881d00319580024080a175001ae0823808008ad0f729080420800959124bb4808c0610b402bc08136f90001d4805a85b108009008030ef0395b8801a080017b16fbec80180802eb70a85cc803428a94c005a0800eb9046848804e1000029080006b0dc555009c1e98c4005a080080555a4c08042080040f00e0c4800e1466e000460804c6702aa2c802c06344c0016080329907c650803208f1b19000014806c1a765c000408176f50000cc80140800f7f0038bc804e0804e950083188028085c1cb00007881c4,
  0x1ab2c029a088fe00090080007f08004070a2f010008080038f01927080ba0e8304001e3b7340002a08d945f000014801808001ebb9ce34801208007db0cb0c8802a03fa4c00c408043bd001e3c80140803f0b00530c805a7e2a20002a128fb400460d590000260485e400280800fa7210354808408009351f1a548168065a0c01f20802cad07a3288032080416b000a64803c90842c009408021970066cc800e080026b036d48801c6ce6700014080153d0012e8807c05625001948d4388016208138cd0032fc806c080406100060480483ecfd400b208005030148988144080a985000150800e08000c1026314800c0803be101bd6480043264840024080014b09f7a4802c05a65c000609572bf000028801e0803f3b001b948022c52b4800080a05ae7000008801602ae1c00600801ab900a7948030110a9c001a080bb3d000c388136081032100195c86e6080013d00e740803c,
  0x4a84800060da8cc00726a977800b408138eb002860821c080663100128883960800cf1002b0481ec05c6a4015c033a3c003a051d38009608001bb01386c802a034d58002408003a1d1d6f080540802e190018188026080008b18e80480700800503013d4c803c08a2340026033bf8003408004693011d080560827f950008ec8004096964500002480380b5ed4003403deb400ae0801d95008b98806c01ca10005a08017c9002e5c804e08004b17e95a0802001c5a000160cfec4000e080195b037e288022081239d00048c8048292404007e03fa98006244162c004c080161b00c324801e080002f0bf370812c01f93800d808bb7800080803aa9001628806676918400e808024170041048390080020b017fdc801a08007e1760c2880360a45e4001c08032cf0006b480620816e83001900800c082de6b000268802a0809aff00197c80100a350c0090,
  0xa4bad40108080008901fb14809c080085f39ddbc802408006f7045e3c80280800f0d151aac801ea2e4d80012080357d016e3c8012080146b00dc508020037d30000a0800bb909a584800c08398cb000714801e49693800120801da700464480300808143001194807a0cc6b000e808000fb08002e701bf0102f408bb199000078804e024da4002a0800059080020b264fa901b60818e9b00011482fc01ae04001208001df11206080340800bfb12d0f880200b077f900000880a60766ec008c080026b0f82dc802a0311c00096026f4400122a98b00036cf4f94007e0ea0380052080eb9d0003cc8008080139d0059ec8028080026904f70481700a6f9400520807bd3018600806208860c00180804c1b00509c800a4befb800060803761005694801a668a38005802da380002080016f040c948088080005308000bf03fcb500120801645006d50805a0801b25001704800e084042d0002008010080013317b7a08074,
  0x8628a50001e8804241837c00040b6d84022e08003013bd510810a08001df00a0cc81e408058c100041481d6330d5800060803263009bcc80821213980020080008b08006a301ae790016127f2c0002082fb190006f8808808002095ea53880080805dc702930880060820c7d00007480540857dd90000d48040080156500159c800c0f0ef40018445ddc012207afd800ea10d374008808003c70111cc802c090e5bd00002c806a0818697001b18804808003a1053e08801e01ba44000e080458f00821087ec0801f0f022f5880de0a01bc001cd2924c0012081d0230003c0804808002a5049230801a082ce0f0000bc802808015050bf664803608006b966dbc08012080033d00648c802a01e5e80012080062f004524800ed719080058081a8570005588012080049d02711480120800347080055700a71100020818dcf00193c804008000891c7e8c80960802dd300c7208012573c8400262bf610001c0802f830703988032,
  0x5663400e0080034700ec74801608cf7450000188008080011909593880340801b650ea75080440800c5f0056d8800c08018ad057590802808001670932408038080759d0068b0805808164ad0002a0802c080a577001778803a08575a100003c80b403339c00323535b8021607e3dc003c88e61400040801421020394800c0843bb50000b480de27a7e8006002cbf8009208fe647000044804e028c88024c080050363ba50815c3bdd88023208004d51d9a0c801e1fc7280020080770500164880ca0800115080013702ef5d001e73e078001e08020c5000714802c0800c9501210c804074c66400a2080024101ec908044080bc77008eb8806c1c0930002277eecc001a1563c80034080440b015930801e08566d700006c8060046c5c004208000bf0eb4d080780808d85005b808102a259dc00242f642400060bfa48004a080070900522480ca0800c0b047400826cb08df80018,
  0xa10e5000ae477e4c00080804c1501ae6c800c11f2cc003a0807169003738801208009770f01a480e40800829002ab4800c080061f465d5c800e03156800780800dff537cc8808210d82c002c5ee70c004608001b70800409016021007a08000c5054bb4802206b8380218081059d0007588214080062397d430841008698ad000070806608536ef00004c801008003372d3ad480360210d80062080f80b00010c8024bf07c4000408000655b9d4c803215ad2000880801f850008d080c2b84d1c000a0801da50061c88030080062b05e1288050182ba8004613304400080808f4b003f4c800a08006cd2f74688018080009703e6b8802a037434000808286af000e3c804608045af003948801e0802fed01752c806e0937d00048080568f02f740804008011691095c0812c22dbf800140801dc5000a4080540801c2b002cf880b2948c0c01b608005cb01e9488158049df80058080013d25b138826a,
  0x737bc0054080b4b50086bc8004655344003808004431e48d48018080023b047d9480a26ecdc8000c081efe50001d0806604b124014808056750075b4800228fe50001008001cf01db50807a080800b004f7c803c0800cfb001214806a0800251007d7081820819927001d4480dc523f740132081b9730000f0843a7b59a4000a080009d580f6880562d4bd400340800449016314808608011810f3428801c08013af004410802a08009430019a4800804771c0016080333508a3c08014081006f00252880ba08034a5005744802880be840014080013708001e70d334d00340f878400f61f9cc800d80801a3f006dc8803209b36c0006117808000c0839e570000e0802e080428901ac1c815e0800d01046c488024084212700004080100475e0002a08d5c404700811bc30000d480f0085028b0002cc82460801bbf1ecd00804816aef00010080166f001050800c020328004a080524b00a3cc806a,
  0x1f5904000608011a72aacd88094080221b01b750804a0fd0e4010e0800f6702656083a808040310092508040382b9000081f0900001e08527e30001cc80120219e000220803f910020f4803803d6040052080cb6500160880c608011fb0050c4800c034b0c0014080076d0028b480160800503047b50804207c134009608bb71100006080480813627000a508078080303b056d6080b4080dd5f000438803e0800115cab254807e06d5400004059fe8000c080018dafb120805408008bd6404b8802a08042610005dc810406548c00fa080015d1731a8800e036914005e08003d108e0b0800e0801b2f0012f4805a0801583001a80808e03b88c0102700860021008000a708001990a53c100082118100024083c187000098805eaaca54038a080052904a8388072151a4c00140844119000044805a08016cf001d788010081724500010880320800cb9009494800a39bdc0006008001a50276008122,
  0x8004d50629ac808c08039bb0013f4800c0ee3c401140801ec50027ec800c2098e4007002958c001e41bc38005a08359d7000174802408032c900c33c80180a16d9100000c8030087310500009c80d2055728001e1696d4004e0801085007350803e0813a69000d64805a3d60000034100015d0648d8809008086ef0086e8802c09a76000160801a7b0347648018080285100a74c818608001b1037bd8800e0800a7500d67c819c01a31c0018098a007000024826c08016eb007cfc828c08000898c759480a4082a54006a0805d4f0080e8801408000e908002230c4901000a045b640050080027701589c8058080124106d794805a0b28d8002a0800d2d07e2ac803608004b10091f88008025618002a057e4400c6241f78004e08033830031c48034cf713400200800727064e7c801008b918f00003c80de0801d71162be880c803b7280016071a9c00d864a24401b002b65c01c4,
  0x1a43c01e008041ef00fec4800e2817a00078a37dd0004208000bf08000c702b19d00186e8c6c004208025d907f82880760a04dc00ba309c480320080720700762881ae0808e8d003f5481700b036c000c3af69400782ff64400ba0800359420d608004080044900715880181125a8006e080486b00f91480220801ec70120a88008095785500002880660d1494001008086cf0001bc801e080aee3000ab08006195204003c07da54009c1e4a4c001e0c523800120d9cd400241063d40068021e84011e0829fa100006080360800557018a14805a08024850008408050080031d160be0801e01d2fc01241ae884029c080120d02b07c835401d9fc002a0a2add9000008800a08279dd000114805a28cc20000c503da800cc0800d8b0059d08006080046901cd9480900800acf89712c800616ed6800da045fac000c08098cf002c8c8094,
  0x9c238c01a208006ad00474080720800265006114800833e68c00840506840076abc378003208018550527fc80ac0801c55000c0c8072080015b00cf1880243b9df0015c3ffcd802e2020ea4006ebc43c8005801f2a8000e583514000c07ed3c00280800e873a527c800e08004bd02de68814a13015c039a080076d01c20080361707fc0012597510006e080045d19f25c8028137bec001a080026900d6d080b80800265019ce0800808018c70064f0804602010c001208151510002a080380800fbb00bd7080ea080015b40d204807e08942000f408005a7003e2880a409cad000120801acf167164801e100002531079081300800355670bf08180080569b004e308092082bccf000274811e0810c8d0002d081ce08003d1015f9c815208000ad5e9070806cd8d918001e08182ed0008148046080038f0041d080240811cf5002ef8800e2052dc0004080034700a92c80e4,
  0xca3ec00427c1d9000360f9bc400960d10e8007e0801d1b00a65c800c08005c900fb7c804a09daf0001c0812f3500286880d20877101000024805608039790007d8800ca2553000e4260f18002209020bf00002480660800ae5003438802c0dc8800064a40d48003e0800377006dc480e4080c2bd0051d48060080007f055a5c803a2751c001340802267007198818402c6700162b13e04001e0800125016fb0804e08033cb02b41c800e170ff8004c0800c7700d980800e0656540028080006b023034800e151d98003c044380006a0bd44400aa729b08049803a5e80144081fed10004a080220b9274000e0802d1f000d4080b2310fec000e0796c000126373e40010080136900615c800608044db002c70802603f6ac001c080691700d05c803c08001070d1394800808004e108004fd002e85004c025f740116737060010e,
  0x803e2f00ab8880160a7eec029c0bc9cc012c9fca6c001e5898e0000a1b53ac00120800d3d0830b8801251335400060803d1f00f828806c08c3a000921cabe40136080438b005010805aa1bb54002a5501b800c0080abaf0050e8809e08003b338bc9c823a08055ed00af28821608001cf00b60c80060c68e0004e091f5b100003480100805fc500320480308a0dbc00120702600018080c1030085b0800e8b849400d604e85801d61ffd5c004c0800a490139ec801e01d058007a08003fd00d91c80580b682c003201cbe00046020e8c000208000b501bc1081020800dc7612314803c13b7dc009c080016f0fe53480a6080524b013dd080e602b304002808002dd009894800c16b3b40012080673f00f528800c08007550224a0803e48c44c003008003a100756481fc080015d11aa4482a811bf8401fe06e3c00016,
  0x800049080005398478d00060808dcb000e28800c080007f4b0b40803268ef3400cc080034754d304807c08010af0092c4801e080ec5d0021308126080759d001e0c8060080327b007614801408d560700004c80c40b4b9403140617cc0012080024b1504788094822420003e0800329235334805e08b990f0000a880120803419009d8c80381e8414004c080b5df00ba8480060800fad0e5bf080f00801cf90935d0800e08005bf00731c80401ebfdc001408103e50018bc800a0d1238020c0c82600178086772100003080ea02b4ac00260ad75000a20807bf1000544806056b0640016083426d0005a0800e08179bf0018ac80b208016af008d60838077686001e60bc86400180b0d5c001608007b5008868800c07c0e0008408f93dd000048804a0800db7002f5c802e080102b00ec5880300812931001de88032a03e7c000a0810805004d708006080905300018c8006080071f1db8d880da080188f000d248096,
  0x71a3180032082d4f90000dc8220028b840018cb5ac402ea4be270001c0800185013458808a06a20c017a080041b03bcd08042080317f004adc80080800b8d069704801e08a9f55000040800c0c279800180800821066f688018627f38009631e70c00a208063ef000ab8807e0801915005c6c801c0803463003c0c8090080027701233c803e1c8c0801c0be5cd8013e080048b186b7c8066870540000808030a90032f08040503d3000380801ca502f6c0800401a86800740804193018dd0803609198d500003481da0817639000350800408020ef001008805001ec9800ac0800595003d50806208747010000ac80f6792580002a59cbe4031e0d231000541d3518001c08035ef0013b0801808037d5015120805618fa4c00645010540098025dcc0246291730005809a8000006080038f064a7c8074080019100cf8c8058080031383e2cc803c,
  0x8006a30feac8801603cb04002a080412100cf7880da0537640022298020003008000a32daf808048080020900fed08074041168004e0651d40052080210d00679880020802ec1005b0c801e02a0680094080ca001e230088c002e19b3c00066080166900120c8026080166d001088800a080002f16fcbc8158ae952402d60cd918003608285350000a48016028560004e0232a40030049a340008080838f0001c480060806caf01e5a8801e080006d0800083027e2d00960804bbf0125e08268080003d0800053cce9d10008087345f000040800a0861fc003608456650000c0802a0803209001d64803008005293f60b4806c1416e4004a064c6000940800191026298810a0ebde401120800f0703dbc0803208008ad2600a4800a08086990003d8801a080686b00190c80182619740058080c8950004ec80e022105c00180801aff002b24800aad88f00108080551b00396081d4,
  0x36a64c00a0080103900c4bc807e04fed801041eab20006a0b0ae400140835e55000044803c0d8cec006c08317a500004c805a248c200354b5da5803e408009f704c130801c0801949237a688002234d6c005208f6d000060800e3b01238480428b58400044080085f002f9880160801e0700e184803008110c9001b54805a28a9b800140800829005f9080163f3b04001e08131dd001d58802408043a900e2e0803e0893f4100011c804e0be528003c0910e3f000050803a0800119080020b04ca95001e08046810157e0806e03c9a400d847867c000a08006f77476c08038080157d000af08058080071f75efa0802c08001a51a66c8813e02428406041c8dec00180800b030031a4806250aa9000305c0e9000b208029a10010bc800e09be30003a081912d000d5c80120846f6700028880180801e0b007a28804870fa28000608ea09100003c809e0800827004130803c,
  0x803c8500172c8028353d0c003808006f104054c801e06ace800122889a4008205a660006e1b408402d60b852801ae08044830290ac8092080018d0d5b3882dc08020e3007be080164ffe240090084395500044480205f648c01923ee8d000486fc0a000040800dd549b5588060080cad90054788030080075703d1e8807a098eac00060801afb0080488058080064700b3b8802aa5d584002c08034e102094480221308d80006550d1c00424e8b080020080f517000338803a0800dcd00198c8068080207d007144815a0806db70022b0830c0800133080024b029659008a086c529000054801e0800c77711d988020080115f394018805806721802220800593080061f0058a5014a08067030008a0805665faf40058083724f0000848002080007f08001990c2d810030080625f001ee0801808259ab000070801c080002508001610b7f49008407cb90004e08000e90111fc80623ab49000180802c0f000760801e,
  0x242c60003408001e7080065300dae90054080120d47db7080320804ded00fe54802485d414003608003b9014cc8802e0802c1700056481ce081ccdb0006c08038080119b081b9080340801885001518800e0379cc00309d6cfc00283440dc00e44bf5dc011c05bd6c00900801c2d017f2480d83e3fa40046080fe1d00024081b808054b3008b30830a8adfec00200804fdb0296cc800a0808d230052688044080f4210001a080160808e510014f480380807baf000514801c01d6c4007e01d610000e080092b03e74480400800551007f8c80a80808b070005dc8192915480002a0802f6f040e3c80083f1b1c001608000e504c2908078080067f0030008086080013700d654807c03bcc400080805f57027b1480040802417001c2c80fe527728005a0801e89016dfc818a080096b0452a0807e08003cb0055448020a8cba4001202f14000160800503080071f00396d002a5da8c0000206b264003c,
  0x1f27800080803d21020248800c0800cf70028908060080166f0325f08064c05058001208003df50f43c8126cb9988003201d8c4001608000f1080017b01ff9900420839f070001a4806e0801a8702b7c8806604b55c0028080574d015ccc8002080478900032880180800047082378803608145f30016c4811405dfbc00060800d69081868821c09f26002d42ee64801a6b8d6d4002a0800d850f53a8800a024ef400560805f09008b7880d208132a1000b7480be08030fb005058800e0803c5b0327a48012080041b41430880040809401003ff0804208000293581948054255dd400420801517004740804a080050b06320c80220800a6f001b1880c00803cf1001248820a021eac00140808447001804803a08000670b85d880c878791800640800a752de6a0808a08027d10127ec8180082fdc700006c802a108318002c0800d55012fe080540811dad0000f8805a08000c58c75a4804801f5dc004c0800049080007107f5e5009e,
  0x8004b187effc805a080009501abc080422339bc00d00398c402b432201c0034b88f9c003c11b68c008a080b76d004ec08026a663ac004008007f7630b4c801a3bbc40002a3a49cc00120574a8048008033a1004808819c080035b04f170800c0802e37037008803c0800f0d0a548080180800e5d463bf0800c08002d715c5e8802a02a5dc004408004c7029324801208022250008f880420800f4d02381c809005a1e4000a03d3800150082a7ed00006080180800119080015b021ab1003e06a1440054ae0d9c002408006a1c135f4803424fe4c001a080044500daf88004b627a000f60821e890002648054ac4e74005c08015f7002c3c84ba03d620025e0800a931a0cac80020f05e000fa0835d370000cc802615e5a00012080f7ff0004648036034b10001203659c003008101c90006448006173e4000120806a870028fc80520802d0701a80880f0,
  0xd70e8c000c042fcc005408079d900183c800e09877003ee30c0e40042081070f0011d0802a44f5a4010a27b99801aa43df54001022347c003008031b100edcc801e08438770001088020080aa830052a8800c14f120002a08000a307946c80640e088c021808101ab001e8c81fe08008f9284a388016080025f01014c80146a45c4003c072094003a08131b300124880020801ec71397fc80d0081c27f000dd4800e080fdb7000148800a080189b190b3c826c080b2bd0051d481bc05f3ec000a0805dfd0008a080480800377074a908048058440009602af84000808110b10004c4802208001250816c080060da28c001e10c18800a202ec2c00244d993400781fed44001e0800f0b018fc0808c80cd38006a0802ba9071454807e080042d01dda8801e01cb24000807daec007e13685000280800e7d5d51c0801e080ad5d000ef480c8,
  0x8006fd04de00803008008a51e98e080700800185446ac080540803d730021d8808c08002dd011b008024030cb80060080015b048c88801c5ee9c000320925c40016080877f003b10803c08003a96c4ff880b4080a37300447080540800fbb00bc28839208348ef0001e480a0081567f0000cc803e080337900f4d8809a0800de50015b480082299ac003c46f62400660800b110025c0804298713c0018080175d01ae0c80040802e3302eb9c801ade04f00004aaafd800540acce0009208001e76c38a4826408035b70472fc80b432a85c001602e7a000b4125268000606224400240806f830005ac82c60b6d68004e080060d020f84808a4904a8002a08709570001e48030243484003608199190009288018473e7800160800fb3475e3c809015cd5c006c107eec003e08018c702f548801c3d41000044745bf800d610fdf40054032b74003c,
  0x8008690069c08014080dc9d0016d8805a065884000c01d66c005e086f497000090802a08004270cdf14828808000710cfaec8020080038f034b5c802a067678001c32b0e0000e1db084001e080028101d4f8804608008510050ac804a08207cd000bd88034080019108005ad008e81004eabb5ec001a99fa90003008002c51eb1b08016944514008053d6c4000c19b3dc000407661400a40ecec401baa3be8800920805d5b000adc804eb5383800a0c7a23800f603045c008613e950028608002090129b481f4080eb390020d480060801b59003070807c080045d2df198802c0852f69000200804892cc50003c080bfad001388803c08001eb170980809008131c5002d208028178050000e0800ceb0019ac80160aae38001e08004eb152dcc803e080189d01a1b0801c08006a1087ca881920af9bc01b60802ce10ab978800808086f500d0188084080139f0320508018,
  0x80044503f0848002080004708000fb06a64900be08001cd75729c8006aa706000026deb24004e231880002208023a7000a5c802008000e901d42c801c0800f0b22cb548012080000d52e720801e080049d94d07c8012080df85004bc08078054bd000d40800ac1666868803c4fbf5000840841d1d0004788046020ba4001a0d1668003c0809af30049f0825002751002785d6820021c0236c800100811ef3003cd8802a066fe400aa03caa000522a789c008013de5401242ab7fc00ce058a0800240800871450070802408006f7032ca8801c08042970052b0800e02b63400600e39e40006546148007c061290000c08000bf1f56a8802c08035a1001ac080584a83b0007808007b500e460802aa78cd4006e090ce0b0000108040080616f028bf0833008000b503e3d082c00800fd34d9290809a8d3f0c000608000975391f080780806a2b01d0a08090,
  0x80011b105fb08196080158314ac548122020cc000160804283001e3c800e0804a57002b28809c9c2d400078628c70001808174b50007a080181393300016080004f080025706221500120800d3f001320803848761000642e816800060802a970173f48036027690007e09996c002a32b6e0009ea443f403d803a5a402e20800c83001f10822808284b7000920800a08082b50021548008080949f00b08c805a4c0dc80010080035b006f788072080736100042c803c0804d65000414800608003d1005f4080540838d49000288802a0800125034fa4802c080319f000d4c800c104d5c00120809e170002b0802408d1fd1000038804c080047f2a7dd080300800edb0f9b10801e93621c0084032064000c167064005a16c4a0006218761c0102081dd9b0000e8866a080016702ad8c820c045b4400060800f0700e5608064026688006e1301140022080bd5f0003188006,
  0x8024a1006a74802403b5ec00840800779be20548026080577d000c808028160530000210d14c0048080e449005d44800a315ac8002c0800bfb02b0d0800c08003134965888022278d8400120a4e500042080151103e25c80e07a0624003008018d90a3a84802a080159700116880103ebc68005a02d3e400ba081bbb700027080d80800e35296940868433d15801800801b37006d08806c284e20000e087252f00004480060d74880040080179f0045188030080046300406880384026e8002407ea600012080cf55004054804e0808747003520803a1cd37c00680801db702ca34804e115a80001808010250aad50804208009d93a4f44803a084b2930001f88014773c9000840803bff0004d8803c080001d08003c7156ad1000a02088c00082993a4005a080e143002cf8808e080002b10e30c80980800851048d84838e0801ea1015cf0804409098af00002881845247600158,
  0x80a3af000844800c0953629000014805e4db8c00008086706d00007080a0081063900039080661f79ac002c080074b01316c82700800cc7004b4c813c5831f4007e03007800140800a4903c250801243dffc003c0805d3100262c80060d1408037208011a500869c801601f0c800260800c0b00535c803a090454f000048803e0800b2da9d24c800a08001d301a748803c084fdd70000f0805a256584000e08000c108001150cd60100dc4e8e080044080064112d9c081cc080cc23000a98801204cfa4000c08001a5083a0c800ca8480c007e0800233160e18801e96f564002a080b381002298803008045f703e6e880aa0358040016080c24d000be880441ba3a0001608044db03b6ac8002ce1070007c0801c1904a2f8800289a92c001c1c92e4004a0b0d08005291c4c40428080069d02dd7c81e0081795900159483c00802519095a1c802a08043e70038e0801c90dc080006,
  0x801835013530803808027550290e0800a0800de5230d0c801208042dd001f9880d20801e1300b30480e0035eb40094a881e401a402565c053a12cc6000245dacf8001ac35e9c004ec16d18003608c8a970000448088080009707e27c8018080202900219c800c0801499028df480060711d80032080565d01ba6c80644d9ff4002c0f9ddc0042756a700030080006108000df026a1100d80804a87004720806a5764bc009e059b300016080188f0038f481d0062e2400120f5c20001c0284880008080804b00f6e88028085f6800420800eef40ccbc8014080136d007f3c801892c8c401d80806bbd00030c820c0802d43068c5c807c08015cd0058ec8038080085900990480640801229292fec80a40805227006d34807c046b9c002608002510276c8803c080727f0054b0808201f46402a6080008b08000a702cbe1006e08001a3011b04805e0803ee1001458800c24dd70000e,
  0x8008dd0037c8800c028fe00012080095f003e948036080038f080052f0091b1001408001f7019ce8802e06b364012e080048b184bd084e40801e8f0313c8805408024bb03f600803c08004cf038f88806608021e9006d748096080019902ffd0813408147d10018b8801e08088850003dc807c080183b0119348026081898b0005c8801c0807900056080115f0a19e48004080230b0bb86c801a490c48009a086fc6500005480ec1ca12c00226238c80036083072700015c8002569138004208000e303a46c800a08013f304ad308014080074f004538813608006c5009ccc80b60801ad700823080dc1369c802f4036b7001c449c9d800ee8b4f4c001e08009f700bc108038080220901e58080360800d1301edf4805a080002f0ce1a08006054d7c0072a7de90008e087bc670000b480140800ab53d75fc804608005b31080608014080020908b8f8802808030010364988062082d78d0006c4802a080005908006d30403d1000a080b27b008afc8036,
  0x8004fd9d8e008004080a111000858809c08007371b9b4082ba08003d116db34815c02f6fc00360800d4f2154c880542d9f80010001b480027c0800f95001428807a0b8d3d9000004800c0802b970c4514806a0800dc701d8088020727ee800be0234e40006097da0009808004e1962d508058080062f05b500806008004810f1740800808001c9042d7080421c77ec00f60803fad0055c080fa03291c006e08005810053f080820800aa9061c2c803c03d77c000608007cf020e68801e989e14015e08046f9008c5080cc21594801e00801091004c288198028d780066081ae8d000584803c08445c10000d4810208c1cd50000208006038c9c003608008593f62488058049638001208005f30060e4803e0804207014528809a0b7f2400420801349038d60801e08012d10015548054080a04f0002f480a895e53c001208049690056b88044021ec000642828e8009c0800089080035b09f3c10024,
  0x95979c005c0800b6f072c7c80ee08e014700004881b808189b3000f6882ca4e5f74044403595c00420f804800280800acf011418800c08225ad000c0080660859e010002ac800608006f175f288800cc2a0900048066180007442af18000a08aca510000b480020800425003b8080d80af7f0002208030fd0780cc803c0804de10008f480380802135000d2480607c8424000408000351be5ec8006046170009208002bd0150f4801607908000126f9ec4005a08265cd0007f8805c100006b08000ad024651039a03e40c010a08002f9038d3881fc080085322ca1082e808a4d65000060802a0800d8b00375c801e6ac1d00036087c9c0032080061f0231808010080059900372080500803533001b40801e080060701c094804c0815623000474801e08002cf1eb4f0803e0bf8215000004803008171770012ac801e3c66f8000a0801ec7020e2c800208009eb37d380800c08056830168e8806a074d9c004a,
  0x8001fd00b78080605851400028a9b39000020800b65291cc48018084475b00016c802e13f9200054080032900937880241000119025ad08048080d1b10002a08012132cfc000c0804e910051e48060080403102841c800c0660e4002006010400b44b401c001c2bb024002a08000d308003c7070579001299daf400188956440006089d780044080594b0123108018d9d20000580801459002850801e080026b04b6cc804e0808fb700049880720801505252b1c8020075424005a080031d148e20812c099ff8009c080d5350032f082c808093f7001c8080f008003d1014e20822824ef700092d4c114001c0800af10072fc8132353f700078bab5e000ea7871dc007e2bf290000e038d94003c02e894002a292d1800480b6c2b3000008800c080ee67003a40802e0804e190032dc801e0882883000078804410e520000602a8fc0004,
  0x3922400b802a63c0030038f94010e080397d0013e08080080118d2986a0800c7f9e5800460fc1ec00c60806fbb0015908036080380b0011ac8018080029503012c800e08008f5001a9880060ac8a4000c0800cc70025e480180810805001024804e0d2268010cbbadf0005c080014b035a888106089583700009c832683bee0003c306e4802a0da372801c8080413b0040e880100803f3d000498802c080056501dc208052080cee30001a480120800e3b001188800e080031d033f7480341401b400ae06c738001808015cd08f478802415bc40003e67d0a40036080009508000b50896a9002e0802ac500b1e48030157b3c003c2dd8b4000c0800065080006b35e4f5000c293f7c00120800ab5006f90801408002650f1b58801c082a5db000630814608000b308006a301fdbd005e080071f022b18805c05da70000a6093fc002a080025900aa88810a11349402be0582c804bc,
  0x2af3c003e08008a500dfa880040803ebf01bc0080a401c468003a216f24005a080463901d010808608abebd00001c801c04a61c000208035b70004b8801cc1155000f0080002b0800067066331005c08002dd038378817a08012c1000c34817208003a90074a0816403b25801180816d8031a08fab7f00005c801c3777240008b8d2dc008231ebe80002080e90f0002e4800c080120d062f2480f60ee3a0019008000f1080010f030601000c0361c80014080098f47a2c0800a102da4003c08002b308002cf00981d0026080096b265f2880221d6e5c003c197b2c00c60801d4102a8a0806e0f7724008a0809e9500961080360808b0d0004048070080413300057c80b00800239009b1480ae080cd15000bf88400080384700670880548acc00007a08080ff0021c48022028b780020026188007608000b5080018d04da2500f0080959f0029ac801804afdc001208001a5bc6da8801408019b50e36c0805a,
  0x80002508001e73a2c8100280802b4f000a5080206b3dd0009684df24007e158cd800240800cf13a4780807608006a30634a4800274c5f000ee08008056a90a481e80800d87330a0480ee110da8024e5376140018302ca400120221c800460804f7b002f94801208e7fa30000188006082258500072c804e080027701bcc0801e,
]

theorem S0 : RSFrame.seg 52999794000000 52999794998084 0x410400000151540114411554111510515514014555545105455410514414114115514405514414514054514510504555514554554511515514510514515555455514554555514554415555515555555554555454554514145514554415555414515555554554555555555515555555555554514514515551555514555515555515515554554555555555505555555554515554115555555514515555155515515554554555554555455551511515515555554554515554555554515155555555514555554515455455515555515555555555515515555554554555455515515555555554554554555555555455554555555555555555555554555515555515555515554555555555514555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999793991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52999794000000 52999795000000 52999794998084 0x410400000151540114411554111510515514014555545105455410514414114115514405514414514054514510504555514554554511515514510514515555455514554555514554415555515555555554555454554514145514554415555414515555554554555555555515555555555554514514515551555514555515555515515554554555555555505555555554515554115555555514515555155515515554554555554555455551511515515555554554515554555554515155555555514555554515455455515555515555555555515515555554554555455515515555555554554554555555555455554555555555555555555554555515555515555515554555555555514555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999794 * 1000000 ≤ n → n < 52999795 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999794000000 52999793991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999794 <= b) (hhi : b < 52999795) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999794 52999795 RSData.cov b hb hlo hhi
