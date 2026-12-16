-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999799
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:59:33.512099+00:00
-- url     : https://prove2.me/submissions/06d67c17-6e61-403b-8fc9-d11df4f16802

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999799. Every even n in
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
  0x9a9e7c01ec080046900868c8018080a4270001fc804808000bf23215c805408013490018d480360833a730000b8802a08193b50026848028080259d07290c8012080285d0cef7080ba3ec91c005a129f1800500857547000058805a0842f7d0000a4801009a524003608028db030108801208052430196bc800819dee4004608002d7014a78800e18915400943eadbc0056cc9658005e08000a710cf8c80f6080bd5f000330807a08012df0237bc8670080085333b13c817ccb515c003408001516ab954802a080043f1ae3688050080017f08c3a8803a08000bf060b9480020802d1f0005b080b4a8d8e8003c21bc5000280800ffb258cc0801a113fd4005a5620180010c9f28800680802aeb0759988006112694003a080af9f00355880140801d390081408028080015b030c90802a09333670000248024053304000e0800281084ec8801c153a80004408000c1040b28809008025cd085da895b0,
  0xdbe48003a08073e5013aac800e03e158003c080788b00079080ca08002230800295021e7d0006081e359000e1080260858e470000ac800613e5080006dc8c8c001e1d91b0002808000171fe000802c080019100d74880cc25b05000ba5c37ac00580823029001404800c04abec014608009f7048b9880b808015c10057d8800e0800a4903e03c809a0800bcb009168801a0802f4d05389c80f69d0898004207678c00e408009550216ac83340dcb840294089bcf9000084802a0800e6b00df98813e08002d7045b7c80b028d92400180b7fa4000a59c868001a6858c4000408000df08002bd043ee500180800dbd063cfc803e080008b08001670271d1004c01fba8015211c29c002a1d8c60001e04dcec006428c38c004402d6bc00880462b4001a083d100004080017f056e98806808073bd007f28801803bae80184080003d080007f1fdc4101a40800377004308834a,
  0x16b48000140800137080032b02ba49001c11d4200036080191b06c774800206dcd0004008042970005708018080296f056100803801e65000220801efd102834802a0800be902fad883aa523d1401f20802a2500104080220817c9500110480600800043038f04802a056bc8006c05efb0007a8e57cc000c080e0b90066ec80040800fd30586a480244f38e400540801369014544808455698c000223d0800034035418007408051890052d0800a477cb4002a070fc8002408440350001808054080087147467880ba08c80e7000054801e080063d03ead8805008002d700b28880523209c4000808023e30017e4801608013df000f78801e08007cd03cce4805a080051b0ae2b88036067be4006c08074a70040a4801a080015d0ca4c0811208002f50a283481e001c8e4000808002650180c480dc0800de5001f2c810814eeb405b86b661c00066eb0c8002c0872dbd000070800c,
  0x8028750014ac805a08005ab10b07880b00800035080014b4056c900280a84f800200800a57012a88803a1245e4001808012732daac4802c03d4e4001e10e85001084f45600066080157f01fe4c81c04d84640350054efc006408008e906c78c801e6e4ab0003208020ed00aba4801e02c2900028193200000214a89c00a60819d65000090803808a54d90000408030080576d000c2082aa048bdc018e38839000820801073005fc4803e09fc97f00001080240800fa30048f8801608158410011c4803008300a100012c80300804f9100057c803c13521c00e608004b12a8048825205525c02b808069e5004d54800a4f5f90000e133acc003a02bd40001e080d3870004ec8014080029301aeb480b208031ed006e8880d4080b8bd0055f081f80801ab10241608060036e2000a20801b3b05ae14802e080079d14d600803c08034bb005da8802a4fa6dc0036089859f0000188024,
  0x56989000642ea4480044080003d128ae080ac0800b470453d88006080c3bf005274806804a104004601b7e00020044560002e08060f500198c8018916ecc0026080403f04a2e8800c0469300022909f3c002a08022630045d88066080021d09993c8024080048100f45c802a117e70002c5292c800f4094c29100003080d2080250701b1a48006158e800024080107b04a8f8805408002c5045d508024048be8000c08004ff8a77108048cad2200096080055701e95480780800e5d01709481dc59b3ac0076080041b6abae081740340f803600800151403068800808008cb025bf880280913765000018801a83d79c005a0c0910007008000c108001c101a8b100204a8eb0003c9fd628009c08003590a2be08004080723b004f088206c0c1b4009601bee0003c356308006605e71400240802e570852bc805a367ca0000408031d50180488066,
  0xb69e8002a04e89400180802d89003bf4802a0800035080009da895d14002080036d080061100a6c5006a084e0970000d880140800529003a90800c0800a39323e5880180a6f51f000008804c037d7000020800da32a7e7c80660800821021d6080300800277028040803408019a9021708801208018130131c480200800a930208ac801202fb30005a027ba4007e08044d700056085681b0390013e0ece8c0050080da5d00049c80541fcd9c00181d3b9c0048a56734003008d95c002a080033b0084f88022080658f001cec80360802e9d00202880500800347006358804041e6f80026080002b080028d05440d0046286d1000ae0827e6900006c800608181030019c8800201eeb40028080a7d10004bc8062080fd550018b0800c082c30b000298804e96bf2c004008007278bb48c8036080071f497d3082d246e844053a08017a50bbc58807e08007cd14d6a480720603c8000c080056500cbc0801c072288002c,
  0x800115022914804e0dc398007208022a300794480080e2a5c006c022eac000c1abd74008a4e5d4000f4080349d086d78809c0800d550131a0806c07f9f8009808001c90174f880ca288fb4001408023090e6a048066081cc130002b08118d609e004dc08011a506c6e88018108a2800107d8d88001408025cf0364908034080001308003cb3a7c5900180802cdb00c2b880260800df303830c800a0801cf900730880a8080032961a0588072053c3401bc09ab0c002a0800281015f18810890cb280014080006708000b3055301005a45cfd400b80f73bc00200801a17119c5c803a486ca8001e3de90c00140801a2f0014cc803c082e77b00022c8042d43eb8004e08024410014ec804e080015d080048b0338b1002a0808f15000214801c080002b08000c70e97b50054089fff7000054822208012c1025878805049f1380130044b9800140801df5037fd0845a44ecd4019e080045544d300812c,
  0x805e3100b8e8801208005cb11ba8480220b4510005008004c1019d908118081023b00480081da0800bf50483fc808408070ab013e0c800e2f17b8001c0358b000440805d55011d2880843f8b60001228c51c00b4082d2f500010480a004a4fc01984debfc03bc0801f910065bc800a1d8098003208007e14896ec803608024fb003fc8802e080017b00da7c80080801fe70023d4804209c80250000088004080006503531080266a264c0078080003b09e14c802a2d218000280237f0001a0268e400220bdcd80074080586f004a5080dccb3508017c0c93e0022005baa000c6028cbc00c0021b1c00301aff04000801f42c0082040aa003c6d3013400d2082a52d00009080140e720800240c3640001e08002ab01e7948030080535d002bb480603baacc00040465240038080078b0266cc8060080a80b003bec80ac,
  0x3633b4004802b8e40014080046906760c801e0800eb74b6b90806c08031a9001838804601cc1400cc08003fb0165848068021fdc00280802b4f001b3c813a0768a0036c0800d8b012a28805e080002f0b2c2c805a0806b270145f8803203619c0012d31e90000408018670627d88024080027704d5808002080085f0136848028080183b05448c800808002e300ab7c80b43c1e6400d2080ea2f000370819e5ae65c02867099c800140800cb9074ea080220800f4d00255c80060471300026b9efac003c0800eb9002764800cc9b92c01300803847006d2c801e7ac478003c08022850008a08224081a73b001a38811e0802a6b020e1480aa047df800065a1d2c00240801319005c6c801c17a83400064dbf5000360800a9f2bf17c80960800b150c2c8880e00801da5036278815a08000a3016b2482be080139d0038b8800809ef9f500000880344f87b00008092a8c50000208054,
  0x8076b50002108336a994c40024080e29d0007bc8044080149f02351c813608136f90004c8802a0870f6900003c81b0cddab40032a02190000608062dd00b36c801e080099b00759880040802a2f022140823003a360003a0803be10633e4803208230a70000c880ee080006102559c80201d095c00ae75b030006a01be7c000e08054190003e080b808004272f4510806e08015911ebb2480ba08005930165e0831e08000ef042a84802804386c003c375bdc005c04102c006406276c001a992de8000a080242900ce048012080090538733081225c7964023a6e63c801240289b00014080394d038068801608015bb0021cc809e0800ed5001360803a3a58640036080a67300030080780800959192c90803c230da800984c5b480064052ce0001a0810f37000604805a0803b2d001388806642ce5c0010080762101401c8104033ecc00e88648040168,
  0x8003470800683008c1d003601d8e0003e03631c001c08086b700a86c80423d8d38006808476dd0004788372080015d0800161056b1d000c184b3400341e455400060800c2f7705388008086d99f000188800c0616c0008e080052901eb34800c080274d001cec807e0802b2703d770804e0ed93c000c0800c7309c75c815811b1d4002e310470005c0567c8004c05c700000e088334001602ba28001e0800dff00a764808608521f50001f0824a080018d07239c806001d844034221343802369facf4000c1a137c004208432cb00029080781e18e000220a6a39100000c801e08d8a0002003a82001c8094ed0005e08036d10077348012b88930003e04f6e400180803f3700061c807e0815f79000128802202480400560fa178001c081041b000de080420813ba300072c803207a9a80070080006b08003b309f859003e7cf4bc0046,
  0x8001511f1b50800807b16002500865fb70000c0829c08641690000c880040801b05037e0080ea08005d5006084802402a23400380672140054996d040028080417b012cfc801814fdb400180802afb01aa9c808c5a8cbc026801b30c00d468da1c0004243804006e21695800580801181004008804e24a28400020803fad0029c8803c0800a8b92ea60802a080a53b0007ac8018080017f18ddbc801e080ea7d00026080be080008b08000c502a3fd002008003130076ac803c08001c117ff848054c3a594006a080042d00e01081400801b8302a17083d801ef40004608000b308001f702634d00420809c490093308096086887300021c800c750174001ed45950006609138c007403514c00220209e8007e0809947000e4c803c41193c003212d5e0003008129d9000f80801e0844fd10003948316080ca39000df880b008000f1080047f03b15900600800dd3002788805e0803c7105d1148078,
  0x18403800120802ba30196a4800c08003fd0187148186080017f06c69080620801df50bdac48054088e6fd00005c80d61f2cd80066081278b00012c8018080024b1ada5c803608007ed0f48f0803e5cc68c00e4080a3ff0003648018080016100eb2480300801ebb000d34809a776e98008c08001910c71308078080009708000b302906100ae0db74c0154046464003e080048100a96083be080055d219bdc8002082ba5d000820803408049e5018738806023d7080084081643f000a50802008003a915bb308006083aa830005d4800c1788ec000a080738d000438802c87bf60001e86ad8400040853db900015c802401c044010a0804c2d003700801e0800eb700db4c803a353f10003241836c0214021804004a080010d022cf0815c57809800780a88fd7000008803408079c9000ae080b0080560b000640803c0800b2900b248800c091bd87000010803a082abdd0001a48036080067f1461f0801a08052c700c83c8016,
  0x800419136bb8803a54da4c0038080c39d0003ec80243e2de4003445e9f40062086b9870000a0805a08001d300bfa48016080005304ee4080140803841004e5883f005def803de01de0c00480b22340028c50694000608037010051f080060807b3b0066cc801e10ae9800083b92e8001c080051154ee80800c104cb8001e08004eb004d7c8026080003d080025f1e1ae1000402bb1800142165f0001e0888af30000c480460800c894da6788042080040901dc7c80c8082368d00008c82e20a2b5b300001080f605913400e20803a1f0010e0800c0802875004ea8804e0804a8901ea14803616aac00012082db290002f4806e08033250005c0804808002dd006970805408006a10e1d1880820949969000024820c0210ec0006081447f0003a0804008023530af260800608004250899dc807e08011a72c20988266080d19500013480347a9f7c00bc08019490009ac8028080014b20988c804a9931880028,
  0x48894005004c31c001e080321700a4f8801e0800097068dec80100808ecf0022ec805008036530662ec80581214640002c49118004e01dd5c00220976c8002408012c10fad10804a0800239052084804e0800b65191900803001aba00040337260002a0650dc000e080bbc90032908006080a6cd00392c803a02f070005a0800eb70efba480120800115012a98809641ff64003e4af0900012080094d1afcd481208b645c018c0f5d9401ea082e60f0004e081040bffa801cc0240c00222080002527bc1c80e401b4bc003c08517c001819c59c001a9c0c3800660800fb302cfec80280843aa50001a4808a393a68000e0c2c8c001608016d917f0a08086035f140066080016f00e6788030ac4168005a080022300bec4802a080028d0105e080520800089080019103d95d0096081fac9000c9080c84aa44000dc08006f70095b88008,
  0x80c8db00791c801c618e4c003209a2e0000401a988000e08003fb012e5c802a08001610201e8803c0803497009970803c080609d00db88801e08fefe30000148004080031d015b0480560634e8000c08001e701f1f0802a089315d00004c80120800b5104091880660817371001814802e080058f601ad08012a98804002a04a448001e080039742b2ec8078080041909117c80c0080160902402481e60c58200014080040700563880907901180042080e4f50006148070080021d0ad19c8032314ed000a83af540031808009d9289010802a080026b08004b1007ccd009629f71000661984dc00f0067f940060080045d0d2c94803a080aefd00021080423cf9840024080430f002ae4808614e198003a13710c001e080864d000588802a4171440036080413301af88801a033e44002805163c002408008bd1c11b48030080048100fcb486e627b7100030192d900016,
  0x8008416b7e70801408e85c500002880220801f0d001f44801208991db000060802608001df035d0480181c006400040801e1700156c80320804e950237c8804c04f4a000aa0801ce1033e9c804608009851ca880846a08188ef0025f480120806817000ec8808808006bb15c588800608000e39cfb34801a08fddcf000028804e02019400f00800b8900450482080800d8d389034805008411bb00004c8016082f0b90005a0800c0800eb9013728808c082e4170003b080460817cb7001bcc80bc0bd3940214021d5c001208000431de3e08030abd800007408121b1000db8803c0800b8d0054e0810e08014cb151ec4803008204890002a4804e066b4800640800bf5012840803c021c78001208000e30bfeec80b408002390b478c806008015cd0020c480562b8310001608117ad000534804e08004250137b8800256303c00c01193a4008a08000a3027d9083520800b15002ff484340802327001b348016080156708743880020806fbf003af4803c,
  0x8005090314288020052238008a080092f00a64c801608007b5134ef880e422f890004a080892300122c806c080364f07b7dc80c002fa4c0094763eb40072080f0350008b880080801df9008ed8801e08026cb00593c80100801e1307e3cc807208003fd1ae5a8806c0800029112fb080200800161080035f060dd1015c080095f0addb882100245a8027a084e1df00018c801e2f1e280012080141b000e4c801808059570078cc806c083efef0005c4806c082a0a70000b4800c0800607026b5c803e1c6c30007e0801eef020f6c80480806b870004e482fa2c9bf00004043f6800600808a85004578801abcbc54000a0804a810297c080300803533006de080142035a8001603cc6c00325e1618008408004451d90e081de080046308005c900468d03d470d44c00180800cb30161e48024090452b00001480160756a80062080c3ad00332c80160800aa900316880840871465000060804e0d053c00240939840066,
  0x8000c701818c803608185ff0009f080780242a000320803ec9000efc802e0837f930001e08054080040f403938801885d0e80002080021d08717c80181d40f4001e038c080006115954005a1b13b800c6c59e3400180807dd501613c81de0abea001ce77bc140048080698300d254805608000435c370880040814dcd000180805a1b0a140024072aec006806070400e2080002b14127080e602f1340022080493700a3e0803008006d9010c8081340942fc9000028800c1b9500000c08006f7076b68809c0ba31000540854319000128809a080570700054c8086086b80d00006880660800d7961b8248028609f84003c08023b1000aec80563b652800ae022cfc032808093b500081c8030033edc001436e8cc005e0788b803780584b80032080151700112c802a0856dd7000070801c08005fb2443f8801e024fb400267e3970010c,
  0x54ad4c002a07ab98002601a62401d229b578007404e890002a022a2c00be080035b323be0805001b5c000f0080483d001a2080fa081745500020480781ff5e40006971910003c084868b0001f880060a884c000e0811593000130800c2d58e800340802b33022890801203c21c002c0800ed5044dec813c01f7ac02a20816d35000d18806408006cdd8e8b0809c080521302b09880320800f430073648066071288002808fae0d000048806204cb4400b40893c3500008c831e0888c9900007080dc08695ed00004880fe65ff84007008043270032ac803208005111bf2988028080026500613880240776a000140800f53003548807231fd8c000a1000de7037380802401ee88009004a4780012096c9af00000c81d608377d1000058801c0802b8d0040b080aa03f8a40234080e893000b3c81f0033c0c0018053004001808001bb030c0c800c,
  0x8001330863cc803c0800af142a81480c486775c00180804d8d01524c8006080217d0bf2988008080006b080010142c329007e08009a9008404805874c01c00780802231032d3c803808029bf00074c800c08e15f9000014803c087dc9b00008c800a0889ebb000078803208005d10184fc800c080067f18da84803a080295d036a388278080e807002908857602731c005218a908009672c06c001a1157a80018081a857000388801603aa1c00120383280002081ad1300217c8042253e10001c0800dd5006c18803c08317ff000600805a080074b5afda48006157440001808000355230b0820c0803067024268800c0412a0004ed00dbc00de080081504f8b880b20800c5b004e248008046ec4000a022b00002c04c1d8002e080020b0241bc802c09e044004008014990208d481280802527003bd484c0080076124ec94802c15437c004c08012b301683c8018393f9c0042080040734da008012,
  0x4b3c58004c01ed500032080bd590011b4800a158f5800424651d4001a47ab800012065854002a8993d800b808009ef00f588804204ff7400d401a72c017208188cf0020e8821c08000b320703082e21a73cc00080c9b14002808000df056cc481e008003f1171e1c80ba08bc3710000188026080020b01ed4c80241e6f1c005e080d9eb001a288012162aec001218fde0003214165c0060080558500278c80d801defc00a20b0b280024080011908002410d9c01000602002c001008002b33bdc2480301bd16400a4081a35d00016c805a08000c70800125011fd9002495f710000c080040f05dae8801208ed0f500003480669fe2780058134d78000ea3ecdc004c08000612122d481d0080476f0470448124028ac403fc080496900246c801818741c00320800b51060fb08036080044922df2480f008000710227b480960801e9502e088802a,
  0x8b9ad3000060809e59f59c00ea15bc500022080588d000f2480c8080fd670016ac80280984fc000c083285b00012c800c08008c3004d34808c0801d5d0036a4811808001b70fec64803e059f180010086a3cf00007880500495980072072e3c019e08031c300069883d61ed4940066062b200038080023b0567b0800a02b02c00680800abd0b13ac801c0801bc50013ec801405c95400d60ca200001a080748900067c803a0802f7d00e50880200800dc932d9f880280879e53000078802608008db37d28480043a1724001a66a0c000043093a8045269757c0042085a1750000708036c264ac00160801e2f005c588012082a99700015c80020569500004166e48000e0841d970004f480360800a9f00d04082940808ce900b198826a088b94002802268c006e01aba800220800c310fe73c812008000e33b2a94809e0800305080042700cff900180801b3b0009688030,
  0xead780030083e2c30001b88046250a1c00202bcf54001c0800059039e7c802c254584029a0800a1f002198815408022e5000b4080183d7e50008c0800683082cb880880862680054022a4000241a96b80030080009d02c598806e08145210007fc8516b4389000340800b03139488801408001b70beb808042050d64009008053870003dc8016080013705d3f08074080035b004948801c08009770129f08060020b50000e0693f400160ade08000e30dbd400942a02f40156080a72d00676881943584b0009a21846c000807baac001608002b300b100802a31d0f400600800551009f9c801e0800eef1b34b08032a6589c006c092557b00003480160800a8b00e628803608037f70009548036553ef0001411e43801f00800c5b003f7880f6099f0c00a4080020908002b300803d0054080058f0034cc801029d2ac00141ac65c00b2,
  0x803f3701d58880a00832ee10000788018080cfb500094883f60801a2d006b34805c08002f50db59c81e015dc0400720288a000241b2c1800120800a9f03179c804808002a10183948030080179f001f3c807e4df348006081ee5800a208009fd003cd4808402d134003a080d4150003a88024038880001a08018e516aa8c80821a323800062ef554003e75784000580adf7000b408003ad3789a8803c0806227007170800eb0e7fc00784bb2040046080307d01f0f880d8244de8000e37c0cc001008b57d100003c8014cde4ac002a0800283014fb0802801c2600042080dd150016ec80f60f507002e2080051114b0d481140800527536c9482ac08000b3a6308c824060e8ec006893c43c00240754b400ca0800191038400806e03d504000405be54000e08008bd051d00800a0a6f41d00000c800e15f5f000302a4450000c,
  0x825734011a08964490000f8804e030e9c00787a2864001e08ed60000c087541f000038801c08005cf0e66d080060801867000b1c803c0801ab100dbe480c00802be70038f4803e0826d000580806e9f012660804e0800fad02bdc480140817e330000f4805e08000a708004d501c56103260aa68c009677ef7800101c939800060800a3900198c804e384720004807cdd0008c08091c90005c8800c08008a50108a0844e043344001462477c00760822f490001b080060809a5500d1dc805c0800e2f057a1c80040800d8100762c803c0800dcd008844801a0803d0d05bb088052170a3c008005853400400268bc0032080553d003230802408009591645b8801807f438005a08003d70c805c80dc0cfc8400b40d2aa40072089a9c70000c0800c0805d4700f078803008008ad00b118814a6a5c3c008408125f500288c802c080028304d3248054080f38f000124801638bf800014,
  0x8001eb514654808e64ce4800b40801b650463b08008080c8ef001b808016080059500a164805c048c5c00426669f8000c072a00000c080ea4d000a588030080acf70007b880a0153198030808083d7014638805e080010712d404816e1a7720045856d010003c0805e21003e088066c876dc001e0800685008e70800a08006d90044048002afa3d8000a04b69c00420800617014640800c0801ea1003c48800626c01c004a08038d7061c48806403a2c0002012ee0000a8080a60d000fd0805201e0fc004461651c009c04d75c00420804339003448800a08006830134f481f40801e170039f480b44501ac011806021c001a0822c43000a00806408004c701ff688002082b9b100025c801607765800f82d99c8001e02bcf4004c0800745002fdc80de080014b023208800208009e33ec4bc8094bfb83c00901d7ce4009663db3002ba,
  0x1f86000324f324c004608001eb019d7080360610ec00d80774fc0002022df000300806ef301ccf080e4080031d026a588024083111d000220813c08196b1000168833c080079f00add0800c0740b804a090830800060817861000e9c801807078c0006084e6a300005080ee3652bc00360778680030080a001001c9880320809301000244805a0800b15102a70801608008ad005ebc804208000b54fe36080565e2e2c00120800ef901c0308006d9606c000408004196f7ac48062080006b022ad8802a056b4c001607b678000804dca8006a95592c002c7e3694007e069380004808b851d00005080363a0d8c001808011a5088cdc804c08008f900bbec805423fa0c001e0800b1b009048808c080591701abc0802aaa66e4007c0807d33015f24804a88c6a000364c235c000a0800191a831e0800c080018d0109688012080215f01f53c8008,
  0xc49d9c00f43e87f4001a3fafb8006a09c18c0006223788000203b8cc001c9b139c00204561dc00640800c411ac09482060804453005e88860c3113f0007807ba600006de087400060803c1100f0c88022082542f000d1480bc8d8a5c003a04cd88000208001a3048afc80280800137052464801231db20000c088a33d0000a8801e1ab58400440800bcb00d91c80460800061788c2880482074f80096174e1c00300446c4002671b6d000347581180014080002f04d300c08208001f3037cbc803214ec1800ae08009a30b761c80d019f9d402280a2ccc02160802173029ee08384080c93d00013880b40811b6f000150807e08002690800517006fe5001e08023f30bfda8800e14fb9c001808bd14002a81ae58007e246d3c00360a3a50001208014750049648006080078d7aa2c08024021358004c,
  0xe772c00140803dc90004fc80364238900160080116313fcb082e808032f9058f80828e082c34700018c811637f708003608002e7007ba480302a15dc004e735eb0004e0803db500f27480700802cb300486c80960808fb90018d8808004ddb8000c0853515000050805208000d30171cc802a1a4b28005608008e1b36014809a0801df5003348801a080006103488c804810e1e4003c33cc1c000ad86138006e080c5a7006adc801c8c8c8c008008059e900169c80163885d80002080214f0147c480eed42998011a643914051608002dd029b68800e216ba4002a08007eda86cb88058027c78012e224cb40012d71778001e022a0c00160800949003a208044024088003c09c76000061a107c0022080010f08001610e13f1002a08004a30093e4805a080b821005d4880b60bbe1c002a0800b23003bf880a6080125f01458c803688d7f0000e,
  0x8001b7023994803c01bd5c00ecca363401c233cfd0048c334d7800c40800bdd00189080387df920001008002cf26214080440472b8000c080055d650ea0803403427800327f062400940dfa34001e08001f30145508090a85af00104080033500d4d88004080067f00aec080182a4ad0000608005650b8314804a081f11d0000b080240806c31017668800cc701500064084e199000258802c080067900c190809a080dcf900051c81e608001cd02031084160963fb10000148070209c94001208006070828c080080805a1f024710816808030d101852080a008047ed001320802cd0bea8001e0c1d0b9000004803408082c700582c805a9f0ed000da21dd8c001c080321d023f64802c0800d8700938c8004080029303f4d48014ab44e4000a086bb9f000048814602087c003c080b5ff0015c48058bd79d4003e08000590408888010081f909000078811a080089f4c3c8c8060,
  0xbe52d000e4088146d0000d8803c0fb0100104080a4750062a8831c164df0001427aac8002206b52c003c4ef8c4004a01e598000c0f5ec000121ef04c001208002d72fd898808e080035b00555c80a209754800083b4ad8001e96719c001608a12000080652d0002a08001bb01286c80100801ecb001b6c8012080285b0156d880504cc9780018080297500e75880ba08006df01a3cc80a208062db00e1508180080124100455081c808007270815608012029f44023e0282c000ce0801bc500a9dc82820800a2100cee0800408404c90000d8802c08018b90172408052080023b0c5f9480d455cab4001cba7764001e080006d1a0400807808023c509f8d0802a08019cf1007dc8026540fb0001609cda4003203d460008ecf6c2400e40800b8904ded480840801b2502e074800e081cf3d00045880060800b9900359c816c080085f4f85c48018,
  0x88d8bd00005c807e0800233980300804e0c2276d00000480060800d85003ed8803a08dab9f000054807e081be1b0000a880680800dcd0012b880460803b810051fc80120bc598001e080c10900012c8072080a07500607881be080359900224c832208016a90529c8802608026810010048028ca59cc000e0800bfb011e108004065ad800500aaee4f000008805acb98fc0028080863f00039c802a2c03d0004a1a6e6400300800e3500137c80100800a1f003a8c809225883800b45e22f0010008012b5010950827e0927ed900001c809a10000672e1a0080d2082e87300078c80663ac2f002a808013bb01534080602a5f80009008007cd0302e08028080061700cc90804a02334400700800fd3031d94803c10000596d0524808c5d424c009a01be88003002134800380800623bd5c388004084cce5000300803204eac4002a08016d900a26880307f6798000c0897e0b000070808808019930029408438,
  0x8001a508001d301c5fd004a0812be30005a8800a080a3b700084c801208002bd080c70806e0800115080015d01300d003408001cf035b5c80380801e7100204480280818167000744804420d38c001608321490008e8800e0802fdb0097fc806402cb2c027208007574e8f9081da0801613000fa4806019e1dc00403a78ec000808006650028cc80c608013d9056ea08004122ce800ba08006171cfa34802a080003508002a118c3f100302a61b000fe08001fd0114bc801e07dc6800467c5e9400ae080755f015210805608046f9000de4804c081192300210c808a08545ed0001088006080026939927c80bc043b2c00e865e2cc0006019fc802f608007510031e4814e16509000448f8888006c0800c73033050807208001bb0800223013a0d003c230d64001c080079d370adc80803edc3400f4080f7ff000c8480a8080026b3a5c3c81f201dd000018080003b08000e909e1310074438368001802dec80006596c3c00d8,
  0x8239a50002c4803608028670a8918800c08014b100d3e080480803e2902cc7080440278a800cc0fae500018080031d18c1c0803c7fe6e802bc0801105003210804a0806f3d001474803a1c1da8013867753800a8854d78008a0415ec00783d7ab4003c0309240362080089f003218807c082fd59000390802035de50001e08002090800257025095009a08000c1080011501b1e1002c1b1dc8002a08006830433dc805a314fc00022083b1c70002c480540c915c001a0804207000a6080780a16b0b000010805a08031c30083b4804614b6b00060080009d0c2d30802602462c0082080004708001d31879e1000203ddec006609e0f001f21c9e7c0036caa9c0006408003f517683880600800565c5bcc8808608010a300be1c81ae141c3003e6080016f0d8d04801c0800b2966e9dc80660837481000480804202eee4003e08000d30534808054a1997800100801003002418801e,
  0x80011501434c802408029ab0d41fc800c080f2a700150c801a673858003418baf0002a367044004e0801bd70c08a080267ce11c003c1238b4000c0dd9b400180800175040e2c803026515400060805bfd018ef8803c08027e30101b0802a08002839c4474802a0802d07005048803c080028d1826b080e20801c4b03066c803808004e10ad07480d805bbbc00284c99ec00967332f004da08075a100023480320e865800425a0fd400064ccdc8001e19169c00100803ed7002814805004d4a400d602a9600024093fa8000e8186a4001c063d740014080073719eea4806a03d6c8001e0803c2900539483b008569cb000044800c08004b10057c4804e335048001c0817b870003c080180800aab00c870801a082c75300035c801e086f6000b408026530cec4880940b43f000480800d858446808096080283d0d26cc8002080051b004f708016,
  0x1ca6c001c0842ba100003c800e3853e80024080276b009ce08012a8986c0004080118d03a6448024062754011c08002c500955c81c2083b100508080004f1dbaa0803224b83c00702084dc00440da5ac0004080091d00d9d4801a080002f080047f07b6390018799c7800c653eda4001619cd70007e0801df500bd24800c080dd5f000c5480300c0d1400680c00a0500000480b81c1e4400240808a4f000e94802c2acdf4000c4c084c002808174e500012c801278fdb000d2080048108004c700c5350020050b7c00be0806c8f00753084aab16c5404860860fe300003080089a1f00002a08074dd00025c808a08007cd01d3a88028080024190067880200800d2b4808388006080410900057480042ab58c0002080de4d0006108054083ac1300005880846ece40001806cef000224ee28c000e080646700e210800c08007450165c8801e0780940028,
  0x8007c301d298804201a5d40012080621d001ce0808408001b7657a3880780802291000888822208000b508000c5183e7d0012080cad9000240803e222af400480803a4b00056c801608142870002e8801a0804fff0015f4838208009f75ec9b0803e0803afd00044c8120080215f1604748024080095f010e448010080729500099c8050080cde50012d48040073ca40014080438b00bf8c80720801b8318988080349653e8003c0818c89002760804406573800a608017b3097d048014335a14017ab68fd0001020b2900024080008bb55eb880600ae948004808093b30001c8802a3818f40060480bac00b610dbd800f0083a4bd000548838e09c30c003c080e401004dac82180e906c0034080e5210003848072221598000e059aa40016080015b18f9c080025111cc0042b3f8d8000401ba500030080632f0002d0800e0bba19300000480dc0800cb3030edc806c08003a90070ec8014,
  0x6227c8001008000b508002e7044f2900020306c4001e303c9800180801247017f788076b5aea403081490d4036c0609ec0162080040f006ec080044138f80002080657d0093f4804e06a20800a00802e5b004488800808009d90613288018080137b11bbc8807c01c9e00006080ee67000abc802409ebec00080905fc000c0817a8f0001cc806c080046307e2ec800a084ea79000048800e10164400e80801da700282c80060800d69003840807808002f900eb50802c9672e800100244c800fe05520400600800fb540937c8052080033d092ef880bc080003d0800097055f01028c0b7fa8009c0a7eb000c00800a85004650801208023530008dc80500800a6f2d7c5480880800af101a49c800608023f9108c9083ce080049d00ff7c800a3be6e0004408020ef053d9881060a9c5c002c042e540006d58648004239c5240012080024b08003ad03040100480834a8d0005508094,
  0x476e6c02da080188500d308803e203974004e085b1cf000100805208006a3b5fd4c806e080013700c08082820432a4000c1871fc001c1d1a4400960dd10000147ee7e8003a08003290942b4806c088fd400fc0802fdd0812f480bc0ed3740066246850003401bd6800420800fd32f5e3c826c09181c00784ff384013c0949b6d00000c80bc3dd20c0046080001f233d6080e608000294a111c807e19a908000a08113ab0046ec800c084244500021c803c1993bc004ad6b1a00040080cb9900426083260825f450004e4811408022250080d4800c159eb400300834c4500006480280849b3500003c801808001df042ffc805001daac0010080031d85857c805a080006d0684c080c03cb940000c0203b8038408052c90019208008080008301e3508016020a540072083c967000300800c1511e8012009d5949000018808c1841500054,
  0x8007c90044ec80480801df50023d480ae080046900430080c416993800900802755000c78800208ff863000014801e0804807000de880283478f8001e32aec400fc0d9e3c003221701001d208039eb001a1c81c8b9f5ec02a60a75b000d408003375e277880360802e3f000b14803441d1ec005a080011904038080bc13f0e800e20800dc72e49f4800864207400280800a8b0b9afc808c85cacc001c08059e300614480025af6500024124f280028686058003e05e1b4005a09553d7000028802a022c3401060800a3d006a9882a806b48800a6080013700cc9c803e08001b121413080c60803bc300d2148028080015102216480020800277b6a91081b008002dd080048b00b0b100f60802159004b8c803a081d7ad00015080141855e80004080c8ed004c8080741de10801420801d410232bc805408005770080f4807e08021970013b0806615006c003025ee6400bc,
  0x2f7ef0005a28be6c004001fc14000e1b49c00016293274000819aaec00a83cdf34003c3df004032a0800859078c588144080ac4500716081720807e01003d44802c21052c00100416640026080266f0276588006d7d254002802451c0092382388006a1858bc0066874488001a08040b700043c80782703c401ba080006108000c777880100c2080510d00f70c809a04c2d8000241bc8400160801a93003468804805f3280006080011b1375a4802608003f1007c7081cc09aff8001a08086f500845c804608614cf000048803008016750158b88042080160f00d644808c08b3f8700001c837e08006a1310fa081660f549c0030080a32b002484800608ba5f5000018806e6bccec0028347db4003008005270303b4807a0815ce500090880a80800665037a088100080011902d0d880c808009fd051ad8803408002dd005460806e3aebd4000c,
  0x18000254fa130807a08175f9000a64807002037c0038080044908007270035ed047e0e0610003271f3d40040080015b08006d3015925001e0800da300141080260802c7702c344803601b3f800ae1c6cdc016c0802363000aa4815c0803e2f03de3c806208007090027f880245b5fa0003608f1440018a594f4006a08337b5000150800e21bb7c00120802581030bb0801e13cd740030080134f00386c80f0389824001e1f05280034021b1000300800e8700a710800644d0e4007e081c83d000528802641f91400400388a400380800dcd7c814c802a0806b87014fc880180e6c7801e408009a30052e084340811d650000f880c6030c3400102d38c40006080069d005880801a56174c000a112b7800860804219000c5c802e849f90007a080011b04e9ecc0587cdbd4013e04f7d0004208001250f9bac8236080109d055b40800a08019ed019794800e,
  0x5eb78001267ca3400368e19e800300800013080001f0c9b59003208001cd03839c8018a7a2e40180d59f34031250f6f00010b23b300012097ac4007a03752800040800a6f099090802c1282d800469fcce400200802417000c1c801e080006d2b97b08084724358000aa022640006080492b028c388020176308029203d7c400240801a21239b4480383ce3bc00900800655029e248004a747bc0042080004909dd4080360800a8101d7b480544ce5f40062080d1c3008db8807808b5d03000028807001b7f801b06085680300080063d01954880020eb7b40072080151f008710800c080229f04a6c8803008011fb017de88042080092b1323a4801808008db0065bc804231d060009a12945c0032080293f008218807044fa48005408f88000301048e0008008010730015e0801e08015410206d480184bf1240022,
  0x800b6500dd5880060801d4b0ef22c80f203f308030a2c53bc00140801f4900e254805e080062b124740804e03b334002006b6b400060800251080064700a0290016d4748c0020084618d0001dc80ae08089510050308108080072707870081060800529d772dc8030080d840024081280500078c800208021d7020ff8800c060470003a08030a3000c6c803c096b7c013401fdbc000a080033704b6a880366b8ca400a81b4b6c00c82c7eb40016085f911000090810e01e6b4005c68b9cc0040082ca91000bc480ce032ce00090080060d46b5c082280801c1301f450803a0803a150463bc800608007cd12d47081d0080835d000c7081ba080a52b006dec802c0c4e621000004805e80fce8005c03a250001810a120008a080ee19002434803408002b3020ebc809673eb580008d6acc8003408006d90045c08080084767d0004c082da2f20d40074080085f007ba48016,
  0xaaf1a800a80470b8025a8fb0940166b751d8006201dbcc0022080005302bd708048080006108001a5029c410032080134902ee4c803c0321740010080042d025ecc8014071854007208005991690488004080006d034770805a06a53c000e2f8ea0002a03f9740010080bb9d0013748048a8bf6400082707f4001e0802f2701a4508142080031301266c802acaea080320107c98001e08b99ad00004c80a00c6bac021c080332f07d88c819e08000c10301c880c0080022d014f2880c6111d44000e2a9820001e080051513822c801068e59c00380499ac00247adfdc00120801367001ca8800c080501b00c170801e0e4e6c001e08003df01b9b8800a08492bf00012c805c08009d9031b94804c054e94003203a2b0021c0804357001228804608001df010c14825a08001e708002e70553e900ae08016b5129d84819e04cac00004071bf80048,
  0x80026b00ca3c80ea087b38001608008dd012bac801403efa4001001f98c0012080007f0215d0803208187f70001b4802408017ff0041cc801808038d5002894800622d1280012082904d000c34807608014d5002328804e06b7cc00740802b7b02494480304f90c4002a080044f008800802412b7b800360315a400825344c8003c0a7310003c0a73e8005ad06e24001808007e10044c483a2311e50049e08009fd007fbc80c608fd405000018801408006b90b9a4080840800d4f1b4dd88022097f82b00000c806c58bc9c00ec02fe0c0004080d7b300752480264f91b0001802e940007608052e50003cc8024080470501875c8020089acf100010480160ff4e0001a027b9c0018022dcc004e0af820000c15441801ba08264a10002348062080427d015e30801c0833c3d000078800e06a89400763954f00122080146f09b5548352,
  0x6e4130012604e70c0046b7ea48005c147620002204c26c000e323900000a08002571ce1a4800c080368f02bb24808a142ec0000602ba6400aa08013f90598a0801c14887800e608441770000a480ac0347ac02902503dc0154a7907c004408130af0025f4802a080384b018e208034a6a3e800020800a2102596c806a08013d50014a0805a08001331bf1d4826c094e0cf00001480280806f6100bff4801e08003fd01a388806c08f369500003080320841aad000094800617ccc00060afeb00001e08ca8c005a0800c775ba45080ae0800e2700478c800a08019b1245fa0808ad1a93c001e29c6700024080364f05bd5880560850c650002a4803a1da0180096080080500aee480384002ac04605577b4007215fc78006c0d287002e80802acd002a00809c09bf28000202f54c004e0800d2d032d98808a27b894003c,
  0x45d0000400800853c6a38080148f56280018080302900d0b8800a05811c007e0f2a78009042d578000809ff8800640800259017520808a096f2400a4087d2cd00016485a60892cfb000068836c0803cdf01eee08054275368000a23ea64003608015c500fd38800c03b520005606115c001e0806a87003368800a0d05fc0018080189d00147c80260245480010080b80f00058880d4080946d000be0800a08000490743c4803603e820002608033d301aee480102c16b4002a0800ec3562b608066081e917000144803c06b4840006080022310fad0801ec453e4003c08003b917400c8018080177b1042ec801e095c1000a80800083031920801e089a43500003c80ae11a6180038080017b041ed88004080064103399080e4c53bc80182887bac0066080b01b002788801eb7e06c00783b48a4001202d968007c08008271e8d308020,
  0x802b3d0431a8800c080028d020e90804608001cf11efa480020800ffb002c20801625c0a400547d442c0038080b4dd0001ac804c0893b7b00003c8032080119b0a38e0806c05a9b8001008355330001c8802c98e0f0007820b4e0001e080c37f00377c80240edff400302d595401600da0dc00927e254801920802b3101594482f80800c6d10d5bc827803a9b4004c03b13c001808038e300098480500800ceb6956ec800a0706f8004e02301c008416e3e4001a08008cb753280806c0806601006fc8801e0833665000074801819d7bc0060169a9c000608001af5c867080040805a4d000468805410dac00060080012503270083800800be900200084ba080017b175e8481500542040002080103f443738805801f6f8002c0800fad01c4208054081f0bb001598801e080010d14788480222ce158003806395800040800463023340800c08000c5013cf88014,
  0x803f6502a714808c2ac5b402b202839001d401d8a8000466bb8000181ac310002a0fa884006e081b9730000a0805208017ff1e88bc806c0812713000564802a0801afb1b81f0807402f6a800102fa2e8006e1e0cdc007808121eb00301c800a06ee98000801da08005850e8a80018080021d6cca98803c080374900060080360800a990033b4801e0805117003798801e228b7c012608558a900003080a883ce8001ac09177a3000038814e03d4040006080215f013c80803e094de1b0000148040357a2c00423d8600000eb2664c001e0802fab0280a8801c1e24f0064803f2a0000e08040a901f1fc8046080017f00d2a8803639a98c000e43b170000c4f02e80082192f54005001ce2c003c0802f810144f4801e08bb1a1000040804208795f500017c801e0800e8f0192808012bf902c014416fd840006,
  0xa8ca64004ea21e20011a0802a250020e480520801a0300742880ec0808fb90003b0805a080307100515c8036080023b006d7080ba08137e7000a54803404f704004425a524001e88e650000c01a5180034308bb0004e08456d900003c8008080f7eb0031948054cbafbc00a608002ef5499f0800e2f111c004c6e53440036521670000c02d5b8004408082d5000350803a13a394000e080366d026440805a04175c004611fe8001500621600230089a8000640804ac50026e8809e4532cc00060a2700f0000108024049228005a75119c035a44abc001b00804e5301ebe08064080003b1a67d8806808032e9003298804e060884006008023590009dc80280801eef00087c801e058da00018080130701eed0800608105a100077480780358bc00b608000b508001f7035a990004080004308001010683410006080146b074e8c836e080038f0065f880d6,
  0x800851039ed8804c0801e13005ca0803e0809463000e9c805808013670301d4800e071eb80028641c88001e08008db0ad67c80080827a87000ab4805e08004d507f8c0832a09a01e500002481020800065080014b038239009e037564014e44523000620c0d04d000004824a09c0145000018805c0800a81002800808a0801b73001354809602bf40000608009f5008b0c80360801e8907c148800408014210723c0803e08188cf0000ac808a080016f0aa110800a021954001a0801af311cab8802202e4c400380800655005c14802a080031d080035f00e0610048035e90003a0800199080037301674d006e2aaa8000f40800bb90234a880f00802333002ef8825e081f1090008ac80120276a800c00807a23000d9883d4082fccb0000508012c1c024003c080c013001174800a451200001a8e34bc0006080100f0010408022080095f008d3c8062080928d0012088034a83a500014a33c58003a0801279024bac8050082bc750001c4806c,
  0x801d0900141881ba0805aa3001f5c842e8bf8b8008808003134340b8802602f98c002201ff9800600826d53000498805008426dd000068802a01f3c400540800f0b28a78c801e08034e1003190801e857efc006c080161b024d7c800a080016f080023b019a89002606faf4007c0b6214001a0846c91000050803c08005bf10790880280820975000348800c08318b30005d0800c08092ad00028880560800b9305c9cc800ca2967c003008029d500472c8040080011508001cd10bb650030416afc00b60801619001ee8801e08053ef0004e4804c05a5dc00e408223190006e4887c08001b1622dac802c0802b690a5f1c8036080024100c19080240310e80010097c98001e08002e718fccc8002136738004e02d62c0048080215f0149e480100800b65525a5c8036080042516ab5080080800d7900352080ac0884bdb0000488026080049d0c27f48022170a18005a080319903545480080802d1f0013f480060806ddb0047488018,
  0x80005908000892596d1009a10d004001e20dde00086098384002204de500024080139f0814388078081270d000288800e770b6c0064080023906420c80620816f1f000730800408002931467a88024080069db767e080d40e013801b60802f6f0288ac81d8094c4400300804859001e3c80080800745063994800c080e585000154805e0739f803800801f5100a98881fc08000c105e7a0800e0830f2300004c800c8681cc00463f2ee000540d159800a202f88c000814ef6c001608001f714a348800208002590349dc802a37d1a0002e46b8c4000e089629b00006881a4092726d0000208040924660000c028fc8007274ad440008718bc4001c086483700003c813808493af00014481023cdf98000c080083301e450803e08170350012dc806c20842c003a2ef6f800621a974c000c0839bef000064803608012710d900080760800a672e7ed4806e,
  0x8013ff39600c802c080c55f001c5480040800be90ca70480d80800239023ebc80cc08012730040bc831a33bc00000a0800a990030cc80480800c0b03344480aa080075102040880ee0b5d7c001a08013690039c880280866e80038080d9a5000728806477eb90009c08000e30502f8801408002651f3d3080280801e6d01a040800c080856d0013c8800863f1280072080289f001e7c801e069ab80010079e7800020e9a7c0006080033d005d5880a01e103800babb69ec05a6080a6510047b880860b2e7c000a0800d79151458818c08001b1dcfd70813a3d4cb4001828d86c005a13f34800040800737071cd0800863a2e00016080f59500149480d208016c3001c50805a08004a304cfec8020080496d000364804c01dfc4000e0801afb0ac358804e01e58400121040c8000a0804c210053ac8014080039708dcac8018082b12f000734806c32edb4024002e424002a,
  0x80204d001038800c08000c708000df7c64d1001e10000255529b4806c0ebf7401380d0b6c00d80501cc012e0800061052000803490c5580044023e7002d0275e3000a00806d990003308020080401b0009d080040cc82800180800d13085c38805c083ce77000100803a02589c007402018c011a40a0b001241844e8003c0b9c1000260c9acc004008018eb00147c80c809f064006072cff403460801ec700d6688002080288100d69c801608039cd016f6880240824fd3000150806008000a311f9d080380b04a000de080098500662c81ea0801a05061ef080142405a800240800cb90935e08034080020b0b4e88803001de3800de080050b01b15c809608033ad04a5b08050738250005408091d9003268807203d264006a0af1100054083d35500004880a20800f0b008214807a08000c7013a50804e0800125080062b01f5f5024c0694dc01540815e99000594800c,
  0x1a7dc013608002e70087d881a4080017b27a59080180802543006a808018084840d0000908014067d9800120800dc700ae4c801c07ca1c012e2baed0032e0cb9c4007e08000ad08000ef7f6bd9003e0800257027c5c800a080094d04df8880202c160800060801d1b002cec801c0441e4003c08038d7077214801e0818da500021082e408047350031a8800a085f6a500006c805c055a3c0016080102102025080b03b4eb00054aef09800d279865c000a10003ad0335d080562db77c000a179970001ad77554003a179e080092080017f0f0b7480040796a4007e0800c0703b1c0812206313400cc0829dcd00016c811a0270700072080013d03a564800a77f1480180795ee8003c08016d91113c080125f88cc002c0822025000194800a081be6500009080686483a00088080006b080013306e2b1011604dc44004c04718400326779980040,
  0x801d690dc110802608271fd00061c801c025e5400da082b50d0001d88046048bc403869b32a0001c05464800722d59ac00f00805ddd00264c809208148630002c08070080002f179ee082c40666780038105c28005a02f2ac0010080008308000e5372f6d00260efe780024080015d00aa80804c08019490ad598802608000b308000d3144945007828ac2c0070080002b10e99c80a4080040f1736fc803c0800f7f009e448004080cc43000b4c803e080049d05dbd88064080011b039e40804e08017c90c8acc806e08002410b1658807e08121570005ec801e0a5e809000010807c050f8801266ac3ec021e08016f709e590801c0c7de8004408be31f000050804808025310055c0816807741001d2080031d18fb7c802a0805e69002aa8800204f954008a0800a3da54f60805808009eb3225f08078276cc0002008006a302008080040803a15000a0880423cf21c003c0800e7d0d95e480440cfe4401c8,
  0x812bd50013b8807e68ba440252080061f003e38837e07062400dc0acb73b00000c800606abd8002c0800b8d626e6080160809a0f00c1448054668e4400d2080b249006af8800e447e3c001c080009d03f0fc8012083635900063080060ca2b4001401a674001208056d50022b88024080254f000d90800608005fb02bea480b2080027741dae08002b6e334001e080229f0013a0805808f80d700003080300801b6b01437080862dfe8402a4080139f028e9c804a5f5478004602cc340014029d34001c043014004808004a3045a8c800608116590005a080260804efb00331480a64537f8010427da00004cc74ef80086220ffc013c23d17400de080035b010cf8805c081a3f30000b0806002a350002a083d59b00004480520815d8500010880561d8fe400d0080fe5700033c80aa01a1b8000c024e0000a80801c09018110807e0800b93013d748082,
  0x80ea71005850803208001f700a88c81d4bcec2401d808ae743000024802008096c100bd5c80361dd988000c5415500064080027719c788801e1de7640084081b99100041480120801dd7003de0804808027e30134d0802a21f57c00a40d6d8c004208021d700fd30800608041930248ec80700ad9ac00620800199017d408034054be8001208268ff000bf480e4080025f008ab480f626d780014008000c5018200818a0802f2900c1ec8066080163300bd60813e0a506c01a608761bd0000c8810e080048168266c80162383b000302c01f0002a0804c99014c0480b0b4011c004c0803a67012b6480c8125a2c00240801b5500d37c8046080a3af002d00804408025bd002b78809c21e8c0001e320af40046c3c708006c08026d5035ee0807808005fb0043b08026c6a82c004608005cb05fa78812c080079d00258080780800259707790805c0800fa144e13880460eb92c001a,
  0x80055100b820812c0801ead007b7880368abea4008c08016e1001b1480225e93800020128fc0004c08024f7113988805a08001330800347014ab5026001d534002a08069e300442080160de0540060d37b8c008c0274e4006a049fc8004a08013070dceac804208005d5002f5083960802fb30004ac8118bad23c0008080134300f334803c2bba4c00b40800ed50279d4802208344cb00036080060800be90f003c8014019ec4001e08030d7001130814208009718cda14809e08033250005f0804008007510144f0801e080154300a02c8086b7d5380064080059f457020809c223638001408063d9000d40802e08005171390d480fe08109750000e8804ec231c40030691f0400b20803d3f000eb8803203adbc003499ce4c002a0c661800d204f4940042080009701ca40803808022b701d4b084980b35600016098b48f00000c80240a2b040014289cc4009a,
  0x80041904c3f880e60800d8b02734c8022083a68b000108800e306af40028025efc0080080254b0e711c80401dab94001408008c303c274801208c110002801b3c0000608001b101b6cc800e080260500938880760c1d7c00026cf65800302c0d0800a2080521500cc34800a12d8f0001e08090b9010524807808008cb00519c830e13880800ae16cf3c000a43a988003208004c77ecf7c802a3fea80001c080028d0a18f8803c080bb27002730838a0802851006bf4823402811c002a080051b0096008014080035900a7a880300b6b9b7000008802a02fef400660801acf000e68802402b030003c5885f8000c080796700028080400bdf00003208022bd0322648006080041900e470803a080091d1e1d7c802a035fe8004408001df106540802401aa980042080015d011abc805206891000740802dc7000cb881301824a8016401dbc00010,
  0x4993c80018080526d0096d880084cfaf8002808fd0f90000188020021ff800720eb55c00340e6334000e01c1c0002e0800a67dc9efc80e008011470cedf4806a08022a3005cd080680844185000100804e0804d95000be4802a08006fb3342b0801017ddb0002a08012d102f64c82b8080071f0065c4806802f23400a809562d7000014805e13e15002ba08045c700403c801e08031db00a4e080240804f870013288024080029506197080a008001c151e4f08018080007f0f3d2080560839fc5000544804608162490000d8809c0802807000a5080322ea3ec01f6080d4e7000660808a08078ad00254480620d4d5800540444a0004c08021a1005e9880320c6574007883276c001601c368000c0c29d0004208153e3002c6480361a1fc0005c08006a101ff28809a13bda40306652a580038080803f0001e880e80801885034a5880ae120fb4017008000656db5e481ba,
  0x16db9800420711240012081ce010014d0804806ca20000c097bf2b000018808c0801b41001a3081000801e2f006cf0810e0806a91001d9480385a08540024a11b5c000c0806241000a1c804608046c7009348805008095750037188066100d8400767bf96000080610d0002a08004c75f233480100278c4001408394e700014c8084a85d2c01a408c97400dc0574a4008c08069d301005482b6081032700199880a4080854f00112080160805363001dc480440825bc007029f61c0086089307900004081300801d7501caa0807a080de770010cc803a1fb2b800540800c6d00147080c012f6f0001202ec4400060804ad50004208068080e35100065080a2080025908003fd009f1d001e740dd00012550dec00dc228ce4005c194fd4004e1047a000340e3bc80080081b27b0000e881c807191803e20619ec00c804441400ee,
  0x63a6b00008080009708004c105df21004e08000df41474c804808002391ab90480cc08001a5021b6c8022080266f02dfd880360cd0440006080044f0fc66080180804a890239d0808008005cf03859080220560dc013a09d1c6b0000088142c7086c0152080d2f10001308018080074f00f26080820800dbd1c9e9c81acb54adc04260808e15006b188034080568d000f9080304cd610007406728800960cdcac001e08181030000e0806408002a5123c7880180800277007fc8804408008bf003f20800a0800da302001c802008223870001ac80160599a0001e080251900a8b480500499f4002817accc006c080958900e0948066ad397000600802fb3041910804884660000bc2e5658029e081c0d50003fc800e0497b00078083d0d90000408028080016f11cc108054d5c288000e35a04c000a08023dd0015d883800805c290266c880d211ee74000a5d59a0001e080035f004ee48006,
  0x80111512fa6c80b208003f10062b8806e080e3570003a480240403fc00547705ac001e0801ec1179dd0804820e4e00082082731d000f24800608000df01db508054027288004e0800161080028100a89d002004f4140004080269f0010bc803e09323802ce08001b1008cf482160800c89010980838cb8dc3800040aa7600014c6fa780022034b3c00560807033000ab880301d19b800060823f9900095c805a023f4800e20800509007d4c80180800335144b04801a080220f0ed200807608008053a21448008080016f46189c80362ef718005402c570000402d228002a041c04005608004cd088fb8803a08091990011dc81920801159092a9085b203d4f4003e080566b0016d0801e08003730098e4800c808e4c002408079f3000734800c08027530407cc8034082c4370000cc800808043a502335c80180243d400184e1784003c0840dc00162493c00048,
  0x800821023da880240804dc901f6208014080152502c4c8805802d3d80074022c6000220803029020c7c800220a1b8001e080ed8b00047c800408000e9080035b0296dd008cc09344000a396ca8003808154d3000a4880f40800a8b0491d080f20819c2d00042480e433a0fc0084080bfe3005bcc83464b003000a208001af0800251067a35008c4f56140040080774101a214804a0804549029de080340c280800260818eb700011c807816ba1c001699aa70006c080737f001998802c080e1770003e0800c25f2e8004c02a7b0006601e81c000609a0c77000018807a0801a17000a3c80fc678124003a0800035080008b6a6c39002a073af401b00800301024684800863d0b4001611c478002c080201b000d3080ba660f4c04f608004cd04f17082480801f4900164080242879a800540c9c1000160535d4002005050400100826f0f000084805a01cad0001a,
  0x8023d5025444807e08008e1081cb080060800425006afc803c6a8d34008a7164c8000608064c70006ec8004080010d0a10ac801e080010701c2a8800801ad38013001ce18004408003ad25a2308082798d5c0120773e2c012606eb2000084ccf30002a081a28100013c80400809a5700024c80b4b21e44002c0800101080025f101fed004c4bfd740342085dd2d0002a080440d7848014208012970d83e480f2080011b0800883011111001808007e100bd808024062c18000408002230d86f08066080032b08b59c80f22f7280009608018d900cd4c8096080214f05f30880a81770c800340802135010050800c080164f02f7a88018035328000c0800061041eb08012080023902a9e480a2080005304f3088020046738018608062fb015274803a56af18001eb0f25c005c080250700367c81ce0801529006da8845c0805671000be0817e0802ccb0294fc801e08033c101279880120658ec004e,
  0x200ac0068b7247c00222296f805780812acd0033c8802e080218504f044801a0dcce800f41697d0037a56f524000c08033fd00260c801208037df000c40804c0b82a8002408005ad415e60801e0ba144000c314c04002008012b318adcc80180801849002434803408006fb07bda48030083004f00006c804a054340000a086fbe100009c802008005f3005c5c80580803e57001efc803808045410006bc8006080283f013b40801008334070001e0802c080f3d70004e880ea39e614009a039240036e7ce0d402440800655003c3c82d2080317f031918801c02b200000c081bcb30008b88048080059f0100c880140801e490028d0805e080009512a29c8050080132d07e3dc800408003fd008cc480200800be102bb64809601d26000120811093003a248006080035b015bf0800a08006df002b2c8084653c04000e3a73a80094080060d92a2108006b4123c00542cde3402a8,
  0x84fd470000a8803e08024f505e40c843008efc5300005484b039102c00300bf78400020814dcd002a2880a208001c930784c80120801cb50e098080660666dc003c062bac001e1b3100001208cb27b00002c807808249e900010c8010065ba4000608005113bba40801a0808d71004a9c80160800c31006c6080200801f9715682080049115f8005a080003d06791480328f74000010a7bc20003802c150013ecc4c840024029e7c03d802228c02be08004078dba80800a61aa6c005a08018d9077cb88018081ef6b0000a880683434a8015a52c47c001808017e10095dc800208016e5000f5080220badbc00241e9d4400660971b8001e02514c006e0806c8f00c0208010080142f171fc080060804c67018dec803007ba2c002a0b118000140801db7005f1880e20800bcf2abebc80125849d0000e080083f04768c800c0c0a4c0028,
  0x69e58000741f0df80024080b105001450803c95ad58001808048e5046108802e13e96c00120801505290058805008006df00401880360800df30546ec805208002ab080036d02bf39001e089a86d00002480080801ddb0015948012080206300ad9880480804f07000878805a2571ec00100881a2700009c800606e628002c080013701b740801e02282c00880800e8f284a84802c080080f0045ac805a0803f0d0033e880065f635c007c0801aad00cc0c82180a6294014e04411800e608001f300acac85402c7bec007811b83400060804283002090800aa075a400200800859002abc80360800125a970f0801c334ff8003c0821b390001208060d6cda0000608081c700735c80240c4af40032206b8800be081a2af00102c809e26deb000160da46c001e08011e7011e68805008000890561588012025b2c002a08000b308003f1035e310018023080000a02c34c0072,
  0x8335f5000890801e26a6340024019e9400227d18e8007e02cab400540800e95006c2480b4834d2c001208000c558e828803008130eb000a38803e080069d00d8a48658064c74002c080d7830001248018d0679c001c080d9a50003fc803608001cd0dab2080c23ad68c00de0800c5f91f5a08054080585d0070d8807809eb1800c408000a3278d00804e080bbdb006a8c801e08002ef004cc880141a62000016080003529f1e480480814ae9002fc4801aa0cb100082029a240078926eec001a08004cf004bf88018080c3170040e880340801a690809d0801e080096b024144804e02d88800020801bef030d7c806c084a5f70000ac816008008c30231cc81ec0217d405340806e810044dc803808055ed00125c8036081f1d70001c080ea882bfc00100803f4100108c8008aae3dc005a08000ef0216c880100842a550000a8803e08fcc4d000014800c08262430000d480100886f590000e4805a,
  0x82b14d000138804408033070559a0803c08011a706528880120eea0c011808007450c123c80029413f0000c0828ced00038880281720980072081157f00276c8084082416300012c81d608433c700041082c8081997f000840801a080103902905c8022084cbf7000198808a081000700218480b401e7bc0026129a0000400800119023b8080f2080146b011734803008011ef04a6ec80520803f5f001ae8804a0536bc0018096b54700001c80120801d7517d59080460db984002c0806a870026cc806a0801607053778802008001d311baa8808408000e917ef70805e080da3f0007ec80320802c3502633080520800509004b3c802a0803feb002b3880c80b8d9800b2080060d00f30c80720800557b9a840809e0801357134e7c805a02d890055c0800083053c5881c8080f485000438803208086e900026c809405d30c006606ced0003008bddd3000030800208051cb002ecc801808190f30010848042813698005a080159b03c2e4802a,
  0x80d4dd00019c817804218c000211d640001e70e52c00540801bd91135c480241c1fec000c0a0d14007e229280006608003ad0431848004cd05fc001e103110003608031b1022f8c80cc021b3403200fec8400662901e0004e028c5401ea445f5001d4b7289800c20801b6b0012648004080065302418c800e073ca0001c08000890542b8800c080cac900051080080800d030044c0801203d99c008e11580000980803491002110801c080042500c558801e0800aa9001b6c8104080f7b1000104803a1b43e0005008f5051000040804008003b3080051700714100082bdd1000fc02625800e20802897000d74801404f3ac02500e32ec008c063cf400d21c5110031034ed50007e0800b5702682c80180874d4300002480240801a2d01d3948044080017500d84c800608024050ee4388022474bdc00d40801ca5008494809a,
  0x8d13c500004c80a61ac4a80336080057702057480ce086200000a3e5bcc003e08512bd000370801c168fd800140a91b0004c08112690043c8803808000fb080078b0120e900480f1d6800c40801c55012870813a085d017000164823208007b5377448818008006a30049f8800642d314001a0801bbf17eaa8804e39c26c004601a0d000740825949001148800405ff40008c080013900ff88800c4aa29000a8038840001608007bb045aec81104ce8e400100801a1705d02480180800371137fc4806c08007cd2df5648200080850900022c802a1546480028090844b00004880440358a000100802795034680801a7710bc002e0800be95c5e9080f07066b005ee21fc6c00200800fb500367480360997e800c6080195b01f5bc801234f28800527888bc002a0272a0001a0800d69006554805e2efc50003c0802a2500229880420b5f2c0020,
  0x1e166c0022223b30001e08477c100024c80620800989029890800c01bed800280846a0b000318802c06061000660801e0b01bddc804627e2c8006e055474003406c1d4004803a7940008080683901e74c80160c4578004208002bd0106bc80c61c1568011a2000005ab7c2cc01e08023b100430881740865f5f0000608296080235301c0c480100800373006a2c804e326448000e08000830b4dc480060800dfd114af08078080c385000b20807208127630029848076080025f031650807208003fd0625a48086a69a2000ae034a3c02a408db75100006c805a367278007e0800a3d00ce4c811c4261c4006019070c00060803e650005c8805e0800dff5355548042951258019408193450000e080ee08184270002f4803c0800d8502a21c804235260802a0100001d1164a880140806553000320805e080119b386acc800881e27c000a080017f00c540801a0801e25001ad4809c,
  0x8006a1002574805c023a640028c927b400020822c37000070801c080166d1029a88072082a113000aec801a0645a0003008005d53862c080ac0800a6f0033188030080134301324880240839c9b000240800e21a6cc0010a43c940014080cdf1000ac480fa247e7802fc020f50002e0820a2900116480300803d0d0105e4800c0458c4001e02e920006266c55c00e4060f2c013808001370baab482da407d90006601b9e40008080a8b500533c803a0a64a0003206da9c002aab4498001008003fd008088806e0800377008f6c800408015d71cd28c805a0800a8501a250807e080477100a284805c084680500008c802803d5cc002c08004d5086f2c80043bef14001a080143b002ab8801e08056c01120983379000018803c08205bd000d80804a080c595000164829e0bbbf000bca8581802a608001b10124b4827a08076730007c8805a892b6c0008,
  0x9e9fcc0022059a000020080089f00334080280c477000180806c5b000e4080120804db10093fc80120800bcb021e58813e0804e9b0223a48002737f08000a095e5c00d2080a3a50003c0800c048f4800781869180032c947140010384aec00ae6b902800420802359016dc483560438e80166080293f0872948020b93e7c002e08008bdbca2408098032a500082085ea5d00003c8032100000d0800035400e990070080005308000671fdb3900380805245025798803c156160000c080bafd00804880fa0bf70c02b2080033b004a10802ca72408004608003cb00e514801808000c5017a9c80320a75719000008802401ac3000461efdec0036080081503a4e8801a081e07f000b4480365a7b080006080763f015d7c801814e3ac007e16a320005a8bbe84007e071a70003003ac1000cc0aafc3b00000884a201d6ac0024080007f01f08c8018,
  0x80933d00725080220823099000d2c808c22feec000a6ad46000a22f63c40012029088003e8952bc0064029d6c00080800b99001ed4803c2af7b400820805a29000498823c0827d970006708102091362f00002c824c045efc001c080158f020f7c802a598ff800441d24c0002815c0f000480800e27001fe0800c02f20800a8080151f001068801e080060703008480320800fd9009d5880582c5488003e0800a9f007abc81da1c497801c2042fd4001c08001f32ef4c480120801025569988805a0e5704001e081f9e500007880ae09be7ef00000c805a097869f000018801a080230b00b84c801c2e70f40048081032b000294816a0800185292268801008002ab0b5c38844c08069710003d0806a01c11c001a0800a610adcc8806c0840f6100043080160802089002db4802a0804eb3002310802408001a5050838803ea2a6fc000a08020ef000bb880320803a3101255c8018,
  0x8f590800f0080025134a6e88018bfb84800b4729960003c08010c9003e88801a080041b003854802a080001f08002bd162521005208006f70b5c8c801e080007f080009732e68102b20800463155cc4804e3ad88005f00210a00012146324000a0816ba10029b880200815fd900077880ca08005510178ec804208004cf03bf1080303778b000020800f6700404c80127242580016080017500d674803008250e70000cc801e1383c0004a451cfc007e113b70000c080443f0007a880587cc1e80068180000b4728e880c00e0e78010008003290567488020081f90700096880d00b7c780030080180700103880781bd8a8003e08008f9c149a4812c01ddbc047408048ef000dfc81f20800503044648801e05947c0022ad9da8005c057910001c081631b002f2880140800ad9044b3080342a5898003c080259d0d7790800608000d308000df520a1d003056fbd400180800b7b126d148092,
  0x1000029733098801886b878001803616800361de074006e08053db0013908034066498016e080007f22688480020802ee70a8f3880520826db50002f4800e080959b001a08805e0800e1d04026c8042a59af800180804c55009af88024080043f00acb0801815bb800030080092f016da0802c080457d000428803644630c00a0080024b0790148024029c4c009c04536c00840801b0500093c800c06f354000604605000720341940038084d3210002e4801c3be02c00a2080040f190e6081ce01af94010a0acaf0018c06398802b0080152901267880120800407014154807204323000420866dc0050080022309c91482520800a4901f378805437c0000018080a651000170801c080024b080035b0152e94002080521900d334806c08000bf02074c80480809ba7001454801206362800344dfd60002408039dd06fa38800c08045050003c08062081b0050003048052,
  0x805399000dbc802c29df14007e0805b1f0024f8800408023d5001a70800c483a0800120800e27049824803229e8d0015419c458006c3a02f000440800fd3591a18802409b480004c030d6800cc0801271005e50803208024670b1cbc80180871840042080033d0144c88078772648002e08000c13548dc86020801faf00092880e81678f800080b37cd9000008802a080035b25cde4805a080086905e6008004afb408001a08d2d40036024818001c026760017408006f100adb8808a0801afb01fc8c807a080089b05f81080040800d69007728800267dcd4001c0803631010f8c80500800da300bf84802a719e18002a5f020c00ba0803bc3008a50803404c7e8005408001d30b0b20801a08050d50003ac803c062a3400405a633c00140806aa30003f48024afb0f403f004061c0126070fe8021003798800d202dbcc00be,
  0xb5d68001026bf38000c2eda000120082e3cd0003c0800808282f70000708018080041b00dd808030082548d0000a0801e0806fb5002cec80400244a4001a56ee10000aafc47c005c080477d00182c815007c8ec0180084d8930002cc83b40812ae700049c814408005f34340e4811258821000140afa55100000880642a1440004a206b84006a08012310522a8802c081104d000100800c19c97800285cb668002421417000260825a650003a480040a5dec003c3f525c001e0801fa502cc88800c08010e700f03080d80800241023280800c08002ef024ac88024082c20f00006080241e5f88003c08000e908000fb02da2100060802f1100477c8044b2ba8400c0080094f006e3c801608002e3036c6081820808c99000484843808013bb02011481ea08005cf808e48802a05fab4003608004fd309d98807e080039701647c8012080265306ac088056080014b1b0ab4801e0462700022,
  0x800f430017e880fe058c1c014a08001af00f548812a4bd44c00600800a8544e26c800cc1a73c00201894fc002a281ff8001c080016708ab40804811dbd0007202de7c009008039bb01056c806c0800481651684804a4651c00054085cddf0000f8802a0804f6d00157c80040805f330048848036080083303e0708188318940021c080006d080010f04adf9016807b18800580800097219f18802a0800ed5153114806629dd98005c07b8f0016c0801247005508800e57653c001e04dc800028080392502259080a808079d50001e0805063164001a808070630054908122081fab700052480280805d4f0006b48006080011b01707080985853a00046161514030c0a3cbe500000c810a08000ef02cea881e4080006b08bc2080123259740026110e30001608000b50232bc80121f2360016808005d102abd0801a1b40ac006a080046301b828803e0838e6f000584802a,
  0xdbc70045a0775d4003e046820019e133984000608025130913e8814405d5300010080a6490011d0807208020ed01233c801e08001e708002cf030871006c1de218001e08096ef0005ac803051df74004e08000e30168c0800c73813800443870e0005208000d303528c809ea7e340000c08008bf04fa38806c03037000160bfff4000c3b82b4003862c494006642b7b0000a08063670061bc815e080035907990083880800503004710801207716c003c0811e9100339c816e0812671001c08801408006172e5af0803c084f28009008075bb00032880160a9be4007e08002654998f080303a36b0003c08004935422688086080d4c00f01d7724003c08006d909be6480345b4ed40054433df4005007ee6c0138080065b0030d480d6080017f189eb8802c08012790063d080b81302c0002a080191b04d8a4812808015f704072c81ea,
  0x8013ff183e548018080189b0c44d4807273b44800600802eeb013f5880280808893007db8804e098b2c007e13197000140c0fe8005a01bcf4045a0800dcd019d40802a097504f00000c80420852c3100007880300801ce1052638801a080132700136c808208001c92151f0801e2ceca40008080a83700791c804e1023b8002a5b18f4000c05cf2400c63e905000b20c21b400f24ec41801900800b5d001c0881520800dfd03a354800410bb1c003608008dd0f6b70806008010031241d080380801c4b017840807616d52c00240810729001ddc805480375400028dc16000180816381001390813608005e7c1889480360802bcd000798800208002a1400f24801208017ff0012b08096025eec00f008001eb013694810e08007c310d96880160800bf54dec5c802a0800f953f76c8800c0293d0002c563c0800460839b6f000054800c1ad4d4016a0c26200048,
  0xfb444004c0b0574002a4a6be00002c4cc34000a02a678005a21204c0042bd9db000780314a0001a6a7614001e0808e8d0008308078dd0f80007e0dc7e4010cdcdc4c021c618ccc007808025f900beec803808043e10009d4805e027168002a100000d0800065bde55d00020802231000d408016082eee9000234807420c8e4000c083c86900039480ee082ef87000618803e02782c00280804409000b34800c52ad0c001a0802eb70017208048da585000422b539400422940f800dc080b62f00183081ee0a7d04009008044fb041c8c806608a09b100003880960818ae10002cc818c17bf9c00de08238800520346ec00242f178c004e1bde00003e08006c512e3b4803a08007ed004b308024085805d0000a88014044c200256038a2400c64ea098002a08077e900026480240806e75008a3c8020,
  0x97bcac004e08015bb001630809a0b4204004e0805e570007e080260800ce555b4b480540345f4021608155fb000980818c1acde8001003e058000208007cd02f39c8028080012508003d7057265000608012cd001bd88018273a38023a080047f003c54809605905800840ede10015208022ed0dba7c800c08003f100596c801e082a52f00086880280586f8006212913c03040fbf64000e0800185080030500b7a1005211dec400a418e60c00100801b9d000ce48020218ddc0106080089f385c688032080060d0053ec804c08006df040bb480c0c40224004408035710009ec801e5ce01800be15273c0032149d5802920f782400aa387d70009054b4d0002408028f70149a88046044ed400680800a63001d4480160d9e00003602f7e400200800125080021d014015000a080141b03e1c0800c08031910018a882cc0800e8702f6b081c651c0b4017c,
  0x1f5edc0012163308005a097f6b700000c8048080028708004ff00704500620562000024053b580058080010f01d83880200800167383de88136087c47d0000248090080162507e264800608005cb0800949002791000e5afd9c0082080330700531080d41d594800220ab65401760ca8b8003c039c4000660800e5d31cf7c800a6d84e002460807de9002964810208000610cb610803e080b52d0009a4801001b27c00021b535000461dcd24003e076be8003a02ac24021208005150df75081de0807c1b0002f4807e080085104e618800608dd0a500003c80620800373080044f004d990004b76480008008008f5075580804608079a3000654801e080010d080062f00dbd900980806ebd000f98808408029a1068a808022080332500f7d4800212dbf800b406c430002a080c9df000254814808002510830048224a59a94002a08045af0212f08016089f94f00006c801a0814ea3000bb08006083363b0000f4806c,
  0x285a400340818dcd000d8c80060803167006db0801e0803a7903870c800806119c00060acfe8b000008807608001a5143de4802a075f180026080103d0077bc80760265200036036264000e080d415000418802408000c706fd9082fe084678d0001a481e083f70c00800f2624002808003d101ffd4800208003df004240806c08002ef00cb1880280800277016ed880fe04d6cc00c608016070219d0808a0e4e5c023eaba38000440823095000118802208c904003c080689900f45c80da08000a7080024b026a290010100017503d2a880180d1fb800420292a4006802ac1400c403ce64000608041f305a5d0810a080088300562c805e77c880004a153cbc01ba01b288005008038dd004718803601b7fc002e080037703057081047e38f8002a5cf20c0468080234500cd648040082349b0003cc8036080057700bc288042026b5c00128f44500012,
  0x21896000360c1f04001e0801723016088800c08026c300a96080180ab43000040807591006e588020092018004608058d500549c8026086c4c3000130803408006a13a91e8802a0812ed70000cc808c7bad440058025ddc00080929240006080022d031870802808001f7009ae083660866e7d00008482c048cdf400280808bbb000534803208052e5002ba08124bb1d1801803dd208008a0800097b3e7f480d408073e700041c801c080095f417024802617a0e8003603007c003c1a5c1c00060804f4900039880a81244f8000a080217d00114c805c5c344c004808009d9002aec80c6080085d108470802a08f0e40010679af4003601d7300042082704004a2512e80058080052f6c1f38803008044bd02cdd880fe09fe6c00e20800ae53d108881da080a60d00048c80bc0904fc02c808217df0004bc82cc0801db7000a0c80060cffe80012,
  0x8057070002f88022080483d00105c8096081afbf000288800e322b6400046267b40050080f87b0002d4805807f56c00ae10dfb8000e13b194003408f9a2b00003c800c080007110e05480120ad4a800120802773001524803208013430e1b80801008006c50103e080f80808e730001d081aa081f9510001b4861008010fd067df480686033ac004c94212c000c0811cc500051c80784f320c001e080036d128010802a03c95400780801871077fdc800608008bf005a0080900800b5701506080120801a21001e84800c3d9b0c00080bce7670000048028080062b055a7c806e08014d5061768800a03c174001a023120001608003b300b43c801408002a1179f6c801208003df08004930041d9000408036e9000c6080325a07fc0046085bf0019808000c102418082d80803853000cb080f402ee4801b608009770017ac803e43630000e29681540246a0fb90000e0800f4d27f634805a,
  0x802e39004374801808089ef00063c801e080016100c6a88024038940003c0817eff0000a880180803b9b062aa8810409058d100001080d850f920004c08028d50210a88018080198100a6c880a2059b14008cdc5ba400b40801727003f348316091848000e06042400a03d4ae4003c4429a4003c08148a30001d4803008001330800137038ab500620800923002c38802a1fe61c002e1785d80180093228008c081058f00049081b40800a1303a9c8800602bfec00ae08046e5001f20801e6b9fac000609f5e8001a634a8400302284dc002e1372f8009211e0f400280800b110139d480d24c30b0002c8ccb1800360800a570f092c801802eea401ea080006508006230377e902420477ac00b208033670095a08048080263502bc508020080723b00139080880801475002c4081040b3fbdb00000882dc01b580001e080404302937480160274f80008,
  0x8a094f000050805e08018df0083ac801a0fa3c0001e0800d550353a48066123ff804c608016690020ac81b8762b84029808002ab039a2c800e0826245000790807008044830007b0803808009ef003f20801e08002d736cd4c80666a6ac800101d7c78000609464400c202a628000a08010b1034d34805472d944000208050ef0081b880580d0938000c0223e0004a3eb5940024624a7c00280800397008f1c80f00801eef00231c802c0800af30137bc8376080014b089f70800608165f7001dc480660800175162078806e08aa52500001c80840a78cc003075e86c006408045ef000ad4807e08012d101d490804a080124701b08c80640801bd7052014819208005119c9b10800802fe600010080570b00d680802a275a9c002002ba9c00c006829c00b401d0d40004048bdc000e08006df0023e080e40800a6f28b9c8821c17b6a0005808043070143d0801e,
  0x36263c033408001df0b550c8056416db000668bd23400426b2660004801e23000a82122c0000c08184c9000578812a7a4f24017c080064d76837c802a08001c1026c78803404caa0000217e1cc001e0801997025fa0801c0800e6b1298e880f809daf80120be61c800341387b0001205f46c000608008530043208008081193f001e10802ea29f840018081023d0031a48020080011501e70c80287a550c0072129b10001817b3e000c6039d8c056c3fad5c022c0803d21002484802c1b1694004008013bb002a24801208000bf0800139064ed9002a080081500393c8012083a9000a4080095951cc58803a6e58240048080002f080030139e46d000e02b618006404fd400020080b807003200805e0f76440044080006d0800355030105002a0803235071b5880120800233027f64803003baec001c02607c000e250ed00030,
  0x159d38008a08002b30b366480680557b400fa080007f01dc7081620804f6d026acc82480aabdc02ec59ca54008a369f9000180800ad958e180802637873c00640801ad501c7dc819a025a0800345389b0005c08002775314888012a1423c0076137298001e05445c0008080274d00f584801e080016f01148080880803a4b0134d080080801a05000da0801008000d3d0cbc08006589ac4009e0a8880f0000088012080005902f6fc806c02e0ac005435e64c003a0807d39000960805408007e1b1ec2885a072fc78002c146a20005a0eaebc002e027210001a02150c00120822d6b000158800c08006f10125208034080292100538881c20802113055044802a0d6320006e080e46d001444802e1f7e0800d208000df3122ac803e0811213002248805a0812815003f0480120804291000550807004509000741b5f1800280808c5d000288810a,
  0x80259705dbec800a08033470018d8802a02b6d40056084f20500003880880800e570846d8809608040250008648176080220f01a2f080240560d800540807af5006920807e0800f1703cc3480ae0803cc7004dc882ac03ab500076080545f02934c80ae9e5068003c08013ff016050804e08002e7019854806c080022300cabc803c08005290993cc8138140e2c00801cfcb4000a74b800002080b540006c2ef83800820816d3f001cd480aa020530000c07c1d800240f97d0000a0807e2900789c805008003fd587234803c133b7c00ac0d4d3c00e40800a610021cc868c08000ef0800409029e0d004e08018d900c3b0800684631c0004d8549c001422bcac0058c2e8cc00d20800d210987608030080033768afc0802002b700001608012fd00285c80020c21700010080002f3b61908048274ce0002605538400b20801885003e708002080023b0f5b7c8052,
  0x676c7402cc08088210004e4801c0800cb5003c6c803863238400220802719001c80804e0804b49001eb4800e08b0075000058801c081e95500075080143f76d8000c08008db00e53080900803659005ef0800441482800c008001e706df6880420bf9dc003208000b501c34084ea08049b5000c3c802c080d855001ea480164a21b800240b5fe0003cc6dba800960811cf50003fc809e08000c708001b1015d41002a0803bd100a29480340a7e4f500000c803e0567680004080006b034e00807a09f6dc00160806b11004260801a01aee400728c03a800420800c0b3034c482e615dd5801200800a97056f2880ce080026500749c8024080f5c002a0800c6101f100819c01ced800b0c7ac6800480801b3b0008a8803401a9d0003801f90000a010d4c001e2080189d0082cc807e0800551002b00805e08008f501a01c80660800251009ac880320809f7700030481c00800bcb07f5b48044,
  0x811117003f0c80320801163114a4080780800b8930a3908016080033b16e96c801a0800c2f00205080240800c5b004138801c139b9000480867c6100006080440b9af8006a1955c4001e0800305010f0881ec080135d0332708140080013900fb90805a1aa7ac01180800e170103ec835615a960001c4643b800121938540054080184928311c8014080215f0062ec819e0d8e480070080139d312c4880020812f5b0027a480160ed108001a03f1c4003a0805d670048c08092080284900b35c806a0820bcd001158803e8e444c004608000e502c340803809beee5000010805a08079d90007ac804c1699bc002c0802777007a54802808012b9007824804208074dd0165d880b402d03000a40811e93000188804808075a1003bd884f6beae74000e0807b170011b0801e08027b9009afc8004065cf400cc41ca84002401c194001425cffc00540807ced00025c8010d0bb7c003c,
  0x8015970dea2c801408006f1070ffc8018031a2c002203f0f0003c080064d07d17880020806d0d00e42c817a136120001e0c83b4001c080b7c100a26c801e13ecf000322a155c000a080332500421880140ead30001253008c0028080062b1ea914803608002a509f7b08092080230303a2c48016080127d00d3e081f208af3c00cc08a248700005484da080078d053f10825254b46c002a080055702b818806e0803761026b9c805a081f511000ed880120fb72c00060819b2f000e98801c0800d872d9480801a0801ca5009044800c085752700026c80366f25a800060800d8b0bfdec800c080663b00481480282983ec0030cdc29c000e08001af088c588024356330000c7e348800822fc24400123bbd70001e08042c505580c805a698520002a08014d5000cfc83860801a2d02f900823817bf5000b608001f700916c8022082915500042080b0083a80002e,
  0x17750c00882cb41c002408011c500290480c008003b9008274804208000e306f600802a0202740026080cb350003a080460835d9d00009c8114080169f01ed1483b00815ae7002c5c85b00800b8d009a448006080006102dd208030080084102f8808020080010f06c5c0801608015b502cf948020080217d0246ac800aceb2c0001a0817ea900015480900800293092d0480400803e77010944801e439290001402876800242284c0004c4674180014040d80003c0801a890846988048080bae30009c8801c0ec7c0005c5bc238002e080033b05241c80ae08013d90daa90809e081fbeb000154800a39648000660645fc0026090cf09000028801863449801a20e72f4003c08297b500009c87a00811407001fb480541cb8a400420800f2904e290804c08070330013388032080062f020bfc8004080425300048c800608001a523dc008036080010d08001c901a065000e4082f8003c080018d103300806a,
  0x80127303b8808030080032b2014208048100001f0800071419d31000cbb0e7800260804db10004c4805204a7480012c79c8c0018080059361bc6c8012db0210000208017ff002b54804e08006b9003b30800682e7ac00188476ac02f447987c01260800bc3108a0080460841e7b000084803208057a1007ff082048225d801e60800b65084e2481a408011a71108e48004a10844000cb5b1d4004e025a8800500803cd10015e880a601f4c4001e08619000060805ae50007bc804402e27c001604eed0005a14472c000e031e800022080630500503481320804bad00088880180800d1f0ecd4880149abe80004601a1cc00d2080048b011eb08032080943f0016ac802a0232a8000a26cb2c00bc0800773009c4480a678ffc000b008029d5017b60802207ded4004e081459d000480801e08a08af0000e4804408023d5002bfc802a4fede80006,
  0x83fd39000050806408001c90172c8806e08001af02f0e4804001a7e40012081ab8d000648807ac8de84005e08018c7000eb88020027ad8005408023dd000fd080880808dd30001e081b2084588300003486360800373038a50800401ab38002c08094e10012b080340800119010fc8802c0800ed1082670803406844800260809b2f0002b4802e087ed6300006080300801a93001200800205b1ec004c03573c000808fb06f00002c801608002a10e332880ae07f9d400064590c000140800fe901281880340831b0b0001b08038083dfd30002c080043c055800aa08b6fc002890abfc001a080051519d0e080180817161000790800a15546c0038709fdc002e0804b0b01d6d081b2084cf40546080368f0012e081dac34274005208001af228a3880060800fbb012e948008080d01500014c80a00a4d540036081cf3d0009c0806042b100000208004075837fc80340802e970336cc808a,
  0x85fa790000c4809a080003d0800049058ad1002608063b3001edc80040810e40012bf1168001e23453400380344140006080161910b6a08004080d50b004068807a080018500c88c8030121e64008e4cb738033208044ab002dec80f61107680018084af0500006880707ca80800180800565124bd8808c67f1c00216075df4022808004c1002ef4804e08017c90021088028080dbcd00136880245914500014ca9c8800226b312400f601e94800080806da500062880660802ae30056fc80040801231005f7c801e6ed0a8009c08000950232e0805408008f50d882880aa080bf870080448016080002f0800083052a59000cc8e02000c608013bb000b7c81884717ac01cc02cc1c01ec3de57c011609c70f9000008801209679150000148046080038b2d91c8800258a47c00340801271072b3480a8080b21300039c80e4080016f0b796c80146b5cc40018080024100d6cc8006,
  0x55600022808008bf980cb080220594cc001e01c830002401a1a8002a37f0bc003e08004eb550a18801008000537c71a8802a080bb270008dc806208001a302c920809635938c001608001df00bf8885787fbce800340c1830000e0800a67290bfc804608003cb027a98802a4f65b400a40802afb000cec800405088c0092080010d0218c080420800eb100a474801c8c097c002a15d65000f2080012500d1448084057ab4002208000a3039480801429589800640360900006080038f0046ec80060840b2b000078800e0803be3036fd4803c4d1f640042036e200048112870008e14d7a4001208009a3012a50804e4909bc000833bf5c00b4080756b009e6c8132080b4f700128884f6080085f001b548030080046902219480320800ad9744728802408050530008e080ca08036e9000744811a080409102b30880c8c9e968003a080010d01110c8008,
  0x37b78015e02fa4c00060800a2108ae20800a080149901781480066fe280002a197e5c00c608000c5012de0803c08002d70111488098080a4ff00d1f88034082cd6d0001b080080800761584c80801274c2b4004e080003d04b1c08034080d04b00034882be616794025e901b60000c18652800500800aed31dd28807c085610b000030801a4cc5d4001e08002e305870080460676ec0008083286700050c80246c2404011e08247a90001e080ea023cdc002c08007d300485c81300811183000ccc807a08001bb08004b101f5210018698cb00024a17038000601af2c009a03b9b8005408028d900e400808405b2480014082af2f0005f0801605127c00d4133bbc001809369400340fbb44002a08002330d4430801a080c93d0008e480424262780022056e74000e17726800060676ac002401ab4c0162080030102806080f0,
  0x8013af0088f8804a080003504790c802a0814e750025308070080268f03e97082643aa3e8010408021b50102e080060800ad909734c8004407ba4000e42c67000040e4708002a080c881004ee48026080017b1451a8800a045bac0080080021d00e3bc80a2829f9000de098f84014e0800eb70cdbd88002080549d00314c80220812ca30010b0802c0833325000568802a875654005208007e101cf80803c01b07800aa04594c00de6ecd880058b45bf800260800aa900701c818433dc74005608361d900023880c605ca5c00580813ddd0022ec80a80808e2500237c803e0ce54000663e80240028021abc005a5a345000bc080107b001c4880dc08004cd00a140813432eb0800c408019fd0021f0801208003e500c36c8066096c600416080485b014a1480120800b9b10e67080420438ec004205ceb800040edf000026042ebc00a6,
  0x751e300480b12cd002360804e950005448054080ca01001dbc80120828ae30003e880400800257756fa8802c08003cb030ec0801008000a708000b3adfa610012db0774005008001a300d21c803c08113bd00142c80880826111000a2c807403c4fc001e0821df30000d0810e080642700ea0480760800e5d030588805c0807c07000350800a0818b930025d48008081ab9d00047c802e08006cd003690805a08005b300e28c809c0237cc00ec07114c012c081ded3000104805e08000fb00ec28805a0a3054300000c802c0800c891a045c821408000bf1205ac825a03cc100034080bf89001bd88008bfcab8003c08000490800859045ac100300800edb0352a080047cf968001e08193e7000354803608000d3074370804208001cd00b0c4809e04dc5002a40856c800e6080631d0023d4804c01c1f40012080005308000e5083761009c080281f0059b8800202254c007009b4bbf00000c800c02c9f4000e080916700419080100808eeb000450803c,
  0x8003fd02c49882500800b29041aa88006766a1c0054080047f003f3c801208000ad08000f116d551001201a99400480804bf10040ec8008080c95f000394801608019450030c080bc08016cf062948800a080d09f0001148038080098524b704800a0e5ad00056027e840148080016f04973483020802e1f00dbd080060800239043834802e5d919800080816a9f0013e8800c0800427004420801202b004002e080166d02622080240800f59005f28808a08000a308001f302b9a500dea42e78002602f1dc004208000ef0d458880040807e410079b0803608004bd062784801a08004a9004f7080360800ddb1aa3dc819208012cd0020c0802e0804ea1001be4803c080098f002db4802a0803145018018807a0803c430059cc81a80a5e27d00000c807e01d9880038143d6800360804be5037664805e098040002a0800209010af4805c523abc00060800cb300414880400800c0b0a3c38800c0800b2d04d730801e03458400384552cc000a,
  0x10000171c95d8c08a0800cc77443cc808c0804b31001484802e08027af000f30801e08004cd34d6ac807e080055715c918800e0af4fc0046080166900c090802a080085105f6048030080f38b002ab4801408000c708007cd013bd502ca080276b008800810e10369c004c081f555000b94801a113018004c0b568000aaa210fc003a047b680050081d15900027883c6080b9390004fc800a0800e95001db8810e20b9ec004208012290082c880140e0330001e08005e700e20480123640f0002208006cd0531b4801e2e2c90001e224acc00065374f80078080ce93003b5880e0080144506276882c4080047f73b950803c0801c1311e4c8800a0800a13012f84800c0826b75000174803c08200dd0004d4804e0817711002328809608050a1000ce4802a080051701da1880b00800a490089988036070d9c0028c929c4002608016e115a310800408001b700ba78806c4beaf00026029c5c01b062954c013e,
  0x80d0130001388086977dac029e1ef90001e6864564013808074a7004074805008025190045748052a9ab80004426d6080022110ed4004208000e302dc3080620804fd90019c480a20800cf10036888076113f1c01620d43b8002008024fb000928802408e990002208109db00053480080ec2240042080023b01067880d208009f701ce74802a081d4ef00136080048d60d8001808012b502761880c8080022d00a6e88006082132b0013e48042080046308acc8800c0821b81000070800688c3fc002ecd7bf8002c1c595000845811280228081cfb500077880ba0259ac0022080438d0061e080120800bdd27ccfc80184262dc0008d46f8c00482c1a9c0046036ae001d605f18c00040802d71000ccc807e3adcd000c20804b4900446c80be080049d00a11082ae40c9c400300804b59000b6c803c4b53540034154fa4001e,
  0x10eb3400440800dfd007c64804c081604f0000e4800e03e87000303060b000b4080dc51000578801c0877557000150801e18099c000c0800c25001be4806e08002dd0056e0828203ea8c00067105f000160800685058fd48030080011b748944800e969cf8004802865801cc080010d08c100801206a83c0012086e0f300016880f80802f5100087880dc08ba5e900009082d20ad1c400040800b7b01e2048222080002b0754e080121dcdcc000e080118d260060801c445f98000c08001a5080025f00a7710008874d8000462af6fc024e08014d5001bf8800c089d40004e08a62d1000064804822bb9c002886b74c0098087c3c300009480c6080254f00062880460cf00c001a082b693000178800c08027530617b0800413f158000848b7380016255bf400780800dab0012b4802c122a94001810438c005808000a3025b0c810e08000c108002810d31590030,
  0x80a2bb0001c88038080283d002fa8807808016bd00f1b8805a08059e90229ac802205e5c00006080602f0233ac805408fbc630000248026080065b0112c0801c08000471722a880180801115004b18802c583a80007233301c000c081ac150000ec809008002a1a164ac801e2a9898000a372a2c0098b582a400043dd9c4002c080a4570005e48156a9b398024c5ad240011a953a1c003c10fb4400040802c93003a74800e862970002808010514bd260801808008050ce790801411bb9800a20800b9300334c80280801ae300438c80080800a3d00d48c80240800fbb0033bc804c081b9f700197480ba068d3000723eee54000ebb4470026e08036d100459c82760800c73025008803017260800140800d1f012b80800a08004d544a2348014082d41300029c80645b81bc032608011f5005710801e039cf4009a070140004a127a2c006a080013d00fdf88006,
  0x86e39900007c84aa30e1e0014a19dccc002e080035f06267080080804d41006320800c01c988000a0801d71000dbc80264e533800ee2694cc005c0802905000ac480dc298fbc0024080092300f86480843a8cfc000e0328900024142b98000408002230852608030088bc00026080393d00efec80160800b2d25bb5880140803635000b20803c08003710403888058080035900e268801208002930163a4806803de3404b006567401cc080247d00651c817c04ad1400dc080115f001884800c084294f0002f4801a6a3150001c98c658001e08078950064bc80065c889000320803463030cd4804c080013900f6cc808c1f0c84001c029c9400140cc2d400060802acd012eb08024bfe3e800720801ba7054d048064025644005469b5d400360801639031ab8805a0802a4f00351c83d2080028d0928b0847408008410341e880020d9fac0016,
  0x670d0400020817983001ab0803c0805cbf0089188028080827b0002e8807a0904539000034801e08003770800a130041d900286f8e68003606b7fc0006056af0002c08002f5080032b020669000c0a88e000640801c5510114880020f1294003009e3a400224bd83000440804bbf034bf8804e08164170028b48180085702300004c816204c418005e027aa404680a3a3402460810e070014d080080800b996c7fa080482cca70004602e7dc001a08010f1005cb0804608012fd00a1648024040d4c004e4ad7e0003e083f6490001e48030080010f0ad024802e08009050019f88024688fe0003208016cf0b7f8c80280800805002acc8032080080f03bdb8805ac2bd6c0028be15ec017a0638100026080065b00832c80ae44f288000a076a9400620815d93002690801e0803c7100b114804208227690002b0805a01a17400d20800a6301b60880fa080033d02ca548128,
  0x804ad50386348008080800f00085c80120824d6d000220800c080020b037d98802a080329900151c81420804b31000930828a043dd4007e08008530111208052063504001440ee7400ca08039af003900803c08009c754f288804e0801e2b03ff6c8030995afc005a0800a491c94b884820803ad50266a4801c08035e700c2dc800c15bb2c00124a4ae0009e08002a51934e4801e080590302b318803cbf59f0004e0826ac000a080002b1389c080c273340c004e082af130000a08016084f4c9000324803c79f5e400a20804b1f02101880187ed2a800020213f40052370da0018608001cf072864816e0898dc50000a88014080527300ee90805a6bd7dc00a60cc3900008080013d01d0c0808409dac800580c2748006e0f7e5c00241b94f400fc0800c5f001e6481d40811c770034cc80b8080003509941482d608004fd0d0038800275295c00221510e00006,
  0x843763000444800c050a3c00c60800f7f21ad288002c05c24001e08016d902a418802a1cf6e400840800aa9001fe48114096b2e9000014832208032f300204081100802ff501e3a0837e0f4fe4003c02e384005403e27c00100800c110ecc9480180aa75e500000c802a08003df03726080362a1f2c0036080630d0002b880080801933007cd8800c068620001c08001d308001f3010609002a01d214000c02d93c00540232a400180801a3f00d6d48024c5bbe40156a67d90008c0800f4d5de918808408fbb87000010806a0f141c0156572010008c08c47d7000028804809c2ff1000008800a080034703423c8066058758001408019c70741e0802208002ef0177fc8036156390009608024170073a480c6080014b7f7e9880a40800dcd54043081680e8fa00234ceb3a8000a08565c003e0800b2900683880280801b65010518801493e450002808001a51040a08066,
  0x802ce3000504839058158c052e0800d0102d87080480ec0a00012100001d16902c803016728c001e0800e57002ca08020765160002a084c7db0002b48048080163d00d16c800a0801079001908801a2e8cf400461eeda8002c04a1b0003c080112705c3688022087b19d00014480a208009430d8bd0801404daf800360631fc004e01a960001e08009fd002eac803c081eb39000094804e0800e8f3a3270804e0434e400220803995074550802a0804adb00321c808c0802069001f8480640d44e4003c080ece9001a4c80aa04f390003640dad4014208006f1005dc08014a71cc806940802af10030f08008080169700ae2080520939c4f0000248090080f06700084c800208015410016588070096b880030771e8800020345640006325cd8001e080035900464c800608001a5012e0080b40802b6d054b0880580852d800140244c0000c0a3f58005e,
  0x80da0f0002a8819e080037704df5c833a0801ec1004038804401bdc0002808008bdcf1d108114093d68f0000188072080263f053dfc8204dd111400d808002cf0e379c80a20801163001c0880083744e8002802cf8800260c5a3400160800347078a50800c080b2a90096a880a2070be40056053548008401d08000127ad1f4001207c748000408005f3017550801a0822e5b00088c804208005294e3db8802808001b11b1518802608027c500120484d408b82050000ac82400804553000e6c80b408174bb000194803a10594800080800cbb002dc880220806ae10073ec805a08083b100e9d08014080004f080006d9f0b99000632ed4400180804261006d94803004e8bc000a712788000c0c2d6000cc09ab18000c080006b4d3eb080300ab1500048080006d0371408002080980b00522480a00800065046cd480300803b21003534805c9c889c000c0804505000f7c800a08411970000a880c6,
  0x80137b1ceca082280827f2b00019080160800dc900462c806c08532c00180fed5400120832fcb0000a880260802e2500fd0c8012081016b000ce8809a080055100303c8038083bca50001dc80047c6284003e08014e7001de0805e0b2c2c001a0804919000350806a08000350534e481a6080b2b70007708030080021d0c55d0807c959da8001404955000220a187a300000c80421f4148004e0801087001524803c083d1570000e48002546bb0004c0839827000438808615a6b4011e080068500fe1083600805e9f006cf080380801d41032960805808006b90a68f0800c01f33800e002f938024008003290be2f8801c080947b000360800c3b6c58004408f2c000720800755c1568c80126e49e8009a45d644001208021fb00fc608050155740000a0f108c000204c138001808116770013788022036c9c001a0803be301ac00800c080c641004ee88034080130d0613808044,
  0x4a17c000608004c12182e880700824bf50001388092082d28900020c801608011d100340880aaa5a76c0034080013912684c80061311000018080119b0aad3080068c8bb4000c46619400da0b3a580034080037169eb5080360804a1d00084c81ca0810e1f001490809c3bb9480018cf813800b44d4340043802d61001ea35526c0006080097104767080360230ac0042080121d40d28080029d0954001e80b9c0003408000df0800167130ab90078d352b8003001a928006869cd58009a08c1fc0002464380001c0c3e58006e2b6c6c0010dcb834006805b02400040f7d1c006c695514001e0668a000303b610001e63dc6d402302c971c003c080038b03b5cc8022184f680002909ee4001c05a024001e04de200002c8eb8c0030ca69cc02ee,
  0x8018df002024812408b7df300003c83c808001eb1d9744802a217ff00016a35c54002a0fd7d0001208016cf00255c80320ab3f57000008805207260c0012080201100174080a2086adbd000054804217a4f8001e1f127400200b9412d0000048048141b3c01a408005510ce90c806c8e0ce4028008004d502d5ac801e0800a6f0075f0803e9648ec002408009430049ac804e079f10002408004fd1b44f8808223dd5c001a08005990129d0800a080199301abbc803220f4b80040080006502d918800e08000b5080038f022805003406b79c01d6291aa8031618b514003c08000ad565b6c8036080019108004bd0172990006a44f0c000c01ca1c00500806e150004ac803c05e3b40010089f04002c06a4fc0082136a4000500801613000ce08052084424500053480540284dc000e0800f250c6bc880a608006650287c4800c080f8b30032dc80666f7ab80002,
  0x6501800521aa624008c0cb6a40010898d9400180800c0b01b024801410b4c400f60800c89001df880de02b444014208050b700d7b8808c08027d100b2d08028080267b00480080260823b7900058c800a4a95200054080443f004098806e186b8c001e0800407020fe08010352140004e080028708002bd0065c5005a08013430ff990800c08008530952688012023ebc008607f538008208009230047c4804e080014b1f64b880de08012470070d480a80800c1101bb3483c0080363b0034bc80ae26e1a0000808358fd000110804e080018d04435480760c83b8002a02718c008a4a9220000e28744c001208002092f9ae0800c258bc8004e24c14c001c0801bd912804c802c0807d4d000284806c255b5c028e577ec8009027c1b8001603e634003605ab70005608005f300409c81cc0803e8106023480020800d79002ab880a6080040f0074948050,
  0x5a96b001f60834cc006808001f794e01480340800aa9007314800e01d17000405177d003c209310c0058080279d000b94800670683000360800ac10072cc80380800bdd00c07c8042080138b00145080180866713000160801e080491f0008cc801e04581800e403bd200082d17fb401d4119a54007a0800971004a8080281555500020021970001e1b8314001c0a895400082b4b840082100000d9729a88102080321d00699c815608000832ce818801808006bb226308801408084e300c1a080300892a19000100802a212f5c00060800da3008f20801635b7dc00744cde6c000608018b910c88080b44106f801f0a7140801d4080014b28f89080380802e2d001e20803a041e2c0056cabd000142080169f085854809008c73c0024080020900b9dc800c0803fcd016af4805c089a1400d8127ba4007808b75ad00001482ee,
  0x800e87167ee480227089a800560430dc0072080332b0014f8803440dc10001214897400d404757c00480c60e11000004843e0801d89001688803c0c9e600016080519702907c805408001fd0322d48014080043f00359c801c0800b990046ec8024069b3400a2cc70e000120800a9931fc44803e0801c3d0d1240801c08032b3001b1880185ac25800f00dabc80212bb8b3c0058080048b01d5ec803c08003f1007c7480440800355004f3c80403d821c0012081fccd000780805c08d4a47000068803408011a50a4d60805005ad40006a11d1a400ae080ec6f0007b081220800cc7009bcc8040080329f035334821808000f1080019101e9d501bc08022e500113c80401a501400920803835001280802a0816baf000b54814e89e05000804068b0002a0b21bc002808002c5073b6cc030080003d04395c807a18d928015a080410b005604800808000e565641480045eef3c006e,
  0x8036af002574802c0808c89008774807c0808dad002d54806c08006f100279c82c40cc05400203443ec00760c88f800321915dc003402592c000e0806d7f000520801808022b709d91080cc080c18b0061d8805808013ff0151f88002081acad00031c80a20354a0000606dd6c00360801ad70068c880720800761a0222c80900298f400280800a970091ec81d42af95401620803d850005e8802c084a21b0000d0802a40accc006c080d8910012a4806408003a1003f54804a080026b111dd8804e0802a9d021584800c08cfd4006608035bd01d6f88030b7e228000a3d64940032055430006c080046902e3d880121378ac0118080a693000a74817618c93802ce080020b030e1c80860801e25001a508018080005908000e50375810010311760005008034ff0310c0803a080033d03caec802a0b2c98001487883000580816bf10001208020080a7b9001b2080223153540038,
  0x811041001e2882ee20669c0046080438b00825080680898f65000080804005d600003808028130047f0802808003010dfec0800646b9b4004e3918d800ae080017503365480c625daf000121613c400182ecbb4003008000df08001cd0124450050080094f0085fc8108080210d0289b481200800509005044801c07038c00360c9e58002c0819937000f7080040a3e180042111294003c080017b01b89480241e7194002609039800760835a8b00012c800c0829c2900048c801a08001af0845c08004187728004e03152401561da7500110031f70036a4d5b3c0104091d2c0036249688001c06a59000142dc698000c0802fe7002ed0803408006790028f8800612ba9c003c098db4000e1a1fe802ce0796740012080191b077f88802004d0c8003a08004e10603248012049ef000020243740004,
  0x80c28f000688807e0e8d9c005a01f4f8001c08000ef03d980801208019db01d4fc800c01ab8c00ba080017f08002cf014c7100ae299874001e5a4ea8006e44f0b400300aee84005e122c40001a22a9fc00160800ce347cb208042080e3c50062c4803e0826a010000a0843201af5c0040d9c014048c0819c1f000414801a08020ff005450802207d54400120ed198004ac3d414000a081bd1b000120800e0bf4385000004800c047a2c002201f2d8004201af04000e080aa47000ec8802409ac40000a080010d0e26bc80120ab7c8000208011394c9a1480783dce9400780800a572933448096080494500e038801c08000670800097516fc1003c0800ffb00f588806e1a10d400360800d2d561b0080100802acd00ff60803c0b46a8002008054b301b4188004d8cc6000ec02fcd800160802eeb0172bc8020550594004204b98802d0,
  0x8018430ae8fc801eab3688012c19e070008a0800ddb1b754c805208012b504d118800c081116d003cc0806202693c004603f810017c0803551000b9882be05c3e403641b11f4000c080026500b0dc802c0802fab00577c8004080011b00ffcc804208004ff1536d8800c08006830041a0803c080ba6100a398807ab7ca9c00ac08009f7461124815e08000e31627a0801e08c404002408011d10047a4800a08009fd013b78805015bdc80022080041b03ce6480061d9e08001e0955ec000e080017f02344080180432d000240803eef00330880780803577006b4880360f817c000c076fac000a080013d131dc08018544f5000240778f8002065f58800761f6b84007208009852f2ae8813408047e1024910813c4d9e68033008000e91d0c8880bc0800d1304048080160805c870134dc80540d994400a408002950962b4802808004c7022bfc803e08235f90008688018,
  0x80006b08001010b076d025402d5b4001808cb1ad00007c80a0081e5b1000fe482d624e370004408030bf04fb58802e03567c000e02f690003c08098150004b8803408020770d02f0802a08001d301ec548002080042dc9c388801c0801c2b007d408062080016702842480941ff9d400600889fb900009c8032095bcad0000108006068dbc001608032cf01def8807801afe8000201d94400360800f5b16cdd880540c9f5000640801c810011b88042a3bc6c004a98c2d000606d4ad000d608635a7000024800214d820005a0cc374005413c15c0054080223906afb4809402358c00a4080082300e39c858c08001b101bfcc80ae0800463009a98805c0800c8900208081540801acf1a0fb8803004d2f8000c03f2a0004a11ec04007e453df0001808001fd0105a0805a1416d4004c0d2c6c003ccfe7fc002a08011a700e778801e0dbfe40014,
  0x8017090038f88058080001f081fd8800c08000d342c600800208f265d00003480b40804b0d00502c8028080008b0237248014267a5400060b0db000640814a950023288036080244108115c8026080006d080051b052751006c080015d00e99880121f8814005e2ce3380050080d7b30001288012080093500538480280204cc002c2b388c0036080006108001b103a301000a34a3f40084043b0c0026086abfb000088821c036aa002b80800c83001df082ce024a8c003c10a10c00420807a8004a7a4d6c0034081e86500014480620804fd9009118801c080031d004920804e080f485000444801a08001916672b0801c080340f00208881880800aa90464a8800408013c3000e40802c086197b000068801608012df008f4c805a080023307b8e880080a832710000088016080156500ceac800808a997b0000c48076080ec7b0004b0800e73474c0022051930002008073210009b080645c9568023c08009fd009b90817e,
  0xcf9f000421aaa14000608000f1031ce080180800e5713479080080acba0009607a974002408009f500ac848072080095f00501883ca1036bc0066080134f001218800638ba94002a1caaa80048186eb8000e0806d3900127c82aa0800c6101bbe88198080043f77a4088126a2af74002408002411aa2dc80420800ec3222240800e0802fc305ccd480540ce5cb300000480660d3910000a07229400aa080229d000778800a082a7c30002f48018080a0e50002c48032525fa00054954418006c0622a00064080013d0969d8806e08022a30019b4803c0801ee301488480403beddc00f0044ed4006008001396ff6e4802c0801a2d001b74801809402400662d84d0001ca191780068aedbf80042083364300037c80340618b400322eec5802ca70481c04781c8fb4000c1483a4005a080e73d002058810e0ae3e40002,
  0x80ad81001f44803208a3f8040e080037701996480c04026740004148adc002a0800025080006743d461000c078318002a0801b5500df2c80440808f1d00030480c41d73cc00d4026f0c00480801e25009e448052080b165000318806008007791418888032027f74000c08008bd047c3c8028080006d06cf54800608000953d53908036d28964000c0807cd5000e3480720802cdb02c5f8808c6d825000465c4f9c009c44931c0008082d5d5000b44800a0800d8704c27881040800199103f4080704aa96000ae080f4af000f9c803c08003f1db60e4801408cd61900005c80ba8fe1f002e00805dd30069f0826608b3345000044801008149cf00012c807a0828c6d000850813e08001e7017aac82142bd1b4003e0800e4b076870801e02297c0024054344002a08068090130a88058080159b0bd0d88012471e9400180acda3900000c80de0820cd70000a8801a95063c000403df740036,
  0xa0bd0f00000c80600800a1305b46480c80b1cc4003408000ad0800101157cd5004ecca3f800a40819489000170802e8458140012081b10001edcb12c002c5f5d6c0010126b040068080bc8f00634480060800b2d609f4081244c2d6800ea6ad61c0542030f20001242209c01fe168e00000401d3e800560b22ac00660800493073280803408000e90800359055189002608a537d000064803012158c00520805e57000528801204b63c0078080531d0008dc800c5f0c94003608510e900003080120804e7900135c807a080038b0e2118803a080362300156c80840801aff034524802601d2d0007008003ad914850801808006110789c0800608b8897000024803215721000a80e4f80000a04bb6400062027a000540e80980074080020b0800269023111001008002f9024cf0808a469764014c080511700b3e4819e18cf58008292c61c0024,
  0x8009a9047088800c08000fb02e4a0804e08025190f5a54800e082d5bd000088801e275be40046080118137f86081100800fd30014c0807c0800829032ce882003361e800460851c7d00003c819e0805dc70064808224050a6800103841f80050085a09700012880660800d1f00f4c48012580748003c2b3150001e08118610002ec8186d007d80010031878001ad56b3c00160801369001d58801a0562b400341c4364000e9bc47000a00804ded00a5308030080006108faf080ba0dd184018073860c021e083e491000040840c0802e1904bf7881d008009eb092758801e02997400820870480008080ed59003f588006074704004c080023915923480968c4dc8002c0b18b00018080727f0044e080105025c0001a08114c100083c80040911c4300005480140807e6100130c8066376bd00046784fec000201a300001c163de800ae,
  0x80a76f0053d4801c08011c518704480063e3ef800060801bd9000dd480446dc114002e08007cd5d1b18813a2ba7040100080060d03ad4c832608000f1011a08801642d11c0042082b7510000a8803ed6a27c003616cc100030d936700214083e8a30000d880b0ad13f80018080356f014c488004080008952ecf08096080035541c124800c08001cd0e15dc800c0682d40002087388b000170805808002e717aea0800208003e503ccdc80060800e5900131080a203be1c008808001af013df481ecbaa02c02c6080802301457880ca09e94c00c0080013d00c144804a0d9a90000a080c9b500024c805a080ca93004d2880680800c89001598800608010f1000f5c807e53cad000240801a2f0da818803a3e4f24018002573400f608001914ae308805044fcd800421346b40082080120d0079808014080090507b48880900803e65008078802801a1d800504244480028,
  0x864081000030807e08200f5000fb480540806e89000f0c81e608000250efc4080f808007ed0198d0845608046c700066480b40fd8640060080067f00551c801008014b70e4f84800e080b4bf0021408064080609d01fc38805608000df01e2bc80460800067080058104c2c1000c08004a302cb98808c02c5f0000a15f684006e6d7920003a08008f902cde4800c0ea59400d2080138b004e908020027130005403c718000463f300001e080254303b604805a01a97000a808005d502814080f202f7f400a2080aa4d00540885da8a477c000608208210004c8802408015430077d08038cccd60005a080013902ed9c801e183c1000520800fd3051f3c805603a7e00022083765700006c803008003290b3ed48080080009704859cc0d8080045d03706c8022080050902c0e8802c08003b9019f7080700801997002af080780a2a20001e080010d131034804a08019b1005ab080ca1d62bc00080543040048,
  0x8019fd000d7480c20802dd3000748807008033a3008ef880d20627b4009008000e908004b102229d006008006fd02b944802c080d7fb005a7c8078bc8ed4012608042530016a080700800ad91cdf40810408411af0001b880b808776800ce45fc7c00e40c2f995000004801611b9f80050059038000a0805d1900102c803e6a6b380070dd63580090371688000e082eebb0002b4802eb59350001808002e31fc0e0800c05d648015c08002f500b1f080c8086300017e34779c022ab1775002501c5cf0000808071f5009500800c080015d08001eb028d9901d808009eb162438809e036a9c0018080b9ad004c248006021d4000220e145c0006179fd0003008289cf000750804a0804e8b00c6a4804e201ca0003a08281d5000174800202b3b8002819ab6800027b85b4003409f684002662f9e00010080c45500024080740802629007e088154,
  0x175188000c080051b00db0080240802027002fb8801825162800a2080d7b10051b4806008061e10003fc800e1fa0080058409a58004804dec8003214bdfc00460617580006080217d07d8d480080804dcf0004dc80220800e570024788006b4e97c007809413400c0080018d015d74801404822400823824d000480800685004f2080c867ae7001004edc5000c8080019900aa808010080166f0047a081d00802737007fc08054100004fa42148851c081b13d0000a080220813a8100054c804e08003d10800427011701004e0837f250001a480180820b9700036c801e080222b00a7288038080d17d00020880220807a230063cc80260933b800060e278c003601c280000a02355c007a0cab38002e0824ed500083480800802309000fac80160800af17c87b08284179728009c0801091181a50805802f7000078c10dd0003c08698990000a8803c080ba170007208042,
  0x8047e100271880500809581007c18802a0801073072b8c801c080c6cd00042c80020b19b8002208009851bcd1480ea050fd00066080150b27a59c800e02571800240823d71000320801c08261f700019880060800e7d002b8c801e286320001e08000ad0286bc80260d1a08004c83dfc00002080109d033a7c81180800c2f00d23c8158080187d02d784805a1150d80036080305b00973c801610000612c4b10801e06cf0c00200801021000e6c813c1a8d7c01460802273009a7080fa0c87fc00240802867000a148066080055149f4e880501595980034080028728980080da080143b003c4c809601a8a0010e08016db0053cc806a279bd000600b39d000120637740024042a14003e2654a800280800cfb313ff8806e0a1af40078083300b0000648276080189d01888081bc139e88000611856400ac48ca14006008000fb0bfcf48042084b81d0001208024,
  0x3e4a54003401d70c006208017bf25756080580800107080012501959101560a574403f02fbbe400365ff4a800061aea1c0002080004724d268800c37b4d0002434a6a800b4099be11000020800c08002e71e0a28807008008a525e408802001fbe8001808512b300026880544669700012083f1a500053c80160815ed1000480808a2c60dc00c0b0e76404bc0800f5300140480f0080d0cd0039848008d4bd84000a080006d082e3080060802089005784802c08076df000e8c802aba1108001804bdb8002408005570877c0802201eb4c003808010af001c248078083de6100020c80360986d85000010800c08015bb17aea8800c0800de501940080d208016e509640480a80251fc02f80805125011db48002a5b648007e0801237010f648016080063d2bde50802a1e27b401d4ace84c006226b13000a2080080f0062d4827608000c1064f008016cd6d64007e,
  0x12ae540012080336703d2f08030080003508000ad54afb1000c081313b0001f8813408002572589b081f6080015b13fd7c81e008524ad0002c480200800b571aa8d480060b6cd80030b20b98004c082ea7100006080b0082956700014080306306e00066081272500350c800c0800b47130e7c801c13b38400080801337006e5480ba1baf40036c41aed800640803fad008ca080360800977001dac801e873ca8002408000b3080010d042db1006c08024d9012a088024c8a63000780800acf009d2080540802c81055f08805c05a8c0002a0801b4f10e74c800a0ae2e80024de1a1000140818dc9001b2880480819b2300066880220811339002ed4801808021f10060b4806e936fb800100801ce10119e8803c08002a500c09080680800f4701a1a08010a87200001401a4980010048be8002c0802b31001420807201a2f4014203b268025a08074b700049480d0109794002c08002bd005f6c8060,
  0xb34c400240993c0300001c8036080138b0412a0818c080085d05fd5882ac0801613001570807208039e5001834801008c5d970000248014081f33f0017e4805e084a38000c08016ed0102308014080ab890010a8805e080121d0028bc835c0cae05b0000048054080c4370071b4801c0800b51381e04804e0800b475cecc8805a02222400069cee98000604626c0062080028d01ad98809c6ff0d000d6080109d06fb648018082bc570003e48002080040708006f1004131002e0806781010cd4801e52a50800620db01402d008001a3081f0480b406643c00342d111c00201e8c74007617af480020027388002e083bd4002a082aaa9000ac8801ebb155c001e080202d004830805008001610475908034052f38005002ea3802b80800bc3003848816208571d500004c813e2f30c800a008002f50127c8801e115134000c0804a030008c48014132bec0010080044f105aec8024,
  0x813e0100013880ba05bee40014087ebc002408000ef01012c801208000c70c4930808a080fe5f00015480b457182c001e0801b250011f8804008018a7000eb880500809e5f0008c88082100007133e45480da0476c000340fc138002c4800002c10f42c0f407468801640c857000d6080220300207c80c60800013109de880f00800083045678803031252800020804e5300a3fc8012c02750001e0cb4ac00540f87ec0030ba0dc4003c26dc34005202c670001e0800ce3001164807a080164523a0e0801e2443e40046080dd23000c188078090860b00001883f6081e2f500026480022a6778002a0802ac50013cc80ca8b467000ea0802b130726e481b0085f4d10001a482960884721000130807008003f1202b3080060b8f74002605cc68000a441a2c001a10927000180800a6703f28080540801de101ab488010084317b000048800c0802c0f0009608026,
  0x9072c0020c0800eed001d48803c080035b08009d9004911021008053810004908084080163d003e1880d06b1c1800020844ac003a0a47f0002408010fd024288806608002770259a480200800bc34a0fe4801608001753b7cf081264929b400aa5391b00010086d7a500003081040968f8004008103210033a8819e08013372e72ec804208000c5021b28802a01c76400500a0dd400181d7b9c001801e14c00720a123000d8082f95f00010083a2dddafc001008002a5067d4c807208022090010c8807402f750000401bd68003e080178d000f8c80b408054610002bc803621870800b4083c85d00067080120882bc100001c802843f7640012037488019479bb9001fc2ef368008408157b700225080240826a79000f78807238cc4c00380800df300b93c81182e458c04320747600060595ce0002c0822f87000608803c08045bb002390801c,
  0x42fe7c05b408004d50f296c8042089d8710000a0803c080dd1500629880161dd324003837cc0c0006221800015a08030ef00c2c4800c080042518927c8030080f9a30012848008082c10b00032c807e0800b9b05a3f8801208664ab0001e481687d13dc007635fd18005c080073705dfb080125b552c001c0800047080015b0c8cdd002a080540d000780803236778401026d362800a01bccd801e640179c004447ba8400060811a3b002fd880060b84ecf000004807ec8c3f000040800b3f0f3ca881080801bbf17f1188014624a1000820800fd1045564805a0802077004f9881b2d2b00c01743054d4007c9009e400020800f4f1065d080483dc3a0001c08006df00e088806608000c50644f4803ec2c320001008002b303480080500816169001ae0803008006d301150080160800469091cbc801e0a0cf800442580b0006a1b13440032024418004c,
  0x806bdb003b94802c080013900e4ec800a03dde8001424542000d2504104001c081439f0007bc800e0806a07002f98802808147b3002d488012080470504629c801a9a45400072080141b00246481de023be000260809a61005ac4801018a41c008a0800065080015b188fa1004251a67400020807d5300287880040802875008af080241c18f80032080028102bd2c84da01be50001c0800e091dd468803601a79c001a0806409002198810e080085301302480941e0e0400180a3177300000c8042080156b001320801a0800cbb00533c8058083515f0003e480981057c4002e0800bb9003750801204128c001e08163f10001b0800208018df001acc805e1d0c10003c2efc680026080993d000cf48042083a5b30001a88046099deeb00000c80500509bc009a104ec80048085493d000108801a15a5f4007013e74400420820add000180800204a3440064080b2d30048e48054,
  0xa296550000088016080052700b07c813408162070003a480280826b990006b48344029b640004bcafb4003808019c704e874801e081381d0001d88010100001fa31268809e080107300a3cc80348d64a405040800443aac6f4801e0801ad7013500808a03420c005008007d3105dcc808e080d5770001508006081002d00012c803201e14000182a3bb0002408edc8006c0800283032030800c0efd58000c08000b501ce408064cf31f800d80298f8002c0805bf101db30802a156a4c00c408004cd088a7c802002822c0042080ec0b002630805a27fea4006608357a1000050805e080012513058480863a18780028080679100058880560806d25001bd48004111b1c002c08001bb01c02480de0801cf90028108382089d6c01102784ec00060800101098e40800a08070c700092480664634a0003e035d4c000408088cf00320480a408022e100a39480f008042f100078482e0,
  0xa395c002603a5700012080035538bfcc802801e54c004204cb48002608000e502316480160dc020003c080188f00991880b01b46580058081a08d0000d8803214ad7c0022080010704ec30801a0ade9c008232fb98003e080160f001b44804e0f48e001f608000c7243c5483aa0800329060ee0838a083eaf500005c80a8081470700145c801601e7b0000608003554019c480120806947000ba080240810e4d0030d8803040c63800120bcd54004e035b0800180800427011e388096080197908907c801a0b361800421c0de4001e0804c01000da8807c081b1f300015080020822b2b0001048012080e423000aa8804c0c35d0001a08040450005b484741c2244014e081dcab0000a880389ee378002208006bb110004800e08000fb1405d88022080006d03f06c80020800907004360801016f0800018126210009c080013301588880300850f800c8,
  0x710bc000c08a7539000044807c01f56c005002d23c002a027f88001808022e500120880540a871003c00807133005f3080340412f800f295e8740024080dd9b0006d4800c0800dd500599c80ac0b079c000806232c0066086a127000110807601e12c001205ed40002008006831e050080220804121001a1c801e791880000656a5040048149a3c00200d7264000a10000676cf9f08078080187d00fea080ce080008308002590443cd005e02b0c800420801c55061d64800c0803a0300efdc80260d80e00004082deff0000a8800608b144b0000b4801408003474fb94c8004080042732583c8054080011b08005b3012a8d001e08019330fc9a8809c01e90000240800053036588842e1a3e3401b00802dd302a7b48174080b75500208c80100801ea100120c8084044acc01100d297c0022080872b00bd18800c22a79000080954a0001608004a300dc14800c,
  0x805b4b0016288076372954017c08012310e03e481ea798d8001e201ed94006a081895f0001088024081d4010006608024080017b08005090137b9000e08001af0d31d4805e0804ee9009a808032975154000c200c74007808052e500049c800a0800d3f0d7a008014080811d00075880360323b400c408014710039e4802c12383c00220bd22800143366e0003c0804ecd002c68809a08000710b9d24819a08000c5085e4080060805fe3000ac480880815f0b0001748068080094d0211cc81c8022d9c01da0805fa10017908196080406101e804803808002f502ec34818a0802795033a208054291d38001401fb700006080293f0014a480b20310e000263b28ec00181d8bf4002e089c2b7000078801ecb1894000c3d8324001294b51000180800de70a78e0802408000b501966880ae0800af30027fc80422ddea80020c8114800ee08002410447b4820a08001cd00e3b8815e,
  0x4a7a8024808066d100597880880800cfb00ffa8803e10000474e6de4805808039cd001434800e0825cf7000200801605217c001e95f928001e1e57540036080aa35009b10804a0802ecd0024c4809641f09004cc208a280014a71110000a0800083060e64802c08cc16f00004c803c02779c004201cb38005840bfa80024080003508001fd0b72d1000e089a7c0046080341b0005e8802a01da24011008036cd00c11c833408006174a99dc80e6092e4a1000040802e0801ee3000e648032080016f4c5d008054d15fe8001c0800095198660801e0815ddb0000b48012101c400020080006105ac8080120800b990022b4801803cc0400709d36d400681f579c004c08060790016d4801a082fd97000050803a5a0c3c0104026c6c025008005996c9f6c8078080008914cb5c801811e6ec001a4d6d40001e0357dc003001daac0022073f200014,
  0x25304002a0451a000f40800359036af8802c0800d2d00c2208028048e700084080055d0036d880620f200c005a0804e85000c50803605416c000c08063b3004ef480780bf624003c08002ab010a8480720412c00054080a457007a78806a0277d400b40800de50085bc80ce0800c9500bec0805408c43930000388010080023b006588801e08022db00b79c802403636c0012080010105d5d0807808098b900b6a081d0080005304cc408030ad76e0002a02a15400f608022310064608250b0748001ee2500640028427c740018080024b080032b0071dd004a0eb43000060800199048a7c801820539c0016080026b05e4b88054080132d06ee80801808001af06d23080480a2540003634485c025a08aca000cc080f1a50038d8801008017e903d8d8801208007db6afefc8050083db130000bc800c16cc0400ca0859c530001c8804e05292c0176080045d9ef6f08004,
  0x1b23d0000c08003a90ebf388012100000d5efefc800208093b3000e3080462a075c001a08002ef008d50800c08e1383000028801250d4340028a07c34000e0d020801b6020c24005a080046301218880480804db3035b2881180c22f8004802f9e8012c18bac000a80e86b003aaba8a4c004608572050002d0809608002092458ec806608011830186a88092,
]

theorem S0 : RSFrame.seg 52999799000000 52999799997724 0x410410414514510515515115554515555514514555515555555555155555455555545545545545155555555511555545555155155545554555555555555555555155115555555515554555515555555555515555555555555555545155555555555555555155555155555555555555545155555555555555554555555555555545554555555555555515555555555555555555555545555555555555555545545555555555555555555555555555515555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999798991808 0x0 D0 7568 = true := by decide +kernel

theorem F : RSFrame.finOK 52999799000000 52999800000000 52999799997724 0x410410414514510515515115554515555514514555515555555555155555455555545545545545155555555511555545555155155545554555555555555555555155115555555515554555515555555555515555555555555555545155555555555555555155555155555555555555545155555555555555554555555555555545554555555555555515555555555555555555555545555555555555555545545555555555555555555555555555515555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999799 * 1000000 ≤ n → n < 52999800 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999799000000 52999798991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999799 <= b) (hhi : b < 52999800) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999799 52999800 RSData.cov b hb hlo hhi
