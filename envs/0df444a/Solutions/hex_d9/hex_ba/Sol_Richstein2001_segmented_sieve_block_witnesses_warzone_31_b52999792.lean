-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999792
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:57:10.114849+00:00
-- url     : https://prove2.me/submissions/7989a828-bf7f-468b-aa66-29f3964e092b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999792. Every even n in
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
  0x1b9e801de080038b043734809e1b409000ee08028970a9284801437430c00e80800347633bac80360800ffd09d5f080780801db7019a40810a511e2c0090147a0401260814fe700214080d60f36fc000208037d503781080060801ebb03f3a4800408014b701ca4c80240c2fc4005c3b6054029e7415400282151f2c000e08a605b0000e0804808001a535147080280800065249b408030080166d1f67a0800e01b074004631df2800b0080263b07b0f8800c330f4000fc08170350008c881f007c098012e080821f00616c800401d2d4002c37b2440016112380005a080015d04877480141387c4001e0801d1b010928800c18c9b0000a2beb64002408006ad036534807e01c6c8007e0800bcb00189c80440761a4000c56a20c0012095878004c548820003c1ce5b800080dbc8800fc86e8a01614,
  0x8002a14a661c803208021f505b6c08214064a58004e0e8ca4028208016931d18b8831e08c674500009c82d00810bd7001b54808c3ec7440028080007108003b903d41d00020786d000180800449509e0080100800a31003720804a306df4000a080041906b958801a0805dd7000e2c80220b9c4000380a0f100022080033700833480320842ded0003c8802a431ee40046080098f49bee88014021f200054241b080082081b0770010bc806e0802e2d0b366880067eac840016074460003e080189d00157480180730e400280eabc4000e0805453000ae88048031dc800460804973021b1c80560801327069500803a0dd304002a216ee8000c0802573004f2080620800e9b0074cc80ee0d8d8001460287ec024c4529e400a6080b46b0048908092061ce4005e0801e2f13eff0801408008db01fd188010080e98004458346000e208001b10800233095ba5001a,
  0x389ecc00520802bf9016ff8802008049e7009338805a08565e700002c80160802011020ef8805a08076db000d8c806c2edafc010e080064d0057908330a1ebf000ce08003a1013424800a01bd20001a08147310003d480a80801609162ff4805e3cb460034ebe9464000c08108050001a4804406a21c003c04016c002e080046900add0803608011c302fb2c80601e7af4001a08002b3096410805a9079dc000cb9363c00060809c2b000b388066080018d09dbd4805a08002813cdef88040080296500352880e6b1827c00c41247c4018e080118100812881600985f802f60a9c6c0060080059f3da564800a084408003c276e70003801cfc000fa08136430004748032080298f0030e8803403618000ec08055d9003838807e08041f901d864800a090a5b5000048808c7f7780003a0842047000144801208002dd005b68807247ed1c001a6f10300016,
  0x1b05c007e086b9e90000e0804618000112a7674803e080071f00e858800403c3f000326aee2c004003a1ac001404420c026e080020b15f88881b60869c8b0000fc82840800419005b1c80ac0803a4b00420c813a0801517030f28816e08002d70226c4801c5fc6c4001408187ab0000f4800c066c1c000a082411f000240801a0801c09004b648022080024b745368801809000fd000018802a0ab9b4008a084c417000030800e0a6e1c00120824b000460813ceb0001a4803001dd24007a0800c2f413890800c63d618008e33e88c001a080163d010798849c080006108000673f75f10450054750000e0800a930e5d2c800a304ce0006e08012b5001204801e09ff7e9000008802a7d8bc400360556e8001e08064db002a3480040800c5f001a4c8036080047f04642880840234f0004a0a4a2c000a7a2e1800380814ab3001ef880600832731000208800c3eb2e00042,
  0x26acc008c080efdb0004ac809465bfa40026947aa0022808180410015b08198055960046e080621700040c80903482a400883e05a40030080669b00c2dc80781993140030258e4c0020c9aa0c0030080020b077f74805207dd60008408009490037f8804e08734c50000548044027934002808007cf164a54803e796118001c081b4730011d0800c08002330aca288056082d0f70006148016080626500708080301af0a0001e01a154000208012530019a080460801727018f9c805013cedc00de1c4e880118ad920803840800abd6657c084e008003d111ee0080180828f0001a080041b0f8624801e2ac560001e02d334002252f920001208190bb0002f48048051ccc00181d9acc001a0800b1113c718801e025b94003cb3048c00045a6444005c5c7cf400843b6084006c3c80d4000c,
  0x270ec010e080142f1d5f88825c020f4000aa036d54001830a864004c394cec00260802a6b002c78808e0800ec332b17c802c080296f03658c80f42c5fbc006e080025f019b20800a0800cf7270d2c808c554fb4014a0822f9d0000e081960d152c002a778260003c40f5d80104080010d04eb60804e01c184002e120fd8006c0c29100024c656b8009808195790005c8807603012c010a0800cbb18b0a8816803efc8031c080181d04dc1080080826b990000808004080155f01a8c8805a08038410030b4800c0fc6e4004a05072800e20803c01000d2c818e37e45800c608aec4900008c803a22ab6800240802f45000630807e080e56700021c8032026750004836d600005a12793c015c08018ad0933dc8046081c80b000168801249cb24000c0241bc000841c8ac0022326418000c080014b08001c107a5e1005a,
  0x800b7b09ea6c80541718f400320800aed031618806a1b93fc00de080124101abf880180cb808003001c398006e0bef54032805b0a4000e080013d0264a08054b553e800a692463c00f01cbd2c0128081328f000dac82e21243d800d801bec8002408095350017c0800a08029f301a0048020086d54f00014c801219e998000c0800b470b7770801008038c906e7f0803c0817087000138802a080071f03a2b4800e08014bd006a288088029388008a0802e1f0076a480b4080478700093c8024080258d0065c480180802dd3013a0480660851cd100007881ac01cb800090078fe0015408666d1000198818c02b32002700800043079ec0819208006072f5164808a08000614f4a1880fc080085f01143080600d1f10004a08116b3001ebc803008003d10827ec800a0800fa311a97880080807baf000398801231f8d40072080215b0121d080120bb4a4001608001cd0224a08026,
  0x8388400a0080098f0117fc80180804ab1001cbc801a080007f057e80800a0c4434001809bb14002a0800821057a0880ea0445ec00320805761000490805e1e0084003608000ef00fa0880385cc9d8006420f6d000b40801fb5004a28818808000890cc9988034ba2eb0004e825fb400cc115d94002c1b9a6400060838a80004080005908001cd02feb1003e08ffd400040803ec90274ec8032028d680042050a64010202a92000347ade88000c1f90e0003c859db800a8303b58004a0902fc00e208000bf030fc08476080018d05c7bc815a08030910527a0817602effc0016080095500d2a880260800a85129e8c8042381f6800660804339019834808e08044c902b9b0800812df40000405c3b800a8c56b08005c09a8c5d000010800a080b5670002f480e633fd900004081b8ed0008b880420800c61003a2c8018,
  0x80285d0ccd5080300c1650003e080064d12bd8c80280802e5b0aaf1c83ec01e4fc01ea0800ed507534880142acb30011e096ce8300000c80c2081316f000590803c08004cf337388800601b4c40006265a2000700800af32b44008030084c6000540800259171ca8801220ac3c0038087ce1f0000c4803c0805b1901496c80520800a9309fb28806e0806f170002bc801e080422f000370800408001d37338a880740802f2700064080f008246410000a080ee08f76c02340c522c004e08002dd00ac80803c202f38010e08005090107ac8018080207d0030e4803c08004a90032ac8068080252700483480700e400c027e295708000608002091a4fbc801208089b9001378800c1a5ed0000669896c000c155e94002807311c00020803ca7001aa880a81bc7280372081bd310014a480102268fc002c56542400420800397008c78823a0800c07350624809a0800c732f1300806e,
  0x804aef025c20803001b780000c521718002c0819345001e70802e3df0ec00240808ba9001554806e08016130967d080402cd6f000c806368002fe080257301db1481b60245e800060835b43000324809c080402b03b04c80aa080005908001bb3c9881008a08028d90063d4800c080100f00157c807201f73000101e5af0001824ea600008080210d009230809608000efb926c48006081ec310017188006080e4470001fc8352082c0bd0001f880960801d710017dc805408007510023948104080052704d45c800a37b3a800022bf8040058be4e44001408085cd000374819c0801d870026ac823c08d074d00002c80e40ceaa400ae6e835800220b301c00503d50bc00420800515283e208004025b1800c834b4e8000a0800d5504aa0c801408003018ad6fc8016476b200066085d4550001d48050080933d0007fc80fa08010a3001bc08002096f2a900001c803a874938000c,
  0x84c0cc003c082fac7000114800808020fb000c5c8066080259f00dad8805e080062f07c56c802a15e7a8001e080010f0a6c5c80020cca18000693490c00160801e490d764080360253bc00121351b0000c08079670059588044080129700c790801e01d7ac009c0316fc01da026be800c40bac6000ec2faae8001c346350000c06154800148fb0300060170e30000a0304bc003c02f184003614cef800c217c54c009a08007c3035fa0812203214c001608002870077d08030241470004201ac1c004a08194570000e8801602b3d4031ed451d001e8025580005e0802b97000d2c809cbc030400681748ec0006430b70003c05ffc8007002c1d8019a01a30c0006032798005a0b5424002a08a54f3000050806408035770075a8816a20b1fc00ca,
  0x1fc20000b60800aab006244802a082ec2d000340805e0a5e9400200802417010c0c805808003d70055bc80020802987000910800409dcc800b40800d031406a0800ec30f44012408079690003848048080003508003d104b1ed008405ff04006001ca3400540803bf5013ddc80cc02a21c002c24c01c002a0806779001a08849c1f9d40005608043ed00062c80404ce7d40018022a64002a03a89001100db5900096083735500023c8010080094d03369c80984455d40288533bc4002871310c001a0800fb3051160802e06aa7c00261b27c800608277e8001e08220810003dc801c080edf700011480aa080006503b6b08034080116f0d2f4880743981e00076a491b4000c072aec00de080007f0800293072d21002a0a761c009009491ad00000c81622570b8045202f44402dc08003df28abf4805e595a7000080800959a699c08052,
  0x8000a30311e4800608092d70029608064080079f0068588014080636d0016f080ba646e8c001e052a80003c08ede7b0000288012080021d00f92c802208008a500dce0800804795000a00800511028050800839a0c000160803833010b6c800e080e5210032f8802e08000a70175d480020802c81009cf88024c1073000b8080108508aba080263a3694003008183650001e4805a087bdc1000080802a0245cc003c08005d56d162c802a70c4e002bc0801079004638806021f64804c8063d38013e0800b7b01e0b48014080477d03c2e4800c080059f0078c4800c06dbbc0018080594d008b0c801e08006df00bbe8809c092622f000020800408003554c54f8801ac1f9b40028addd8c001208000e3080024105bc51000808000d308007c9013f61001e08009497b4abc80460808341015108800c222a8000380802429010990804839058001f20269b4025202b918001c04d94000d408001bb042a28810c,
  0x19699400ae4e6638001c0800679002fd081400878fd3000050805a0800685004fc480d001a99400c00802d1f000924804a0800ad90e313880d6084251500018c81260bded000080800161080018505870100462fdf3c003eb8a93800c40898615000090802c08003f10ff338800c100002f847a0080b2044f7c00260800aa9004150803c0801cc901b698801814bc780154080098500930081bc093fb9700001880a208167390010a48212080127d0012208028080000708006232b9ad140180885a2100006080da117e2c008a05b6a8007241b2bc004254245001080804205003c20802e08066410004748066080011577a1988012080008308000b30a09ed00ae1d52a8001818b8f8001a0401fc000a0801183005c40805005bde000240801393004ee8801c080016f00ed608014830af80018b713b800d20845c4700005c81f625b8280180a21e7806300e20c800060715740050,
  0x80d2e3001a04801809f66c100000c80ae080043f034f20805a1a3dcc0042081c27900049880140807d3b001c40803c080673f0096e880240805f7b00050080300800281006a6080ac044b3800c80e927800d008019a902f0e880aa23f0240022081abeb001c808026080010f05b61c821a08041ef000600802008002b30ce540801c089ebf3000018800e0d0d6c003405688c000e08001af009008800608002bd009c74806a08021e903568880f0c2b57800e02633a80030035338001c0800b89167970805c02c33800340801a11009b70842008001fd0737d0804e01cb540162bd0bd0011468e3f8001e080c019002d6c800e089bf630000d0801228000055cbd2cc048083ab310001ac8052319c3802b88639b8002a18950400560807a93008ed880340800029a136a080140800b99002fa880367075cc00601601fc003029b82c0072080134300b858800608024d910fd0c821c,
  0x803c35024f608012080667301220480620800d8d002a58807605a864002a08004ff08086880320808f3f00710c80220ce7f0002687a774004c01dc3400060804945006d208050080acaf0007c081540802a5f0013c8802c086a61b000040818c080f9a90056a881e41913a004ca080183700168480287f7f7c001e08012530405c0804247f34c000c1ce0cc000212cd60004208016970017fc80122dd9e8001e0827d7f000814803613ea30006c40bd48008237dd540012081b22d001fb080020bd2cc005208090170010f8800208039b3000b8480180801645001db4808214f490000648573c002c080006b34bd94802208caa801380a99380056088c2330000648016817f8000fcb02b4800500800bcb53dad8803a020a8401100850e690001e480300804ad5007d6c83588f379c0372080155f03cd2080322cc28400121d26480016,
  0x56d38800040211800074d96d48004e0801a2100119c842c57c43400b20802947019ec081bc080163d000be882b4081b3890006a0806408001250173288014054ef00040080783500051080869a447400c6080024b0ab60880821c8234001e6af4280018080064102d6a8800e04a444001610b4e000180776d0000e083294100007480221cdbb0008008000830ef650808e3eb68c007a0800cf700340080601b0bc000dc40e408012c5d1fb000800800593004750800408008bf001b488030052f080008d4cc78001808004430225b880060cfd4c0028054084005680438001086d22b000be08005c905de4c802008e630b000014801c37941c000c430a94032008001f300c5e48418080010f0389f480480439a4000c1218240020164224006a080ce93002328805c0c2480000a02ae940066,
  0x8003712c1a80800807de10001206ed14000a08003cb022a58800608092c3000abc803608003d10078c0800c08002ef080033b0174a900085db27800be0829f110002f48066080283f0d7eb08032081a6050001f48172080013301fba881da08012b90670ec813e080456100d608803269e4f4005802d30c0062463d000022080062306aefc802a9379f8006208305dd000734801002d3b4012208007eb48e0c0800a080098905db6480740400840042136b4000120325c4002808005093c69248054a5360c00320838a91000040803017b2e0002208280570000cc83f602c6700272081415500040480ea084791b00005880040df7d0002a8c7dbc00060803c29014730800e0c077c0024240b44001208001cd00b5888090080299b001f48801296eac40040990dec001e0801ff30176b88012080048b50b6148006080975d0075d880ba08b223d000054802c0800a991d8d9c8042,
  0x801b3700a0a080d60808a35000f548012044a90002a080beb700357c801a220d0800280800125080013719fcf9005a37eaec011a092616700003084b008001bb0287108020099ad19000010801808023e3003640808e076944001e08006b966e748802a5af2ac002608000e90b1878801808a0dc3000068809c08005ab00bae0804ea0519c00ba02a79001720801b47016c2c80362f5500003e02a1ac000c080055d01eb8480486c61cc021c19a3ec002807a5a4000608475f70000788026056e0c00280805dc100401480020d34c8031e13c6dc034e09036c900001080060801b65000e9c8016080009707cd88800608038a701913480248046e400120cf5a0006c08000ef016f08800c08000710219908006082978300033c803c8a67ec000c0800cbb00be8c80140800bcb00222480dc080207700d6ec801208050b700057080141980c8002208050030194f4806001e4a40072,
  0x80205f00a77c80140535b401d208000134fc7d0820687cd9c01c00802a2f04eda4800c0a2680500000c809802dbfc000408004635a8b14805a08e50000960801b8300c96c801a080357d02bea080180d49b0006a11505c0036106a7000180800641006600802008003972fc3c080e2080031d00560480260800fbb425ad080c408007e174b51881a00805111001018806c0e1c5000180a7a20000a098f8db00000c803208097a50045288034b18d0000b008005d500da2083720800fe900e42c81d40802a5f035c14805808016552e8a2c802408003df116a3c800608776c90000f0800808000e514900080340234d800b609cb0c001e08006530025108010028c5000ae03123c01a00fc89c000a08004b10097208048080006d501bd0802c035b180004041430002a08001f703000c805a0810b1300214880363f1044003808010fd007ea48012019ef8000408003a117aea08080,
  0x80036d008a0881080803f3d00fef8806a06ed5400900803059000a5c8072080004305fe8080320c00bf7000004800aacb618014a3e055c008c1bbb64002408006ad003de4800c03154c002a29bc580028080090700d15880a80801ac90009d8804408066eb00368080cc042e18003c2553d002760802d890a159c833611691800300e6f98001008264910000a8801e18165c00560fc050000a0819b23001b3c80560801f0102279081b6160394000a102e10000c085818004808005db01564880660800e75002d548024080125f001be48018080d4e300203480300800241080035f007f5d001e6e6c5800080800059051158807c075960000608000710800257086f4d001e04b1680084083667900063080aa0800a6f0a2074803002407c00160804d830003908048083160004209fbdc00180aa8a4003c11ada4005a29e740002408214d3000078804e,
  0x31ec4008811db7c00320413c000520800dd500a02c8008080c1bd003cdc804634ad00000e086f6c0018080111503620c802206a4d0006602a90c001208008710f8580802a42f5dc000e36cd70002a03244c0076080dc27000630802c0804555037318801001af580078c11dd800140802159013fc0802a0800e350013c4803a08060ad000e28806e080c9df00013c803c08083b90070f4817834433406021572b0003a02ca2400480e0034002a0800bb93490f8807e8fcc1c008c08077b90007e4800c44331400060800e5704e9e0802a277e8c00160b53e000ce080044f40d474804c03a6bc001a0800b570b4938801c01fc8000c00800047168f0080262a03340042d85c30001c08000f19f007880440815c13000190804008013bb0e1b708108081188d00252080b604926401fc04484400fc08000df0800161114f55000e,
  0x89ecc000a02e428000808111d30013e8804c080058101113080140861ad7000058803c08290d70000d08004080af33000828803c0803e110009f0807205cdcc001a036818011e0830cc100018c82661972d000ca0272f4004e08004c1009ae0836608000c70185ac802479247400920800b474acf18801e080172700d1ec801e2c62d00012067c7c002e0800511aeed30802c026ca800160806c9100030c803c08013df0ddcac80129a9e90003221d5d400d8068f44004208006fb0449088046080040f14382c8072141f780038080037300c5088036080df1f000364801c0800dfd004f1480060805d95018ca8803608006850d63a4803898de5400060801a7d008d80801c318b2800bc093530001e0802c570ac2ec805a026a20003a080284900c39c800286a7b8002a08003e543d8dc805a08074a70004a081540802afb001db883900804d5903736883ce08004c70c09648024,
  0x80889300cad080041191d800fe0805a4d00e99c800c22903400ac16e3fc000c0800043482064804a084db810000b080520c635400680800c9100574c806c080909b00310c809c4ec03400e20802911006678803808001190bb7d880280803d6f00160881200800a8b2361d881040803037005d80834e0808ed300618480d20800b5d0023c0825c08001df050ad880140800059037f60802e0384fc007889e83c0014d5e00c003a0ac99800060801aa7012d44802c5eaf0c00160401b8003806ab58001855d648004c1fe2d0001e0800bc300137480d204e390006e0ad78c007007523400fc1c8024003808004bd0033a480f00800d0155db2480dc7524fc00900802fa5002a0c835008012bf0f537480165620c80012080074f004764804208011e70163808032333b0c00720801d750092a881660803ee10012fc81040283fc00f4080260f0ca08c8038,
  0xdcca8003ac2aef40014024224000401d184002608002230d1b28815c0800a7f0292a084063dab2c016a08000470327808046b2d34c001208000b5080052f0245d1000c08009050066a880a4332b30000ace472c00240826a5f000fb480320813267000cd080902554d000281ad84000720237240020229804003c0801db3000c448022080135d0b1660806008003f5648a208068080067f034e5080280800b51002e8080603eea40001208086a50116f480b60df25000a2080010f08001df01103d003c9176bc01560821d8d000d78808208008f5123d8c80a808b10400840802e19029b8c807e0800d0f0543308050080164f1dd71080900353f0004cbaf1f800080934a8002208000df08000ef026ae5009209a4f8b000020846c0800335004a88813808001e709dd88807e0945b3d00000c80240803d790546e4801224b1f0004808003df010560800807ddd0002a116dbc0006,
  0x8000f10800305095881015205fa9401c608000c71d661080f0072ff000020800593a4ac4c8018104284004808004cd73c1fc80a2a54e3800340800aedaa88008126080468100ecc48408080010d61e9b48020080ce7b00167c80b216440000aecc50940018026004001408008150064fc80540815265002cb48094080073726cdfc80b602de90001e5a052c00820801b310407d080080811f4b002bc080366ebeec00300985fc003408032cb00078c806e0800c83002270804e03a9fc0006025da800ae0b792c006c08067370003d480906acedc001e080364d01398880360d261c050e08006230029708024a6cab8007e082038100036c8050082cea50000c4812601f640000c080004f1c3b5880160800e1d003a448026063a10000a0a7904003e0800083080029502d4a1002808006650e29b0800808001cf080032903bec100ca08001bb01b66c80660b436000a414ba080048,
  0x8002f919f4dc80e40205ec0014080263b0e84b4820a08002ef01e61082040802fa5015068807208bde9500001c80180abdac0106080015108002e3019669014c08003b300cf50801e1f25ec01987673fc0028080177b0743c4802a0801b59001ec0803808098b9000250801608126ef002724806208061cd00ec20800619cc7c005408006d903425c8010080276d0263dc803c08008593c88ec804208002238043f0802a081a00500035480060805b2b0008d08138080067f0d7dc0803c137a18000e0dbd540108030c4c003408001df01c32c80ae0495780036080166d001efc82040802fb30a302c8218080013d021a0c806c080096b04e6ac80eadca9a8001008005fb00b9b880140843e8500004080240800529520c28807e01d27c00f008005b308007bb00314d01300800e3500921c800e0800c310fd060806a0506640030041b44000208790cd00003880b472a48000220804633014214805cbad7cc005208007d30042608030,
  0x80cad9001a30812a0800d550227f4802a093e55f000018801205d9e4002a0805a1f0018f0803c0fd6c800501a2c8800b40800239032ef0828c0a68780012081208b00132c802608083a7000938805209af4e500000c8048667a640012088dac3000030806c0697f8001442e7d00012080616f02075c8024d58df40004080bfcf001ddc801a08005db00339880063c8c3c00de0d85c000e23fffe401aa0800035080016f25bee900260841c0f00018480464b189000c808009fd01064080242f2ef8005e04218c011046d0140238078c54038a080555b000e2880060437ac0008031cfc003a09e598003c080022d00933080080800883008680801808035000300bb21000300aa8f0000c080080f0148e8800c0807b350023e0801208000a79133f4800c08002c5089014801608009432e4ef880260832aa100061480b2036678017a080058fad9c648060,
  0x81b2f3000090802498bf98002c28a4d0001808059ff00ddc08028080030502a15081fa080043f0129a4807205a2980040080017508001c102a6a9001ac08554000608001e701bad880823a9d1c00440bd85c00780800b1b44676480240800283236ee4802e0a72f8004a03b8fc000402af54000867537c002808079cd0095c48014033cd400d60806d5d002ef88164080091d859b208462080029302102c800a080095f001e4880380803e330007e880342350500044080ec690015e88028067e1800600800e1d0a8f1880900800c9d313338803206b9d400400804adb00c69c8044265b7402a603d600001e71880400540a2eec00160d08f000061bc894007208000076a5000801208c961d000024804e021fc00002060b540048157474008a08080950017d8802e080025f33fabc800e160a6000880299700066089ea3b00003c834a,
  0x2bbfec0028080016fa9293c8050080110b00169480040a4124008602182000640847f03000198801808006a3038e98800808004e100a7a880540312700054027568003c08210b300007080100803a5b00207080320b7de4004e0800a7bd73950804e086ac407d402386c00a608001f30a9560802a07131c0002537f98001c08007c90abb10803c6d52e8005001d1b8002e02075400de0802831004ce0802c0b29ae300000880420800ed1046b7c808208088210111c0800208011d7004bc4802a7b2ba8005e08004c7058fec802405e37400300907a0100002480120bee6000122c8a4c003e080021d6d13c0802ad16c24001c080036d00909c803608001510190f881500f92b801f4082d1870006408250137e20008008012df331760826208031c70686dc80180800af1016af48006080281f01ad60806e08000ef080010d154d5d004601d80800080ca168004c,
  0x2796c000240800269008dd8800870bff8004c08002b3008af080c8064e4002761cf6fc00245bbc64000a0829995000228802408000fb469fb0804813afa000d4079e6802ec084958f0001208024050748002a14616c002a080009d0e4bd0804206351c006e080019900c4d0809c304e980022081f421000b1c80f24b221000f40800ed1001128800e086d61f0000a48096089732700004080402130c0003e080399100e0cc804e082d72d0004588118058c98001a0807c81000b24802201b600001208323990001a4806294b0e8002e080366b01b7d480ae0df62000483c31b00102023d6c03da39981800f0080125319d938801062e96800120808ab300035481fa081106b00010080540f14a8007eab411400605e6474005e0800035080033d1499a1007e081cf690001a480ea0800455008df0803c08000c15c4318800e0d11ac000c,
  0x1bc9c001980c59700020080279b00073081ba25500c0042080602f0033a8802c08001cf021c80804801d570007208311b300013c802e7a17b0002408004450bfbf8800e080d99f0005248064082feb70001448056d5d568011806c4f803ec025610002208007d300da1c803608001a500e8e0801e08002e30346bc800c01b084007e081b6d30011d0803204aefc0016080028d08004c100dbc100da094714000c8da94c00780f098c000a08000e50199508056080f2b300601c808e032898003c0800de7388830803ed1f4a400340801ecb17af3c80aa08009250023a880d0084fd6f000228801413711001988962000102080146b2add3c8040dd7bf4002009d84c0010080007f07ad3c802051deec00fa08008e10269888044dd5360007806329001fc08162ef000a38800621935400260c296000760804ccd0016bc8108080017b080030501fa650072,
  0x8009431329e88082a54974001a84e26000f00e42c000f008000c1080026903bda1006a029bbc005a0850833000078815c2defa0006802e2b0001c080319f0013388048080c3110060d8805c0861a6f00029080901c37f001808267f001c008001250179d0800c0cb8f800561669fc003608000ad0cb000803008018d1188da0808a088add300003480100817f5100117c803008001150127748152080062b238d188226080048b005b2c807a54bb78005a08099d7002b7c8016080047f06bd48805a0b327400300800599061e6c801e105a380020c8acb8002408002950091f080480806317019de0804c8688d8002a0800757aefe34801419e93400763172e00078745830002c03dc1803a80af91800a6080b21f0055ec803219e3b80094080017b028d10807e08e5c3f000024802c19e43c00301d60b400520815fe9000588805c08046010038608010,
  0x800355080035f021125000c37b454004619d8b000480801a6b1b0ea0802408033ad059e98802a6e466c02300803c6b000a9484fe0802b2704a21880be08003290100a48080080e9b90006ec80a06873fc002c08022f700227c801c0ef8bc006808554c007808001d30149a480280802807003654804e03a650001e4d652c002a04f3e0001201b2f40024080008b080017f01bc850002080013d08001cd0145f100480672e0003c05141801cc0803b53000ab0804863c60000740805c47000848802209d47f700000c80e408015290024b4806c08008ef00e1b480f2080378d006cd0846602a4d40002274e8000220800ed559a8f4808608001b106f970808e061bfc006c08016a9010b3c80365202f00038096e6a100002080100c2f400074080617900728880120c193400420802ba5000b508042080941300035c802208003df00a128804208068590056f4803c08001d3653844802a081523b00022881a0,
  0x64d120008808001eb016350803c02eba8003e083a9150003c4800a08002830658988008080f0350002a8801c0804e4f000e40801a08023a700482c801874d32c001808008efbeada4804c0800107012ccc817c080041b00ea4480be026a60006801c0d0016e08f39c00280802ac500072c801808000e5a89894805a0417c000602241000002be3f840030082c60300079c8028080035f00758480480800a6701cc14806e08002a564136084fe08097c300219481e066658c00281cac1c000e0801147000e088012029eb4003601bc2800280c2838005408018fd003bd0806608037f1054c54800c082be19000204807e080363b0052508006021b04004e3a8a38001e0791f4001a0518a8001611d03c002077ef54017808014bd011fc4802a24bf5800140801eef0a50a0803408000c508002f503b7d9004408001bb163e10804608093190050648098080149f0040548030,
  0x366830003c08520e500017880181c3688001e0800119374854800a623988000e19b2cc0082a4f9880362080121d00110c80f608021fb00e7088006080078d4b445c800c08081b3003e3c80340800b1b0694a480120800b8d0488e880120800cfb28cf44807808010c901b33c805a080085d01f770800801e7c0000c08074dd0022d880045da620006c18b958005a15333c019a3d4a20002a679bbc03c664000000a2a77a3c001008055d900531c802a080489b018a38804805c988002a903534001a26e0d0030001b6d0002208006d900be74805a080b65f000378803c08057610006c080240803ff101dd48800608235bd0012e480440301e4001ccd4d6c0050080025101d3e4801608357df0000608042080f87b005f7c8036165ff00014044bb800062540d400040e4e3400123536d0001803996006aa084a1c10000648036,
  0x70c2e400665cc0d0007e080103f002f1c822a0bc4a0000a081228d003ef4801e043770002c062c080042248a1c004007b2ac00b60802bbd047a6880fc09541002d608006df009c1c816802615c0048080b69b0002bc80822493c0002a0800ab50853448002b7d048000a0542ac004208019ab000e10803003501001100805c770025d0800408007bb009b888030080aa590019688024080003d08000650a43a1004a080083f890a2c812c080a4c3000f4c8034080044304bdec8024080006108000bf254acd001e0b3bc8001810c578002408069b500537081d4050178033026f3580108081d3ab0000a8800ec78efc0012022678008e225da400120813df900070880180803bff004cf8801408411df0005608078080010d08001370cf3110006082b20b000c44801e02b6880036080060d01fe7c802e0800251716a6083661c578c0048bda89c006208000c70367408018,
  0xc3bb04013c080b80f0020348326080a46900033882ee01ca4401723341280014080004f04df00803a080c09b00276c80380809b95001f84802e0339c000083932f00064021a080030080007f02bf9880cc0800239080025f009cf1003208011a10e3d4c8042080612d0012e880120e52dc005e08038e300a6988008080010d08001c10132b9008208010af01953c802acbfdc001140805a3b000c188020080060d00408880300f21380090080078d4600b8805808001a300fca880440a3be0002a080664702191c810208000b508002090f774900d208003b984ca5481780e9a2400a408008bd498fac846045b6340032068018007808086630079d880060823da900007c800608006855128408004080283f02335880240815799002a30805c08005ad16e54880280827509000768800208094010002a480d0691c2c001e109b7800bc080089b0109f0806408bd683000078800e0fb1c4002208001a50a951880240823cab0008a08012,
  0x81460f0031688090080011559aaf880060801615001bfc828404688c000c8a1fdc00061da830005e0555e4000e080161b0153e88024532bd0003c07b578000608018b900247c837203e638000a080930100f95480060807d63010368800c08001f30110d080081e2b6000600815661000a60827408000ef0bf2c8801208023c9038f0480720820695000090801808003a900bdc0805c0800d010059d88072082de450009d4802e02b098009e084b04300004480600804cfd0003f48010080021d0b1c9c803cc5a06c005c0af84c007608005510fe970808404ca280230081c17500032880b40805381007c4080d21ad274016008020e700080481460801bbf003a708076067efc000c08004bd026214800801dc740016080052707e090800e0b7694001c038c640002080030102a11880100800f7f017868803608009431b1c2c8006084364b0001e0800c08011fb014bf880380241e80036,
  0x463d18009608277d9000ab4804008052c90158648026ccb260002e12a434004208019790027c08012036e9400388e87f400229bd468005608018ad00f2b4805ad6f9b8002a63cf040052023f700042080005308003291321ed00c802693c0118080063d04e1a480fe0641f0001c0801b590c7c68804e08008c301c134800602f310004e08003fb00cdbc806e085f119000058813603132c00ce033d9000160800b7b00486c80b40800a393cfe4c81ee04688002ac080cf6d000638802808016f900e5f8802008010fd0795b8800408001852fff7080b00800907002710800a08123410004ec800e1dc00000100800481007260801250cfac001807521c0008080257300349480460800137080044f034cb1002c0800c6d001ef880a00805c39001e48802c088212d0001008330804560002e022c2c00c08045640030080038b03843c800c08124090000fc803805e544000a,
  0x801ef703841c8006082ebf1000350803c08626ed000268805e0801633000abc80928dc1a8005e098844300000c8102080008b08001b102e519049a0805399007c7c81f801e28400060b2b680016080106905a4ec80e00800133013f9480f4265e3c007808153d100015c80320802d610158c08042048b2c004e0810a030005e080a008001190290a0802a08b149300009c801e0815eb30006f0802c01b548001e92b394002402b2ac00301d16640010080082742e2a4800e0800ae703abe8801006562800841000005a668f08162025b5400600804c5700189c8450082bc9d00081c80085eff1c002808007e128760480020833aed000598800a325494000e027b98029e081a47f0019ec81e00800c5b82155c800e0a9d60001e0e59dc000c08001e74f274c80244f1adc000c08033a30026548016080055701080080500800259217c60801e0801d09001894802e08008293cfac880860800ab5010a8c8312,
  0x35d0dc01ec0ce20c00340367d4001a08089ff0001e88078080079d003b68802408010bb00475080544e9478005a086ec40028081f3c002c2ead14003478a98c000e03f0f800ac0801bd100159080083f292000ba080015d4c77a4810c08005fb00afa48146dcefe801560800593045a4c81365ec3b0002a0802b4f00bdcc801e0800dc9005520800c080067901861880622fe01c00520272a0001a08001b100aa1480f406d464017a0801b0500aef080a80800287312540812e095b64b00001c808e080009d10eaf8804480894000d806ecb00004080289f041688805002e1380006adb61c008e0800eef0882c081ee080047f33def482c25c95e0000e0af9e4001c08133f7000d4480144029ec002e4f47a8008c08013d9000c70802aafa4740112080002b08002410d07b900360800e8f2b8a8c803c0802c77001104802a0800ae568ed408002,
  0x23e96800427051bc00a8157be4002a03fe400018080cdfd005bb0805a043f2c003208019db000f0880546313f0002a1c7df4004008000c50409ec8036142b900012d5177c001812858c004e0804633040e60809e232db400180806c8300023c800438ce8c00840813ba3000b048012080015b228c0080361aeb6c00140802f05000a34800604a720003408064c700c918803208054550196cc80be02dbb801080800c77001908801258c0ec005c52a524058c0807e290156fc809008005e7054c9c80060801aa7091428802c08051a3001570808804ff800030080149f010aa080120800c251fc23c800809164c001e080609d0004908072642a3c009c0802e2502a37480660806a9100368880943f9ea000cead14cc002e080020b752cb8802636c8d4006017687c00061633700030028310000453f2380056,
  0x8364c3000048807e0805fbd0018e4800608008db01b5d08084028788005602690c002a01ae28005408113cf000580801e0cd2f40012080260f004ca0802404dc6800461549a4001e0801003001f5080144bbd98007e080795d013324802808036bb000c84809e08fc6001420894dd700005482d6080013320175083fe0800305005da4800c02dc1400760801aff0a5e7080f0080096b040590813e080c7fd00189c800e080032b03c9b8806c0474e0001208002dd56156c803a200a18001e37e60c00360800e4b0040e0802609899010000148004d9d0c4004a04b5d800a002fcb8000e08000a709002c801208000bf0800161021ea900400389b80014099df0005e080183b00b28c800cb6637c002024149c00a808029d500b50480363205c00076080326b0020348026080061745dbe8835a0806d93005114845c084364f00047c80540803c01028ae4800a080032b025320803c,
  0x80062f00889c800409a4f400140800a6f15b0ec80460fc678008c0800b8d00c8e0806c08008f500219880221a844c000e08009f59081f880060811fe30001c480100518c400300818ee90025a48048080024135ea94801801d604001e0802ac501d8e0808a08069b30004a48026080004f08cc808082080003b08000c1159565006810a8fc020e08021c1000c308018080017508002f903d7a10006041f6400309352d401dc080eb09000274809401e6e400440800175024f0481b6081210f0010a0805208022670031ec80c6646410004a02d124001e01dae00172080156b0011c4801208002ab005c58800e1ac234001018269400de08000c70475208038ac3570008298fd2404260800f471a0220808408003df6b6ce8805c7408a00060080016f02ed60802a08005950160c4800c08006fd00bb24800a0806e9500132080380862f4b0001908112082076700036c80684c30dc021609831df000010804c,
  0x802fab0033f880e408008cb1c5b608118080109d004dd080da080017508007eb00d14500cc05da7c003c1f7cbc000a36a248000202f1ec00040802a89038a84804208017a50728e880500812faf0001a8801c0800269057c908020080848b0060b08004afbeb8000c080243d0211b0800e178db400780a7b5401201c0dbc021c08347400ca08002a1033d0880a813d868016a0aeb4400cc089f69d00005c834c0804357002e448084080727700521480383059e400a008044fb02f9f4800c08899cf00006c801238adb0000e02626c004605d108001aa5e3bc001c155544000e08020ed0bb900802e080034700c78c8060040d340006088eb9b000078803008000b301eb28805408005c908007eb002911003e0801c8d000a1c8028038094004a085b5000a2c4a8c400ac0807c690176f481340832b39000154802a08012bf001fe8801c080a4590014a080b408023590c94c88602,
  0x800ae50649548058061d04007a0800281016868806a08021f500a08c809608064850007088030080026930ef888020081d0770005c88018039fc8003a08043070012b4804209b3a000020e967400a205add8000c080114500d600810c1821d8051e04b224008e0801639010c50826603e8ac000c081539b00170c8046073e600048080546d003090800c0480180038033ec8001e02892400361ebe600118034dd000441ca0a800102415d8000c08005e7004bf0802c082e4b10000b88010080364f06d4e8803c0801517007f80804405d448007e058604001002d30c003208005b34d6098803c662b00001c022ff80024080010107ae80800613644c00d20801cb70c2f10808a19c2fc002008d06a500001482aa080058146ef188138700c9801820844e1f00010480a20803eef002750807602e98c004e0802b8d001cf880e0,
  0x8006bb002c388022080059308005e7003025004401a1ec0006080055d2000f0803c097c18009c6637000054a0ec2800105c47080054219e100020047770000a08003cb0d668c801812a82400320801ca5001778800aacf58400060f95880014155ae001e41587a801aa0251ac0126070e78008c083de61000260804e06425c000608000c1016108805a17b5340028cc972c001a080001709f400809c253898003a080048b00825c800208030ef0005f08036d1411c007eb53718004808d69b70000688016080135d2f8b2480140804bd900d03c80ee08011a10021d88008080094d06b648816008001b101888883980802e850a9e38806a91644c00de0800493050118804801e0180008c89d080054c178f0003c0806f85000298800608036b900125c803a3b1948000e03dc64005a0801bef000aa8808a08006fb0ee5ac8054,
  0x8028f70049508050088aa450000d0800a08003fb005b14802035602c00c60267b0001c080009d066a0880840b89b00164080024159a4188004080658d00252080260800083035174800a08002b31575c080440803b7b067558820a02a7c400540e33bc03786fa484024a0218e8003608126670002ac80241099d400020800017080029311594100166de2f4002a08607510000c0801405b378003a0800a850c19d480960804c0d001218805c08000df0800139299a41000a085c3d10000fc80543ebcbc00ae13edc800ce0803b230413cc80400808e1f001a6480021d5958004c1189b0003e08015c10a253c80ee083548900007880800801087000f68800604a83c002808017e9005e5c800e4fe4a0000a08005f3032964810826b644000803346400642fc40c0108451a940224222ee40246552ec000100802011006360804e0800cfb1e6b4c83f63fcf480008,
  0x84a5b1000084802c080392500254c800a0813900038080467f012fe08030570b80003a220344004e082c027000810807e08009598a3fb4800808023c9000ff480580e4e94002c4f12ac03768b6f500018080002fbde7c0c06297cea40064080038f00ef3481160800ae5014c08805208000c50800119012415003e0802969000aa8804608025cf00113480360800599100d70807a0829ad7000244803c163fb40082474f00012208000c108000c5436ad50028080249b0cc36c805c080759700a6348096080d6bd000238801e3f340c0070080092500cb048044137a1c003a08001f70a1c708030a0bff000c8080b3870042808028026d300138082367d0003c083d40800035844f18800408005ab00e910807832aa20001a0aa3d4008e0814275000150808408003717aa588808608016e5003d948004080413f0003e480a80800ce5024e6480089445f400104422240044083b3f90002fc8028d793dc0096,
  0x698b0024a080010706534c80a80815d2500059480740e021c005e080b8d5001998803808008e10056d8804618f78c0030080955d00206480060328e00048080e98f003b1080180800e95513ea080ae0263dc000279cac00022080058f1f5174802c080076d838624807e084d91500017880b4080235900254080820b41ec002c44e66c000a08006d3080790804a092c2401d2498ee8014cc66b0000ac0800f070277c8807a11ffd400be8821f800080800f6b012ad8809408000670528008098080654b00061083400800295016290804e08033eb00075c80148ee154002e0bab100020765e300046095a240032047e000052027bac001208057b502e6f88026080011b08001c9086625000c02eff4002802b854001e074478018e080040702201c800a0e8578004a08006d306d694801c080058101179c84100804b49000ab48078080747b0035fc8040,
  0x1456ac003414b71c001a08000e307fd5080461b6264005077e7b402c408017950a67e481240965dc00020800557004550803408016cf2608c8801a2b31bc00040800a6100ab6c804208003a105d048801246ec9c00b404a184005608022850d4390806c0800af301a038800c0803103000a40804c1a88a80140080077306a4c880ca08002f50730bc806211251000160835f9f0000fc803c08001c100e1848006080091d00bb208014082f01b00005880240658300088080038b0afe6081e2036674042a0800f4700463880920848eb9000394804c08016970198fc8008cd363400a6080246b00297080b4080070930b4788032080582d003274801e08009850054e8801c0288f0009c0800dd503ea1880200819111000d48800a08011a700d05c8012519300006008064210066c081ee03e9e4002a08125150048d080400800373052ef0803c08112130006d8804e089e46100008480440e8c240252,
  0x8083dd0001b881024308a4002a083d3550000508016081593b00045c8032080093500eb60804c085bfd3000048804a87a87c00582282c4000e080a6bb003448811808000e908002590d62490026085cbc900007c805a0adaccd00000880880816ef10000d88266b69fe4004c2f007c0048080143300182481080622a4004208000f1023be080b4080194502dac88018049ab8008c0a1b70001808003050800445014841007208000f1080032901bc05008a200cd801c008001a501b0d880725ed91c020008880910000348144035a44000a4058b80038080d6ed0055b880240814bb700361080c008003b91f1150810c080074f9fb3e880f803bcd80174083ed5b000320801c0802eb1000af88032081b211000914800a0800e7100147080145b0d98002a038aa4003a075d8000020800151013de4801c9ce28c0036080397d0019388080039328004608059bd00ec04803c0ed864020abd0fc0028a,
  0x820aa9000104802233726000380a6810000a080576d020454801e08005a72ca7e0801808098f5000570803c5872980044081365b000610802e0800527006b64800c69434400020800f25000f388034080021d0390f0804a0fb204025c08012b31a59748006117288002a20171400020203e000120800abd5a3a0c805e1b09c0000e08003131168c4828c5af0b4016808005ad23bb6c815c0801a3f0931a480360d2fd80020566b58000a084737500009c8080021d84005a080928300b33080061bc9bc0082064b000002044b2400f008148790001cc81ba080094388ca28822201d2ec007a0800841002b70800a03f084000c4f121400080800c5f00cb84800cba5b9c006608027ef000d9080b2081b41500141c80b00541f4039a08000710cc2b880020ee8d400103a3a1c00500644e40018480514001c08005030645b48032,
  0x84d8d300009083780801c5501c980805c0800ad90b57d880162c1a2c000e0804e7900da8080de08000c501f48c800405b224000608004bd02427080080e92600052080005908001a3642b350050080008302e964803c0829737000064801e23bbf800360806485002644804208003730600b8800408001af1818908044080052f8975c8801654d62c0014084aa5f0000f481f2785c5003c0232af0008a080082798a634801205a128005e08009eb01c0ec80080800595093bd4817a330b680040079a28000c08057d1000ae0804208022ed01631480020800e4b0080d880a00822f090004c8801a347264001e7760f8001608001af08001fd06af2d00840800fd300a5fc80060800b991d69e8801a08277e100019480040800283a19124802a14f4d800540800049ac84508042080146f01424480500ad96c00300800833011534802808913c019a080003b1ae7c887ea10c44c000e095828000608060d9016bf48024,
  0x1a42080048db0ec800420807357000214802a08022e512dbd08012080721900023c801604fec00014080f781000b6880340801345354e1080565379ac000c70bb2400ae17c2f00094547578006608003c7023cdc806001b51c000e08002a11972c0808208003df0142d48392080033b00fe7880a207c2a403345cbb9c031433c814001615c7c8001274aaec0002080107b1a58b0800c1bad1800122a92d40016080a1c5000828809c080d343000930800c3b152800146e2df0001c081d9650003188024085293d000090800808072430005808028080051547e65080420bbdf400560800d85002f00802e062e440012081092b001980800e05d9ec0076086083b00016880c604640400420212e8008c0293500030080078d0053508190080016701053082ba108b3c003c082e1bd0006f4805e080052701acb8807e081902500012c80de,
  0x800293010c5885100800dc95339c88040080102b01e4f8804a0802e3707d1d4804208000716def80800a0800ae70019d480809ca4740028087ec3d00002480064799d000020325640034dca9ac003e151bf8004c081d785000870808a01dcac00240824ac0006bfd3a8001408001df020800808208076df00585c8014080006502db54801677e938004242b604001e0806689005ec8800c080010d13a3d080320800a5700305c802a080018d6df738801c10000532021a0803c080274d003e58800c0801faf084570800608182a500171c805a088c50002a0800905003084819e080001f0cf000c0720804297034bb4800607c7700032033e7401d2080007f08950886c008002c50f2ad880320809e530001fc80640800f6700a68c8032084a98f00006880180800c0703e2b880121172a400120800a7531018080100805617022e6080240ca788000c029d0000020806caf001afc803c2a6d940006,
  0x1a84c0034d3452c002008002410fd024805495428400060cfa40006c40bba800be0804dfb000594800c08087470002dc807208004cf4cde508018100140005a08733c000214dc8800100800827002e6880620800d8d12dea480ea03bed00136081a4c100009c823a080094d1f2810850c119488001e10153c000608000470b5090801c20e3980060aa2f98001ebab514000ead7940001e01d864001eb72138002407448000125120e4002a021128008a6dcdcc003a08015cd27fd8080266d822c002408134c30002d4801008224710000b4806619e300003229489c00280ad13c002608011a500aa00803001c3a000e81e7350006617040c017033ff0400040289bc001806252c006608006a100b220805c0809bdd006e3881ec08012af04a530808a139f6c00a2,
  0x80310901efd8800c1f2cf000329a6d8400180da7c4003c08006bb01e3bc802e08000e9bf6d78804a080045502cb9c8040080f7b100036c8014080305900065c80520802d1d0055c88044bcb5a0026e088e14100003c838c1d7b3c02ac08f4dc001608060730003a880068648f400480f86f400021ebd08005e08012af0033b4800c4d349c001808a922b00008480140528c4005e0801591017460807208038d5002d9c802015487401321c53b8000c080024106a8808028713250000c0aac280026080e34d000d24804c1478f4010a080030503c22080124f43e40042593cf800fa1971cc00b60820fa50006b8800a080015b07e144804e0802fcf000f1880368c886c001a080067f005228840c080008b08001bb02cd91014a14ab6401be0f0fa000f0080116f029cc08016080019900caec8030092acc004e080f731000318801a08001cf0990748024,
  0x80121d0028c8802a02fa2400664091e80012ba510c012c02b34400f61b2fa000360807e470059f480d805e89c0174c4e0b40336080008304bb70802a0237fc00260ddc500006083a7fb0000a48048080026902989c809408016d900267c802408006cd002f0480ba08029d5003570800e083712f00022c8004080004308000499ee945005a0801537001128803208016b500311c8084080193100292c803c37b34c0066d0a1c8001e080836500193480dc0804f07000f0c80240714cc006e080076d010d50802408037f3000dd8809c1d5150006c02f42800d84d3a3801780801511035ef884e206834400f408003b908003f50074350018b66934002471ec140014080b71d000194802808106910002c4802426af0c006608004e102bb788020621ea800183a31680036752aac00880330fc002409739bf00000c802c0803b5f00052c8016080457700555080e4,
  0x46d8cc000405b08c009c080009708006bb01aa55017a0891dab00006080382c8c7006040864d15000048804e2aa1dc003849b28c00fc081b037000104811808018f51b590480320805e3100cdf080c608000430397cc8004052e840008080070913649c80700724140032b48768003a080813100120c80360804a1d002658803c080010108006f1018ff1003608005179cfd148006080038f00bfe8800808014b700e188802816f9c8001e08032ed000f6c808408003d101856480d808000f101755c80860801f7b0030088132080353b00670c817a08bb200588034310019e1fbd9400180805cd7021274801e0f1468000c08053e90003b0801c092598004e08071c300a014800813b344001e08a81ed0000708004080018508002f90135a9003e08007e17365bc800a27ab1800120e2614002a0889d11000060801808df913000030800e38b21c002408012412ccb34800a08005271fb5b880240d7c100024,
  0x8001fd22d2f08066080025f0097cc802a08020631071d0804201de4c01260800067080017507c941001c081770d000348817608004fdc3abec81006d63d4034a0803c4300c7e88168080268f01a398806608085d5001ab4805405c8c400485e16cc004e0e59a8001610a07c002a561078002a0800bdd015e94809201b3a000360878b4005812567c004808020b901b6e48012080004308000bf03687100200810a7500437080640856b25000108807e4286dc000c08007734f8aa4801e0802c2f000be880c608006df003cb480500815e0b00175c82d406f51c02c4080004303d4c4825e08006cd00fde0800290282400160800a7f009ed08044080336702fff880e408040a30003e0803c493b38004008000f1080015b0763f90066080025702b08c802c08508f900011c80240804e0500262c800a094a35f0000188006055794007208018ad011d4880260869bff000134800608008410020e0803408bc2c9000078800e158fcc0024,
  0x3d1a18013436fcb001fc08003e506ce5882ba09bb84009a0800a7b002cd0808a7b087c006808175d500014c800a0801c4b199398801e080ff4d0014ac8074082afbf000974800a080005308000e56c20a1006e27d1fc005824a1dc001e0229f8000c08000b5229d40804a395434012a080076101e4988008080031d06aa18805208141af00134481140812dd30008648032042128002a080790100062c80a208008cb00658080300801fb50060e080665891a400300ecfcc002a46016000520800d87028374837e60930002040274c800ba0800abd01faf480020804945011180804e0800481899fa480161221d80030080178d006798802675beb4005401c48c0028c5e7dc006e080051b00e8288058066828000e080010d08001cf05e25d004e0801acf058210800a08001e703f9fc804e0800e870014a0802608003350430dc800a2c33400074080775d002108803c0801021001a608018,
  0x8cec9c004c08b1c8f000024804e239fa0001e3303b40012080002b080003d956a01000e080973700b2f48046080a2070002288008080018d08003fd02aef90066985c3c00e40807f19003d6481840800a4941b4dc8002263d08031848eb28007c0802615059b80803cd298e80006084579d0000848012097160100001880660ce934000608089ff000f0080a40e7808004005308800140800dc7001c30803401a298012008028ed00940880060804813030ec4800608199f3001ef08050080008b6bf710801204d14c00a208017ff005d98826e094c5c01e2044f18005e0597fc019a080900d000698808e080035f0052bc800236f328000602f84c000a0459d8002a080010f16757480961c95a8002c05542000220e2bcc00660800aab02805081020807b8b0096fc805c08003f10880cc80cc08ac5c007c140fc4004a08002518252b0807627fd440036,
  0x8005bf661560800cd304280068028868001e08002efc8bc64808208016d91d52488056078c44005e0fdb90001e08029bf001b0c803c02dc3c0032c6fcf8009a1f839c002c08b2721000044805806df7401f808c18400ea0800edb00139883fe08001d300b7d482464d8a9000820802eb700636c80420800655004878800208015b517283480400eda2c004a12e1b0001008008ad005790801202f40c000825a83c0012085fd97000038810e08001fd088904800a08003a902dfa8801a0a8fbc00120804643000d30800a536694003e1fd98001ea0803835000f54806c08021b307572c801a0377e0006608004fd00328c801605992800f6081f13b00072c8174080043f021ad481a6087fea100003882a00800821145fa8802e0b1d8c000e1a0fb0000a0802e3700078c80a4180001127ff2c800a081f12700012080c208c2240010080061f4894d48014,
  0xa0968000c08006d90ff8708062080044303496c801e082436b001070803408002770064c8803006f768002a6624fc006e02d118004008008a5004f08800e0800bc300be54804c0800b4737af4c800e5d0e7800700a0ed8002c08021c10020f08010087b6d70000f080e60da804034c0800d55008c3480361ae2c00054080048b081a68801408001f3031c1080061f8b5c00221c0ce0001e03ac7400325000002717680c0340803217051cd88012b700b4004208003f500d5308014082239f000098809c01c8b001de57689401dc08019a9022f94801808000b308c20c80a21af5e8005a2e4e34002e0264a80068274918001c08000350501f0806008c772d000030805a09d5fc00a20801ba701510880300801073006b2880f605c06402ea0800139ab9a7881980660c800b47485a00042045b2c0010080079f49c35c803e08003010cd6008010,
  0x80ac4f0001f080461d95ec001e082e11d0000a88060080e8ed000168803c08002236a8150804408116170032f8806603d16c003408018ad02562c80ba08008150face0800ca4ba28002c0803e05055f90801c08007ed0060a8849a080c0ef0059ec819c0801cb701812c80240814b870036fc800c30af5c00140805ba301e94c80181717dc0028080044300edb48030080091d00e3ac804208f818900006080ae084a7010002c4808a9ca1d0001e4ffefc00728669d00006080b1b9000a1480da0dfeb0001e150aac006013b67400460498a8002603bdac00662a93700022080058f016c1480ae0803cbf0034b08066d1c274000e08007570030f8801808001df08005db007d490006080a5430006ec8060aede8c003650cec0003c080016f04cad88072080011b0130ac8190080d3550006e48296081fbaf00077884920896f4700007c8072080075505b930800a33dd34003e080016108c780801c,
  0x28df404560800083482b8081260843fd900015c805604a668002e08286430000b480c605eda0003c0c835800e008018d1001868801219bacc004608005570178688020ad62a8002408013670174b0802a080020902d2bc80520802c8704e3a8800808005510c956880180801ff30b13f8807c08007eb007500801a080028108002a5006015003c0836703000044802408082df0024a4809008051cb00671c81300803be100a704801a476e28003631b2540018adde9c00240804d0f00874c80460800115010878800c080004f03ae30800e080038f08003d7013835003a01c8c0014614665c0072080020b049510856e0311c400260805ea5010dd880780813f690014c880d002e878003c0800101080016703c061000c0801d630009d88044080183719d60080a20816e5b0009ec800a08011f5003d68804408015f70079a0800408e80ff000018802a02481c006808003fbafcbec80ea0800da343916081aa080011908001c907c51d00102b6c8c006e,
  0x8007090fbc4881da0266fc0004081f21300017480240802a9d001cbc802c080047f013c9c800408080db0005c4805c0803a5100b104801e271c700006051554000a080217d13d0d08072080010d0134f4801801a81400722ade780002024d640028082cc4d0000fc8018088b8400022d8ed000ca080008b080013731d215000c8fa654004e65fb6800746b30e0003cc73e580118080c0b30027a880ae2fb62c00660be650016242780c04760626600124080061f005b08803c0800089080009d7d89e1002608007db086b6480162580d800440800f43003f20801208d2f4d000034802403d3e400c602dfb8000c08001c1314050803a08a3c2b00002480205a3e540082080612d00e928802c0846a4500008080160810421000744804e1f33380048090ee800200805c390002788166daf3f4001e081053d0001e0800c08000c72f5998808c2e9b100142,
  0x5e0f540012077648022608000d31fb03c80a8080040908004c700af8d04aa09f398d00001880ce0840c6100008c805408008dd03cb248058cf22ec00da080264b001400800408001b1389c88802408006df005cd0800808015b5102220802408026270c0fe8803008005ab087ef8808808006b965b36880480800fb5063588804808001cd236718800208c400f00002c80ea1a75900024080a0d90062c8802208091450003e4805c08044bd005884803a0838c9f000048800208005a7171fec800c09a33400a8080013903378482921c2df800b6025bd4000c0800427287f0c807ec112d80040b265a8000c04cb90008c08008595a9c3881d2345b34021e0800aa9039db8802408029f3000b50804227de4400be46d190001808007c35ea9a0800208004eb0848b48028087915f00003c814a088a595000078803e9483ac001c0800eb7003ad4801208003f10214e0802008423050000a0808e080018503c93c80445623cc023a,
  0x8003c70719d083ec0800e27204848800a0800925103a34804e08006fd0098e880420bdfe400780a70df900000c83a4056aa400f0021764001e08031f7001a90806419a0280068067f58000a0698f4009608001e700acc8808008b2ab30000b8804802d23800120e73dc005a08033eb008230800c080b0cf000968801c0804997000fc0801e08230a700009c80c808005ad009c8c80a008363a10003248006061e4800180806539003bb880960804229018d2c805c080c46f000494804e0801dd7002168808e039a5c015043e9b4009e17dd0003f60801ee3000db4816e0800083080021d185b4900523dd4840078585084000c088af1700002480480847dad00018c801803b49c00021d1b18002a0802ea5003a7c800c08056390114d4800a15e2380014082eff10001608042080110b01106c808247fa1800daa8976400be08104a1004c98800e08045ef0049248028086464b0000cc8020,
  0x1832c400182de2d4000639f030004809fa20001e5079b40060080245f005cdc801e08018b30bbc08801a0805219018f1c803a08020ff0b59808060080079d63da40802a78d2b4012607c320001a08007cf1d2a2c805213f1e8019808067850035e880080825add0000f880220a1895700000c8174080531d00125480a4124e3400361b957800420354dc001601d628001808e4880044124ac00006164134005408052c7004c6c801e0241700196095cbcf00000c80900aae5cf00000c805c080094dd5261484060800bfb039cc081340800115074db8805203c4bc000808008c34d58a4804e0805c89000938801e0851e9f00008c801208039910014d880220801085018ef480c608003f5007a588002081a17300223c8034080035b6cd86c80300802f57004f8c801a0b8418007e0829d410000c4802e06b580005c1ff6b8007609b1cc007801e5dc001e,
  0x3c9cc0462080009713e408801424725000041a8d28000e083daa70000a4800c0807e7d000604800411007c004e08275d50005d0807e5545bc000c23fba4005a0810b9b0028c8802a12939c008c14302400d2080013d00b908800c0800329023fc0801c08005570048d8807e1305b400202b799c00f0080015d02ee6480280800e6b3ee5cc803e08034af001ba0806c0804609018718806c080486d000430806a028ac40072085ab690000d8821808022e5066578803a084bf5300014480aa929ec000b4022cd80594080b647007df0809603e2c4000a08052ff004290803c080016f0be1b8802a08007d30068ac803008424c00660804e37003798800270524400040721bc0024080766900abfc80060806bbd0005288018080549d000d08805a08006a30024e480920800a1f13e4d0801808067270003e0803008083d500d600800c0eefd8000608001df026f84830620e2b001d2,
  0x80020b1b1cb0803c080976f001188801e0800a6700ff84806208024b5023168801808c5bbd00003880640753c0001e0804bb3012ec4801a08008050ff050802a086ad0f00004c800c080421f00b30c80881b239400320800f4d117a10801c11f2980002080327b05396c80280800083aa9cf4806c107b5c001e51dc500038081c45f0002e0806008022db00b36080ac1195c800020803bd1009d548028cf4254013a080015dd8980084bc2f73f8002208004a30efa8480123bfee000020800b5100cb9c806a04abc8000e0804e7903a634804e1d3950003a08002bd8d066c8030c2a444001e08000e311988080960804ec10006fc8162080178d056df0806e080033b011fcc801e080254b019b08802808059bd0027a8801e2ed214000608000b302ee60800e08764c00fc08057e5001d1480180801d3f0007b480100802d07000c8480ea1a1fd8007e0800737077c9480c233ee4800b40800c070ee6408262,
  0x92ce800300800a9700fa9880021254bc001e073f780052100025101409480141c3034002481756400180800107080035b06961d001208004eb0473b0803007fbb00028083c4810001808078080500303b670802a08001f71232ac80480855cc00300876cc01040800d3f021df4813e080df690001288502080007f080017f0bf9650096026c28018e08020ff00239c8042080063d003c0880280801369006858809202d79400360809b95002908804019d028007208057a90006e4800208001cd010070800405b5d8002a0800985003444800c080685d000234801e037b00006c08002517a4b588054093d80002408010f10045d88020b6d628002a0cc5fc00060804c93001d38805408021af018550812a08079a30003e482100d7b2c00085a20fc004c0a0e02500000c8030080f2770018e4803e0aa7b801200a4230f00000880f00800f071048b882f8080078b01309882000805551014588801c,
  0x207e4004e0895f210000188114297240003806d210004c080003b254568805002b4a8001679a31c002a0805e4501e408804a080c7310005cc8070ae737400260800359080036d00489900cc08970af0000408052ac8d74004a0800209014128806a080079f0f834c82de08008270040e882342ace90006c0800b47b4336881bc08095090083c0801e08002690266e4805e0801c81029f588036080061f027a5c8060080f7810008f48072034ea80024092aa8f00003081040819585001bc8800406a9e00060302160004208001a5019bfc800608012b900375080bc0afe98004608003d7b7939c802008001251e2ecc801208016f9000bf880220804577011d84800208019ed000a60806a08009552ad35c816283c5c800080802e1f01bd8886c0026638000a08133bd0022ec80140dc5dc001e08022210350c0809003efe00030080cff70056c0802e0860c55000054806e0800745002d5880a61ca8bc0042,
  0x65ea4000e1c34d8004808020771665c8829a023a64000a6ed930002009fa90002808006a300c5a0802a080af75000dec80120801115419148806e080029588d87c800c035a8c00227a8dd002f00808dad000230817eca4a0c002a0801d4b00f9c08008080db6b000490801c08000892a1db8805a021cb4006c08043250300cc80140804a6b0003a4814e08271130001388006b0319c004a080d687000428800a08012c10588e4802008d5df300001c80060577d8001c080018519257080060b4714003603b208003c080003508001eb15690100500801b650cb92080180a0993300001080a0af03500024c97f6804e26a880c00c44fdd0c01e6080026508c730804a0800d792f9ad48030cf1784001e0833be700016080348739d800262cbaa4001c03cf3c00aa3065600064191bf8001808000ad022f98801401a5000036080246700df3c8088,
  0x8000d316973480d20800eb137dbb0803e0807d330005ec822c08010fd003864829a6efb9800620801aa700700c800a098310001a0804ee90026cc80521c75c80026118084003608ee6d900002080240a944df00000880600e49e80036971dd403ae6dc4f0006c080586d000b98801008000c70779b8800e08015c502b8bc804008061ff0027cc801e080013d035a008048544ad0002c08001f300a04880881a06280014035da00178080223907125082be9686dc001401c88c00940802ce102727c803208067130026c0802808510710002d0804a956a4c001c29d5ac000608033670028388068046688002e080141b006f9c80d20800be90379088108080962f000888817c08594002da080a56100491480060806bdb000300802c0801583002e48802a049fb400042e440c002008004ff06a2ac80220801e010024a88014051b2000543b4808019e08008ef05f9a4804c,
  0x8006ad0033e080183edc7000240498b80046083588d0000b48014055d5c001c08012bf00213c804a9ec338003403dec0001a0229fc00ac0800d3f003ef480440800655141a7c803c0805a110075bc8028080b8cd000384801e080202d0b542880260801051003c94805286e728008c100000b407ae080f4080baaf0011e88276022df4004208008dd2eadd8811c0361700184080083f002658805cd9c91000760803bff010bcc80480c1efc002608008f5004558801c0813300050082eab900073081380c95c0026a02a45400160c57c0001e0896f40048080f9fd0002f48038080707900071c800c04349c025e0802629012fd081541c89d8003808361b500006880220b475c002c081b89f00016c803408017d5000e04809e0809517000a48801c0800065069d20805a080268101f55480e008018770019fc80040376d4008c32d49c002215ed18008a,
  0x8005db0114cc80140803a6d01502c800a0801b05004a8880020207340006080077300f518805203a6740062082296d00008080240cee88005a0c496c0040100002fac90ec802c08000496081f4802a056728001008008f900601880081d4e9800060801c13001bc4804e08018b9000e80802408131e7000328800c0801669002c6080720801a7b019e648006111c50008e08055ed0036fc8048080006b142d048006167448003c0ed300005c08e448001c856fb0002cc2451800063151dc00400800115a7ff4c80a405f59c001e0802ea30006088006031b1c002e14d0c00080080b69f008540800c0e0b2800220838a89000414801a088bd870000508046dcb414001e0802cef0017e8806e0800e753514fc80e80800fd900abb482b40860f2b000074820808047890006848006080b9b7003d6880120811e9100090c81220907d0015006179001a20806f830040148026,
  0x478bcc002c0803a870008e4801608015c105b2c080120e3afc000c12e63400260800cb9024698802e0f59f400180800aab00153c80a408698c002a08166a3000f708040080050b07dc10802c028fd80012cb0c14000a08000670e3d008078083abd70000f08110081efcb0002b083280800a1300366081884db97000b4080047f00ae9881de08005ad00594c80120816f37001bd880b6032a14003c080058149acb4800a0b8650004ab798e40006080349d075a3080ae0800bdd0a216c80060800d1f003ea880343758a0001208003d1083bbc808c08d343f00006480480801e6d00245c802e081d8af000f48803c18fcc0007e5e92fc00c261f7c000104f8ae0001819cc5000200e6690014e081d3e700009c8018080020b166e84806e080298f002ba88004080031347d780825843cb3001ce080061709dee484c80804df900408c803e0802ddf000758803c08004b108359080be,
  0x801b3b072a90807608000a301e4748018080007115558c804a080043fdb1c00802403edb80036080de4100058480240800fd90b621c801c08040eb03162c80620913849000028803cd84370001e08000676b0abc8082080036d00447081bc0800047080012503517902c04ec8a800340c2b50002008d6700052080226307d8a480380800b6501255c801e0892e1f0000a080b408014e7000b188346080d50d00018c8036080007f033300805017402000d80f2bf000fa03b73c003c0853d53000084801ab90ab0001808e3e79000020801008020c5044940801e080df4b006bdc801808001f701610480720803925075390817008858cd00005080480804c9900130080122817ac000a0800bdd00322880c8080016f1c310880b8080694700445881085cea88008c0af22000d60811c3b000c24801a03a3c0002e08019b50059f48078155cc400e6081e5bd000088801001a83801080418f8041645f31c0004,
  0x9ce09700001480409e373c001e0800313008c70803c0807075000e58804210d5ec014c0807721001604803042589c001837fedc00306aed24014808b4340096056e50019a080472300080c8306080013d0116b0827a080594d000edc807a0800b150249288070081239d002e9880020806e89000554801815c94c00160f5d480014080980b00b2c0803a7a05d4003e1b6f7000340802ce3000858800cc1dd90008a080360700d2cc80781327a4000806c3f400ca0809e2d0020b8806223684c003437b09c002408050a1000324800e08009a3844328804c029d00000e08013430056fc811a080d2a7004930807208175e10007b480407abc44013809285f300000c836089660403d4080bb4f0004b48006027988006a0800241d29f24800e08009d9008998801c0801855011640803802c99000220c048c00060dff800056088126f0001348012,
  0x2d5694007260fe7000b422504800060d9b3c00063cab900066040aac00080803605012a0c80220800e4b67bdb08026080817f002b7c8060049f1c00a608063e9003168801e0800151031a64801802e35c00240866ac002431e6240036088ed71000030801208017b3082a7c802a8b3d88008a0945e3100000c803c0754d400120801093001ba8804e08000ad191eec80060800551007ec080261cd92c000a08028810020a08044a23028005808032ad0014588504080074f0385208012080003d08000c5042c0d005a6fd8a80014080337900afa0803c08000e3080015b0cc71902ac08013bb001ab080e208021a1005514800e080cfd1001790804604eb64004e9a1358002002cb18006008001f3b39ae8802a080ac37001f6c803a08002bd647d008014083fffb0002a880e80800d85040ae880021dd3f4005408038470409dc80040bae4c000c080e203000684801a019e38001e,
  0x329ee4002205b35000248ec69800542a12c0001a0948c9700002c800a0572b8015005e30800367231ec0092080259d02654883422c2634005808571c0048080925700018c805001ca6c0004080113906f654806606dfb0000808014a1363c808022080274d00156c805a597228002008090df001d6880040802ec10017408018196a7000de080377f00059480ea07248000200800a7f09cf40803c080014b3c7648803a1cf4dc00ba01aca000300800cb3006d80804e080043f0246e4801e0800f0b47c868802c08015672ba9b08012035b04004e0800e1720bcf081b07063d0036c03a918024013d8a80210caeb68005808002d70d0ae880540260a000140677d80046082cca50003cc800606e82000360715bc000808be82300004c80121cfc000054080006108000ef02e8690076a6230c0008081a305000a648004,
  0x117d7c000a080abc10024308012116cdc00500837093000064804e080089b08a3d08126037ad401c8af16fc048c33f56c00280816d2700054c801e0822d69000930801e080035b0c978c80023bda7000103f3450007814f820000c0803a87057d98801a0801d99003c2c8070bd002400120442b0002a08000170800025bf895d00e60807d1b00073080d2080754d0018ec800408001370800335049d1d009003bbd400ba0806c830012f08140986e90001e3f7fcc001089c934001802325c00540800df34cceb480b608000a3080028711fad10004080032905911880960801ec1001e6c80ec01a37401ce0a9e6802d0080a86d003f8880241fbd40001808007133b3690801c02cbc8001e11b8cc0002080220903578880580800053071868808a0801ba7019b6c80542aa764001e06b250004208017a505f57480aa0809841002048800c08000fb08001251d0d8102640811c0f0025b880a2,
  0x80f763005484803208002ab0453b080a23571cc00c0080181d00cb548058235bcc00320800b2901b5a880120801e2b00517480100800c771b297c856a080fcc50010e08018080215f030a50806c8d0be80008080433902be08801c1e027000422200d4006e01ed9000460337a4001a08008ad0d74b0801c080b40b0016388002100000d08000b58a0ebd00640855a7b0001a4800e025b500012436c7c0048062194000a082f045000828801a29bb34002a0801c131642008048081523b000c10804e08419d500004c80424a55d00006bea4bc002e5a8fe80012d3257c005a080044500699081c41fe48803f40804a890068a08008081b92b001810809a187d7c0018889c5c008408131b30005dc809e08006bb002b58803608005090178648048a56b1400b2072c78008c0801d4b000a90804ecbee2c000a08001bb00d5c0805c0801e95002e2880a6937ddc002c,
  0x8010f126aca08018080032901c0d0801c0803f4105af1882a8118ee800160d1b5c000814da24000a080110b006be8808c08017b91d08c080580ab9f0005008019fd1829f080d002457000980801acf006c20801c08020ff00bc88810a0800f310037cc801206f7f000160802e85002f3480aa197e700058080d4f900210080d40803d1b006c2880640811eab000ab081b81d96200010080160907cb0080681fbd1000880dfb600044080368b005978803c08009232af560804c080012501fcc8800e080e61500416c802e41847000603f59d000d466099800de4707640244a3cc8c024e080b4490051588006080bf0b0028b4802208340d9000048804208001750ac29c803e29594800ba0668a4004836167c00280803b9b0012848018080141b002b2c806c0805cf90009fc809e2c10a0000a08edd4f00003c80e413c7c401380928ce700003c801208076db00abf0801e,
  0x8048ef001fb4808841d42c003c0802d4d002304805a0216a8003e080137b0082dc808e040bc00080081e71f0015408052240f9c008009e1129000014804e080003b08000d3752781007e3bfe1c03240800ef90047b48040083f2db00024c80120801a69054c18801e08226c00360800a8b00c2d08248081d15900062083deaf583c0040063b940008a22a74000404af64001e080062f00ca50801a69600400520227e8000c08bb061000060801a0800b570689848030080630500b134804808014e304982c8046080033d010ef08008080471703fc208040234a2000060809f6d006594803e3b2dd800160eb23c00060adee000c00682e000180804c01000390801206852c003095865c006e08022b7000d70805423f1080120561548004608a27c005a080035f080050b007f6900840802e3307722080e01afce00046080ee4f0008f480d208003470133508368,
  0x80081516d190800e2143fc00040803ea1000ccc80f26727a803406b2ab800b07a54d8001808075070002d8801c080006d080031d0f1fe100a406ada800308c5a1800160801c450099cc8024019e9c017608007c903459882f809b7a3f00001880060800167449ea4800201a858002a080092300ae14808a039f70008e080234500cb048006080018d1610e880320800a616f1abc8070083cb0300006c8170080356f016abc800a0800fef415b90803c083ce8000208009050420ec807008001cf01c17c8078093aa4100000c823001a044004e080737f0030b880760800337004fec80080814add0003c4802225b738001e0589d40062080083f03d2e88136082260d0000b4842c0802cff001a648092080017f00b420801008051c1001a408072080716300e3dc802c0362bc002208001cf104940802609326d900001480d21157b0000c08039fb0034e880700ab858002c08000b308002390c4d010018148d50001e,
  0x801ddb00623c801c038ff4001208045c70226f880540800a49007d1080ec0ef9d8007008000f1ca276880260804bbb000674807097e12c00120800d81003df880ae59fe7400200d8a6c002208001b10102a8806608031f7000dd4804e0801319028e0080144ab658000a08005f32d62f4801445c1340052080095f010428806c25692000180806fd7002970801a08000951263d480040801b2f08cbd480140bfaf8700000480120800337005cf880480551c800420802173096a24864c947514002005965c000c08020ff004d5c800408001cf7a940c80240800053080058f02bbe50044087a50900019c840601cf800012080032b084ef480840804799000ef480020809ce9008990801008115b10004b0800e0d1314007c0846eeb00006c800c187eb40002128600002a0379b4001e97a930002e05ed1c00180821d150001748038080c3ef0001f4800408499070003cc800846702c0076,
  0x8031db0044ec80280802e2d088c4480b45f6ab404b608001a30309a881c2080d12f00021c806202a5500178757fe0003008026050018c080260859b1f0001cc80cc025d84001e03bea000600ee520001c080033b657a38803c0800f0b03e1908018080075505e9808014241f48003c46306000060be7cc000c0801af3000e2480180801a210e4e9c806c08056ff0002a4801008631e50000848024080060717f07c801a6e7508001616b03c017c08029bf0e280484bc4f5eec0022235cc8004aa5f47c004616f488018e100001f6eeccc80d60800b7b0862b0801a080035922658c805406b50c001c01da0c0006024b700002081792d00067c8070023ed400080d4774000a0de28800488826480002b55d1c00ea080c109000d40804608264a9000174802a080332505c7608018080788b00039080b008007372099f0810808017950029c08576,
  0x6f2f00052080114706669c8014080076d043304801e080011501c9b8802208001a301088480500812c1f000754800408019150189cc83e0359eb400dc080690b01454480120800355004c8080661452cc000e080023b00a29880460e41d4006e0801bd90191b080ae08261cd000124802a0c6580000a08013ed3835bc807e993450001808070c30156c08042075bac000e080cde50002e0809046228000a2080078b00715c82a06a0bf4009c08027350577b4802a030070003a028d4c01dc0801b91000bec83ee0803f790007f88002080026b00c0d4804823cac400821ca67000087d0cc0001c0801597095808803c022290006c067e480020080151f183c3880160ae9e4003c01a424001e05bae8001a080582b0017a48016753ac8003e0b2ae400faa24938009e0800515ca612480787bf4e4001608006d95503b0806e08847db000034800c,
  0x212d3c003808066410028648040080254b00a704801e080059301c17080b4081d07b0005e8813208092d7010644811a080046909f630818617390400302a5c4c012e519f98034008004072af2e8801a0804337004844801808009e30043fc807606ceb8000c062940001a03d48c00181fb0dc001818cd7c0016080008b148200806c01c698003e08c366500001480de080003525fe10802e0800b1b001f8c80d20800119080013309b3110002d2286401e40c28ec00380801e1700385480e40980b401360d8a80026c0820c930000888018084c46b00005880422264a40028080e23d0002f4800c080013304491c803c0227f40018cd613400780fe784002604d2a800127729dc000a3ae3f0003208016cf00f08c80b20811c1d000108816208003d102082c81a012991c02500800ae751500480323a9b2000223a194c000e0294400018,
  0x80156b013884803e080160f3134788054473540000a0800239c24f9c80980808ddf0004248016bb87b004980800bb700b820826c3a9108003c8032f0000c01ec08000c0297a000160a288e900000c802c08370b100011c802e3f81c0001e0434dc00140817f0900031480460800481003630803238c21c00105bbd14004a01b4a8003c08006110bd1c0800aa2e6c400920956c80016080194500131481380800fd9008c1c82a608000d350d7208030080279b00d5c080b40813811000708802a14c19c002a080c1e1000d5080320800e1700359c8076080dee3000120808c0804a6b013228842a088c26d0000248006080125f044a1880260800df3477974801e507160003ab2c8fc00301000017080004fc27c6d002c1e367c002a080943f001520805808032750007b0804408000c5026368801e080fc0100017c803c064d5c0018080d9f700091c8012056d20013208043f1001aec8010,
  0x8001b108003130378dd000a031ab800263c724c001c080b07d0001bc80067efac80038149768000a0803be10033cc815c09d3bc300000c841c39f79c01481002b4001a080ef1b0001f0801859ef4000240805aa300b03880186036b80072080f44b002ad4800a0812f83000150805a1e389400300396fc01520358d800100800d13048618810a01e4c4004e23cc78010e0f3c340036080159700544080160801dc501f4c480420eb7d0007a080854b0009d48084ba6a04004c081994b0000b4801e08002411f20c080720800f59177f8480360e8230025408006477255a880a008039cd0076f880aa08001990f28f4826808033ad006dec810e2441b8000c248c70001a68692c004208410ab0000988058083358001a052cf400061086b800220800a7b00234c80560801c3d006718809c0800a9900b360801e715b4c01200208fc0040,
  0x80448f00d12c80820fc858000208fe9c003a08013f3005e8080600228c000020801181052e2c803c0ebba40016080014b034548805a5efc740062080215f00c3a0809402f5980072080092502d18c80d20800449bb0950878206a3dc0024080228709770c804608005110f53e880300c2a48000608009c7016ac4800ea869b00018080139303d3a0800a0617ac00260802afb01e500802208008a500cc54801493ebc40090080127d019b94802e081d9530002b8802602f3e4008e08001eb0083d080320800c77270d9c80f0080094302441c8046d39da000329b590c002e08012230140a08048d0677002f4acf2a8011a082049100083482cabc65200038938ff00004021b5800563dcf84002a0802d3b00e728803008005ad32ecb88036d202a400760803f59007fb0817a01f6bc002a0800e3b0436c880ec3366b001080800251025b80805a,
  0x80636700104c81da080230900e61881d20800d1f001b84813208007e11a81a0811c021c980042080006d080013302ff450004a74564004e08059ed0009c0816a0fa73c019e08e10b3000010804c09ff18003208042430005fc804290ac90001e6d83640028083e3d10001a48018050cdc004e083258d00004880300800191081b288032032c4400280800257333114808a08001f32137b0805608005990dd2e480d601c1b8012e0fb98c00825c9928003e08002e30252f481f2080010108001cd029609021622efdc02ac0800449005e0c8010080049d01ce9c8024080028d006aa4803003dc14003c08118a9000abc804a08004ff0182c0808408006b964a7b8801c0840000012080158f009dbc8002040f18008208043ed00bd6c8008080035b97bcec805e0470e800ba08004e102d21c801845b43c001808481330000cc800e6f258800820801115001b9c8008081774f0006048034080060702e2b48050,
  0x80dbaf00655880420808095001e8483e6080158f00a10881ce230e84000608007cd004e70802a995e84002e08002875f9640802c083acdb00041881b008006bba070488054084e0970000e0800a080050b009774803c080069d3957548006080163310672881026f111c009c080d493000a2c806608019810279c0801e080184d11ed4c8012080011908001252ee2a100560807f6300f6ec8060080044f0089bc805808005c90041f480020283c0000c02e328002a38ee8c0010080c911001b6c80120802fab010d70803e0801b250140b4802a08004fd0a6340821a08018491a6364803009ad77f00000c801820f6dc003c0800b0304656c803c025c1405c0af4bfc00247b9ea40004028f44000608004c7a20d50803c08001bb15aba88008080169f0a7608802a08157e50001f480363d72b800044805a000920800a75176b54800608002512bb5b0803a11c2ec0020080022300814c80226025c800360800b292228dc8038,
  0x80004f08003730c5701002608001c90337b480c608018c10020f8806408010bb003660802cbe94380030024f58005808001d300cdc881b608003ad04c164800608006cd046f80805618e174005808009e3001d1c800c02637c031e15891000f0d7f010000215bfe40012293be800220ceeec001e036e580006080010d148efc80206c6ca400d202055800180800623834db880d206cd3c007e487c18023e0d4f4c00f6080bd590001e0806e080c2110010cc805402efdc0010080017f08002bd016a1d000230dbc8004c05c460005c0336080016089ab4001e0802287001ec08050058d2000de05ddac003c080044982b8b48108792a2400723044f8002e080006b074e2c815e18e42000720800727012e8480de0800ef90b4d40804602d2ac00780c1ecc007808332ef0000e480120800fbb02949080120800c9103c30c8012,
  0x6651cc003c0bb86c002608006cd1adb788036080060701a86c80422681f8003c0809aeb002080804608001e700fb7c8018080b633001b3c802c029f0c003c025064000c080570101a55480c61673f000340800bcf6c112880e02620180072081a9150011fc804c3bd66c04a008026690050e4816c0808d710029c480440800a13047dec8012022fb8000a0801df900144c8048084969300003c800e584db80010080006108001f7044a4900c2084a8ff0001848040081dee70002dc8024069c9c002408f3f4002a04fe60001ac5b9f400ac3cbd24015c0802e6f01cbb480383385340010080003db72d848020028bdc006608005a70eb040802406fab80064080069d017bb08194d247a8009c1b4bd0010808011a1117f4082b808003cb00dcf0803a0ec40c004208002bd0eb308804408006df00fdd0802e08001f707d7cc8006080028708002a500ac69009214c2240022,
  0x979754001c7ddf24003e080028700f680800a05b2cc002c080330700c80c80a60870a8003808077b3000a28802ad56a94002e080033d037c38806650c90400da210988005e86484c00f8083fca100006483be080116905040080380809a9100c6b0803a080157f003b648230081f18300036480100800859c139ec81040813153003adc800a087514900018080e00818ffd0005c080288ac7b000300bbe900068080da510002c08024080266f0a3a48804e31f9040018080903700055c802808085a30144e480a20800c772876588042082ccc9000564812e043bb8008208002c50c82d4804808000e901070480360e4558001a38fd4402e8080efe10022ac84620844c17000050802a0c88cc004e0800355107200800a05d0fc004eb78250003c08080f5005178802408001fd080020b033e7100300802f2900075080563085e400347eadc4004807242c00c008034570005948030,
  0x8008f9019194802008198bf000ab4804009c406300000c8006080052f2843d0801e0a2684002008011d104b184802a080017f029800801e5d763c000614a2f8001208001f302ba248084080286702dfdc804e1414300036080d7a100073481180aa724006e0800551007c18801e0cf49c02040800bdd0072ac82442ddc74021ec1151000ca080009738337c806c08000b302dd5c80202d0f34005a080363b00059080e83156c00014080240b024c8880e2a90254000c080a67300041480388aaaec002e080015d0192f0801e0800551533754804a08024dd024b608040080006b16abe08020164da000c4066198002608007c9001ef4802808080a5000534802ca29b2400069f6608004c08000e9b622c0830801d29005da0816df300162c801408025190757848070be78140012080d2fb001110801e08000bf080016702415d002c0801b6b0055f480160887be70000908006080c3070007448068,
  0x5869bc004829fdcc000eba0368002e1299e40008a8af54001c37a58c0018080754d000d8c808008016cf17b6cc8016080052701ebe88014080074b0e62a0802e0807d45000294800e075308006a48c7a400141215c400342036dc000c08006ad071094808608019db0303a080b8845970001a244a8407c2080028d012848805e080085100f414800608008bf1a1f9080060800edb002bd480660800a9f006468803808015c516df488022080032b00699c80143fc0ac001c0803127002e2c80300800a7fa2d1dc80322c3d8000280899b6b000030801404c508000c080159b066670805208004d504ece4801409b50400340803c4f060f0c8074100002b1751ec816c08019ab002c1c808a0800a61016d58835a080015b0122dc802a080009d0515a0800808001990e3170802a08041ef00c3748096080079d01aed0803c08000c10557d8805808041e700a668802a082913700009c808aaac1c00012,
  0x657e400f00800277007a34806e080035f20ed18801807fe88001c080c96b0038408002252dac000608062ad018a90805a025714000a083801b000048802a08001011017248020080bc230060bc801cc0ee14002a08006c52b675880384510b800820809acf000f6c81bc08038e300e9dc84e266cbd8002808ee637000018802a08016c300239480302f53bc0026081cab70005788012082bccf0000bc804c1ee3c400320d9bc80118966e88019e08002330071f4812e0801d7104a7e0801c078b880006028044001a080100f020dc880220829c15000084800e5450c80036080229100827c80580851a6f0000b480261ad3e0007086a2400054080030100da88806008025e1001ba8804a0804f85001f348012080be070003a08034081e4610002e88054030330002c13833800883c80280386080b91d0053d4825209afb802f46882100028066e400066,
  0x80042702e02c8086095698007c080083f004aa080de08001b7080038b008b750062080ae000608f512000580800eb1296310805648bbb40072080040924e56084cc08004b101b0a8800c19a6700060c71610000c08004c1003b8880200800e6b01cf188076084bbd700003c80e608000654703608160022f20000208000c707f46c8078080030161199c8022081228d000a3880b60800a57009efc801808005ad00c2b4802808041f901a6c4805a0d20d80012217ddc005c08004ff9a9d9c801e62f150001c08000e5035268800266bb04001e0802f0b0491f8801216c1540010638a9c0020d85dec000402b65c0104082149f0004b480a00800e17030eac84a408013eb006b3480080b48fc00300812373000644800606e56000120803d33000fa48010080050329d62481285ad45400a6080134f0c774081d6080161501adec80220805fb30073b0802cbcdf2800060e62340004,
  0x80121d079f14800e0809d0100e3c080e80839d6100045080302882d00578080636d0004a0804c08c472d000048804808000a3b03718800e080062306eaa480221854a8000267ec7400d6080161500cf78802405cee000a408013d9015878802401aef0000c2703c800300800119080023301dd590018086140b00018880460825fd9000f6c80aa7bf428024a0806fbf000834805002b12400220800175090ed080320800a7b001bd48040080346900555c81802d1f44000608006f1027ae085100800469004f80800808004cf00caf0800c081ca0b000238808aa7e4fc003c08088ed005d2c80063cbfc0001e01ce6400221e8c4000a2023034005a3427f8005608011390028b48066099bdbd00001080120800c5b01070c801864b22c003c08003ad020dc480042e233c000e08007cd0398e0801e02a7f40070080134501fb548044b5cc34020419f874000425e36c00e4,
  0x800713c8d5ac8030080017f016f7480200800373009524800a08000bf064c08802a095759500000c801408624a100023c806c0800a31002b34803603278800121def040042080114700baa0804608000d3237204805402658c0006080013939b9a0800e02368c00fa08000a303c27080240802f750027a8802a0800a81004074808408c7bb30000848008080d10300017c8064080008914b284804ea924f80060080049301f3988006060c84011ac0bb9801ec081dd610002a081fe0cf18c01c808008510a0104804808008e9807b1c801a091a90000c08149db001e2880907cc04800d6080a5a3009834821e0800185080045d028371000c033418003a0dce240050833164003c1c663c007008018710044f4800208005ab6c00b8804e080fc61000e5c801e0801169001730801c08000e5080028708e1e9002008001f34bb1e88024026f3000540807dfb0008a8800608001b1200dec804002184c001401aee4004c,
  0x802f45003fa0808208005950079bc803804fd2c00a608002bd0140a08354081021700046882ae08053db000aac802e36e10000060bad74002a08001bb0bd7208026080509f02b264808201a310001802fa600032082060b000a84806a1c24380008bb49980006085ed9300014c8130080261502e7dc802c1b2144006c459b9c00a8039fdc0010080006d1bf9fc80440801a1721062c80e40be6cc00cc0886e2d0000ac80ee08c144d000018802693920c003c08028310026fc806408011830ca0bc80780800cbb09dfbc815e029810007008021c10165f0825408165c7001bc880340800529381c60802c0800305d5cb38806008003a91b6d18805808001eb02d918807e08754c00362ef350007ea0eb7c004a080008b021a6080960251b400220926dd90000308026030fac0066084be6300005880280795480362080ace10009f482d64c94080186bc29340088,
  0x800f290152f482761c06c800620817c6300220480101557cc001808009a99b183480020e95300054080788b008378805e17196c00c608002c50e8bc0800c061d8800b008099e5004d1880220850ba50001148006023808008c0800239080026b0170e1000c08000df1880a8803c080008b067bb0801e03ebac0036080269b0bd2f8803023b4980006080062b01294c801e426e00020421e7080004080112d00255086ba83fd9c00140419ec00040800709345054800e058ff00018080405d004c00807e0805683004e1c801e08044a501bbd8802856d5e800680800e57014b58801c08001750121b08026161234000a08b009300003080902327d00006082209f0011dc803c0802807000684803e080059f00505080180800dfd034fc080040800fa30150d8805c0801a69003200803c0832e690007a880181af4b8014809b968300001880b00800925001b38816c449f100014081270d001bb88024,
  0x8104090048bc801e0802ff90011308018080006d02908080720804561003704803484a8b400541763ac00080b90e390000048048085510f0002d4808a06b6d80006085b0cf0000a48006de034000180261d000240889580060078a280028080238303b088804808351eb0007c8808c03c3b001860807e6b00d25c804808291050000d48054a6f7e4014a27ce38008408de47300005080300485f00022080010d104bec80a2161298002404d580001e4c87a4000e0398380166082241d00078c809208042c5002398813008032c9022098800c1f50c001220800b47035b3c804c0800ed5038f0481b2087c37f000080805e0f7764000c080229d0213cc80500809df10022c4801677a1e0003e080452b00532c80181a9c9c00340805c4b0033cc80320800821001dd880e4102ee0008e029e14003203b4200058080156b00a110802cc289a80232,
  0x8aed81000090803208059e30003448012080151f04a3788024020380005e082498b00107480a808003370800515011ae500260a75d5b000008809004595800940800269c1d9a080501e58c000a0080017b8e0800804408016250024f8807c08022090ec28080d8a10790016408031c3005018803c03dd30002e080004f5acd14817611fea8042a08a73ad00003c80f008e828f00003c804e0800859004188805ca98bc000340800175073db8803891dd9800600800ae53021888036ac615c00fc0208dc00d60800bb71c828880183773b8003e02d35c00520800551010a28802608037c9015c3480c60800c61080290800608007ed6266e4806c080048103250c80640805b3d02378480a2080016108001e710890101b6080026b02793c803c080006108000ad061fed000867459400040836b8300026480b40805da901b53481140801c99000f3c808037438c02260801e4900472881a408008a50049e0802a08001b15f8aac800208576bf000088804e,
  0x80015b41ab70809212676400100801933002f1c804a05d5a8000a7194fc001a09fbf0003a0801319086eec80020801b830774988192082e5010000f4833408112b1000174805025a44401720800f0b013728800636249c003201f7f800340800251013fb084a60512fc002a0804fff0265f0801c07492800080800c310127588024080564d003bc080220804c5703a7f4800e74282000580801fb5018330801e0800943075fe480180806c29000edc8068080551b010b748010094c9f5000024803c080084111e2cc8014080074b03df34801004275c0008ada6a40046080158f08cb08809c080017f048840806c04b3a802060800107041f14816c6f67140236080179b001ec8829208001395aa8cc80420800095031e3080060453e40002080011b00d4e0800c081c9af0003f8805a05a5fc000606cae80106082f14f00006c80240803ee10025d4800e04970801186227e8000c,
  0x800fb5007cc880060cf9b401260e9490011473e3780144118b60005a08001df5ede7481bc081f7330001bc807a0804be3002b0080060ced74002a5c7da00048178930024a080442900495c822a709b38004c08008ada126b0800c0801fa5092c28809c311c40003e04426400300237f4007c02accc00200812d51000484801808049e10005cc800c30910c001e035a9800ac6ecd9000624668ec000a832278002c0251e000d00202800198081c2310000f080da0278fc016019916402600506bc00dc0801b7317bc8c804202c8e0006c02b3c8007818b6e8001206fb1c000211c7b0002a5d57ac00240801e250412e480181c8754005410f74402160801f850016f0811a08c575500001c804208010bb00bba8800403a530003c080035508009d9004879003606aa4c001e,
  0xc40ca80016082746f000f3c80bc0d38dc01f841870c0286057618000608021a1001254803824c03400520f706800260804d4101771480540800ed541063c802e2000005dcd3e88138080b6570004988038080ac93001a7880106d4da8002c3fb080003636014c00c6d819b80294080101f2f422081020694540040204f84008a0830a9900025880089bcc6800100613f80036340e3c014a080061f19b22880cc080684b00150081fa02d82c013c5135dc011415183c005c05122c003c09aa6c00b20800133080038f03dba900c235c2f4000408002a512eba48050082b97f0001ac800601e1a0001008000a3080015b03d681002608004cd116f9c804208076b5002b308058cb2200019a08805a30000d480ba195f8800540800779031cf0802406ba28007074d5880008745118000408005650284d0800c49eee80018,
  0x923553000020804e08069a3005c4480160a855800440800e57020030804608e29c007208005772f2020800e31a0d40024022f840058035cc400247d7c8400c0081abeb00120c802a08000e5080017b017df1005608a52c0040080a2a90001bc800808026c30016e4801608bde803620802a6b000d2480ca0835ec90000f0814c048dd80016080125f0afaf4825e081f8250000f0803e0c710c002a08007bb002aa0802408003d75ccee880180800c73496f488006274afc007208011d105b5e8804c0818e830001e0800c354258007e4b0c2400140810cd5001064802408041bd0011fc804208006a32d9bc8805891942800980801337000de880b20800f0d01308c80d208005b3029610810a0802225000854805819625403660800083080040f0218a1003e448b64004e391aa8000614746400422ed8e8004e24d4740034080875b013c44803c6592ec00387e6db40012,
  0x8095e90004f88018887ec80032dbbeac000a08005db019b60803221ff1c018407eaa403360801a4d01855881c2080899b00075c8014080091d1be5c4801e38fba00010050b80002c08000fb080015d25e9e9000a08015c1252774801408042f100bd34801656604000a84e90f0008008010e711cc90807208036ad003cd4809011314c003c02261c005a023d400024277058001018148800080800f0700cbd880188c12c8002a082a2c006a0f4fb00032032adc003a080d823003ca8827c0801ab9000ae0806e081d3510000a4813c0803e77049a34803e1612100024080762d00023880be080191510479c805608000e320ac20815a0e39040050685f9c004e0806a93000310800abca834002008001d396044c802a08005b3594038821408003ad196b60808003cda0006c08ce8800a80833fb5000148806608005ad1719d480d008008050047dc8176,
  0x7106bc005e156df8008c033dd0002a080a37b00dcfc809608041b7000490800601b1fc00340c953400de089feff000060813208001b742afa4811c0e05cc0202d4874001640e2d680112085ec1500006c811a0803f91002b2080120bafe4004a08161e70000b880240800151d1f12080fa01f6140056111e00009008010af0098e0807c0995aed00001880080e5d08000408034ff0052b0807e0804cf10004ec800c080058108bb9c800c09336c00562e7ea80054081bc9b001a30817202daec0008081fdf9000494802e080004705ca0080ba082a2d700093c850608004fd675e8081440801a11008c48801806f2f8000c08000fb0fb270800a080f4210014dc80d2080015d7a140880122252dc006008008cb0094bc8072080002508001370ee7710126a7acfc001402a8540006080041b1faf308006085fdb500005c80c60c38f8000c10e8000046034fa40036,
  0x8031a90006fc80840209dc00f01a42f401a4022d7c03f2391298007e0801ad70373fc8048081dae90000ec80880800a3101c47c80140806011005054800a08121000200800de70090b080167c59b400028a44c00046d561a400a8750474006ca79bbc01b808002ab00d444801e9b1c200036089d53b0000ac811211d210004a7f136c001208000b3080025707712900220fa0bc0008089fd130000bc801c08252af000f3c800c60f4d4002a07962000140806ca1000aa881441990d00064021c18002c080637d00029080780802c3900d46080c408027c107cb18801e4bf2ac038408005f300d43480980800b93001acc83460806b95001908813208004a9156b1c80500800d2d00250c80122b9a5000340807393000be88024080028d080059500d201006e08019ed0111348064080048b03d374800e080006508000bf04c3c10010080004908000b3066121002cc1acd800060207c4006c,
  0x4063401ce08005bf60b6c88226035e740120080a4cb0024b48066a309e0008c0d51580094070320000608cd9af000024800e08027350021f880100800fd100d5a8804208005090317c48044cf025c002a03c818014e0801d351a68d4805c1dd3dc00720a41800120080025702204080100819213000ba0806608453950000b48018080250100a6bc807208c4c00002080321d01624c80040803ba5020f34810a08006230177a0803a080007f1a3b44812818cfbc04a402448400e8080cc0d00501c805408074b101acc4803c0800c5f010e548018bfd5ac003c080015d03897c800601d43000020815661000ba480462437e000800373a0013205f66c00780e3c8c003a0ae4680006080534b00654c803c789744003e092c5f90000288016032a5400324409680048080fe050002388006d3c6c4003008acbad00004c804808006bb169c0c8070,
  0xd979c0030891ca4008808051df0012b4805008021e501c27c803c25837401840e2c2c009608ad3d5000060804209eb89f00000c826415570c00da08040f90450e080060e803c0040082149700104480685c4f8c002a22fd90001c77bff8006e08017b3038474806c13d9cc00520f0c6000c00808c1d0002a0810a077ccc01d8406854007a03d4d8004608b7dc300002480080808e8d0014748006a89e80003423bab80020256f18008836cbe8015e080151104fdfc84e634f24000120803ae100de94801e100720002a0800067453eb4800a1249380048076a8800540b76c000364e3ce4009808006d9003ddc802e080008b08001cf078ca90002052ec400340803fdd000714803027db54000c040bcc00120800dcd026c408050a21b20001c080061f01c458805079c9a8005827bda800c2,
  0x833b59000090801a025ed4005817df9c0012084d755000078804827f88804880800ceb0015c8804c08035c306db908002081059d0011bc801608314b3000180800c08000c5028068806c08077a700345080060ded74005a47727001f408001b737c448802a076804001c0ac53c000208012b501461880187b95d8001c08007b5284730808008429ef000230800a1cb36c00120802cef02b5a8812c1ea3e00068749a70003a080134300434480680593fc0234080099b01672c845a08006df00c93080085411e0003a740f64000208010c92b5c2880160807663001efc802a0f8e680006a1ba1c004802e26c003e09298470000108012a1b424004c084995b0000cc80ce5e782800181bd508000c1373b000d608114c10008dc804a0993db9000010814208032cb001464805a0800209013c6880120ab384005408001a3080041b00e215004884305401a0,
  0x83618000612a72401c208003cb216ed880460217ec00da204808004e080008903436480460800269be38908014021bd8004604f1dc00aa0811e5d00336880b208006d30b66c480660832003000348808c4e1100000c0800805c231088076519e4c005c02366c001608009070051a8801a0fb6e4004e0f4b08000405f1c0018c0831d830004f8818804c6a80166080006108003a1029fad00e60780800022a7feec00120854dc700016880980808a6d001e6880120801a0300538481c210c0c0017a08032f900681481a828d9dc00320810efb0036988076080795700cbac8014080003d060cd480360800fb302bdf8803c082c4970006a0806a167754001214ac78004808001fd08707880504fecc800643f6e700018747d80006008003358523c0803c080022308002570351d900360d029c006e3f6a0001d4081a9a1000158817e21333c0036,
  0x10dee0005c02957807540801e8900078080da50bb4c00105320d400543268bc004a080017501b7d0805878e4c0000e7ab49c00100806e1501a2d48020474ff40024080d013002c1480180824fb500013c806608002ef00850080047b14580006c0d3bc00126c94c80060acf7580002080023908004bd01007d01c623080800b00800b9940f448800a0800a3101fdc480120803bc306cc6080061d6004001809c7ed500000c804808000df080020901fa0500c00816b0d00078c802a082662d00054080141160f8005409400830000108018050540005208003052f2bfc820404a66400f00827dbb000b7c80de08010bb13a9588368080184d005f38801c08008330e60d0802095fff000220bb944002008031c300134c801823cf8c0046080059f05535080081edd20005a572c24003cbf50ac001002e584002c08008bf02035480a608db100014,
  0x8033d3038f2880240805d4f0007b080fc08629b100007880540800133080042d0157b10018080009d08003fb069a81005a080ca4b000bc480180803bf50033fc8012080002908002a107bc790030080017b080032b011fe9000e676ea400b43fd15c00700802c7700050480382a0db4000a080007108002870753f1000e0801fff031514803c0219ac003c0623d4003608bc58007208c21c700001c805808042850024cc80181000013407904815c0803a1302e2e4812838e7fc00340821cdd0007448654080f4a300012c815e1b2920007008171430000c080080801afb005e10800c0a46023000008800c08000ad03850080040801327007578801a2767b40012044c2000600801c2b002ae0804608004b100c5dc8018080e6e9004d4c809e71f138002806a608006203b22400040812b6900114c801ec20eb0004805ee00003c08001fd007db88092024194001e08120df0002f8806c14e7f0004c0800397336a38803204624c003a,
  0x7c2bf400080800b4700f74c809c2c85d4001808041f900395c808a0801bef0030988120087688011a5298c401f25cd260018608000df1a121482dc0834e1f00017c806c569a5c001627a3f8003c080002b08002950cf121004808020a101401080301c8630001e0800ad9005424802a082386700066080200800eb70cf3e0801c14cce8001e0200c4000808e98d900001480ac0800b9308246480bc054f4c001e085e9af0001908040085530003c08016250139f8803c0801b6b00bbe0801402d998008208b62b7000084803c0804681004dac8024080044f13806c8048080770300042c80c00fb79c00c608016ed001308808a08000e3098cc48002494f000058028f5000480800d2d2bcbc080b609f3d4004e08003f1006d28804208001fd00d2a482ee06216802640800ec300325082947b84c8000a0801b55001194800c03402c008408041930028a48032056ab0001c,
  0x8001cd0800223009a150002080dd9b0001d88042080486b01769c8030020f24002a0800cf70ac0d08054033508004c080144d00c030800e0209bc00a607816800021ae204000630069800060800b5100525480ae063d700018080003b0800119066c81003008000c101c8e0803a1d8f2c004a0810f030004488012047cfc00300842a5d00031480160801723005898803c080468d00a2308026080281f002cbc80640fd614000e0fc5c000e20d439400380801df5044b6c8046080074b004e00802c0b9b88044e08025cd0c312c84f80800b89001ddc8060080abc1001584801408063c1008744804c9313d4000808004a93807bc8060b6b7ec0040194a0c0026062c000018045d90000405d4c800062b5aa40006085d06d0002d080260850da3000284802a080263b0115d080520805dc7001d6480304cbd8c000ed163f000460556ec00262685e800ca,
  0x40584c00d24fdf40002408001f3044c58803008005cf0076f8800c592200004a08069b5000364800c0800a390454ac803007fc94001808050d502e37c801e08003e500bac8800a167bd4001e548d18008c0801d89000ee080060c017c000438cb44001e084a22100045080aa084eded000134805808001190800359021ad500020804e95001118802a080076d0713bc80060800161026d688078254e2800460800067500c9484400800d030043dc82e0080443b01884c809e125dd00034864e8800ba082f3990001a481b608020e30f3be8801ea4e374009284efa8001e0805347000bec800604ad80002823a4b0000c081ad23001db88038041af8002a0801c4b001234801208257630000b080160806f9d003624800e180001f13bff88010b1d938000259ede400a855b3c401060a2df805ac08004ff00b7908024089885100007880860800be90016fc803608046c70008308022,
  0x82fcb100055080520801fe7005c64801a0803aa5002db88034389eb0012e39c154009c08132af0005bc800608001c9049990800470021800660200940026a256b000280801511004c208006b55da4007e0801931043d28800c08000ef02a3c080840801c2b00343880320800101080010f021efd022c33f144000c080013d017f7c8008722b6c0018080074fa2d4cc8450042cec023a2779900126762724001004d514001e1cbe8800600800b93004c38806007b31800120800e570db7ec801809a63ed00000c80128ffd900018080006b152c40805637c01c00120215f0000c08005d18a88d8800a79575c00480815c6500141c80200c298c000a08a19110000608012080d0ff00405c80320642e80012080474d0003d48070080043f02b6a480c80809e5100643481780993ab900000c853c37f64c0250080084100ab548036080023b0305108026080ba0d0062448010,
  0x561000007ea2f48c000e02d7d800880803e57000d68802c026d80009602ef4c03d608e0b0300001881140800061080017502e681002008025b10031c080340801e7101c8a8802c080033d07f18080829e9b8c00060e8ef000560800abd25f774804ea59c080060080831b000548808a08002a10207bc802404760c00465e2480024e03f2ec01422c4de000a8844c50001e5780c4000208139b5000910803c08000e5011ff8802a08176f50001c4802e041c880014080298707c580801e08032e9000c0480c008005ad051dc48004084961900017480241197fc0002082f543000070812a0299dc02ba0809e810060c881ec0804a6b000410800a08004cf0077c48002022a4800288e10b8004808fb0e900004880a8080161b2350f8809c1ea2f003ec22da28004808005e7051e088028080016f00c6d8804408033a1000610801c08002f5b554c8800c080010d1716c08008,
  0x8372950000b880649ffdb000081b05c0000608073c9001d0c800a01a760022a0890de500007486d2085f44f00005881060801a0500f99c802c036514009608114eb0049b8800a03987c001208000b501eae08006095ade900000c803c4cbedc0002030a4800160800a9900276c80500af07c000a081654300037880447f4950001e087c261000064808e08000e51346588026021a340012b1e788004c035d30008a2a0f0c0134bc65c4007c02d78c00720807991019d28800c0801ba701392080320c736c002a06df78009408000431101c081b88b213002aa0800f4d0204b480ba0800a67001c0880660459fc00fe0df94000585142900030080028dc2b5f0804a07327c0082019f080006080064708c58c80125256a800020783ac0102080b21f005ce0805a08022e50019ac803c0800a4900895c807e1ae6d8001c,
  0x362f7c000e1129d000041d4918009602283c00420800bb902db2880240813e77000ff080080814227000160806a1b524400ba0efe98004a080c85700576480420809275000500801c2baaa800420804f6302756480140808c3b01055c8154080b5870007a4801808002ab4da93c81100ab3ec0252a63e800004080094f003528846e5622fc00381b7d14008808006b9452664800e0800bb712dc00808408057610275d880342e7550001a08010fd06d5bc80180808b0d0002cc8060204484000a03e0e8005408474830003f080d209618c00485091fc00120801faf00b4a8806c082af01000780806e173fa400b80800df301686c807e0800065092568801e0817437000c6c8014080160f01ee24800a08074e70003c0803604577400600803ab700a35c803c0c993c001408004250098e480040ba744000e0802a13021a30807008016190276f080122e94f4001a,
  0x1b63c0006056280000808015cd3226108016080059900708c80c803f224004c0800823031c2c80020e48a8001e76dbcc00109ad574000c0800b5700e75480180814ab3001e548014059e240060080135d0010f4800a0800d690e4e5880120805d9500858c802024e6cc0094080011501be64800c0569dc00b608000bf0800277025e090136083820f00009c801e0579c0007e0df254000685fe48002408004a9019050801408001198214c8800a04f254004a1594a001ae023f94004a0800283080040900fcb1001808014e301828080be4c04ac002606c3b8000a0c68f4009608000bf08000e509337900d408003df0082d0808a080277300cea481ec0e77c4012c0811083001d3c822e02b43001a2b089bc00241abcd4001207ea800044080be150002088004080016705601080361743cc0020095556f00001480340b66040098074a4c0010,
  0x1b0084001a08002cf0800515009381005402054800101ac3b800a25e5264002608703030001b8807676e084002ac12e88005c0812bd100083080e408003d764430880ca09c444002a763c80004e080030550f40c801e082169d0003d880da56a52c010608020890ee668830808021a104034880460801ee310e54c802c08008ad007ccc803a0d188000c8080340f01379080b456c36800a0080058f08554880120288b4000e08071d10003b880700800593004cc880e40824ee9000660806c25c5d8003c08363010002d080541790b800080801241002368805a803314000cbfe094001c080120d00d224806010000832249048014080148d0010948006080139f019ca080300c730001aa08000a30800101019625075401c44c0030080247f000dbc806c17eddc00082c8d2400180b498c002a0800359080079f004319004e0334e4001e081fd2d0002e0803adbd65c0030,
  0x80082700403880440801039003d00800a09948c000c3f00840008b3698c00c4080023946505480080805f9500e1f48046790e60007e56844c000608aa03b000018800e0d444c001e08042e30313c080521d0a9c002c08002f9080048b006afd0186105ed800460802897002844812208256130008188010080969d000258802a080737f00027c800811289400220801ac9000c608024b204580020a762b800a80804b6503cc58815411c6a0007a2c6e04054404d814003e0800425063028806a0945439000024801e135d380020262ac8001c87f8a00020209fe0000c02f7c800520843fc004e4455180134080b1f5002260800a0804eaf00bff480260804db1006dc080107d346000780802947000f90805008000ad080043f0302b1007e032c6c01f8509e1c0118d0217400aa08000a7080015b145421001c061b1800a2081561f00093c8078,
  0x80626500d48c8040160e0c008cb8edc40054080006b0800655037095005a6a8e60002e08060ad000ef4800e487f28004c08021f1006c30800c0da688009608001677855148090080485500f1d4810e1c611000aa02bd1405041780dc0114714a84006023e04c003a36e658000608016550041948042080023b007ff880544f4b20001e6cb28c0090080156b33e8448036650988001e6a39ec000809c82400580800a130cbf4c800c09153c001812377400a8080e833000fcc803201ade001c81b4ed0000c080094d0fb2e880360567f400400800e7d0853bc801808fa2c7000054803c053eec008a02ed10004804e240004e0821b1700074480120804297001080801a0803e110009bc802e0800d813e2470805c0801f0f00ee18802808006cd03d038801e0801f010180b486fe2339f0000608059db00272c8052875a00003c,
  0x802225080dfc803c080016f0978e480ba2d24f0002c080014b0800347012159006a082dc0100018c80600808edb000e4c804e768dc8002018daa8006408000a701cd4081083140d001be020fbc0162080dc9d0007f0811e4fbdd4011008ef3c002e08cba53000018807e0800eef002c6481320af758000e08001eb01384c80941247ac00206e7fac0042084088b000190807c08004d5210348800e0804c210005e480820219780020080178d01cf48806c080050b00eb60807201a9fc0064080d565005a848008080215f017d04801c08044a50012e480543947c401b6080017b00b74883e00861f9d000038812a0806839006234802a080142f144270806219fe740036080045d149800808215648c00500801bd100434c80ee0800dd3006780809c16e1c8000c02c01000a41d49680004033960002c47ade8004c080310000e0479e4000601ff8800ba,
  0x8021d7002204801808694a30000ac80ba08000c108001390e9f790064080254b10614080da032ad40006080017b0d32808208941c7002a005e290000801b3e0003c221c380048080003b080013706e1b900d06c2ad803eadc3d04000e0800ffb1c61488004055f8000060805b9700312c80122edf70003c023508006008005ab015b8880860800851047804802e102450003808003370a43c08006080229d10660c8078080013d214abc804e056588007223c08c0070080098512e154803801d114008402e4e4003a080008908000ef1043e9007a0808a230001e48066080c385007a48801e08564fb00002c801208039dd000598806a8afe3400d808271d900006c803211d7f0014e086f75100009c837a0ce5a0002e080210d003d8c809208a731d0000a0811808044c9009510804408007db4e2b7880060b8d0c0018080a4750007b4802a091118009408ae85900009080560808f45002d1c8004,
  0xa59bb80006080049300fce48014ced25400d008003d7004a9480660430f800020800b5d916ffc801006249c000c022e0c0072043728013e08005ab0a752c803c08000590800061128b5d04c2080074f3a25a0808c080017b0a0168806c11273000109826b0001808dde6f000060803809c890005403708800fa0b4e94003c77a7740054080052f02837480de0800d210436c8801a1adf4c003a0800d3f197d30803e080121d027c2c80488c1a8400607df02c00104f27ec00142dfd4c00060806ef90003708018080170f1ab00081b65715bc003a08001910800607018061015c08fcb63000018800c08016db000a50823a080914500b8ec80840803cbf00de8482a6080cfc50052f880140800281099ca0800c0801ad7014698801016c008002cb9665000700567f00014080055101f0d8801e06cfbc003a0749b8004408021af002cb0804808002d7053900802a,
  0x80872f01222c8010080247d037c74802408001cf00db248086080b713001d2080180411b002f20582e4002a0e7ee80014080bef3000c708010080b951000a508014075c380052080033b262b0c807e0361f8003c37e63000540bb278006e1ce53c02dc0e1844001208001e7010490807e0807721001544805a080115f00496080160804ed1000d5c8030080d5350005ac812c08003fb1b5a9c80c0423bdc001e8550c00026080016f00f28c803c021164000a080018d0800335053d79006008000433ff1088072030b94002001ffcc001c0b59ec003808378fd00019c805e081dd8b000120800609dd0400080800f470121dc805808000c10800167121c2d006608041f301a5c881324d418c001808005cb6f4194801ed81b18003808006c50035688004089dc0002a08045f70004a4803c081a440092327ad0001c080075101e498801808022e10fca98804443f4e00004,
  0x8093b50042ec809622ed7800400800265129a6880140800de51bd720803408000711cdb088002081993700056c810c08000a308007c30276b500260944b0005e080025101ef9c8014096a0c00067778e000a206ad9c00b808ddd40060072dbc00481fd19c000808adacb00008c803a28cba800cc087e1eb0000c0805c03f3580042080189d07628c80700800c9549ebf4809c0957e400f008148e70005ac82640228e402fa03873000660b883c00900801a6b23055c80480807b2b0043bc80020807b19006250801e0360ac000c0812f050002cc80402039f4005c08068ef001054803008024f70006bc8072080013d00c400803a08004ff00b70c80e005f19400b4081bd510018648064212f1c00ce08036af02c600803c349dd800180aac91700000880040800a8108ec5082480825d39000440807641ac6c02a80a1dcc9000014816c3da514000808015d7000e448024,
  0x8322ab000080803004b0e000640800b6500be38800c08001ebb14440800e047f740052067980002a08294310009cc804408004490073648148311f9400ce080076101bab881da0880e40034295be400120800ec30022c8800c0803335048c608020080abf5000a6080101bb040001804a13000de080be8b007b3c803008009fd1e2cac8044090c7c02100805a2901d83482c80806cfd00731480903b48c400900f86640006824cd00062698a14003c0802a1300127c802e0656b8001a0814563000cdc80900804459000f4c807e3482480090080016784f1d88010761928007208006a30ed4bc80020bc7a0001e5611ac003a3209d0026408075d100070880f0080083f009fd880c00800d03005c888026d9768c001e045880000c08017cb0067d8812c739130002e01b054044c0800463588a1c804878535c001c2b85ac00b0,
  0x7727400c0080aa3500039c80120837b730007c8805c134b0000103e1660001804e4b000320801ad508236c80183f5d4c003c7613740046080027701a32880600807a7d000eb8802c086d73500020080c00800f0d08ae808382080008b025ee483de4008c00074547ac800540aa81000544e9db8000c08007790ed890807e04f664009a08003770b8bc0807e08000e30800685010195001e080060d39da288020081f2ef000298807608000df0486fc803202c308000c5628a000160810213003d14801a0803dbb000a00803c026e580012384ca4000687f2d800100803e2900115880620814225000184807c080023b05324480b003b5fc0046081739b0005d0802a0801945002724819e29be00020408078ad000258805a0800e7d000fb481e8080024b788a148006036b680004067260000e081707b00085480660800b3f84c838837e6036040072020248000c,
  0x47c2e8001601fdc401c20800fb5003f4886f608118db0001448008aaacbc000c080673100c874801c0811069001374800208014bd02fe888016a8a91400440a973c0016080095f02adf88044527990000a0813c7900147c8098080706301a4ac804c08005fb0042cc8002099010000c0cf2f80024082bb8b0007d080220806d7b000ef4802c026254001e08002ab08435880fa08003c70a7a8480060805e2701a7d8805a068f7c004405c89c008e08c252b000060802c0c9fe8004208001e713302480880800da30010a4814c02647402e203531803fc0222e0009a01b8040030080049d1aae7c805a038da8000608001852eb69c801827a0a4003c080332b000d4480380801ecb01c5148078144cd4005408063c500955c80066334100016081442500030c800c5c2a1c001e23c73000020e120c000a0800b29129b28803c0803871001f808012,
  0x838baf0001bc8048037a1c001a08004eb4bbc20802a0800ad90c76f4801034a55c003c743f640038082cce7000874800a0812f4f0001b08014086890b0001e88064080d2bf00204080440ab11f1000008803006eed8001e0751fc00663f6170002e076d1c00605e7ed4006008001f700936c805c2aeb3c00a22136c800ae081415b00019482bc08063f500eba4807e0b5ff8004e04962c006e0819c3d00035082820802d0701911482160801633049d808040d0ad000008030c50001e41080c007c4fa34c006c071d6c00120800167045240802a024774000c08001eb080025701074d002c292b0400060805dc10003d0801008045a300f0f0800c080040f00e0288024b3b0b000020bbc9c00360836a69000100804208010690210d4801c08406fd00005480d20800043685fe080b40a2d380006080e4010002dc80300800989002a0c809c4db644006e,
  0x8002770c7e9c80600806965000ad4800608020ab0028508008b892e000640292c80024adba700054b3f7d8000249055c004e070f780042080136700392c8096080448f00dbf880580800c830c3798803c0805dd300a8f080500801b9d002650801c080121d008ef880fc08009ef01f3e0842208051d30038cc80b812f03c02d60817a010021c080080239f0011a6845fc0054080020b054ab48036080009742f488804608030a9011304800c080049d0067d4800c1afd54005008071c000a080034707e3a8802a080285b0e9424800808da93b00001c803a08078a100492080080814b790002f0803c082591500081880c0080005903c4d88016080463d00048c800208052ab00668880180760d800160800c5b001374803c13e96c007a0800355037360803c0800c4103a798801c0800c0b210b1085a008000bf114630824e22d3b4001c08005170b0cc4800e08002ab0800821006ac100d8080150b01ed9080be04e3240018,
  0x892b7f0000b88124196680004a031444000608005cb00316080943befc8004a08022e5000c4c81500807895000ca480161f4d4800120ecc1c000e08084830075b8802e0801247003c5480840801d5d00cbac800e080b11100536880a014323800182d508800360d682400600342840038098c0c006a08012b3005988821270f59402881bcc1400ba08000890ae910816c6a9548001417c0b0004287c53c002806f7a400f002b2540024080524b0026ac80e401f9bc006608000892adc8080300800fa3008ee0802a080065b016d64805a08000ef01a568802a08007d359a71480320806dc30038208078b867900028083792b000060801a16d98400ca08000c502992880320811a4d003c6481f80801c13000c64821002ab6c01ce298978033008098c90024b880160d6c5c001411f30c001c0800e096e5c4480120805f090011b8801e,
  0x38bb24004495da2400104e6e4c00ce502ac8000408000470800251074911003e080089f68801c802a080b17f000a6080a608001d3080071f009f85006e798b0800fa083830500005483560801f1b05060880344a0a90001202d774004245ded800180800265006a988012080034700648c8054a2a944006c12fa14000808207610003d48046080009d08005a703a729002a080263b01b75c803e08005bfd78dd880300801e8f1990e8801005f478003808002d762d4d8804c081824700258080080800ae5b40bf080b8771600001e3d62b4005a0815df70001b081501483b000ea0800bb70f081c808408098c30004a48014083714b00011c805a08104ed002ba88040d7b908000608004273348e48056080d84d0002808016080b3930001d480086a165c0066035198000c0354e00018084ba5d00013084d808628000980800f25021bb080342c2d28013408000b304718080ac0801bf7001e1880b0,
  0x80adcb0001cc80280800ce3001eb48068083371f0000d4801e113be80028080139f001128810a0800e5d005f148388080033d0b847c81204e68f40002234ef000120247c4005808008830f3534802a08162110000a8803e080161b01a804802e082fa830000f0808403e68800085421580054bb4710001e08092ad00d7a4802e08008db039648804a11087c00d2021bc00018080006b0555d080fa08029230008dc8006080076d020eb080860801a510681048010db2cdc0054084fe2b0000848018092d5cb00000c804e3f129000e09a061001d402c18800580800419010d88800c0a8540001e0f4a1c00205f76440036048ad800b8080039700ce5881fe08536b100014481d41a01e4000216fac00006082989d0004f4800c080a5fb0006f48076080003d08000e90d3cb10138099fc001f414c55800b408004090043d0801e08098830005148004871e0c0078,
  0x8bb28004e06a9ac000a08000c11282c8800e0bd3d4003c080b999000bbc80640a2054004e2800003db9f208002d6325c00787f699c000a1616b800bc080001f15f4a0815402a55800a408016e10287908036093764021c32ea3c0006080181d00fd00807808004c703a81080064a3404003401b96c00060303f000660596dc00de0800097149508802a0809f9100039c805a048600001a1d4584000c08356db00031c82320bb7d00134080038f081428800a08001af012edc800614cbc800de0800dc90013ec806e1ba0d000ee5a501c0096080ff65000a68803e0834f4f0001cc803408021c7003d5c80260800b6510272880a00803fe9000528808c0768e001420800b572615f48042082f4bb0001088020226ca8000a24a46401100814bf3000fc480460800043080044508b9f9007a0abf8c001e081359b0000e880180206f8002a,
  0x802fa500584c801008012b90018cc8054080006108001154f1a25007e08004070056588128080124104076880840800529008a8085a612309401e01c7f6c004812406c003c08c74c900006480765d9d80004a08006c5006184801612bac0002408015910174a8804808005811a6b388008083f2630001188018556e980004080019105c0a0801a032e04000608015f700e1a08034080023b01f4b880624a36fc0034876bdc00200201f4005e022e90000604143c0012ce06a000061bab5400ae0378d800060aca6400480882bfb00012c80720806fcd003d08804408006a30058f080d008278d70000f08012080040914d6fc8006084622500042080c208258770002748070080010134694480fc0801147001b8484da080008903399080145192680024044a20002a0800ec300326c817208043f900046880382fe0e80034080001d08000610a3111002c0850d0500005880880800577c717a88050,
  0x8085f90006c880420811365000514803480cb740006080013da22310800604119c00420aaa00002c0800dd50020688010085c21900016880aa027524002204fb90005a02208c004e080064d00f2a0800c11e4e80012a95e1c009c080064102d06c803608004a32bddc0804203db3c000e0804ed70005208012bb45cc00820f93a8005c080078b003940802abafa0c003c080179b002b9c80b4047e4c00e2080003b080044f08b7b9082801def8001808000fb080015b15ab49006e2384cc00060800427005ba0802a08000651dc64480180803229009b6c80280f0c3c0012261828007a02627c002808006f10030b480541d51f400207344d4001c0801e0b03f1a4801e081b4070001c88002755044007c0803373073a04800e13f7b0001008009890106b08056181e74003c0800b9b7cc70c805a0924681000028801802e6d8001cc81150001a,
  0x80230300431c8090080480b0020ec80060ced100030083a74700011080f485ab9800381a2e38022004519801ce8bf0bc000e4e2480001e0802fcf0006dc804608633af0000d880185bef180042082aac032c080006b0a3534800a08008bd008a488068bafe08004c0800377031dd0800eb2930c0006a100680090185e8801c0080023900a8a88170080045501fdd8807860ecf8005a1a665c002218b7600014382d980082080199901ca0482b804f2cc0002080015b078400801c0805a2f002f58800e333f1c001e383890000a109c8c003c080109d000d8c804e080076d043cc8801ac7811c00600a9804004c0401dc001e2f5080000e08002651432cc80280533640062080bd8f0001308058080009d1ed3e080f81e56b000f004093004bc0800853024a1880782db518023a4a194c0036,
  0x805347000894804808001c901403487e20920aaf000038807004d7a8002c0c353000360802f2706955c801002549400200801f99001874801c01b38400380821bd50013dc802408c098500008c80960808bfd0004d8803c0a28f0003608000a702f7148004080249b11613c8060080010d03ebbc806e0d420000040802309024d9880360800d2b0073d4801a080017f080061f00a239005208000c71fbbac800e0354b8000608044400fa02b458000e4d4c0400281d97cc00b0080b0530019dc800a328db80078a78cf8027014d49800140ad2c000e408000c108003550410990232664434028807431c002608309790001b8803402efb0000c08030370004c880e007bff8003406423000260801d53000f7480100896dff0000e4801a080539501c57080820802383014c9480201165640010080392f01a6ac8098,
]

theorem S0 : RSFrame.seg 52999792000000 52999792999042 0x410400000110500114410514100110514514014514104104414410114414114104104000514004010004514000504404010114514100400414410510104500010110510514114510410104500414114510510414504414104500100410004404504510000010104404514510100110104014414114100500114410514114400500010514510014414500104114410014014004104114410414014014100004414504514514014014414100500504414014414104500010410514504104514010010504114004414010010514114114110010404510114514114014404504500510504014010514500504514004510510110414514414504114010414114514504414010114114514504454550145100555444510515114115514555541544554155511555545555555555545515555545555554555555155555555555555515155555545555545555145545555554555555155555545555515555555555155555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999791991808 0x0 D0 7543 = true := by decide +kernel

theorem F : RSFrame.finOK 52999792000000 52999793000000 52999792999042 0x410400000110500114410514100110514514014514104104414410114414114104104000514004010004514000504404010114514100400414410510104500010110510514114510410104500414114510510414504414104500100410004404504510000010104404514510100110104014414114100500114410514114400500010514510014414500104114410014014004104114410414014014100004414504514514014014414100500504414014414104500010410514504104514010010504114004414010010514114114110010404510114514114014404504500510504014010514500504514004510510110414514414504114010414114514504414010114114514504454550145100555444510515114115514555541544554155511555545555555555545515555545555554555555155555555555555515155555545555545555145545555554555555155555545555515555555555155555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999792 * 1000000 ≤ n → n < 52999793 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999792000000 52999791991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999792 <= b) (hhi : b < 52999793) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999792 52999793 RSData.cov b hb hlo hhi
