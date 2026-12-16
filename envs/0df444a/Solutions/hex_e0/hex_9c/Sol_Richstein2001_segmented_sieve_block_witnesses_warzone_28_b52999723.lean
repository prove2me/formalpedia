-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999723
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:14.111175+00:00
-- url     : https://prove2.me/submissions/c6b4ab3a-d8b1-42f9-a96d-bc48589441c5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999723. Every even n in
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
  0x8028750012a483de083187d000068807c0b9ee000e6085d12500009480283bc574000c08267ef000bf4803e0800f5339d97080160803ebf0009cc805a080061f006990802402b63800902f0868001208288d30004d480de0c724800440324800012080004905515480160800185058590808c08009a9041f08800c106a000046080c3110013bc8044d4772400300804459001cac80480804a03010dbc804208017f50017d880180a0088002e02895c04b6080404504a580816e080243d010fa480502b42c400d002387400320800c955894008022080469d027fcc80120889cc3000078806e2ef3c400de0b0f00001c0826fdb0007f8800c37c2900030284d300026083f23900019c801ed4e408000a5d76ec00020835f77000050804002c6d000080833ba5000620801e08188ab001f84802a0dd570001e0805e9f0058c4801e653458009a2a909c15b6,
  0xb76e40008080fc29003c6480301de234006608000b508001c101c3b9000c080011b2a8990802808041f304860080026bb0c4005a872518013e080312d009c4c837268ef28000a080022d046ca4801e3f958800860805a7700172c800403255c00500891b7300003480940800397c78594806e08008c30083e0800407d1a80008081158002e082bde90000fc803c080986b00027c805a0b5140003e31c61c001e0804b3b0058e880c6080093514b37c80044cffbc00a808287fb0000b48512bb0780017408002ab08dfb8800408004e10844b080060800a1f0052bc8026083935b0001d8802207c2fc008ab875e000143063f8001808231c500056880120d2e6c001c080080f8645ac804e1baf500054144168000609698e900000c807208021970a07288212045cbc000a0804d810054c0800608013ed0025d480061e9ca800380a5e38004e0852f3900005c8204,
  0x31bd0c0016035e98002a08010392d3d14804e03f1c8007401a230006a23007c007e0800f25022ce080a25ce3d40002291638001c080b4c7003ea080060800c892d18548002080300d0059b0803408043af00055880f215484c000a080346d00099080fe081120d003d648004082663f00009c80121a85d80032045e5c00300800293d04bf48006b27c68009a0800bb900333c8078080428300402c80500785ec000c17abec0046080004904cb3081380841293000060823a310b0c008408323330003b483564e8d98002e080539900152480140bb3c4002e08000d301303880e401a9d000b00257f00036081590700011c802408085eb00e354801c080061f005bec80140800b03073f04803a0804ac3027858802a0801a2d07a514803208028070008308082641ebc002007034c004e08007130e8ab080d008035e7036e7083781d9100001a55f7140094,
  0x7b1410010252c0ec004a0830c07000188800a09e7bcd00000c80720b028000ae24f78c005a0802f57003e108002084bcbf0001e4802808441a3000504804e08043f900048080c60588cc012e0b12c8000602c8ac007cb4d86c00480e439c0114080127305337c80a8080c24d0001ec85a608003590069c08090081193f00012080020c02ec002a08031c30106e8800c081397b000650801808002cf24fc80807c080055d005178801a0ce4b1f00000480040800419003c9c8012080003b08af48803229e99c001e081517f0002f8805a080ae8b000154804e1995b8002405cab00010080020b08003d7015091003223b144000408012c100135c80120801db303b94080560dec2c00a0d1481c0014081c98d0000bc805404e8ec0174480d34021c080637100029c80120800b1b37b740858802ddd0006a01ea740036513930002a03663c0008082608100011c800c,
  0x8007db0022d080220805c29002844806008991f7000024809032bc440042047898000e087a55500003480160803cc70309c080140b35e800a610bef4009e56cbf003c00861f4f0000d080b432f948002e080296500a1c480540800347020a0c8014027044002e08001670304e080320328f4019e0806fcd000b80806a04458c00e40801e3d1a628c80d8080290300075c80240800b7b1ca58c8068929144001605ea10000e60c98c003a02c520001e080195b0010bc803e02c2780088080067f3838f88066d4ac6c00209e4854002242919800b6080006b135b148078104c6c059a06bba8018c080349d0047e080780818f4900253080300800515077570803c081af170001288090080060d007a48800a08239c50001448012080003d080010121d68100304112a0006edcf304002208006d30039008026080065b043d1480160803eef0029588030080336b00b928800c,
  0x80010f01c460800a86391c00901f0f7400c00834de90002c4801e0802231064cb080e008003b3017ab08112080067f00324c8386028d8001780a90b0000203917c005226a52800860801537044cbc800c0800fef002b0c80720821ca7000260800a08003dfafd13c80b40801c550e17ec80cc09111c0018b01a8c00083ebb4c001c1f1d6c011004bdfc000a08001b701ed20801e08006d30025bc8036080017f044b9882540da39001302266b000180800a97002c4080aa08004b13559c4804208008053f02f8801c080011b080035f0234f1009c08027d100a09883560800515706fdc812c0808f6500020c803408001b704ecfc8006080534701f68080180806251006d50801e0801a1100108c80600800f17026124815e0b42a80004cf2df0001a0805b79017e6c801808004cd174164803a03166800426bbe0c00320800083211d90802805d180016e09bcd4500000c80e6085eb80054,
  0x800b89214d608012080148d029a0480780800e570031c4812401d184003203f8200268080820700e0d082b8081d591000120800e0c20e15000004805208004eb49e120801408004a3004808803c080006d0800095af0641001c01bb580048097e7800800801c990010d8801008121af00319880440806ebd0012d080584633e00078b1f990002c02aa48006c07370000ee080030501665c824e23ccd8008a19a7ec00060802a4f0d9598806408000fb1631a0801808000d3080010701dc7100960803d7902409c8056088584100008880600b6c3804922dabf4014402de1400300800af10021f4802808013190057248014027e44000c08018d900269c801001ff2c000c0c3dec00420c1080005a08187ab0004d4802c082efcf000374801608002590484c88006080159b00dd0480b429b74c00f008000a3044d54808408008e9033f3c8042081313b001b18802a19fdac006803580c0072,
  0x5d29c4006808198d30000a4800a0736c800b408000ef0139b0803c1625280008080035f00ad1880301a34e8009604f31c005208003554ccba880120800cb300f3fc8090080061f03e604801810f3bc000e08002f91a0a588024080d597002e008016080009d04d88c812c29a144001241d288009c0809a61001da081d008009054ff480803408000bf03d518825815484800020802e7f0080bc80480804291002d7c8058d97a84001a142570000c08006bb7c2fb8807808004bd00935880400800653002688803608015b50afcec805008028d905573c804002546400f8080007102e054845a89527800d20936e3b00000c804e0801813000fa8800808007f74300a880660809ac3001d8c801202d8480030080079d0128488024036f50000a36e94c01220800a3d00300881c008007619e974881d60801d4b0c67ac800a4462080002122024001008001f704275c804e080007108000b3031969002c,
  0x8350e10007ac800c0802e9700652c804802dcac001227e7500004227e68001e08137cf0018fc800805614c00160529b0006e108dc4003a080037307a64080380800755428690800c08005ad0064788082080014b37e7a481d60803aa9038f6884c20645d400a206e3c000360805f2700868c8058188bbc003e083c3fd0000888072036f44002e076398007e0800c896d12bc800e71be50004208001a50a1914804603ffc0000c418d88015cca1250004a0800c3188a15c802e080038f329100800806f410002208050350023048080080166f00913c801c0809bb700465c80180800269011f04801e388ea8010251f8c400780844cf900003c84da2ee4200048080006b08000c71dccd1001a08112eb0010f4805408052db0028cc8004bece8400504d96d4000c0812c6b0000dc8228b7b8c4005a08112e5000490802a034b1c0054080041b00377c80ac,
  0x7afc1c0006080006108000c708b5190072575a84001a6a6600002208c81cb000024801e058380003c01b948006e08b233900001c805e59d0f00030080658d0002d0803c523848002a0800119164f948032081325b0000e08028081a809000b10806e08cb59f00004482fa0801acf009a4082800dd4c00150080001708006fb1000e1002a080368b01a1248008080077900d5ac800c0812445001f0c80100800751002844803c9cf4a4000e2e7bf0010c081f825000e88804418b8d0001e0802f51000af48004496fa400663ec7c0003808012470131f0807808000891158a080720848ba5000044803a03607800a81f8df801ce5a98f401a0080015108004c100e1350298080011b035244813e08000837b1a108008080619d0042a0801e0802ce90078ac8006090d18002408dc2190000508040080033d02ecb0805a208a7c014a0802f45001278808a07c29c006c7524fc0044082b495000cdc803c,
  0x7c5cac008e243b8800060809c350026ac8054bddc8c00362ae028001e04413c00060803ebd00045080a4080675b023428803c2527d00022080dcdf0034748012161c28000e01cd3c000608002873b4ca0801c0801319002b6880a208004559e8b6c80c28c3ce0000608002ab08dcd480180814ecf002744800a11fc70003c08003e5080040f012d39010e085f32300006c80800802d4308b0ac801209b348006601cb7c001c0cd974002a0b9b80000c59c32801d00801bc5048e9884ec080125f008b90801008005cb00ecd08044080094f0519b88070080166f0f0cd88044083ee5b0001608066038804001c0ddd8400200bf285d000004802e13b3c0001e0805fc5000924801e08082c70037c8805004b2f800040c11a00006080017b03e544805009bf8c00722f7df001f276ed24001c141234001e08000e508001510a0fc9007a28417c0010,
  0x80022d00ad98802808023350007f8812008045530152b880aa080da05003e5c82ac081e9c01020800e27001c48801c0800b8d036fc0805c08001cf0575f8802a0d6afc002acbbca0000a0800f6b13f29c802c0809c4d0053bc8010080ae4900324c80180803455000ad4803c0801b471f295480a2080077301f248802a080193105456480562483d8002e080062b0df9ec80ce029f9000c63d58e4000a08005d101e5708084082f3a7000078821207d29401d8080871d0029348312080547100405081440974a6900001880620800d690015f4800c0801b23149b0c800c2db38c00540805345010c9c803c08003cb02cdc48028080024b08006fb00aaf5001408007c95d34f480a208007274672d880a00800125053fe8800e086f8ad000194800612d9f00030080128f24f7d0805a08718df00004c8010081108100027c804e0803235002040803008007370d0f20802c08000b504650881a4063dc0003a080013705583c839808ffcc030a476f58016a,
  0x80f3590001bc805a0803d0d0421508048080004308000e55b9681001a035f5c00a82cdaac00ae08000ad08004eb03ee61008e5476ec00da019e5000580800089080020b03b6a1001808004090b5350801202ec2c000608063f5004bc0802a04b03c001208000df062ce880180804291000378803e08065ff003094804601de5000260320fc010008000e508002a5014d25005c08000c503604c821407c89c0030092cac002c08001610420dc80b20f2da801320800335075564826c0dff9c00520806f3d000348809e04f2940046780120001a01ec5c00965938c00022454c440014080179b00640c80ae08021e503f608808802a1c8009c08008e9002370801808000c50307808002080059f08f69c80304cc83400460829acd000090802a0f5244003e05b940004808001a30d6390804c08023ad056658800c0800a13049080805c2fe61800540800ad903b5a08088109bf004ac,
  0x80022d030e7880100802d4300064880de09b58c00b62b2c20003a1b26dc004a080da5f00021880a0080961f001698809e03830c00100b0094003627327000440b9de8008e0843add000174807403a32400fa080051703af5080c008bdd0002c01dcc8001808039bb004988801e0802e5b00659c801001ae7400aa080425300132880300803c97000448809c0800f671976008186c689fc026e6611880224080ff850017b080160801d6903b9ac804a08044bd00dd508028182dc00044080166d01a3a8803a080015d1048d480c60810e8b00094880480803e0f002328804e0816ac300117c80388058bc003a080006508000950f0799011a2c4654001e080065b00457880060801f0d1816a4807a08002091ab2c880b40b07b000420800fb3171064802a0800611509768802a19211c001e080ab1100d328802a332dd4003608031a9000ea884f20818d310024ec819e20cbd80022,
  0x8003a90d578c8008d661ec0028095334001e0802573024558803201ca54000c080143b00233c8036085484b00004080280410d00036023814001e25f908000236ebc4008a0800cfb01b43080463371f4000e084a10b00003880ba03937c014423848c0226085ec0006c0800269a2da288036027684000808008bd030d4c8012086b6b70001b880180349e800040802209046bf080960cc00c002a1a10300032080880300ba04802a181d08006c0d95800040080027700630080805cf0000024080285100078884c608339ad0007bc803208009f703c208800a0528b40014082bb8b00067c801641a7e00066060084008629bd380082080082103a08c805cd10114001608011ab01206080bc85059800be080095902e8248260080833f0001c480c408158c500072c802c080834d000a6c800c08324d70004c4805a0803dc1000640800c,
  0x80011b01d8a880540800647038200805a1ee4dc0006092a4000360a079c004e01b9f80024080205f012350800cd443380016a2d56c00380ba6c0f000004802a07622800040800035217fe0801829dcf00042080623b000bac801803189c009608081a7001ad08048080003b03cb40801808008efcbfcd082a2080dc0d0021dc80cc0ef7c400760442c8006814a8f8007c0800053080046303498101f40808ab500b3f8812604ab840174035f54004079868400180803cf10006b48012080017b08001c90383110084037ab80042028344002a08120770002d080c00800c9d004b30804e08000e502dec4803208003d704d3f0801808000ef080078b00f4010078033f100028024240004231a04c000c0830bff00066c802608000610cc3f8819c08031610155a0809e50710c0108080904f00907c82b00809b1d0069e480d288b0f00060b2d550001e1316340048,
  0x80215f000eac802408093430003fc803e71b090001c08003a12811a8802c080151f304160801008010a50021c080180802627069570802c08012b90dec08800a5c2fbc000206fc2000fa081ceb50001a48054cbd4bc009608005ab5456888050080049d391bf8801c0820cff0003008014030448001655580400241b9d74000e0208d8010c080188502ee9083fc08008dbbc19a8810e04b624008c5b24cc0102080017f41410082800800fad02ee00800c080f5990003d88030509718000224e1740094080792500495c806e0d8b80000a289fec000208008e10086688048080763300d358803a0d476c000c0802b97001224801a03ad68003c08014330ad0208084038638000ca32380002e08001f748420c8026164f08016c3ce700029c0801639001e2880ac2701b0004e1bb994001e05c238002a079884000c07feb40542,
  0x800283061ce0805008016bd01e74080040fdde800680800c9541b35880103d99080072080030500defc80028f6720003602066c0034080204d01764c800208044d702d598804804de580018080cfc500080880b4058ea001d20aa5bc002c0802dc70013fc80d61fbc18004e57bdcc044adc8c48002a01c6ec00b621467800065ad934000c0801ef70f8b24801608064490010c880320803d43000c74804808000e3288d1c805eb3eb18007e0800f3115600c800e0facf00084086bb510001b88018080139100c5d88006093c87f00001480c00803e33005684801e08001a508004b1011111004e080067900cf1c8034055cd40114052cd40056b2ee480022378a8c00ea08000df36e1c0800808003379dc3d080580808fc9000d80800213a09c0028029d9c003e023e300096251b840156080019900ba3886e40b8270001e08008cb0063dc8010,
  0x80d6c300071480a80800dc700b1e4805c4d798c0070537e1c000823b114015a126270012e080571f02290c80be0801af30aca588086075f2c00ea080b08d00099881120258540048d1a3b4007e08000a701c908806e080201d000c44810e081f183000230825c08032cb02b0f8803c07fd40000e0802a0101807c80400800de5003eac8020215f2400241fd20400d608001c99beef080e009ac7fd000010800408035ef0010f880b402c64000447bba88001c0800d690360008036080913300381c80b6080cf070003b8820408003e51a626080b808462190003f0802c08086c3003008800402f9d0003e2c95dc0028080044980d90c804a080185523f810800a3c0684003208354fb00015880ae08029e30a45dc807ea860200004d2b71800840800d2d6bf9d08300100002b774a5080de08136f90013d480ce047f6801900504d801f4080025f009f1080708efbf00138,
  0x82b19300007c800a08021c1101b6880241890c0009603ab24000e3acf88007e08000d303d2d4801c085b5cb0000e4801a0800d3f0012d0801e0995cc003608cf7af000038802a5ec61c00128f3390001006ed900024175728006e080241911eb948016083c79100018080960824fb5000174801a03dbe000346dae98000e129944002e080005906dec080140802e0d008f9880188dfdb80114080a577000dc080721c06ac001c080002f229284808a080914f000c30803608013ed006b64803c0a7484003c0e304c000e0b03b57000008811a08000bf018b8c803431cf8c0062080279d023cf88040080041905b21881287b720801740804be502b10080941800007342df8843202be9c0102262c5000380800db7042b00800438b518001210000c70312548020a600e400528356b00038135380005a22bc44008a080023b05a8f8805e,
  0x801387057c6080c608275b10002dc8018080dcd300114c8032080008b0e7dc080345bf2d8004454c71000062c494c0040081c58500063c80de0800167034998806213be2c008e08001190628f880909e839800560800c2f003a04802808019ed13df64831e2c217000240800b1507cbd8801e08000f119a4cc803c080020901b3fc802c18d9ac003004342c002a9762b800243f5e0001180800af1648c308266080d1e300019480c4865b84011a080005308c2f8804a080937300046480540813b95002c4480060804205011200809008000ad08000ef0ef2a100600801e950018a0801008000b303c0008008067fd00028080006117136080600800137080024101b2a100a8189c30007a513e4400060800e3b6314b0802a0801ab905579c8024371b64002e0b8ed8000e08006f7065524805a024238005e080028100f06c806608029470009c08356083f68b0000a485e61403580014110b600042,
  0x2f97c001e080c93d0066308030166d10000c03eaa800440800581002ed080288935e0002c08008691e771880580800119049818802a4d5eb403c84e8c840166397db80002080a2470001cc808a08001fd0082d080fc08000590669b8804608000ad988f1480300534cc002408000972017ec80060800463010c98809008051a70005588032100001d570d0480300802ae300288480126a6d50007008003fb428850806c080759d002148802a05598c005c10da04004e0802a65002c9081aa5d581c008408009590418ac8054080041b004d8481fe1219f0043208000fb08002d702e54d00360430a000161c72a40006080029508d2e880480316f800060801df904b23480c204343800580800ceb010d88804e080138b1b2c94802c95e88c005202568000260f4ae4006a08135e5001320800c4c51f8000e08817d9000094802e0804dd700a5f0806627f39c0012,
  0x2d70c004e0aa95d700000880460a812c00242dca14000e0801ff3008218803a077a9c002c080119b07ee6c80b20800779002988800642024c00cc082f95f00018c809c0311340138080049d4865ac80681931440058058344007e0b2170017c08001a501d2788060080164f04c4d8809c0f6b80001e0815967000334801608007cf0826f88092080026901803481d80800059082bcc828208054c50011408002080033700c99480220f8478000608006f70029c4801a0805d17006928801808079af003028806c08546950001d0803a080023b823aac81e82b94ec00482042d4014e115d400038ba71b0003408001b702fce8800c080368b012f90800619f4c4013e08020ed000f48818802807800481889d800c00817891000238800a08083570094448090080799300fe9480ce080155f0055588222080403f000b5480189fa46c005e0811f8d000108805408007db002700808a,
  0x80094f07aeec803608198e900009080480800fbb013d40800e34fa5c002a08007d300cad082d00801ac901a3b084384f40c0007608075d90002348024080011b614bd4804e0800a3903f3f08014113c480012080048b09c2fc80120803ff1001c00805e080015d07f8cc8024022fa4002408000d304c5fc807808008bf001df48018080017503b334812608003fd021918800c0800b5d043050801202066400300242ac001204489800480803f5900e808804808008ad01a628800cdaabd0007815d0e0004a0edadc00420b6bc6b00000880040800c6d073d40802c2f7068008208004bd0d6be4809208faa11000040827c9e5928001eb3e48c02440802c770976ec812c08000c10800277023c7d0026080e1d10025a0800a108d8c005608004815251a0800c09143f50000288090080039700aa6880c608000890800683020aa5002e09018000780800ab553d4b0802c0823101000178801c080031d02850080660812c1f00033c8020,
  0xc0eab500000480340802c230246e4801205a2880042080b92f0007ec804a3c472000e8c6f75000181a1de000900800aed0126c08060a6788001ee0815133000b1482d05d511403041dec1400307f72ec000e0802069001d808070080001d08001012bc7a1001808db10007e084b80b000174805608010b14760f88018080038f011f388006080166900193c800c03dab4008844bc5c002c24b9d400460801993082f80802a4ecf54001a080050b1f82688064080002f3af110800c423258000c08026150e4300801a08008f50970cc804008139bd0000cc801a0802d4d0020a8838808009ef01f18880f80801039003ff880be08000e30115ec8066080008b0800167043771012608001bb039654813a20989001f27497bc00c68bd9600006080181d0a7d4c8022be065000140cf9580016080017fc8ea4c8048080b6b3002034801a10b5c800340802b4f000690803608002651960ec8054,
  0x92878009c01e3700018317ba00042080a10b0003ac80280da0ac000c07fbb400420804115028110803e082110900107c802808000612df7bc801e080009733448880020800397080041900979d00b401f42400100557040024080023b569b14804a0352c00028567ab0001a06879400ee08000a308e3e080ec099998002e73d31c002660e3e0000605bd8c075c2489740084080083304da74806a080152536894080300251a000de0804c1b0031ec801808004cf0de804801208fe2fd00003080320802e9d0007ac80120801115002648800a0800727005dfc800839f9ec000a08046f9001650800c080ff8f0005288002055ef4005249fad0001a080015d024cac803a0810747004bd880020800095021cdc805e8303580012a4924400300800b9b0258b4805a3fd5900044080f52100249880ac080000b152610801208021b301b14480060800a6300c360800e,
  0x229c8001e0801541007bcc802031b514001601ec90004208011ab00135c800c04590c003e01d33800520822fb7000534804e080468b005c28805c0801247004ae080a808024a102aa90806420aa38044a0807b01002454800808003b90070048042080b1a90007a082204711e00138080007108000df0b3d31003e5877ec004808001b105a5548004081e4eb00009c8020080aa170030d4803401e1d4001e16c9f800620800ceb0012d4805e080057700f0d880ea0800e8f0064a4802a080010f424d70802011d010008a080925700367480540cff5c001e067dd8001c080a0db0002a080020803d190010ac80240847da90000648048083c08900056c802e080402b001bd8800e03583c007e090c50005208001df34a2748014080051b256b7484ce0f5668001e23e9ac00280568ec002a08014cb09fe88812257f7fc005231afa0003009c240002a08adb490000848032,
  0x32aa8c00080800a49059774803605b010001c0846fc90001688018506c88003604c32c003c080060708007eb00402d001e08001cf585348800c0800d1301f1d08008080064705f260800a080121f283f2c80500811c0f0000f483660897c8700002080dc08036110005e880d8080044f008118800608003df0800515005c95003c0843d8f00003c8008023ee4000602b1a800ba029b6c0004058e24007802d7a401520e11a800841a230000a608011fb080cdc801487d034007008080db000684803c080b4bf0001bc806c080055d005ba480f2080024108009070066b900e80801e4f0b5008824e080bff300059c800a0f7938001a1bbb24006608001cd031c78807602c6dc003c0802a55001af4805a0811905004ce080322c405c009608089ff007fd0805a0dd4dc032e0800fef093540805008003770061a0809c069a78005a024914000a07a3a0001e12f17400800935fc0046,
  0x801e6d01bfa88008082033b000e6880720812f490013f48094950ed4017408010a5087c8481a0080490d000f94806638fb58034c0800347080059500e491005006f190006c0800fd9004b5880b208a30330000b4803e08016190027f8806a04efe4006e08000971126d8800c28e1f00016314bbc001e08008ef005388803201dcbc0012080b82d0001408058080102b005d30814c080035b178388804e08047b10019fc801e0effe0002208001eb080056501abed00480bc13c001805004c001e243720000c0801b65015a68800808569750001a880181599c8000c1dc6b0003608000fb07aa7c80400802c69006bac800208003cb15e800800a0800e2100299480620800be9028628801608004a310fbb480260800829009c10806a08056ad0012b4800e08000535455c080580810f750000f08144080440901c0f881ca02113402be03b8d800542b80b0045c01b62800060808a41013664805e021e700042,
  0x8003b901d910801401fd1800240809b2700ac4080be08001d38c2b3c803808074b7001c7c800a2154c000900800985001aa0801808a81002e2080024100fb7c800e456fd000a80f9140009c08d998012608002a1023a2c81f0020bbc0006081d65d00021080442c700800300d1df8000408c439d000060800e08003f508004450085b50016140f28003008002f901f458807a1e3e44007c10e6fc0146080139f02f6c0814ac3ad5c019e0805f99000350801c02be18002aaf96ec00300dd4e4001e0f7c6800140c17e000fc34d228015408014331fb00080322da18c0018080026500a004801002223c001a043be8000408000c5080013308af91002c080037301f1d8815a4cbdec002c038f24005e0800c83035130800c041b98002c080004f080013706bd81012c13ce88001608005ab012f84802a087e280006bbc6d40192,
  0x1375a8001c08024fb002400801408017a5003698800c080008901f9c0803a0804f070004a48066081c66900018080540802ec3000fa8813806f1f80002028dcc001e093b0df000038807e080110501d2b4805408006d9c6e45c8006436d3800061c178c004e029050037808000e50744a080ee08045af000aec80eccc4d240100080afbb0004ec804402a6ec002e08036ad005568800e0808105004dcc804808019cf015c348028080014b080015b0dcadd002a08680d1000198809c7dd6c000d4080d58b007fa880cc080429d00038081180b16f0014008002810cd4f0801c0dc128001208000c109ff9c8020080160f0036a4800601d7c8007c0807de9004b908012884e7400620c036800fa0804ac503711c80f208a2425000050814e15e6ac016e080120d02f8c881045f5ff0003c37c6e80036108cc4004c3d30ec001e077e9800180da328000e0804f6301f334805e,
  0x8028df0ceec8802c0807faf0054a0802808002ef05cc7080441e222800062978e40006473410002e080009508000fb12dc5d003c0800e2f02f184821026f40c025e08007570597c0801e06c60c002608019450015f8802e082823d00051c800ec5cd400012080346d009254801806a364004e08001670f80908058080c1bd0005a080e00806f8f0018e081180858a35000090818009ab3001a4080f18d000fd8804a39e5840006080004774ed6880423ba1c4001e7f9c8800060e28c400480804c0d00338c8012076fe8000a080838f0016bc808016627c0034080106907a6ac802c0814ef700011c803a08000170c2e8080b60800905002d2c816e08a29af000028802843b04802880814aa900046880020803f5f001cac80dc112e0c01740809c6500051c8156080951700c8b8822e08000c7018d5c8002080823f002f988046080009d17c43c80080916db9000044800608040bd03a180801e417bec0006,
  0x8051f50048cc82340800239080024101722d007e080749b002628814a0800151051804816e08004d50070f8807808001a30ca3c88014080095900bd108036080878500cebc8072080018518d8e08006080116f07375c8060080ac7f00bc848012080ae71000290800c080022d034c8880284ab938002608038cf000e2c803c01c0240192080008308005c902756101ea01cdf4000e7722b00028080002b065760803008424000f008000fb044d6082a80800b29008450807808b40fd000020810002b0e0000606d22400080804c930014bc800a080098f00879080840800f29429b28810a08013d50030d480360d6fb8000a081273300023480180abbf40032231c4000540856e45000338815a0298a401881707640066495938002404e9400016080c6850070bc806e26e558016c08022ed01836082a6b72cdc001208035a1000c30806e08005e700c47c80fc02a9ac004e0800a63009380803008002f9038ba08034,
  0x801a050013408060080037105758081800801369036280809c0b1d2800520800d2b009c6c800206bc200036087b03100013c800608013372ce9d88042080161901a6e480a00800cb50b7c3c805a0801639004dd0802c22b088004608000e30889bc8042b2b7680032022a9c007208007f706aa0080247350c800960bd31c000401a8bc00b00608ec03ca100d1000de176d5403a408d0c4f00007c800408000e3080018503bf1d008c80768c000a6225a80074080009755c310801c02c9580056080e833000124802a03419800340a02900056080083302267c80180279dc00760994f800720801d9503a01480686079c4002207a370000c085c6e10001f8801a2483e4007208000a70fee60802e5adfd40026080443f02b3e8808480dd10002840d760006e080042752b50c80a2ddd440006608543eb0000c4802e08001bb178608819e,
  0x8058ab0059b88020086588000cc68fb0002a91207400060800f17041d7080a0036510000802f5000066080064900871480120801d7b1bdd90801e0807f1300410c805e080082900b0e880600806e77011ad880689c50f8001c08000df08002830d395100661bbe140014080150b16087c801208432d10000c88030181e08004007e61800260250940046080164507b480802cb0468800100800f7f028b188284081756d00110082c2080e9a1001a04801408001cd0a254481180af88401e2080332f0008e080660801e89002cbc80ba08001398fb06081c6080120d0154d4801205c73000200806e3b0003b08036080201d003a64802e080b795008aa8801408a28bd0000408006080118319b7ac801c02fb74001e81a8c001b20800b6f0043fc8148059de4003e080015d0211f0803a0800f591a1e7c80083637cc00100801247000f9c80363800003732dc0807e0805171000ad48300080118d0817148002,
  0x80c5090093c88036aecfd400100a51af100000c801a02d5d80024080005908001f3089031000409eda8003621f03c0002080107304ddc8800c08001c11342c080303f7fa00028074a90005c080011bc3e8e8801c08021d700f5a080960317f4003c1275b4002a14e42800bc01d510001e03500c003a080b141001980814a08030c702b40480480820f2700021c806c08a81c00c2082751d000100839665e4ec025c080011923d5948180080045d00a134802c08bb4c002a0803a4b0004d0803c15e1980046052d04001a555f28000408001c100e250800e042ac4000c01dca400365cc4b0001c0800649009d68806e09b985f00001c800a4eef88003c0819fc1000150801e6ad604000208138c7000a3080300880c510000b080480802e07015bc080825bd784006e08000c502bb2080881a35b000c0497670049e08f40c0306,
  0x93c32100001c8310080002f0561cc803c0801bd90033e4801e0800af300b2b080380a13e000128480e40100033bdc000ccfaf4400080ca477b000004800c080060d00bf54800c080762d000584801c0d0f5c0050080263b00850c806608031a9006b00815c081159300011881ea0816bf10001a482e4dca9ec000c0807907011414800a08001750229808032095a1c004c05a6e40018080098556684480960a7ce801a408007730022e081dc0805f470030f880460868b330001bc80201a6f44002a1405a8004806ae98004003bd18005ab2c7f4000c02e284000e41605000469de654000e0801a350054988046080d559000774800e0652400010080660700af20800202da64005e0608a0001a05e4d4002a09127dd00003881060caa04032608000df070d00804608069b5001734803e08473cf0003f8806c0804ed7006fe080a8097fa2300001083fc,
  0x472650009208094b5000cdc803c0800d2b004c3c800a080051b067ec08024025e18008a73bdbc0066083ca99000078800c080247d0c3c00800c081264900196880c8663278000a046d64001e029fe8005a0b526c00424c2750008608007eb04567c845408093b3011c048042080183b0085c8805402adb000f2080621d00734c81e40837ccf00036c8092080007108001019550a100042641c8002a08053db000d5c80120804771002e2080eaa264d4002608002f99fe980801860af7000108b38f000020474bc0034080086900c00c801e080028700ab48803002c9b80032080102b0070fc804c0801efd00171c800e085024f000250806c0800ac1001a68802a4caa6400120818afd000140803c0800e2f1791e8854401e84000180378f000141aa4e800160228b4007e08001bb016bc0803c0a1ce8005408007db07e2a0806841b97000ac85e558004a,
  0x80721100b74c80fa13df40004208017270083dc8006080d3970015f08026097ffc002e0800199030f78800279668400460801c130073c880481b49080120080004f0f3d68830601f8cc028e0801c3d005e80801a080045506eddc805a088d5c30000588078080139f0d5fb8801008000ad01e258804421e20000240801e1300aa0880600800617028a788084252850006c08000d306551880460341ac008c0801aab002d1480820802c350a0f50800e08013f308278480120827c250000708010080059f0800757002d91006601e29400f8547f1c0064ae6b64002c080035900c1cc80462fcb08014a08011a71f25c4800c081e1ab000084800e029ce0002208005e761dacc806c08011c500189c80b60803c0103d4a88678080086903198880a208003d700b8c4802a080222b000b30802e08003052568b48066191b0800781029a800688476e80006144614005a08000e308004270386a9000c08018b3000bf08010,
  0x80080501d2ec806208001cf1d9d70803401abc800562f6e6c001c080157f074e4480060a180800e00800a49049b08800a080149f11b7ac80aa6db490003408011d71ebec8871410000a713bba0800808019db03a9308036082004d000bd48054236e9c00dc2888dc00740c2c32300000481000201840002c0435800340800617005250800802762000a604005c0002081bb5d000190800a040a4c0026080051b015710808420082800340800dcd3a1e80801e0d72ec001e039c18000808250db0003e880540808f8d00cfb080040805db90120d8800c08000471ac9d0803e10653400340800f0b0263dc80ba08000832cdeb883240bba10014608011f50075bc8168080949f00d0ac809017a664019ed6716800100ac758005408043b5001470802c0801981002108803008b2d4b0000288016080003b0d0bfc80140522a4006a08001c9062af0803c092516b00001880c2,
  0xabbde40018080130d002d248078080356500078c80960801faf003960803208005090058dc80344bce4c012c6edb7c008a08007db0d91b8802a27984c00180800a3900915c800c088f38700003c80320ff1b801a208001af08002330209ad000c023d0c00020439880042080348101310c800a479d300048080007f038d608012082cb010001ec805408273af00006c806e0800f0b1ac9988070080037705b03880424901c4004808003b3258d8c823008027b905e4cc83a0080040f0e1f3c80e033897400900869d1500007c8088087b0cb000084808c078cf40024115bd4001c177174002a0801949000bb8802a3898ec002408035e70031d4805a08065c5009c78805c0800175093d008036c8d1f400363393f80006081ab8b00140c8018080082305ce948034080568300f744800c12984c0020059df400640801115043fd480f02d2c7c00261f310800fa6efa840048,
  0x2d9c50004e195ddc000a02f100001408001611080088064080c3ad00237080301b1e30013a083131900037c800608036610282d0801c08433630003a880b0080191b08ab0880100800209097248802c080013d1e0220803601b59c000c080135d07d6a4805405e1ec00400802149096f8480d20800b1b3c0e70800c180678000206766400d8d97d64000c08001390e8274803428311c0062080009d017d4080280820d6b000c3080801adb90002208028df0508ec800205736800180541580048047ba800520b273401b65e7a1801ee1060b4023a8f697801e60823867000e2481e0080015b00c79c80046650640042acb3900012080098528e924802c8c333c00a09a586400147305ec007635f8e0007a080058f00bf5c80240818a2b000524800a080026908002a5009091003e130b8c005e02a3a8002c080220f00a9c0800a,
  0x7a95380290083acdb000068800408002590899a0801ed432ec000c85cdac004e080085dc15bd0805c0801edd075b48805e146424006cc9c24c00620800551a537a0801e080684b00ca1c807208000df030c80800608012bf00224c801606de180012c04914006c0850ce70000fc80c276fe98006408000290800053858c010042247a7c0110080246700f97480481b982c001c02a33c003e2ca0c800dc080052f0179a08044096ecd300002882e23e9e1c01f608022750007088044080673f0016a08010923e80003c08441110000488038080017b0367188016080b8b700108c812c0800dab4c7e74814008000b30ab3f4800a0801ee305448080a208046f9000e94808c05505400dcc21114018c01aff400023707b000460854f40006c150d8006806de3800600a52780024080658d0006a080180816853001d90805e084155d00011484bc0800b9b0043d480e6,
  0x8020e7081b5480100814e0d0000fc80742025c4000a2fdf78003c063600002c080217d000bd8805a47687c002e2b0ae80020477f380016a43cf4003c02f9ac00620e1470004c0992ecb000018803c08002810128a0806637f974002c159f4c0006080118d16df50813835834006360802add00253c824c0800a850042f480ac08001a302928c801e0802dc70297a8802a0802f4b02a3fc80080800b9902d134806a080006d1fe1b0800e08010850dcfcc80240800df30084ec80360831721000520800a080100f00912c803c080c07f000414803004707c0018d5a014003c080b3e10011c48050b17b0400041dbb9c0018083fba7000084801a080124100a300802a0809af7008b2480042cf3ac0060090dbed00003c80f208210df0010008160083b4c70000c08092098250f000014804008384650001bc801a080046900efd8803c079db000281672e0002c0587980040,
  0x80045d065388801208295c00780d662c009622e58800fc08000250a6860806e08010b1002a9482280807973004a14809415c69c00e6198700003a08271c900048c8086080cf550003808006a2150400220800f1702d9f08030049a70002a08005fb003b948048020f04002408001f3080020b00954d000209b19b5000020803408001af0177d88012088cea9000084802408016cf00257480922d3698004001e888007a08002d7080044901d6b5001c08021f102118c8074164b7c00e40804679000674844417117c00101bc3e40302080004308002bd0762a1002a047b54001e08005ad0847308034082f9e30000a880c6069c84001e080059f0035a080060278dc008408004c10496ec807808021590085d4801808001b104b66c80500b3fe400468a288000360800841008c1c803c0806209000b94807210000951645c880120800a8b20cd6c80188e1ff4001ad574b000165adb840038,
  0x8007730a6a2080c0080398b05b720804808000c1080089f016a51004608006f70773348182080023b017e00815008005290f89e083ca050b44003008000c715cef480da023848011808007e10a97b880f2080ed370044cc8048b69d5c000420fd240006c1b900000e0800be101d7dc800408001b105d414803801eed4007010557c004acf461801f2080047f0072bc803a08020690772e0802a08064030005f480aa0800bb70286588048031318001c1fa43000300801a3f228d50805a081c27700146483f60869a4900003080866d43b4005e08003d70048d8803e99e07400460800065ba906081da080044f003a2c8032080058f097ee880284a33b8000e0811f8d00049480120808563006158801c0800013080002b7b2b81004a0812d9d000254800608008511a12e0804c08001070c3888808c0f3190006408052e500bcb88026080283d01475c804cd0881c0020082433700085c816208000e908004cd01bc8103300393a00064,
  0x65f184000c045ccc002c08000d3067cf480d2147e38001c0a4f4000620d74740004080f0470020ac80089eea2c003a01bd50005c502588003c2131c00030416ae0001219b50c005a21dd7800b47beba000ac08000170e7f18803e38483c0046080293f0129c080200800b0307d300824c026e78001e08017270046cc85a001c4cc0010080048b00372cc12642af8000660800335086bd4809c0806859001fa480083d599400040804a8904236c806608004450764e88024080004303f930803e0806073012bd4802e080021d08002a100ed790002080589700058c800cca9e2c000608213010000d0802e080011504953c8006080044901060880480809b9f002e98803e08025810015ac800401f47c003816f55c00100802ea3002814801208002b3029b20801a080004f1417948004082646d0002048024097a84100000c8024080733d000564809608006d3080098f0025f90044,
  0x800fa100319880fc66c8d0007a6da954002a0a39e800300800a31001e3880e2080619d01a364800e0812193000b7880160806427005e2c812803118c012a58e4f800fc18510001b201bd54010008439510000b482c61153f0000415f4f8003808049450385b880040800107080043f032f11001428bf0801c69f7a940074080655f00077c803a080003d08000b5062b8100c009ed00000e08003e504b30480220800161115b6080241021c800020906b650000148070b6afb400b008181a90004fc80a0041bd4001a0d882000301af740001208e864003c0aeb140018d4a334003c08007cd09d62480880be53c0138080e7cd00063c8354036594043e08005d5005028802a08034690006848006291e88003e7c342c0072090008004208029a1000e74801c0815c790028d480b641b6d0000c080067900ba28803008d262b0000288076,
  0x8005d11ac82c80fe0800989099218836c083329b0002808348082e49f000410819e4d5e94003a5958c000600800ec312ca8080360590f4003cd260e4006e04db4000340febf8001e0838aeb000534802408001df035214801e19318800360801db70096cc80066232200026080023b0bddcc8022031410000c080492b03d9688026080d181001d5c802a0ae02800040800e6b00d050800e1b8f54004e0d0fe80054080a28b00155080940806a75004908804e138d1401100356cc00a60813dcf0002408086080119b4cf604807003999c02cc8ef15c027452859402b236c030001e25d6dc0002080211308e4908040080018d011550803c0800d8b00772880080348f80030080860f00a7a8800a0800d2103834c80440921c3f00002c8042080026508002dd008039000a02fdfc00380822e3b000974801e1cbad8001e08008bd001c848046090060006c,
  0x831d2300014480860322a00012080009708002dd089c7500340800ef900176480080801b230a87dc800a08002d7162c9080500801849055550809008cb7e5000070826808001390b3a6081f40807e7100cb48803408008ef0bdff0808c180f680042083b3bd00022c806a080080500bbe08078021f900026740ddc00420800a8101e5e08066080013d080025702650d0124080139f088ddc800634380003260bb39400280801b25151b9c802c79b5140022052488004e081064300099c800e0801d99014c90801e037f0400540392b4028e0425f001d80807a7d00036081a0043c6000460800a1f7cc6448026080156700f2d8801e08061c700086c8052225a380068080016f02fa288022080484700393c801ed1f5080014080064dbc6110800a05bb0c007405da94001c58dfac00800800d8d028c1c8118cef3c400080446840010021c5400320a2ce8015a0812ed70005648078,
  0x80002f08001b714586100080800fa709899081900800017080008964aaf1000204b1dc003a06268800140b01d000541c60b80004aecc60008c0f9cc8005ed9242c0066080006d1f8fc081d0080468d003b2080400801f6700e82080148e9a48008e0800175080019900c5f5003601a970011c09d434700000882d01619d8010e0ce56f5000004825608000b301fef0800c061038003c08040910492c080800800d81001f40801208009550034cc800a02a2b8002a086c2b300003c800e0a6138000a11f31c001a080006508001cf05b091001e04775c000c835ec40030c2aefc0016081a6a100027080840209880072105ccc005c8d949c02ca0edf8800a608004a91143248072af3c68024e080015b284284814e080877f00969080720800287007d04801ac82178004c084bbcf0000608060059a60006e08003a10cb0fc80120be2e0008808048f70074d08072,
  0x110b580052080689f01443c815c04028401b610000672b926081260800e2f01ffd480da840320000a244b3c003055b14400020800fe9010e58809c08107fb000e30802a081242d00017c8012023a0800067366dc004012f60c01043f9af405923b3040003c0eaf1800240800a7f0ade80801408023dd0beac88016080222b08ecbc806208020e704c5b880ea080e98f0003948058050dcc0056080266904e9c88034689430006e8eca24005408255730001648024080253d001cac8028080aa8d000a8c805008151a90020e480d6080547102afd880e408001153d992080120800281034ddc803208003fb011648800c08002332e3c00801e08090070085cc803a080429d000a50800e08013ed000ee481c00822ccf00018c804483782c00b408000ad5d028c8064080013900c60c80d2aaf6b803aa0800e1d4008ec80480828c6f00033480660852c690002188030028348001c08005e70130508018,
  0x8001b100ac80800208020510058e480dc0fd5e4000808251810001cc802a029d20003442580800e4080017f083cd080489b62e0001a080630d00062c8004080908b00d83c8038080def500664480183e5e1c006c08225e500023c801c080164f1752b4802a0826645000360806c0800115072b2880260b861c00a00803fad0005c481e202b4a800940800c83024e1081b808894730000208070080c5db0003c081260f56640038080139f0090c4800a0800dcd027150807a33d70c0034080027700cd44803802d08c00044a316c00c60800a9f003630800c08a52f9000018808676557402ca080660700a178802e080094307fe84800202c0380064205cb0001808bc80002c056b78009a4a6b74001a080004311ee40803c080007108007bb02976901900802d3b0067c881a60f583401a872264c00ce1ca6b0003484ee38001e47eb0c00020800e9b00e5788030,
  0x80f9b9004884802c09148b100004c802e0800503009e40801201cb3c000807961c01845b9194002c08045e3004d2480101682f40038074abc00be074e20009003e1000138083b1d10002d0803c08001af0205f8802a096144005601e548000c01e500020a08000b308005fb03294501cc35bc740170081205b00062c80823277b0002a0800f43001b84811608005ab002e90800a0800577021534800204c95800160804859000a448072371028000e9c721c008a080195102f468801831ca9800820225e4002c0898e400782a6be40252080cd570009c88052080018d4b83dc80060ad1d8000c03d4700002d1dcdc005408046f9018f7c808e11d70800180801271000dc8817c080f121002cc081500800377004f60801e05792c003a417090008497984800ae080059f0300b481be080010f0640f081f80800f950ca3608010,
  0x180000b97b0d0803c2059b8003c080eedf00532080123f92cc00180800f530032a4803c26215c002a0800c6d0d6ac080280802519001bf08038080003d0800071096501004008005950a5a8080ce025bd4005ab75a7000223adf640060411dec000208089570014388024576b20001e08020c5000e8c8082080031300bb20802c7e12b800302392180120033b4800ac13515000f0080095f8cc85082ca08066e3000aa480da080078d00522881900804f8700a9f88020080092f1b5ba8812c0800833162b908004c49098001e0801feb000c3c801a972218007c912f00001a080a3a90015bc8046080105131eb40805a03c6b4004e43a2500006027b0400f20801f990019008012d970e4007209f753d00000880e80801e2b0385f8800e08000a308004250735f500520e6d48027e111f8c03880801b2304404c8020080156700914c810e0800053197500800a0934f7100000c803c,
  0x80028308002b302d8a100020800b29003c7c8028080003b05b4ac8008080774100989c801c080017f22acf4803614b0c8017c080193311a5e081c00804c0f001320858a080017508001cd015f2d003aa44dc80002080b6ed000604805ed4fce80072943074005611a728001e03be1c002e080957500e010801201f61400020808e250003e8801608000f100fe1c80741bedd400060800a3d00f9f880040802027008a608078063ff0003850abc0000407b3480018033a3800565b71f40048080ac4f000884802812116402a2618b78004208001992bcc9480220960b350000308042080841300065480440820e97000134802a0812ca30036b08036080906d0116ec80b8080023b08619c800208005bf0088908034080254b00289880020931dc06e8082296300051c8008825f8c00123a6b4000044b7a8800662150c4000e3b1d3000100800eb7025c5080aa080bbf70006ac8006,
  0x46362c00060806b95001a28802a08034c900576c80140801f490430e48022322ed8001e08001cd08002f90089ad006e08006234ad3d0801c08011d727a54880080869425000028801e0334b400960813205000fa0800c03a028008a0877c35000064805806eafc0002028f00000c01c5b80046080010708003fd01a40d003c215cac00260800119077f38801e08001cf092f2c800c08031b106f164818413b99c021608022e1000bd08126080788300063c85fc08008e100c29c80527f33f8001a0d724c002e66a4580018080037313fd88802c053e1000700800bf51240b080089474e000e80801ba70050d08014085dc4f0000688006080026b01589c80180399ec0022080006d08000b51f22e900380252280022080002b082164800cb22bf400140b197c0048476b1c00b408030b9009644808e75bfa00018aeed30003808001f30800241079a01006008000d31fb44080640800b5109a6c8800c,
  0x3312801242c814002c40801a3f00397880120802f2700120c824c0801f4b0021cc801e07d940007a0322e4007008aaec002a0801c8d0821e8802c0cb8c000360a3834001e0861d270000388034080108500d2308024a6fba800c00800841d65af880022ef47400882e6f44000e04a2e8000608017cb005014808a02a0e8000a13410c000208011ef00af008054080022d0149a8803008302110001a886e2080079d02a57c80380f5adc00468d02e8000208014990015bc80120800bb90264d0801e090aa0b000014800408b7d2500009c801208092d700fa38806e0800a4900203c809c087a2090000d48024128584007e085dcad000230801c081ddd7000738802008010fd2d3d1880160800f47034d7c803808017e90b120c802e519ae0004208006fd00783c8032048c8800283af548005008448eb000118804608000c10f945c802c5c42e4003608004bd24f9f88022,
  0x19a42401522fa1a8024a41b0bc02941036ec002c080481900b224800c080008301c00c801204ea180028080cedd00289880720800eb70031a480080f7c4c003c0809c5f00583480b808027a7036da4826003feec00a20800ed50501888022084d0590002dc80740800fef0c1054801c08000c704ac1c802a080202900f930800813f40000640800e5d002838801abaa2dc008406cbec00ac08302ad00008483142e69cc02e811df04001c0809a8b000264800c080146b00365480080806c050013fc801608008ef367920808c0f3bc800400802777067b78800c0805f570298b08026089202300001c804c08002b30066fc805408396bf00015c80180a21a40078061d1c0020080017f1ae34c80100800d010061bc802a0801a870034b0804e2132340048067404001401e16c001608004eb0f4cb0804a76a04400c408000436a3d048062a68b9001a208011690945fc80f2,
  0x956fc8003a0800af1001d34801e080051b0054188024263940004a08a9bd900001c802e104a9000720800b2901995c8024031674001208002a100d380807a080103f003c44804c08000fb080040f00e31d004e080127d0076c8802021c668001c08e57c5000060808408770e900016880b6080128f0013348034083d249000414802408125470004ec801e080166d073c808120080568d001140805c080044937bec8818631a90c001608007db004cb08020080066508eb508004104418018008005e70037f881520d63940294080051118059c80a8080340f00b5e481320806ebd00159880e408064f90003408012080107b2a902c80220803cb5001728803004c218007e0800565107394808c08007ed0f7b8c80340800d2d2f7b64801e08002414b12c08036080495500429c805a080013900daa0800e0a32bc001814b444003a0800a312185e0800c1de068001a0801c090035b480b8080038b6b1c0c802a0800161041bb0804e02dbc400e4,
  0x46e9e803960203840004958bb4005a0f16e0001e080073733245480a208008ad927060800608083ff0014dc802610002330426e8806408004cf1ffbc0803c0817eaf00013881580802f4103c718801c080240b016260803c0800191920ce880082d1d680052080a0f300209481880806cfd0002ec8030a4ab8c0054c6966400120a19a8009608013df0f9f34800a03ffd8003c0801c19139a4081e808008bf11035084c8b60f60001c08004d5031ae8800c0803701001170806e7d80e4000a0803a6d0158a0800608993370000b480480800a3919104c8096080427d03cf48803c0800823119ca0800659eefc005c0800e090111d48046080004f19ce908030152910001e4fca1c001407e85c0022080002f1dc4d8803808007f7037328817408020770014f08082d06524005c0800eb900148480520800355005970800808000a308000c51a69c1005a080135d05c30c823a0806c9101809883c008d5d80030,
  0x29ac8010e08003a108007f7004dfd00280dbf6c0366080011b0f045081bc0807f8700079880201b6ef8003c080863f005e608018295cd000540803841000428802a08000471177cc808a0801607003ce0802e0801e3d031884811c0810c33000c64816ca5d8fc00f608003551ece28803c08028750009f0800c080065b0068888020080ba2b000178804e08062a50017848012080227304d3d88052070cec004a08024a101d800807816d3b0000403c4f8003e05422c0030d4d82401da08000490800065096d7901de0800167076854800e0800e7d2dad6080400b5620007847fc100180d384b0002606679c00cc0314ec0004080c6130024fc802408000a76518c4801a4aa3f801d82ce21801ac87eec000c00823400012080022d2c7dc4800408000e32cc3dc80240800067080006d16c345000e0a2520b00001080d8d72d0001080cc2f0000a0ebd94003c080047f7c96a480ce,
  0x8036bb001ff4808a03f0b000d60951cf300000c8156286458024008054c5003e5880200335a800700d4cb800c6080871f009a1482820557b801140809007005be081020c120c001a133988004e0800851007aa4800c47fe4c0012080883d000310803c09046ad00005880460801237001a64803801c0e4000a080005908001371b4b19002c17ea50008a08004276447f480120801a930261e88024024fd0000401b8880002965b5400300813a990012f4801e082aa910000b880a62e527c0122080028dcbe0b88114080597b003a708214814938006e6de78400de85bef000c408009a3cf046880620800fad1d75d48016080105103f31880e60800aa90c619c81e44bb844010221a2c0010e08004ff007c2c800202fc20000a080035b00786c800e0803833000770804611f94c002a08006d300cb7080180800e6b0bbaa080380806c5b002cb0803a08074a700591c801a,
  0x80075500c4bc800e0efae0002a0805491001e5c804606df80005007d02000607707e000280ba810000c03bc58002a080094f00cc0c80bc9da89c030c042c6400e4080019108002e3025c9d008a0802683007f88800a0240e400d20805eb70008408042080d68700018c801208008330091f880060807973000c548048a96884005a0800fd90043f88062080b2d3001e1c81140abb8402881bef3c008e31473000060819637000e4c8036080247f004098804408000a703db7080060e5b0400160800463009a38801210479c000ca0aba40090081735f0000cc800608fd90005a01f37400360434d0027e08181f100020c80ee0808ebd0005288008080273700929880100336d8001a071c3c00540f236c005a0802cef001808800402b8f000e608014e7004d2480a00805df10090cc801e08145df000f18803e09971df0000148016080366b006660809e,
  0x21cc00020081c54900128080280800dab0a7b50804a7a0d7400600809d2700085480ae08057770077808070116ca000500800005a0000080941197d8000c080080501914080e0031f00001c08025bd00ef2880bc3688f000ee06d0bc000c8dbf1c00261b4510002a0803cbf00053c814e083a64300006080720800757c0030c8002651968006c085fa0003c41820802260475bc0324080025f0189b48020019ea4001c1af18400140a8ab40016080014b0ccf48805a49a4cc00542a686400a40819de10011cc804608537c70000d880b0097438001e0c95d4001e0b63800096080130735603c813c0e528400b06e9024002a0545c800781fb248000c080189b0195e080640801337005928800e52a164004616a3100078080001d113f4081e028d100010a08009f700dc84804608001b708006f70099610072,
  0x6cc9400408a504c003048fd8c00080800cb5007b44800c08297b90000dc802a589438005a6a1c5400701060ec00ae08494800f009becc3000018807467c0c0002e0804d5103960c803c16cf740026080282101c6a0805a08110bd00452c806408016970058448002156b20008a08069bb00e78c81080803f8b051fdc801008a7d4030c0820cb70008f482cc080ad5f007d6c805808009fd006b0480320803ec50014d8804e05198c0046083fe810002d0805008005171feeb0802803cf0000020800301034b64802808008690ba29480383882d400401d2a1c0012080084101aec8800e1089f400c402f09400840801d2300336c808a080005308001f70651a9000c859a400056b844040018080413300037c801208013df0445c080de0aeb7400240800a99006f34802809b98e900000c80920802fed00056880ba0278bc016c08004c705c82c82f681aaf00028,
  0x6db1f4004855e70c0030080009d07d1f4803c084f573000154800a0800377195f788050080138001623366400480384cc00b40804bf100e73c82a608002e700706880de311acc007e0805dc10020d0800c09d450b000018803e08007cf04745c807208032350007d881321a0c2c00fa1b9d800234025e48007e0528840026bd2410001e08023830021f480063a13480006c12e44001808002cf058fb4802401a13400dc08dd1401f40800e5d73aa5c801c08005e70eb11c8044419a74000a08001a50f6f90802010e110003c0bd118001c0619e0001e0802737006f5480da038c9000340815b0b000528808648bddc0118080026b0069fc855e080b40b007050803c080021d58fb48806e08344e30001e4805e080013908002c5010141006208011ab0922fc800cd8464c00128546c000900800d3d01c36080a818f6d000700803277001dd0800e,
  0x80059302232c8050149cd400d80800599004cc4800c037dfc00ca080026ba04b68804841152800420800053053fac80722be2a0008a08004a304e32480d40800b11008a64805802fd5400602ba2d4002c19079c00d209fee5d00000880f6051f1400d808004eb89cc3c829e2f262000060a92cc00260804fa900468880161e7fbc00541ec69c002c023c54002e0801fff0228c0806c20dc18003c08000e3127830803c0801c33015a38803208002dd080037300ae2d000c08035510065b480280818d4500039c8060080021d08004fd014f65000e080a5e3003d3080c6370c3400ee08004bdafd7788084082f44100006081b6084936900012c83c201f570006c0802d4900a5c880a208001150e779c804c080199303cc0c800e0802309004ca08058080013905d57080e40805585002f288174080727f0003c0801409bde80030080098f16f1f880100800e57027d9880143e0e3000dc062da80092,
  0x80249b00aed880c608024d70720b4805a0563e8003808cd380006080a279007f948072041e28000408000e501a0a0800e024fec00060801aa70a1c38802a080052900bc0c80160800185080028d063fa90032082273300007c82087d08ec012c59996400243dbd740236080018d0345c8803602c6a40016080048b01cf208032083324002808000bf08000c508bd1d01160801ff3007dc080fa08064db000e1c828208a7395000078804e080116f00540c80ba0803b1b033618800e91a70400160800c73006db0801408003a9045128801e097d9c003608011e7201320803008002f502f9c0800a080035baa721c80320c89180078055688000602e73c008408edcd900001482ce474cd8010a080af8b00733480b26930f002061a3bdc001e081b33100057880300c97d8002a0c916c00122c3d70001008030230080d080060802b6f01b86480020dd2a00124030bb80102,
  0x4100c400b0106fac003a0d5330001e080007f05e64480ec08156070000c4800608000fb08d3d0803c2d53d80022080443b0005c4821e2537f800d0080279d03097881260f867c00c8080085f0176d4800a12c58800560811de5000124806401d784002a0a5b40002601e9d400160801d1b0045d88086113bb4001c080089f00735c83500800dc90215fc800a01c8900002db71fc003a08002e72181a880260819dab0007048046a38d80000208016db0387ac801e08000e30175c0800c08001510144588060081b9fd0018588016022164002a0834a8700028880480426d80056080009708006df02a6ad00d0094d6400d23b2b4802eaabbaec004201bad0004e08005270fdf1c804c13a61c000e396c400028080035b034dd08018baeac0006c4ee32800440e35600070080000d080011b3ffc01003601b69c0350080a3b70004848076,
  0x6855800600801f9100c0c880340800a49027e70801e08021f510ece4808a08001d305d360801a1d81140018287714004208008290085b8801e1c4cbc006c0800a610b8eec804605dcd80062088f7a700008c801842611c007208bb127000080800c0805209026048805a4a7a7c01c20540b00546081557d00314c808e08016090b7ac880560804df902391480108c2f2c009c0903e4000c1143fc002a080187f00595880a8080a51100db78804e08014cb00102c8078080c37f000474801e08000c125080080140c4298006408165950013b08018b656e0002c08001190961888004080009702838080264f289c00221f6230008601d7ec001e1a63a8003608009f50c4934805a08013430063b880280800f95006678800c080006708001914cef61004a0f5bfc017204f968005401d700008041aa00017425ff7800820805a4d001254810208000c702373080c6,
  0x1ea3c002208001618f4e7080b00800107024ef0808e050a2402001b05a403d808001670a6084804264e28000a0080050b43ee408074830ab80058080005309ec58800c608f1000680da8c0004067ecc000720800b03983b1480b404eec4002a0800be946da60803c08235850004688024080115f0018608054082cc1700028880069a49940080030b6c001808019510187ac80e40802b3300053c803a5f25c0005c08024bb001fb880d608023ad00123c80680f05cc003408040b7006c0c804e08785c90000a8803e08025270007e48046028c800044a6d45800b408086750002508106080fd2b000ce480300802849002154851008001a3072324804e0822b590003d8805a0803f5f010ee48020110f54016c0805381001b8480fc031d94006e03ed28003c046eb0001607a7540002043fa00010080020b010e008020179840005a06c0bc005a,
  0x807133001930800a20a714000c01d664001809f8dc004208007b5001ef0806c053d48005c0800e9b012ca080400803eb900ca20801eb128ec0038031bdc000c0c8a44001e1c5920001208e0ad7000014804e0810d270010a081007b5b2004340801fff001018805808005a70126788032a9b3a400d6080667d000f48809206b054003c39f3f400100802bbd0018e480f6048d5001ca63aaa400a089325c001acab7a80010080187d0061f880663fa80c000c080886700063c803804be9c002202271000b40801d63111af8802c047c3000400800cfb195f9080560802b6901d6bc802a14c7b00036080055d01276c81ea08000891964d0810a0806f61001e14822e08004cdb69b608040bfd8a0001a0803b39002a2c803608001a5014600800c092698001ca5837000300844c750000f0800c1248a8003008000495c5e188032,
  0x7ef768001ea6b03c000c0800fb5003d5c802c03248c001602940000300801619002e20800c080f17500034880662744f401ac03f5d40154082ff57000384817001e37c0196979770004e14b62c002a0806e450005408060280000308000b38d63010002144ba4003c081f75900074c80a2954c4001ea0809fe5003144807208016a9018fa880200853b3f0000c8800c080139d000c70804e0396d400ca2b2c00001e53cea4007e080245f00db488024a7a780004408009352605188024080025719d830804688f34400ce081247500440881de0802db5000e04803804313c0048080119b0012d4808a2aa8e8019e567d9c017a080018d0df7c8804070450800860800b1103f24480e808013df02349c8030082ce6d00062481040807be90002ec806636170800b26fb394000e03ea28000608806e30000f480a6080013d080017b00be21001839e7f00050,
  0x5016b800783e9ac80040090c1a700001880020800d69038c84800408009fd0169748014080fd6f00022c801808005ad29c63c80160801f0f004308803008d12d50000488048822918002a0800049046c5c805a08f300b000030808a13e354004e080141b00a5c0802c0800b6f00d5b8801e6cc1fc00101bf81c00180c8574013402b08402da0846c002dc0800239403d88800c0800a630025508014088e1950000f880240d6d80001808a470002e080f1d50029f4802a08156d7000120808c0800e1d030f38801c0800f25010950832008017952ab93080040800167091e18801e43ead40012082390f000918800c08000b30800293021631008c22d4080012096724002a1723000054080005302ef2880f00d0118005e03d7c400b6d8d0f000360804121000bb482944bd4fc01ec080079d96b1bc80286fff54003231e61000343e7888003e08038d7023a5c803a,
  0x800481027330801e075c9c000e8d848800240811ec9000410811808001154088a08012081447f000f548038080710500043c807e0807500046476184003c0ca38c02000801a89005e648070080179b0b1dd481f4081b80300010c803a080157f000f30803c081f5550010f880c61a97e4003208000c50b7818801e080040f0557bc80120bcdf8005e080980b00aa4c815c0801f8500d5fc80aa0809445002bc0815409e958002c0aaec0002eaa2ddc002c01ff3401c00802159038fac808403750c0026080017f014bd880480800883022c5880180805a950112b880040800acf0015f0800808001bb03b92080b205e7c4002a0313f800087f5c0800040800313005250800c08c778003208007eb030cc4801c081e46100017480ce3906400034080729b0007f880a2080135d0050f4836e5bba580036080164500cd2480220800047080064103c67902187849a8022e4363fc020a,
  0x2c18e800a805edb80212080af2b00a54480ae7654880028080597b00067880260800f2901516c801808008a504e92c80580800d8542c06c803e08001fd122ec0800408003a9006fa885b405725000700cbd900080080037141b39080f608abfc100005c800a0800dd33cb3d080420829ec000e435910000a6298bc0012080443f015678809c080259d07a2e0801e0801a69000c8480500803ad50648648016b52a9800960801e950023dc800c0800bf5043cbc800c08010210300e4801e080a493008040804e1195bc000208001e76321a0801c62b8d800300a08480096080076d05687480260a693000220808a5f000b64802608001cf08001f7030201001233fa34000c070ef400160803217001b488024032a9000023ccfbc001602736000029fa3ac000442c1a4006009792c7000024806c0801e3d00a464804401b9a4001c080004908001252fe405002a7ac808003c,
  0x80fda9001338803c3829800014080574701e2f880de0373240010081198d00108c80600810e8b00426c804e08001390706e080323705ac003a0fcdc8001e6c0cb4002c080510b003364807801a21c00a06f9eac001a75c970005e0816f13000234800e0808bd9005b48802e08005cf00f06c803c0800d0f22209c810e1388e8031a087f0bd00002c8036450ec8000a0860019000054800602c748005a08015410030cc8036042a38003808082fd00cc988250080044304e22880680802291059a6880062c9e1c000409aeb400120802c8100417080060802d89057e94801408ed74005e0819b0b0007e080fc0801183003528829004c108008acd2cac001811cd5c003c0f3524001e4f1f9000ac08000530320b88186080667300377481da04b76800202547e8004e0806557020c8c8006a021d0004008000d308001e704905100540902ae50000188030,
  0x817f350001a4803e08b564f0000808052083e4c5000084804408159130001948034082395900014480ae08005ab6816f0810a01bd2406fa254658004e0904b850000248018080292100cd5c8044080e2ab00701c80120dd5d0002854144000ec03929800040811cdb00282080380756d000b808005652adb00803e08001cf2d8ee4801e08001753fc668801c08000c1017b50800c0332e8002c026c60000609c4eeb000014804008000a7016c8c803c080017b08001b704587d000e0275800010042f6000600c8be0001e445b9c00080815677001a5c801808016ed00444480160d9e78014a08021dd03621c801e0800265023b98806e08175d500013c809a62bb48001a0829d770000d4806a0b7390002610649c001e09f6e8000a080b53f00045c807e2a3318003208033b907919c804e080069d312d488154081c631001a708440080130700b59080720818055001e0482e80800e75002d7c8052,
  0x83760000141759e80054045ad0002402e6b80022b3145c003812474400480800e211b3b54808e080402100103880120a91dc003293da00007008000c7080033b0254a104bc081e4450002e880720875aab0000fc80383c48ec0076080026ba70ef88032080009508000ad95c0ed000a049ef0007a0801c4f000a4c805408001b103270480b470093c005401f274004808005fb028054801c0956940020080350900673c80120800419c3fe0880d20806785002c14803ac62a000012050bbc005a08001cf080023b0479b900060812ca30000e480b0080026b5194c4811873619401d00292540004080030101abec805c04f3e4008e0801b4f000bd08512080a45700823c805e080b73500045080140816a810003088064080049d0800511008dc10080576c4000c0777d4000361829e4002208005db002e50803c08004932e69f88038b4eb8800060802e030759ec800608006c50063b0800a,
  0x8a934004e080e0d7000670801208077f900053c803c080555b00265c803008013eb002f548006080b37d0021688030083f57b000388804e2efa2c00480836b2f0002548088081c289000864801e080002b2c69d080420800a31470124801e9864f000fe0a2d0c0022cf4110053aaac10c00f001b774014c89281401ae0500e8017008005090216888018083def100014880120805c0b000d5480100890ee9000024800e09d4ebd000008800a08000f1080019901317d001a0c24d0000c954ea8001274b64c002a03d400003008066310002e080061a393c000408002a10800827006c6d0060029db4002c125e64031c0800fbb00b03483e40805413028cbc80260841cd7000128802205db04004202bce000de19350c030008003a120fc1c802a08827450000f0800201b1dc0012852f280036085640d0000c4800a14c47800080802965002f18802a08fa940022,
  0x800b57030484801c72d65c002002284c00d8311eb4002e0dd32801ee080244102212480a208040f90015688064030cf0000c080201b11233880120800949020d3c802a08002b3010800802608001fd03e594803a08003710f27c0804a655e9403660801aa700dee0830a08016c300bcac801e080474b04b6908012080064902bc7480180b2c5c0026040d300028080016f0a95608026432d3c0028401acc0002080001d52a800804008001073b1a80801a0800e6b01084c802a020db8000c0815c3100052080100806ee3000b4080c60806f0d0045e4806e080628300a0a880782cca980090083b77f000298802e135cfc0014080220f043ffc802408003590121f480180818d8b001bf48022080072700409880e4080002f08001d32c4fc103ae08001fd02df84824008004ff00816c8282080014b080049300bd61013e0993cc70000248042a81fe0003815c8900004021f18000808006df1968f88006080058100a6348060,
  0x800ffd002ac0801806cc9000266a94ec00a008007d3003ad4800c0271ec007408035e70059bc808203a08000680542b000d01000065bf42d0800e063a9400b2080017ba6f53081b808021c70011e082dc1722c8004c0800f290073508152089af5500001c80460801ba7003c60801ad2c34c00540802dd303db64802404582c00422bb8f8000408006531782f0804208000e301827c804801b63c014a0911a4500001881ec0801139462ed0803c0fbef8001a0809397009b148034080010f075984801e0801541035fa0802a0814b7900174c8038dab9fc00ae0800841002600806ccad7c8003408016d320844080440808bdb000b488024080043f011110802208001f300c66c803c0809cc100858c81b027d70402d0080033d991b9c8132080a3b70031b0800808131c50004c0801e0495bc003601e0680078029188000a08003010e43b480384c805c003c03b2b40018,
  0x8000c105b888803602127400720800d85075dd8804c26e9b003f6089f64002c0805cbf0080bc800a08007b5005ad880320801ab9017d34800c0801c2b08981c80960a1466f00001080f620c63c00ca0800bdd001bf0803821a7c0011e0801cb700f804835c695a34000606a7c000520c6b34006608003df023670805602f594001c01e1d40090086cc2500011480560802089000ce0802207313400060801d1b00e6d080140836d5b0002c88024629b6000c43f5ef8006857f5d8006a08001d3014b2c8084ca6ca400780805d1900045c80aa0803d21000608804e08002830150a4806c084c5df00005c806a198f60000808b85c70000b0802a0801e8f0a294c8036081f5410006508366ce57b4028e0806d4f0102c88034080000d08001bb5d9601005a080a699000d148012083753100004880380b6726d000008800a0806a690193a4810a080094d012170806c0a365ed00000880fc080016101b8c08040,
  0x800251006414801e08027e3009df88026099194000c1dcb940058bb49f400680803c6b03746c802a1673c0008808008f511f2b080200804e17000df080425575ac00404827e40002080014b24b5d8804c068f100048343740001208020fb03ef94803e1e5c2000520c0a140030081b64f000ef480962800003903c70c020080f08f000130803c028f88002e08000a708001b70191f5002631e4700070649470003c084fb67000348803e029164008a810bc800cc0800ce58488d08580080002908000890f279102d0081a94d000090804e158484008c080020901f4b4800428fcec001e138df8000e023b84002208074e70004f8803216fbbc00060838b0f00032880522f709c002c0800eb700288480360493c000189211f0005a22ed64003a08009eb5310d8803c2df870001809ad40014008006dfa2334080a60800c9d006324806e,
  0x8048e500034080a208058d5001a6c801c0801675000b348080080a9d9003a348046080045d0126d8804801fb480206080008b01a144801e70b020003a05559c002a25cb7800eaa42b3c001e0839ee30000488024427d40000808002ab1e2590800c0871fe7000028800c084c729000380808801b1500218115b40050e08002390181bc80240800209080021d01949500144dcd7c000608c168000c06af7000484573000004203fe8002c169d20000a0800c6d2bd82c804208007db01d2088020080071f0021e8806409c900006e01de8400220a26600134046298000a0802263055ca480600800d8d1f9ddc803608003df00568880b00801c3300bf48802208003e5004d34802a0a82400032555cac005401d69c007c873b6400620b6cd80016104ea400d4122624003c3d7fe4031604b300059649586c0010,
  0x80e75500011080100801813247c508008030da00066026d2c000c064c4c007e080707500ea8080820802e5b000f9c800208007cf12914880e8080007f043cc8806c080080f08a5708078090ba0003e08003291c600c8222080078d30d3a08016083f04002c0a52b400063cbbd000a8080047f0682c083ea35ec4c021c0817849001784805a08051a3029180800c08008db27bb5880100801273001008803c036570000e0da744003408007d329e5e480128c3568004e0800049080039707f045004e0b4d50000c09ffd8001eb5dd6c00360c2bb001c8080002f05da20800c02cc580140080a4ed0002d8802e080132d029274801e0824acf0009908074413978005a08a46f900007c809a773820005608038530014bc80109504fc000e08001f700ef98802443d23000300800a670037308060051a7000c4a9030800c2080082114d5148166080016f038d48835c,
  0x923880026aeda2c00168a2370000e04f55c001c1f5a7400060801bd10010b08024098be8b000018807e0e8d6400b60330a0023a572c8c0012c81ec8062a445c1c0022080b387001230800802c920000408125d100178880180805d4100b5c88042080444500c5c48018080031351ec04802039deec007219d590006a962ae4000e08006171ed7e0800408061c70023e88050080015d00c15880880bd2e8001806e8c8003608001cd07e6548066404580001a18ee6c00160801021003ae0806008007510264608050080008908000fb9646410048080085f0095b0c0160804f490003e4801408006a101e7c4804608054eb0029d080b4a0ed6800fc087d82100015081762cc76401720ff8a0000e08006d31d6b9c80700801505009e4c801203a50001ce09d74cf00000c843408012bf026264801608c0a2700003080060802335014d9c80180801a7b0126548002,
  0xa96300006486814001809f05c002e0800233a8aa2880cc0803577056a60805c3d1c38033c08044a10204b0843c4c05a8000c064620001e0a6bb4000608006ad290bf88062686bfc00160822a6b0007f8805a0801fa512681c8032080055d014ff0802a01a9e4000a37f7b800605598d8000c36beb0005a08023b10011948008080293f0972148072080370700137880580219a8000c08005ad02112080660804e67038a0c800608d7e1b000078803e088a5c0016081b037000120806006dce0005008135f5000280805808013eb03b8b080321341ac009c08005d5070b04801208039ef0073d081f2081962b0008fc8094050d5402b42a3ab400f004629402700845ef90004b480303f553c001c08007554b00b48162260b80005a128ea4008a08000890df158800602fb1400240804f1900039c805008863c900005c80122e2e20001c,
  0x738d800080802441003c58801c08001cf008bb08054080501b000a08812c3db81000b008e7b00120047f5000884368c00380080074b0b84c0821a01a40c013a080d463002438802a0800cb50229f4803008002ef031c3c80a008022ed0081e4800808087a1000dfc804003cb3400060800281116c28800e0800acf037594807c509ba40090269cdc0006a9d838006008000f109e80880500545a8006a2892cc00021a3c30010c8b1c58008008037a901ffd88282080018d1c918480520349b00314178c4800940800a6f0387008156080438b02a60c808a0823bf70000c0800204d7ec01741bb2e4003408139c002424246c000e21db98004008008e104a148801a0801c190012bc80244b292c004608018c1007800807808004ff004fb080201e43f0001c0c1098004a0813e010038d4802408011450464ec814853a0e4006e,
  0x804339004a18806c080e197005960801e08016cf01165c801c0aa904000608005770377a0804e0805a2f0123b4805609bdbbb00000880100872f3500004880066c36e400080803263000cd4804208053fb0006c8800a08001eb008334800eb999080078080d535000958801606282c005c08011ab00301480580800a131b86f481340e7484005e5e98c0018c080095533ab78804a3e30840034045324001408005a70b68e4800a080181d0043508090080044f00ca5080600801d75036e10801e0329ac000e080260b11090880400801f9100ae18859c08004bd015e808028080008314ac90801a3587ec001205af68006c080eabb002300800c04d168003c0809deb0001f080a25dad1401b418f4d4011c08938bd00002c80360800bb90635e080060393bc007c16eaec0042080cae5002fe880440800c6d00a570801c713658004e0ce604000e080032b00a420801608001b70800649009a8d001e,
  0x26ef0c010e074678008260483c0236030c3800540802b6d058af081180dcf8000c00db60000c80570d0003c0800c31016fa8801c61d04000061093740080080bae30086a4801e6bc15800163b9b4400800800f7f001114803a02c80800440805ddd000f70803c080c5a700155880b808283b50000d8808c08049630017b080be281cc401aa0496800168157cb0017608000c516f43c834e7413b80004076e60003c08020b901aef88020080d481007f18800608009890abc34803c028fdc0030080016131758480660f49480052031ecc00b69e519800100800cf726ba88803c080427d007350809e0787f40060ae124c002e080067900ac08800c08001d3010e6080a80800c5f035bb0803c1eb6580032710a34004610a298015ca65ed001b2080bce10006d48042080a4e10004588084080b4350033408624,
  0xb535ac00ca559b1801f40800259009e6080643cf378004a148cfc000453accc008c0804f070075d48088081abff000324803c087ab55000024803c08030bf021fb480e014128c003a08001b113dfd08008084b283000160806a080377500054c803603c7e0002c07a7e8004c08033a307683084082518e0000808001cd09449080100803aa5007290801a080009542ca0c80849a62040088bd5f34001e080078d00ed78803e0942dc00be080111532feb080020800eb100136c80960802f29006800808eb813dc00960427c8000e0807e3500dd0c803438000036a7534800808096d300122c802208011271f0ce08020a7032000120800ed100244c804e0800c890046a08028083e50003e082d4f900009480120800b15002d50806c01c0b800c031ee0800280c118800020804a1d00529c80060801367081c38807e02aacc023826b29c000208001151e35088072,
  0x83d33f0005748006039508002a4c1b7c00640890dc04acb44e04002208009a302c340802435afa8003c053d00001e0809d150015b48006080016702dee880500880a9500003880b80806c91000978801a02cf5c0030c3b83c002a08016eb053b4080880afd70003cd2ab180036296c64000e08012290029f08060080bbed000c70806008000fb4866b0800408009430239b8800872372800460800269848cac80f60802c5700eca0833e1d624c01f0080024b00d46480f8368bb4001208013ed1b0e90805408016690391188064080149f2b194080080843fe100043081660800a8b03933c8104080014b0b5dec801e01afe000660800281080033b02daad002e08003cb042f48807a08129e3000244802208007132a5040804a8241c4001608002a518858080a2220c5c00025ee4880058d39c6800120f83f4017602f4e801360800329080055d0058bd0182022fd80156,
  0x6f7f4800480805c47001828802e1b7ee4011a080c005008868854e08173f3000184801e080271705b06080460805f3b00045c8032087ca9b00007081ea080003d0800047338f7d40020809469003e08801814ded8009c0f63b0006608001df010b5c80280bd774001a0800ec300682080107a0f40009e087f5dd000184800a04e21000121f7034003e080121f0031d080120888aa5000104807c0ac14c0042080021d059f10801208002ef07d09480720658c80056080016705d6bc80ae01a1e0005a086e4c700004c804208006b9016f18808e0b4924021e06c55001f00800a93005b50806e10c4a4003c0f0b2400720806e9f003f68807008144ad000138803608010250061ec802a024a6800180800c8902cfe880122d72b4005a1a18100030080035b004650803c080026900d90880cc080160f00126080560475cc003a025a4000cc0806ff70013f880ec080025f0df91081e6,
  0x8004eb027edc816ab3c84000ae1510cc005e0348a800e60802e0d0006bc814a155668003a0c1764005008001010800853013d45007608008ef0079f8805c0800dcd20edb0800c080194901a9f8807e37c5f4000a8b3548006e0805fd5015ebc80d208021e90017f8800aaaa594003c022cec00240554dc00ba0801145427b60804e080008304d3f48002081520b000280801e0801537002b3480460cdb1800300800581007b1880c20f57ec01ce080aa3b000638843e0800923bfb60c80700803109000c54804e024cc00030080069d00ace0802002de600028081a7ad000690801888cfe000320802c0f000a3480f008410cf000374818408004630d1c348012083a9150000f0800e08001c90100e48036175c88000a037644005a3046e00066080678100f0b4803e340b28006a08002dd04c71c802a080b2bd005190801202340c004a0ac7bff00000880287690980008,
  0x836115000844819e0800c5b001b50815c0800905020dc88016109fd4000808000c16ab38c80520800ce381bcb88024c49a1000ba08058c1000414824e219fa00252038e04000402a63c0006035898010e080189b01194c800e080112d005cf080340a8198003c087966900003080560800a7f297584809aaa3e50011613a84c00480809e8700a10c8004080fc6d0042e4804202347800f6080374507281c80a4082c70b00059c80040800be90fab0c80360800191049f80817c023b4800b205c6ac006613da1800da080099b016cc4800a080068300cf3080f008023ad00a7d081b801e8c0005a061b5c005e4d343000320802875000f3480c41b347401220804f75029720803c080042d016e68803ac33ce4011a08001e7091c80800204571c004c06960c00146ede74015014e07c00f4082d3d300006c802c080098f7992348010080032905589c8054,
  0x800e210e6328800808d9c1300002880cc08000a30a8dc080960b48ec001c08000c5036d14803e6168200004472f38002c080004908000713a5f8100523b98bc012205711800042c8dd000c8956800002897d7f003c008120d70047d083d80802eb1001980808cc48208004c080153d07bc30800e0800b9903607c80342216c40086080026b06fc40807c08d138001a08027af00935c80240a361c001e0516b000100c05d0000c27478800020800d0f10adac80060455d8001c06363000ae0a7bec300000c8038083bbbd0001fc803c67dccc04a80800ceb325014802c0801a870048d4802e2d6798005008ff9800400800071061e78800e08008210196fc80360bfde001aa13366c0298081930f00171c80061a40300048080082712fc00801808000a301a7f0802608001cd167d4c801608002dd009378801e080ee0f00240c801418d1740054,
  0x3282a8002c08413830004a0804e0802bfd00f35c8070033e7c003c080285b003924803e0b8a30003a082b5ef0001bc8008841cb4000a0801c730a264880cc0800fe934e60086c848071000a2086e47300002c80880800779015ccc8020ab020c0028080011b080013307b3cd0008082021b000614800a08005c92c3b3880780804285013f98801808122390001988084080042500f540803208045f5003d6c804006906c001a080110503a89880cc1b5d1000060c66fd9000004800a17e65000d808001cd055140806c08003371a0448804a116404003a9ce0a0007a0806bdb0004ac800a08d7f09000018807e01da8400aa080a0fd002a3882860806c7300435c83260800ae723609082ec049938002c080438d01b400803a053a0c000e08000c108002a107a75100a613fca4000c08034190027fc800c1732140014bcff6c0006080b5bb00014080480803d790098b0803412bbf8001808003b90526388018,
  0xdcad640060264cc40094080ca930001d4805409693c005a0221b800380bc968006408009590070e0800c0806d5d00070880620832d970000f48028084dab9000324844c0d5e2400100f09fc005ab07d0800060805323000384800e080f35f00056080c62fd4cc028c08002871e7f14800e9ddda0003620363c001e08000b508001c90c3e790088046158003c044550008c0805df10002d8807257af84000a08001671148a0802409c6d8001a0b0774006a8106f0005a0801843000b04800e0a0d800060a042400004080ca55001cc88180a31aa803bc0801069002d408024080001d08001a32d1389005adcc79c001e08011ef0247e88076083befd0001ec814c08000b31e0d848016a58568002a080023b017f94804a08118e5000bb080ea20bd8400640ba24c0096080c457005178805608003df00b3b48018a395dc00586a3ca40012,
  0xa44fc003c8f42c4002695c128002239339c001e080531d0029e8801a08017e100347c800a080006d080015d02ad2100500997c000109dda6000140459c80010081f6910002588026080061f0177d480724a732802da025524003e0801645101ee8805408004eb1d9a10801608002877dadd48026505e0800e80808cdd00322880200800277006d28806432658000387fa4d001cc0806917009108835c60d9400004080042502ce68800608002590065ac802a01ab08002c080078d00fe00804c08013ff0263b880aa083a50b00058c805208002e7335fd0802a081f2af000a5c803004713c012808002870067c4828e0802429088f7080c0451bb00022080ac39000d8c80181c8624001e6bcca000500825b01000080806c0801d950030e8805a080468d00076c8078082cccf00049c816208000c5015340803a03dd7c00301792ec004e080025100e49080900806c0500cdb0816a,
  0x42e020038e0901ec005a320250002c05d6b8000a0800d5500ab0c804a550b50003a085a8950000b480081520540004080147500c09c8006080045d3fc378802408009f503cc90805a0595bc001402d9bc002408240970000dc8028080098f008fac802a0e9ad800f00920580030089e7bb00007880de1d8bcc0026066ee0003c070a08006408006b9004920805a36888c002c0800e2700275c82ee0800223408758809601bba4005ab581b8015c08008531d3a20830c2b802800120800a9f00f2448076036f18002a08001eb33345c803c037bcc001e0753f00020036bb0002e08009551cbd748042080ddab001290802ccd88c80046099c22500000c8024080040f4d271c80300800653062844801a080597500bc508004048fd8000c08becb500003081140a651800fc0800133118770824e08021590042ac80a21e0d1000e2,
  0xc2f1e4003e080247f001b80800a045dbc0036080179b000c00800810ceb0007e2c1e14002409f634000409e244004a027610002e113acc019a080349d02728080dc0378a8022a5bec4c001c0801951000bf4802a38ed2800620803109017aac813e02e168043c08001a3b2cdd080260811b81000244805e0c1de800080db3e8000c0bff00004c08003d7063858802008040870457e880100800035051ca8804a122da40012080033d9d549080487876400016080268300eae4801a080045d43ac60800a080026903609c80ea095ab0700001880780662e8020657823c00b4135f5c00460585a8006c08052b102b2f080120800fd33a7754802a08002dd029658806e082f8a300071c8046080002f08002f5099cf10062080028d03139c80180812dd500059c829a080004f0523d882a0b30218003405a900000208002f500640480dc085962f0002dc8032,
  0x80392300f528804e0349ec004802a0e4002a0bc20800320291d4001c08001f70221dc800c081c50d00131480300801565261204818008313270000e4804a1eeb300006125c8400720aa300000c08000e50e96d88016080244105655c80060800377718530801e08004ff02b20c803e0570f8003c08096c100028082dc0f4a18015608147c700202480580800bf52948c48012080028700796880020405940028080033714883c800c27f75c007e0800dff0376e081ec1d39e80026dcb914013808004093d28ec8060582274017e02607000480800a1f07a400805c50e7c800780800a3d1eef18808808c8980012080080f00651c80780800cb38d0f2480d80f2e5c033808003a900d48c8046080025908003010364f9000c080017f00de3080860fd684002208229c9000420800eae0cbc00ac0f88d403140b9a44b000004805803af5c004a08000ef0279408022,
  0x807aa5000c10802408001750275d88028080a29b00a2a8805a080004f080006702e20d000808083dd012acc801e0804a57006398800608bf7ef000074801ca9362c0006cc69a80054080029508002f5015b4100146befa8002e2b7afc003e092cc000b2196fd4005c47785400040805fcf0143dc808008061b500031c8042080038f0111b880a60868c9b000144823408000c7d85a8481320800d2b00ba0080088b9eb0005a0800481141494808a468778001c08227b9000510809218c484004e01f1b0008e2cea04007e0804679004038835a12972c00a2b31960002c0a50580036382cac002208000d3080024b02cec90098081c8fd000a48805a0801039022fcc8024067bc4007608001eb008400800e08006ad016c84803c0803379000694806c080dccf0006a480401863e40012081b4e700063080240800425242298803802dba806be080042d20888480a8080534101d994802006caac000a,
  0x8003df11f65c808a100015d0274b880240b50c0001c0801517017718802ab18cac0072081f00d000210806008002a1005c10808c06a3b80076d86cfc0008179134012a0a67b8008c0803703063b9080280800737027cc080680800b9b023210801c08018e5020238806c0800d1f002ca080540800301038b988012080025146a514823a08000b3036f60818e0800e0900128c83c68960f8004e08003cba25e1c800a080183b000d08808408022e5001140801e080146b0015248008a4065c0094080010702cb14817008006a1003f9480060802681000860806a022fec002a067968001e0801c730586a48062348d480016266e74001a01a0d800180826dd90006c8800a05079c00d808007450142d48002096e60005a07a56c0156082db23000680804e925964001609dc767000018805c662500004608002f91f1d0c85960800905749c9881b40801a7b0578a0816a0802abb0046c480de,
  0x4b8df00018080004950292080180801ef70e93d0804e080031d0645b4800809a3c8900001c80040973a40008023a8c00663fcb60006a08021c111fff4800608002770409808008084012100013080e20e9f64000c37ee340018080012508001c11229050006080006508004810314e901100800679003c0882bc080014b07e24081c21cb92400a863252c006c14e914003202ac7000240806ef9001268806c08002830800469006eb101f6080078b002f6481500800b4707f83c8014081a7710000dc805e08000591c64a0807e080002f06faa4803e08f578004e721fb400340810975001d7c805a32fb500044080cca7002f08805a08016a90013c4805408001af08002e302ba8d002408003a900b7348012085bc730002e0801e08004bd01330c830654aeb8012a048b34004a080013908004c101eb3100220801d350069848084080082700d9bc80120801b251bc90080ea08031190014c480444b9ed4035a08002c5008c90800a08001cf008f648020,
  0x801cc900c55880b42b01100066080543b000c3c803003698400086f7c0c003463ad1c0066082c8c9000180810a080074b13b4e4800c97886c01e4080310300072c8414355ddc00aebabb68002a080546d000c8480f00800071cd00a4801408ca8c700002c8012166328000608022090011a4802e080025f559da0803602160c000e0288680078080169f000e48808202c064008c08027a70444f4807807623400240432440010080351d00c8c4805a08000fb1a1780801a34a6fc00728e3a68003c0800167080090700a9d1002e080101f023d0c80d2081d86f0000f0800e080b7470018dc821c0804fb70159bc8252084901300006880820f354c004a0801e25001b20801008011fb0117c0800c08299990003488050080076d041a288040065e98005a083493f000084813a0800eef0d90a082400802af106dd6081980802581000bb08030080003d03f250800c1ebe18002e089bde50000548006,
  0x81345d003630803c08084470008b8806e0887b4000cc5b71400de0804ab1015b988118d322b805c008002576bdda8810e08001e7012af480dc0855939000204803c080035f0ce1848012153e8800060800fbb0476ac80360800a490074d080bc060ec80012080d0ff0007648018038c8c0024081e0c50000c4805a24d1a800708af9a800b4a6c3e0001e45a95c004a06c7100030083319f000790801e68b97c000609ce48002e15266400ea0807b71005b9881c4080004908000ad09bb91006408083ed003c78808c08001393008908418080079d00f420823408012af271b7880140800191009d708094083abf700025880360802b27000a5c8096080007149be10804408003b3006a48801211b96c00120800dcd00698080180241f00046080006b08000ad0cbb45003c0800095045144805a08091f90016688038080405d0086988018080672701fe88806608064f10032bc801c0806b9301aba480200803b5900334c802e,
  0x80096b013e5c80c0080b9e700482c80460803983006d208030080017f080018d084a8100300800233006960805c08002cf04193880760816e410004a4801801da6c008a08002efa17b88801e08013f30024cc803208013450e0d58800a02457c004e01d748006023f0b8003808182930024b880344a59b000f00800eb720de70806c080010108003470174a90008084f20100038880160c0a44004a3a7ea8001e080b5ff006e9c8054080062f09cd34819608030fd0119588198080065500871880500800cf10015288582126ae4002a0802273131110802e0807e7300092480326a2c50007208af67f000044801c029454000c04f0d4007e46f6e0005008011d747720080400a8a80006c02662800c008007130537a880380801d09001978803008009a9004378801e3f4f4c00841e547400341cb474000c7dc49c002c08026ad0e46a4800c796544000c08041090036d4801008112130000fc801e,
  0x624a8401f008001a300bf7c811a0800a85003498804203398400207878dc004e0859749000268803608578400600854fad00004c809031290403c60802867018b808172080083f04307480d20a231800180800bdd44cc88800c08005cf0356708030070d700008080109325c4c0807262a61c0094085a3fd00011480020811041000490801c0803e65008b0880121b63cc03ba9580e0003008072fd0009008032080044f004864800a08000bf050448801a5d8564002a080108704420080120800f5900569c801e0801159018ee080fa082a35300020480a2080fdb7000bb8805408007db0d9140809215ad74003a0b578800a45d362000707a8e00009201b184008a080006d08000c707ba5900b8080194502c7d8805c080085f003aa0803c182b28004208002a508004250096650214058fbc00560805c2f00f1d080ea0227d4020e032760004216d304001e0800175027720801a,
  0x28e8c4007a508d9800122ddc6c00ee080118d006c48801e08008590044ac802a0806e7500a908801a641ca40004524e74003e080c5d7000df0802208030cb0599f4801a08004e100a448803c68cda0001e0800d8502d87480043ba30c0072080329901aaa8801a01d534000a080378d001cb080180804e1d03b70080120801537001d4c80180802861010104801a08003cb009e98802a0507ac003c0802a2500593c8028077544000208003b32f71b8800676a05c00f00800d871866a48036021100001e02499400060801e2f0f40d880b20800971001ddc800201cf700048085b951000040833c08019a90d2c5880540db32002580804d9b0056f080940816c7b000798808008020b900543880526c216c000c0813139003144807208051110009a88006080250704eabc801808000b508000e5032d6d003e0e47f000ac08009eb0571688080080062f092b58808274214c003cdbe91c0068,
  0x37c8c000e0800a970cf308806614eb8c001e080003508000b509b23100181703c00022080af9f003dd4807a080004f069578801208019990013f480a608008150214988024081752b0000f080080804be300164080a008014e3340980805c0800a3d016c88803a08030ef00d47c80e003ad74052e080050903b4c882ca081b26b0000ec80121dc18000280816057000e10800c080015b052ae88050021ec800520310a4002c23463400225bea3800083635f8001c08000e90ea750801a08002b301550c8058080a22900063c800608000f10ae000800c086444d00007880a20670ec0056080058101c50880700800493013e48801e0814b330000b480cc0800cc714c67c8056080ad0500cd7880280f48a80030081f759000678800c811230002c64145800600805b790007a8802a0808639000efc800a08e26ab000030800808001f72a5bc0804e06678400e20697e004b80801021197390833a0803b89001b0c8018,
  0x4d398001008032cb002b98808c082afbf000140800a08002a100873c80a403ad0c003a6449d0005a0801fe10011348032080034701304882b80827a27000338817408001eb117100807c0e965800360890feb00005480140804bf100246480fa0800281007680801a0318d40046080012508001910b4fc1002408009ad1fff68817c0807d09002080821c08001cf071e58808260147c003c080067901d6dc801208049df00037880fc0d71900048080024100bca08030b8efc0000e082b9c300005c802208000ad1aa2a0800208007c903f28c8004080e7fb00225c80e6040438012612dcb4009a0800577c3316882f40800f0b0b9d60807a080010d015a5480481ccb1c003428fa1c005008009fd682844829e0a70880134080585d0004f0804c080093500523880060885e0b000024801208736f10000d8803e01d41c001003393c00841e273c00b40815b230005ac800808118c90004c4804001b714003c,
  0x1ee8a4003e08011a5000e50814a980ac401f008003b3059c04800809b50c00967ac860011e59d53400360c4fc8003208000e508001c9098bcd000c0654dc00580a9a64001a1f9c88001c08003370049e08032080684d00324480160810283000390800e0811fb30002b4814a2306200004290d78008c0800a7501984080760801727008304805008c4740148080016f05091c848cd18cd4030c087159700002480120f75300036083794f000144801a080252701135080120800233130e04800c0a1f5db000014802201c3b00014a3d668001208012b50e659c80600805189003f44806a053af00014080d2fb002d588022087129900009c8092080fbc3004fc080782e08d00024b64d8800541b19600006dbcff400280804121003b4c800e6d5f08003648562c01380841119000424809a03334801d008000d30b4328803c08007090455c08024,
  0x18ef20003a082529b0000e4811415f7a40012020e20000c1075c800140b3da001c00823f5d0004208104c0e31800120813cbb0001548072030f50006a08000b505abf481fe080025708002f5033181032c0c6b08001c080000b1a17b080cc08000e5080011b135ca90056b92454003c51de34005a08044a5001b80801e09c4dc000c080070900f76480ca080e329000558805421051000140800409027de88004080015b080016f21294100420800305012c9c801e0802351008d00801e0800a613c0714802a0800dab03def080e008002b324cf5080ea0801dd70033348078d0e01400e203712800da04bf44022c02337c00c8022f3c006408a549d000084802a08001f7035430804808023f3111ba0806208222a700125c809a117a6800ce056194002808003f50167c4800e63e0e0003a08e1c3700005481ca080368f03f68880ae081427f000dc481a2080142f024ca8806c07e360002a,
  0x800dd50042d0818c0823f590000b880045754f000c815116000ac5143c80036080609d00705c800c03a6ec00a2082d7e70000c08002719e1c000408009430a75ec804808001cf08001f304f7f500020803fad017ae080fa080bc45000f0c808005b16c001c0c1a7c015004373403444c8e0c010c1428fc005c08001190800175012fad00360803e110013d0809cd24c18000a1b4c5c00fc06968402d2080758001208029e3023efc80060ca0d8004008022bd0183d88042092a4dd00000c809c0804a8f021894800e2bfd6000ac0800d0f018c18802c08001855173d0803a0804ce10004bc806087da0400023fa048009608020ff00251c8016080152b0202e0820008020e30223a080a804c5b000240c0b78008ed55a0c002c38c704013c08035d503753c824236fcc8000c25fe400064080cbdd000348800c053760001206d4ac006e,
  0x6b99f8000a08021850023c4809608000c108002dd01bb89005c0627a000160827a990000e48104080098502897c80285812440006388050001e5e7f4c000e08003fb08e4a8806a08001cd45b1e48020781f7c0294080279b00085c83f0080022307fb4c80f6080076d001f70807c55c0c80006080127100f054807e08000fb032cd08020080055738dc10801e256a8c002e0803119023088806e0802c3504efdc800a08059b3000498804222a304003c063084000e0801d35000d9080288f0a00000c080006108003cb08cd490008080047f003718805e080051721225c8012080020902041880ea02f6f4005a0800bcf01f9b080128bff8c002425c14c0038033ecc001c080006d3528cc800c080042d090aa4801a18c13000460528b400d2080034722b5a0808c0497c801440801d7b1a804082b8079090019808008bf0023e0807071b740001208003710993b480185fc7cc006e,
  0x80dc0d000304804c09e991d00000c802ccae56c008a08de00002204f554001802a1a40054b46354007e0801a2d053b68800212811c000409d20bb00000c806c080004f030e348020d7f4a40004080059508005c9005ff500321a76c80022080020b19e1bc802a0ffe400008d94290006408414cd000408804408004e10128e0800c02d50800160bb8fc008c48c9bc0010080008b080025718aefd001208067310045c08036c08e8c002a080007108000dfb7ea0100800801c4b008f00801edab0340006080298301b6b8805e2f83bc002a0800abd048168801208003371130048066061a880036080078d00ce34806602148004a00801e8f006640809c08128e3003b3880520860283000084803c04314c000c0800f1753db4c801e080188f005c88803c080a9eb0028e080540800293174ac880540801e13008a3080aa02cabc004e25b7a0007c08220810004f88056085d37900008c8012,
  0x80015b023ba080960801c131a992c804c0801b7f002754806003ca5c0018080a1ed00dc5c80200800503062d2c805805c37c000c0802903000c6c80841a10fc004208014e702101880981048e800ae08004b105c1748022345978058413c18000d00856231000060804a0446cc012a080540d001ab88134a034f00004069e580012209d24002c0806c550094b4803a296028002a085bebf0000cc8024300c3c00480802e3f0038c4801208006ad02d618804e0801fbb175e248038301244003008003a10784b4802a3b05e800606c4418001e7a865400be080004308003b31059f1006808002cf5212c0804e08a08f10000a480160827e9f000e2880300819f7f000198800c0800107a73400812841f41000cc08076df0017a883f603d7b4000c0800b99003ebc826a175dc000109f2160006c0802e5b00067880080959167000028806496483000a20959040014,
  0x38b6400040800b2d00adc4801e06f2d0007810ab2000120fcbac003c084238900003c80fc080fee90000e482fa0297a8003203985c002e080065bb85588803208013570015048040080103d00320480561db4d8010c080669b001710801a08040f700f944800a3f23b8031a082b307000574802e09073800140826bc70003b08042128c5c0082080006702a55880200a0b280016778fd400260800481b4d7b080485e3ea000580c885000a808223910005a0805c081ae6700144880be3c8cc4001a042308016e080037700b954827408060850006b480120886f810000f080362fcafc00080c087400100806ff10136bc8048093e7c00f208174f7000800800a82a5a4008a9da418008023465801b403a2300006080585d00038480020e186000245843080024a8e23000d6801b94001411ea7400ae,
  0x2654400382e8514009608001c90808008010080024100f5a08008080161500143080420baf5c004045a13400840805e5700387c8026032a8800040800a570d9fb086fe049d24000638a1b800068b1eac002808040310098dc80061a6d00001e8500d40108080d5b90001bc805002333c017248513000300db030007e3feed40074080017b12f4348072080c51d0010a8800c0800f6b066ad080180801a7d01c7c08018079070002201ac4c01be0814ea50006d08034132a6800540800301011ac080bc988d6803fc0807c3100025081380815c1f0009a0800602dc9400763404e80036080385f020244802a08021a10148f8800609b3ac000e82f1000096080015108007cf00cfdd007c8f00040104080876b010034800a080399102afc080ba08027b903b36480f020f73c006e0341f0006a05c724009867bf64009c,
  0x80139101b514810e36a7f001ba029c1c00060800e350044708002bb798c0066080564d0013a0805e0847fe700009c801a0b195004d20800d136ec28c803e50ad7000164b40140002080018d02e8a0800a08058a9000d2c8050086679f00019c8082bfe54800381bfa58005a05c4f400160802ff90018a88048098268003c081ed3f0000908108080082924a0808068080122300559080160618e4000e09a5e8000c3353b0004e0802e5b001c6c802a085a4570000a0803008000950adf00808208000e3080049d0216fd02ca0800aed08bd88803c0813d8d00027086cc691d580066081cc5b0000fc803010c284001a025018002a080328d06933480280f0ce4000c034074003803c14c0006038840000a080d3eb001b9c802c7bed04002a08000591793008018080303b028d308004080427d03ce58803869900800400827c0d00022880024bc404001c,
  0x80127942d07480b4087a8ed00003c807a053510013e08001019740b480340800e5700426c80c8080c24b00022481ce0800239d9f0408022234d2c001ab69db8001008005d10081d8800e0801849006434808213b19800120800a8500240c80ba080bf890003f08054080002b08004190aa179002a08004b1003234803075942c004208000953a9fb0807e090234001e0800dcd01abc88024056a90000c08009fd0193f880807abb3800640803d37000690800c0c25c80002080023b03a7ec804c080826100300c804e080f755002ca080180c7b90001e08012fd3342cc800c0800a13b29fec803802f314008e0926100044070828026e494064000c080694700024c800e0807ba900e9d8800408045f70005708042080006703243c80060bbc2000080804d650027d080e4080568f0002a8805e0800e7d004b248074080122904e37c81365ce428005a080b17f000dd4800c2c5b0c00240800de50067a4802c,
  0x808e79000488804618bba40036080010f12ea00803602b9ec000c257844001e30b4c0001e02646c0008080112d005404806a0fe16000060ae894001e081421f0007f8800c0805d1702784080bc08062410002f8803408001610825608186080432500872480320813fcd002230802a080391d024524808a0804fd90012b88058164ce8002a1e2b4400b607fac8013c5614e0038c08091bb00420880607566e80130047718014001adc8004233c97400040804f4900234c806e032600003487e538000216348c001e08adddd00009880520c096c009618bef8006204b0ec00e4080026b1ab364800402dbac000e08016550a62b8800a080040f08006f7005ed5006023ae340056566288001c08030a90046e080020801d7d003cdc801c0819ee90006b4802a08012470040b0813404b0e8010803309800580801b2303b088801e,
  0x811abb003e8c80227dc778000ca07b800008071b30009c95a1b8009c4800002b9e6dec02e0e3db40018508c5c005a7a13c0004e080042d0152f48042019fe0009c5de6280140131048020e08007730601bc81bc088ee7900005481940802dc7007c0c80840bef3c0022c419a0000e0802f2900fbec805ab4bab0002e09542400b40a244400360802fab0004e080a2080326f0008ac8018080686300060c800608013450574e0802c083048007c08014b70033f0803208065710038b4804008003a102558480026db5a80082080048107b7748024080601100bcac803e09471ff000020804c080020b078e28803c4225b0002a0802a250274d4800203107802822d182c04a40800f0700628c804608015b509fa20803008001856de840800c033c1800060800373230274805a0800f4725054880ec01f33000464147bc00ec023654005a,
  0x6ca98005424ccc0003c080015b012d08807804e978009c080044f07fda082de3a6a8c03ca025770000e08002830247dc801e0d6ca8006a0810691002ab4804e080513500e6e8803c058770002608005d58cdb9c8004030d5c0056080251301ef50804e08066cd000d648004108ffc00c80a7564005a080aa35000158802808007eb01345880b401c0b0009608004c168bd04805a0806a2b00efd080960802b6900c5dc80020800089080017f1a52e1003a08295c0006080166f003ae08014026348000a124e24007841ab4c0018080148d0176948044080222b0affdc8136111ed000260bd7909000004807008007273659ac82b40803085004b4c804c082bc97000a5c8018045384004e08000170800047d324090102080358f009624809802f1ac005a35831000660820cbd00055c800608006b901dcc8804c08001fd2b95c08072080003d064eb480c20802a4f00b758806613c2040018,
  0x800bdd22137080b60800cfb001ffc808e0802fc3035dd882e408083a7002ce0816e080260f01520c8028380874005c0800ae50396ec810c0800ceb0e964c804408bc9dd00007c80100802d4d001c74801a0800d2b02726880b417aca0003408025d9001098805608053ff00040c8118080f35900059480380856add00013480f412de0c003e08012b30266d8801c08000ef023670803e21b344002808028030014dc802a168510001e0801f91037efc807e30352803b608029f30083d4817408021af00d0fc817e0800fa35f8b18801a0800a851cf23480400801f01013cbc804401fbbc01800809a75000c2c804220d208008208422c300003c8020080744002808024b503ac2c80020821d0f000070800a0801b9d00933c80300800bc30020ac80fc68ecbc00128935800042080150b004854809008000c501ce9c800c4063ec000620a378000e280ebc004e080035f45e60080103947a0008c0896180070,
  0x80405d00be9882b808001a5019f6880020804ed70004248012074e60000c0810a11000488806c08001b101ea708022dac6640024080023b00804c801e0c0978002c2e1510001608005bf1149e4804e091b7800440800f0701ae00803408523bd0001f88002080c01900095c803c3e290400540997e4006009b11c000a080f60b0007e08050081bd0100010080240801f9902bef880180800bb900b55881364fdde40176685550014e0813ba9000204832c3446fc00180803f670093ac802a152cc8004e088286d00001c803619601000a60802629063bc4804a080006d0800443025451003a1a8614013e08113590011a080200896200052081898b0002f480300800925012cb480120800d0106991880500803f79006aa8801804dbb8005808029a10129a8803c080004f08003350f9d810054610818012c08033730079808042184e6c00980632fc00a214fd58001c0ec6100030,
  0x8004a30468f080320813e31001484802208003a1187a2880423ab714003808003130109e48004081b7bb00150c805c0800a99004eac80400884340026080098f0a7368802e6da1cc00902ad854009c038ba4000c0800337007224803008090370003cc803808006bb745654800a0903fed000018800608200e1000924800808b48b900005c803c54e53c00d25c90800018068ff0016608087bb012e94821e0b7418042c080017508003df01ecd1000c08017c9001c28806c08000a3080017b445c0100a872ead000820800eb100af74800208002574e2ed8805804861800f208031ed07bb2480041143b400241e4c2c0014506824005e615720000e08372bf000364800a081be1b001fb0803c043cc8012208010bb0036d4809a080276b000840802a15bafc00cc08007c304a0f480eac9a20000481d1f90001e0800c5f012dec8026428428006644c11c00422073080250,
  0x3aa4e4003004113c003608164a10000a880485b3f08002608022bd09056c8006081a2730001f0804c08001390140588038080374f001ce8801c080184d002790807208004eb080068500531d004804089c00260809ac70028d0803ab3ec1400320862b80016080754d012b9482d808000f1080042d03df7d055c0d60a40012080bd9d001c2080260800407030a6c800a08007ed018cc0800e02a1e4003a080023b08002f50285f10068080ec290001a0803a08011c504dd54805a080058f0093d8800c080145907a0a08018080020b04a0d08006081ca15000b1c805a08003770bfd90800e123c2c0028327714001ac43b10008a080346d004634801c13e17400780815bef001374801402ddac00369434c0002408004b1080068500327900360825d0300073480281f0b8400260802d3b0157d0801e7ce574000c08004a3060f4c801819345401e60807973019ae0821c080017f17fed880e2080125f004b3c842808010910909148022,
  0x80017508001c100a069006008067ab00ac98805408010871aed408006091e54004204ad30004e080d745000edc8002081f585001130801608003050111cc80120803445000b40802008000950bde00803403490801700806e9300114887ea026484000e5471980012080202904b064800c6fc83c00060801aa702528080880801ab1171630803808000ad01c70080040800607081ca8802c0804a23006ee0800685b91400280823a830002c4804a2e9f70001ea7bbac001e080e2ab00579880400204d8007808006fb0094388024080003b080022d364381000c2c3238000283ae24000a0801d6903159080420f5d6c000c08040f700774c804e080002f096a088162080110b004be4805c0832bb70000f4800a0e539800080804dc90335d8801e080234502965482a0424e8c027608005bf1e54d0821656e73c02aa764df0001e0818e6f0000b480020802a89001370801c585a980008080110501c9888052,
  0x800e870027c480fa08000a3545358800c0bd270005c11939802f8080d195001a28804e081039100042c803854c3f401f60800ae704425082c4108348000e0800a6f00358c802a44f758001208000a31696c48048023e6c000432e7dc003608037c9000750801a08055b702c92c802a18b708001603030c005ccdf904003a0813fbd000330802419b828003601d4540006080011b6be71080a21a5dc400361cdee000c808103990003108006032f3c00300800aed0096ec802408039b300443c81320800b5700e858878030bdf800780800e6b0014c8803404b060003c0800c5f0222a8802008003d102bcd8804e0e7cf40006080006d023ec080460b7f3c0038082578f0003c4803a21bf7000200f0c50000a647e740008080015d01d9b4800c28aaec0004028b6c00ba080006d026718800808041cb031888800a0297540006,
  0x800b115b0aac802a08097330021c08048170e5000120f1914000801d0e40016064d70000c11a4c800426c354c000208005d5004d30801e08008333b5a248034079974000208008e101b4a8803a0805f4701581c8008081a65f001b1c804e0c14d800340800337019c8080200817b0f000340806a0800061025cbc80c00800b5d00173485720805e1b001958812003f1b800465d5b8c006608030710401708012043674002a080065b05c5c880240bb7100018080743f001c8080300800cfb011be08026083afc10004c4809a1f99e000360615240066080233300520880480800f53047178811a1663ec003208000f10764c080300aa860000c0801517001bb88028245b98003608004fd3e10e4802c08008cb0531048012088be0d00005080300800bcf001690805e08001cf09c6fc803208039bf003790802ec1917c003612dbd800d408000610fdfa0804e02746400e4,
  0x3d61400440ce56ff000004801e081604b002060803002da0000be0800b9b0015548014080013308003cb00fd85001208027e3002ca8809a10d37c00120800059033ae0801809b8b0004e08bbc0f00009c81d60800a630736d8817a08054110003ac814208008690046b08048080009508000ad0a48e1000e08087f700e71c800a086afc3000090801443661800404fc968031e1d5d1c02ca08049ab011b08804a03713c0006080b50d0005d8803008f2d80064080063d0129f08020080087107fe70800612ca640072269ec00010080007f080015b076f210050080035500dc00800a127dac00081edeac004c08006ad14a3e4801408005db28496c80103504e401b619af7001800800cc700e2b08002c19acc003c080294706923c80c60800b1b0091d881e639070c02fa080007f7c8058806c1f9c10004008008ef05d4b080120800b47014334802a081c4270000a8802030acd800d2081d6510003a48040,
  0x1067a000c04f19a0003c13b318003247957c000408000350b862c802a08000e908004c701fc9900140800059068d8080300805bb10059e0807e08017e902c6248012206500002e09bc9c100000c8018080044900d35c80982edf6c042a08334070004b08008080015d01ade080460803f4101d07c820c0f4744036c080d50b00802c804825f0e400820800061080052f038c71004e7bebec0002080094d660350803c085fe7b0001b88016a85664001217e0f8000e08065a5000a9c80900800f4d0017e4800a080020b0b0a78800c3813000012081dd5b000894803208011d7363e48805e089f301000024805a08064a3000e5880082a7ee8007c0800c8305b800803601c554007e080d74d00076880d20801e7100fd4480cc084586900023481641839ec000a080040fb63880804a0832e5500029c8370080035f00b76c81a008004d54c338480100800a2100bd9c8002084aff3000038801204f8bc00960553e8009a,
  0x8002a10154a48002078388002e0803833000bf48002080765501307880060bbeebb000004804202880800d0080c6910002b881ac05f0f00084421c480024094b70300002081aa0803bff05bed480eed4bd700008085d87b0000a08052068a3c007407ff64000a760a4000240801c8b018558800e0f383c001679db50007808025f70074408096093025f00003c82e808000d30369b4835c04af6c00243ca474000a12ca5000180a5c0000a8080026902bb3080260800f0b01c96c800c0801a2100194c802a0a6ca800101fadd80014526930001201bf3400160800b112cd120802008f1e0002a33aec400b808387bf00017480a208053db00601880480f0dc8053a08086d7004b3c81160811bf100290880360807c8b000544803c3b6734008a08023dd024130824c17a8a8000a080539f000984802a0289b0002c08001c1569978801c,
  0x6876a400d20ed338002a06dbac006a9361b00012080158301497c809c3c1794035c0801b7f0390dc80400800e57066e94800201bc8800d0201be80200807668004e080215f12284c8022080ed5500010880ba08009eb02b074800c0806539007e54801808086870011ac801402247400cc02b93c0022084df8000c080e357001260805a5e0764000e080187d0094f0801602da1400b60d88c800d01d92c8013807c75800aa0810dc01240800b2308751c801a08049df000e38800c08009d900da8080160806fa3001e0c8078193d1c02d808006df03617c801208026ad007990816c0847d6b00004881d6080011901773480580874a8f00018c801208005c9010158806e080c2a700134c803667d2d0001e164f140010080c6b9000c6c80860579f800dc986730011408006c50076988008084e793000038803c0fb4e000060803a1300167c801c,
  0x8383890000988072084b6bb00004c82c20b28f000ec06d17800180a4078000a11316c00620469d001180801421153660805c08090b90026c8807e08488c01060fd1a002d008711c100018080061790ac0002080194503e990801c0203580014080041b0800641006251002e080a897009cb480c815553c000a0801ff30c47d0800e08008f50202cc803648120800e48f6ec0004e0802a83001d5480521beb8002880f729001560800f670e81ac803c0ba2ac000801b16c0006084975d0003b0805a083791900005c803608113bd003cd081aa0b2454028e991ee000c008032ed0024e0801e080de7d00094c80520276c0001208018851b5274801815be7400b00dc3ac012606e740000a08004430070d480c6080116f015420803804d750008808081a70007e08194081e547000aa8800408dcae9000030802408e6725000018803ec5713c0048,
  0xa815040012080e7470006e080040802fed00b1488242080c88f00209c840219b9b001ce081abe1000dac8058080051724c744800e0e9558000c05da90011408005a70800829002a09007008005ab003a38800c08001bb02c190803208003a901457c805a0800b5d003c58800408005c92f5110802c7b06b800120c54f40054c2500c006a100001da747988036080a5850041348078083ec7500015c804e08007d3013860801a080cedd0002fc802e087d881000030803c52ab38001a08034c9001234803a080a17d0006f08060080941300051080860802e010005fc828c02ebe4008c0819d4002a0800b65012d6082560800d0300567c80020548f000e80805fbd00ed6080b008001512509408106080026500dfec810a0814d410005608064332058014a080393d010404801e03b988002a08006cd005d84801859a1bc00320801b370036e08060081d2cf000320804008028d9000a20804eda463c00420811f33000fc08074,
  0x52ac10000c092ebb5000018803e03298c022c08000d30398648260086528b000034802e1151b800720801933001b84804a089a7210000d0800c081d18500018880a0080335b0063a88030126a080060104fe8004a0805fd5000fa4804c0800a4908e614804a080259d000fe8803a080ada1001b6c80660c328800660989f1900000c8018166af40036036b7000804c6850007208004cd05eb5c8184036c6c010a023cb000480c6020001808192b3002150802e689a0c001e080144d000ca88014080de6d000d708018080017f89c98082e0080006d08b74081380cba3001dcc5a99802a0485d2800220801a230009e4801808022670df194807808017a5056f9480f0083630500011480de08029e300313880180801d3f002bc880060800e35001374803c08008ad256aac803608127a9000e58801438947000300802395006b50801e08000832477d4801e02495800061c34740054,
  0x80003b091470805a08009f76d7c7c8008cf9cec001008066410054b480b00804d6500854c801015f48c0002080229100be18803cba269000241681280064d303e00014067aa8000c7c1d20003636cfdc002408347cb0001f480ae081d131000610803a2cc1b4017aaf534801f2474f24001a08b1ac30000b080100802eb1002a30806e2023e4003c08000df080017f26e2c5001e080077903bf60804e67c8dc00340800a930029f4807a06eb280012080078d0510f480223f1d40010408013af00150884140f745000ae08126ef000c4c80600800b990a039480100b748c001808001e70a938c807208001a308001bb0089410078080296f0092108006080060700d1f48072080003b111ea081ca01a1bc004e147d70001611001c002a0ac23000d80801ec100c00080740a19d8003c0d5da00040081dcf3000120802a3321240002081cb8b001bc8801c,
  0x804be303abcc8006080033b161970805a08019ed001a64805601d6f0001651966c03fe09fbaf90000088042080add10065cc802a08009890035f08058a055a000ae01aafc0102080011508e50080441f25980004167f70005001cf1000600202100046a2743401100820c770011748178080759700147c8038105b8400ae3b4cb8014a0272e4007e26aa88004617759400e615bcc0010008002811ea8c0800c0800d3d018d38801a04696c00160800cb32bf638800c0800641006e10803c08005e72daf388032080e83300127c805a0817abf0006a0809408017270009d881940330700028765900005a08008f90b0a9c8056080004308000c509ae21007208004b1027f4480880c08dc00c00800257261cb4845608003590076808026047e3c0016080220302c1a880440800cf7001b80803a0800115c8d06c800e08205af000250800c07ee180030080f8770007e883f4,
  0xa9afd0039008000830863d084103ea53000305215d0005431fc88008a0803e57000a3c800408031d5013f44805a049158006e79144c000a08003fd0370088038080135704634880040805b67003150803847e820007603525c009603eec8004a0801ac915641c800608023510072e880187ae1680028057018000208002ab0d5c74827aacecf000c208006c58fc8f4801010cfbc003c2a50dc008c08004c10062a4804c080df4b005a5480621f2760005203bd9c0026a2b8d000a6c6d23c0006080440b002b3880180803481053da881f406664002b61e33fc013e08009776c4ff8800e08006a311ec2480240802e0300422c80301bda74004c1b1824001e080009708005170207c1000e08639cb0001dc805a0803b81001cd081ba080097105742c800e08017ff0b0ce080724ca71c01540800db706b19c80e0080cea7000484800a089a000042,
  0x1a730c001a080738d000a008030083fa6d000260800407225800aa0c0e6c015a08123cb001a10802c080017507b4e8808a08000c7080060702770500640800347052bfc80d40809cf100083c808818be5c00d803207c0014080083f006df480407a69040024022c74001e0801591007ea8800e08fb00b00001c803416bf0c009e28cd1803ba91a54c01d20800e094184108386028c940004085d8230000e4801e028fe00006080077901f02c80080281fc00061489e800124752f4008a024f40004085a1c0007444fbd8004608041ef0039e4810215d278000e53383c0016100004f7b780080260802e37009644800a08000bf02cfa0803c08036bb0004c88020612698001c1914300024086064d0001088014080701f005d40807e080032b00aed4801808071db0005bc80ca07d2800072080206900357c803c0800a57026eec803008304cd0006b480ba,
  0x801bd900a5c48010028fec0018080129700132c807228f62000200800be92c7460825c1be68800a2080f5cf0035ac8014096e809000014801808023bf12c3dc80220f2028002086e7780012413a2c004892dde4000a173f4000a80804d59001f50807801b00001b8080050b006010819e5a43f4002e027528003c04e180000c080092b002e68806616b8dc00f20800f430174c881d408097b70002f080128a0c8c00180c1cd7100000480be0d8fc00026080166d0049cc808e202ab800b4080137b009cf0806008007cd0096f0803608005cf0228b4801a02a670000408000ad0abe5880125d054c009622942800bc0800427003ac0830608001a30800259017af5000a02d660007808003590042f080360801b2f00234c80660884c71000078801220f22c00781c047c00181d44d4003c0816c630006e4801e08007eb003300800c0276a8005a,
  0x26414000a008000b3324c00800604a79c00240802875005dfc808408000c5026ff48030248cf400c68620c8001a080189d08234c802e080bd5f004b788096080094943ff4480266de2b00154080425b00a248800e0803541002554804e053e30007208017cb07d3ec80284d7d14000808003370d9e4c80126f29f8000c0800b230b25d080120afdd4004e0e05f000400800c8300513080380802987003d60808408007bb013ee881200a4cf0b00000882f4080010f1cb2b080a808016e102b5a0833005b9c0005e08005930113c48044a84f6c001808f058d00001c80e208016190018d8805008071c3009358801c0806d99007290800219d9bc0070bb10dc0012032e38001e08027c5000ce4808c232d3c002203add0005408c56830000488014080035900d240813009a0e00060082b475000060802c11738802aa08019150018848158039bcc0016082207b0001688062,
  0x821f530000e48044080014b08001a5063ca500fc0353d4006a080102113c56080fc08007cfb803f880501800007953878805e08003730707348008450acc00340801b6b0012b4804a126080000a03021c0002081538f0001b88012196ea401aa187210003a08003d1004884802a08004c101fde88042192a440162080011901b66080c808001c90b7b5080a60f7f44026c0803e87017aac800c2a8a7c00b20854d001160807e79002be48186a06178004c080ce0b0019e08008057590001e08000fb55566480ac27ec9400181c21d4001e0800e270b7ff08002b3e5d4006c0808c990003dc80481bcfc4001c0808f53000594803608015490966c0803201f334003423aaec009c092028f00003c8036080793f0182d08018081745f000120802a080315d001644800c080952100d1648006110e3801043162a0003c923618044e5542a4001e08005090b48708008,
  0x80abc500088080220801a7b132f24803209e8ff9000008809c0809a7f002ce083f6080083f0b8264800a0801e490070e0808c0806521000658800a08006d909c1ec80500653a404440425d401b601f12000060800dd301ac2c800c08248d10003d480044cd73c001e080a5cb0009a880300800551232608800608fd840018080055d883c14802a080020b06aae8801a0804739009b3c8028026124001e0804f09000528801e0802923032244801208b611d00004880780805cbd00d428807208038cf0147cc800212ec90009c081928300089880280846c91000168804e0800647002ab480423a6f6801f2080032b01e00c810e0800b650a648880022ecf9c000608273d30002a8800c0801a510239c080e205735402b20802681010128811a080385f014eec803008197b100072c819208018b90023a0804a6c386c004e781010005a079f8400120807f630039f880180801085017918801847cd9800180710a8000a,
  0xb3cb80068061e58000a0800c6107b68480aa0800b03011720807e08000711c46fc80ca080016f0148508030050370004e0805117000bc483560803c5b00171881cc080048b01845080080da0c00082092677300003c80180810a1100168c800604d5800030b6d8a0000208000ef19c79c80123c84980028158a78001a04b1c4002208031430699908038c0c8c0000a08453470000fc802c0802f1100113c80d27d1d9000540800ef901ffd8802a080563f001fac84960800251006ee88068caff18044882bd98002a13e0fc00780801613006cfc800c0deccc005608052ff01c42080540822ad7000278800a02316c000c080e12900075c80060a62c000140808365000a78801e080f035004c7c80366e7a700042930e2c000a0c6228000808018df041e788078020cf80018037ee800120809feb0003ac803a08011d70626d080b008075bb0026f08018,
  0x80759d000490802e04262400a8080048159afe4802608005570064788030080229f000d7880100800c11257fe88056080d4f90028b4802a0803023000bd8808202820c017c1bc8b4003a0800335005f288090ae6888000e1ae664012c08008054e12ac860a088987f0001208050367dc0002e0801697003e94800e0805deb008588809c080078d06ec30800c08036ad07c5c88066bbd254000a080129704d568802c0cd1c00022773dfc001208001370551b8801219269c001e083648b000228800c08018a70010e0802c043298002e0801807084ef480e608002810ab0e0821c1c7ca8000a06174c002a0809073002dc0804e081a6ff00189c808a092eca7000030802a08032e90299dc80122509380018080d943000d6880c80801e95000e48801e0b2e8c0160080245f0029dc80cc08006f1029e5c81a0392d0400d6d84728006602b5840026030740001e77db740016,
  0x8001a500abd880d28dc474005611b26801cc08009250509d0809608001fd1e8f7c809eae2638000c0348100028284460001a08019cf03fa0c801208008ef001e9880400da83800141c652002920425f4006e08056e700046080a808002b3006190802804adc0003602331c007a092aa8f00002081f2080136700426481387e634c001e080033d08004c10068f100224bab9c00320f56980022080276d010df480060984d800720800cb30070a480740c0dad900000482320800e2107a23880540f31800036080032b191ebc8002080565d01c1b08012080b99900025c804008017a50444cc802a0f6468005a080649f001d0480120807e0100e04080ba7d84c400ea080015b08002b3025f690098047e18019e0ab80c01ea084f78011cd26880013e0804a5d00409c8016081069f0004c8800876c988003408001f7329b208008080153d1a6ad08028040b000008,
  0x9224e8007e080006d0800509059485006201a1b80016086edbf00003c806c03a77c001808008e9006864803e0407c8019808076630004b880e808015f70418688180080399b02eb4882a2086903b00004c800a08014e31dd5a0801208009230031ec80320bb5f8000a0817a1300012c812c2b61dc00081097a4002e12a440003808000e5080010f01301100121d08540084081841300010483ca081f34b000690800e081b08b00013480180819a3f0001c4808208000c108003df0449410006024ad4001809c7b9900000c801e08039290016c8805c35b150012008178cd0000b080340803a630004388026664a8c002a139c780054080028d08005d1007361001e4a6c2401a2c9636001561da714007208008330023d0802a09db0c0008a45424000a68d5e8002008051350254188012080402b00920c80720264b000700801253008c1080eac632c4015e08041bd025de0806003d1600004,
  0xf0c1000a2080004f080009586d86d002804c65c007208021a100af6880ba086a2a100006c804a160c30018a0c76ec00446b3834001c080023920c67c80500806dc3003064802a080b43d0001b881621c970c0010240aa4005c08016eb0ac14480be08005ab07b5108084,
]

theorem S0 : RSFrame.seg 52999723000000 52999723996652 0x410400000110500114000114100000414410014410514104005455114504455504554010554404551455554151450415410111414544151455511551115515451110111555415551514454550511555554551555554455515551554410554555555555515455151415554505555515155455554555554455051555555510551554455555555455555555555555555515455555555555555555555555555455515551515555555555555555555510511555555555555555555554515555555551455555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999722991808 0x0 D0 7513 = true := by decide +kernel

theorem F : RSFrame.finOK 52999723000000 52999724000000 52999723996652 0x410400000110500114000114100000414410014410514104005455114504455504554010554404551455554151450415410111414544151455511551115515451110111555415551514454550511555554551555554455515551554410554555555555515455151415554505555515155455554555554455051555555510551554455555555455555555555555555515455555555555555555555555555455515551515555555555555555555510511555555555555555555554515555555551455555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999723 * 1000000 ≤ n → n < 52999724 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999723000000 52999722991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999723 <= b) (hhi : b < 52999724) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999723 52999724 RSData.cov b hb hlo hhi
