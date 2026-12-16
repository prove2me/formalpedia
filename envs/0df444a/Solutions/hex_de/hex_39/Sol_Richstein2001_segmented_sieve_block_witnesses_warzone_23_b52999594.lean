-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999594
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:26:15.015604+00:00
-- url     : https://prove2.me/submissions/896c2bc2-9c94-4bea-90d0-58ce2de9361d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999594. Every even n in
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
  0x80084100292884d65854cc004e080044500f91080820981fc000806bf8c008e25e720005c03ab6800340804e4f000480804eb6f3ac0038080038f00a96480041df9dc00201956dc008808001d302c9ac8026080240502a4708072174fac00d00809f89007c7480fc46677c0008080f48b0003ac801608002092004a88044031790005e080c77300048c813460dd0c02ee0800397008ab0806c08003731117788256080bcf30002dc8014080150b001c3c8040236dcc005c08005774693c4801c0803df301284c80f21d1ef0001808241310000e0805a08245890005bc803c25e2bc000408000e501491c802a08003b97fb1c8806c080035b01ad0080063de72c0050078f04002e03403800c60806109007a34800608001990af1a08014034c180054453dd0001c08001cd0142f880c00800b7b001de880203652a80010154938001408010510ba1d0962c,
  0x8011c30c90b882442de4c0032408000ad0a7c5880560800d0100c224809628c8a0000402f35800180803533001bd8804a08027d1001d6c800a08036f7001740801e7a09dc0006069e280032081077700082480d2b5fe70011808014450417c0801489b8e8000a68d84c002a08000c50ca350804a08000e9080013917918d004203bd08001e080b1f1000e9c802a0816f130000b8800c080752500149080040b5f9800780801c2d041c2880020801f99076b4c85263106080002919e34000a08003d1221190807208016250044f4806e080055d003410835a4e860c004686a69000300800017080013d14cdf100202135f0005808002770111c0800804d0b0004c08016bd014958800e0801d210027d4811a090e5b7000028800a34cd94002c0803c97000e14801008004cd00549c80ae01c9e0002c1083c800340484e0000e0442e4001c080bb97004cbc80ba081f3850001f88060,
  0x9df07c03d06093e40030313434003008093e5005334800e7894d8001e0303dc005808012fd00234c8030194d6c00142f9734000c34ca0c00c6441b50003408003fd741048802008043a502c848805408002dd0056c08028080031d00a95080c008000970357f0c078393000006e080f529000154804e1d973800820fbb14004208001f766a50081a4080a673000318804a080023b011cb48022080007fb3e620803c01bd680012080001d18e91c803e03b37801000800355a0d748834a0800b930f321480ae9bc21802580a05c3100000880a8d667980100080e0f30001c880200800c3101a6f880641b12f0001e577c2c00180820a4d00093c8014080d2350001e48046081f3cf0009f0804408006c5040fb8803a056964002a0856cab00012080320802531025fb480ee132ea00054085c38900022880240809557001d108176080014b222214805e775cc80020,
  0x3cbd84000e13fb400006080002f0cf67480180802c9300a7a480940800815001dc4805c1178fc0030080156700607c80780dbca4002a0bd800001c03cac800080802867063938801603ab2400089d9ef4001808227170000bc8070082031500009c80f602e680012208003f101c8a483520801a0514c5f8802c0801979024c408006083295d0001f4802a08002330111a0800a080102b004fbc80d20802cb70bd0a880020c779c00109b858400e03f310c007e1f1a0802d00800c89003458800408000b31411208018080a0b700afb0800608045ef047d54803263700000960813139000fd48040133794003e023ed8001c1745a00018030e700012080011914364c81b208070bb000c88801c0800527002f70802601de34000a08006c5a2ae90800eb6c03c004c113424000c08588400d208006851b6ea0803c0800d8504bbe880c808045ad003568829a,
  0x8121a5000330803e15a414007816630400b803150c00b00800f0b0b587480ca08006239fa50080f6080014b08547c807a0801105033860800a0308f40030031b9c0014080041b080051500e53d003604700800dc08011c300d6e0805a817c44015c57a224004a0616a0017a0835c1d00022c82fa6e4c38019e026c54005208000ef08000fb049279003008002bd0ae408802408022f70015f0801a08008ef0037dc800a05aca800140800a99bf2480804e1764940004179b74004208001eb28be8880060ab7ec00680ab67c00100802267006d5c80440802ae3005c74801c080080f121f748050020bfc00d0062b2c026402ea7c0714080d3a5001254802408003d762ec5c800e083bb9f000188800c0800c5f00a210800436c0a8007220bf74000c497dcc002c37ff0c000c0388c4001e0804cf1017fc0807608726d90001bc800637f1e80036,
  0x800a75002094807817e1ac000c0817ca1000114804e080009d0621608098d71d300078028a8000100800083048360807203d224016e0ef76000c808c03000a235663c002808007ed035bec80980800cfb00173c80344b9ad401b204ce8000061f15c400d808008f92996cc801c080327b00048c80780800a3902fff4800e1766800078080201d075310806c080045500d13881420d449c014a08196f700072080080803ec5000550804e08681b500012480100b2e3c00600801d39004a4c81ac1c536400600802d4300050c80c4080076d0066e4820608064f90015c8800a08008e9045174801e135978003c191fa0007e080229f0035048014087c5c001e04a0c0004208097390041b484b4040e9c009e0288280006080023301c15480a20ed008000408005d10027c08042080112d0694ec80680812adf00433c800a080b807000408809e15569c00a6,
  0x87a4c50000848170b25cac0060a418b4005a0803299053000804c08046cf000588801808002ab360048802a08075e50005dc814c028114000a081a1cd000768801a7d0fd40022080159b018cc080441411580012083ea43000044811408035510009f482580736dc0022080024b0091f880686c41c8007008055d90292f880b0b6163800ee140e5c003e02bed0005819a520000c06c04800660816b41000504806002e92c031a038cc800a80210e800f068fdf8000c213640003a0800161080019900cbad00544873a4001228008000120804337008f348084080103900384c8020036f64000a08002b300900081b80ea4d0013e61208c00c408003b91ba6a48014080047f00699480460801e2f000c18802008170ff000b68802209bda7b00000c80120807d03000ed0803c0801d9f00469880740803b45002fb0816807c70001aa239b7c01b4,
  0xc9b0c00460800259458d908044080089b05f1f8801208001b7acd1a480b808002f5080032903318d00ba4626c003189596d001ce080018d080022309585d001a0800e2f020bc0802a08111d300013c802a0804b3b007dd8803c944320009608006d31ce2d481200439ac000c080316d00214c81146c64fc00220e9310001a08015d709d274800a080010f26077880123bde4c00680835fad000124801c080a5d900a014805008011d1029e3c8040080d43300039c8054080bc1d001e84800648049800c8080396b009158800629f5cc003c081f21300058c80c003cecc00123994f0001c0889b51000108803608115eb0000e480480806b59001efc806217b1a8000646d3e40016027d80005c0851f800302e2db8012a05142c04021cd19000602276d0001e0800611bdf27c80021394f0002a0805f3500457c801c080c91f004ddc80260805d3d000d4882be0807993015dac8034,
  0xdbe9c002a891368003c0800fb500c08080480802abb00fe9080f6087ba7b0000f4806a2d987001f808000f16666c0803236358c001e2966e0008e08011c3451c44800e4d1518009c05c9900034042fa8016a0c6004003010424c003a1da06000120825ad1000cfc800626cd300044cf20c8000c08017e900be3081b60803bad000f5c8190080027702c6948008080189d00206c80300802bf30020d4822c8c9694011673a27000d2080366106650c8048445d2400062adff00076089b143000024800c2cd1d4006c0800b1b005ebc8006080020b008628809c0298b0005a08000b3080011902cfc500680800f1730a274812c081afed0005d480e408002e7025d2c801054717c000c02e0a4004a08004a920a70080d260262c016c0813caf000174801e0800f3117c71881c4045ec0000434c8d80006080030100cc2480183263f40050,
  0x8bd21700003c805408c30f100009c810a0800a750b961880d00801271032e6881a4080177b005e80827c11215800bccd8650002801c44000020313ac003c50be34001808107f90007f4801ed3b0e800540800e75018e90802e0833f650000cc807a02aee0001208002e30509cc808e0808c6f0001e081200800047080018503dda1004a080094d001e7c804201cb28000a568dac009c0809fa300216c8006080006703c2d0807808000b5025800806e6577dc004e2ce2680084080fabd000280820809597001d00800b9b007af0809056201000180800083158f80801e0802db500090480162fe1b8009608100610006b480e008198fd00130c8054080358f017a4c81480c3654002a0d20600024bdef580006080a5d30001bc801a08003ad5e7248808e0c8cc40006a85a30017608005650669d48010080ef4d00027c81440801ad50569c480c6127f50023a08037070040748008,
  0x4a9eb0004e06b5d4001e03ac68001a2374c4000c081ebc90000dc801608008332014e08060082d6c1000360807a06e884001e080203300c710806c0ffcb80046080142f00324c8078223e6c00d80d5ef400865bdc600112182a9c002006055c002e0b9fa0000c08000fb0bf59880021daeb4002e080035f0270d8807a08089510002ec802a08016e10bb0a087a408005d519b298801202bf040052080008b0800175104eb1000e080a24300c5d48018088f3b700001c802a0800059037a508018080064101cb808004080095f00f8b88002456c4400160534480078c444a800060804bbb000c84802460d4f400300803ec5003f9c8062083512b0000a0802a0805d0b006664802e082fac70003f08038080d9eb007fc0806403b86800540800455009390802c080ee0f001558809c081428100094080c4cb6d480030179f28027e65839400169c3bd000c6,
  0xb82bc0072080065b0528b08330092b1001d401e36803e41980400084080acf70003e88004080268f0d6d70801a08000e5119edc80040ab71400121983f000140807cdb00ae98801c0800aa9003cf0800c08018c101f0f8806c080003d080006709c181000c060678002a0fff240042080004708001fd0368d1000c0aecd8001a08003550194a4800a0520b0006008193a50005d0803812e300001c080037102149880360801a170009e480320945b8004e01afa4000a08082f9001d88800e38ac44004608002f5029820806008001af00e6a0801e080844f0077c480181f4ea400420802f0b0098d0801217b83c003e025d5000fa8e05e40014080425b00553c801c0801b91004cd4804208057d1000d688150080026b02fb9885125df1ac000c080074f0281cc804e081751300260081962cb6ec001a081bda30006e0801e035854000a492ff0008a021abc0006,
  0xda20c001320c007c002256b42804f40800cb30019f082f8044340000c08003b3287c28800c0800e4b006e708012a0749c0044988654002208681f7000120808c08019cf0029f88022080097152cf448060670bb400380312a4005e2726b8000804ee6800120cec5c005e08000e904b2e880120800db70630b480440953e8f00001480120c0e48000a01a394001a08004090090d08054080013d0a196880460800083024474800211de38004e0801c2d04ced48082052cf8002a02153407c8552c5400080800751015d9c8048087745b0000c4802a080008908005f30420210028266a30000e029b3c00e8119c340014080496300c5e4801e56d10000b20b8494004a066638003008451010003e8804e067144000c0802ba900409c803a08000a3080025f0892810006080922f000f84801809358e300002480ea080004f338df08014080b48b000748802a,
  0x406990003a080118d001a94802a0e2728003c080205f004350803221ff2c00941ecbf400200f0b3c000602d5c80040080c4330017b880300809bbd000c18801a08004cd007ccc803408000250ef4fc8090080134515b424816215f948002a14652c000e022ac800420803ad50010f48064080143300128480480927b400a2134238001a03864401121bbeb00092088a2c012a0214380018080085902be4885ba17a7f400180811fa50000ec800c0800acf1a21b48010080064901fbe4805c08015830012dc800a08009eb002e20802002dee0003c08008ad026d08807c06861000060802e0d0920ac807208006a3014e808032080207700d3dc805ab3c968000a08028ed01d8a480740800e1d361c9c806a5687b8006608049ab00033c8122080b28b000428807653226c00440d066c005a0813f550005e08006082588f00073c80285a2c940062,
  0x15ea00006e080032907781c803a080d2110007b08006037f5c00540804c33001c1480b002ba14004602ceb0000808389d500020080600f4f400004081d23f000b28806e022294002e080001f100002515600101ee08002a15ce364800c081a24500019c80f40805a1f00bd3c80540a09bc013808014b70e1cfc80ae09d83004bc1f70e8002c034820005408000b512bf488004a013d0002a082bb5900009c801208000d301ba3880420b301c00ba545f40002c8941b8002a0803b2d0015f4804e3efd68002415d1900042081345d002774802213a598004e0ae06c0146046c4000220800cf70026048006080001f28f3b0800203a7b4001805e364000a0779b800443b0a20008e080157f008f1c81be0801df50c7df882462667dc01fe08166bd00010081b4863bf800c8080dc6f0033388016052044002608004250320308060,
  0x64b6c00300800565459804802a117630015c080001f0c8f2880540867dcb0001b0806803adc0002e0849fc00447f8ddc00120800d81188918800c0803b1b0333e0802a5410f4002e080051b037d70814c08006a100be888136096060d00000c80260800649547ea0804e08020b900093481780a798ab00000c828e0801835011988802c05162000a8184ed00004080077301ec78800e0845e5100007480b4080352d01ca44805e08971800140bc1a000121e394400220806c35001368802cc927e000280819f1500021080de080d99f0004ec800e462d48005e9a2024003e1831c000ea080552b001b6480ee908f100008080031d037a00800a12f8f4004a7e1598004602829c010408000c13e13dc833a0802bcd05ebf083c2080a0990003c4801608eb600068080013703df10801e0803ec300fa84800401ab74001a080387d0062388028081c1cf0003188084,
  0x56922401d208026c90201d880bc08002bd0ef98082220804df9005444801879fb04004e080015b7e0c70801c08006790056e8800e144f2c006a713f58005002eef80028081014b0010f8801e08015c512a734805408043e103c114804208a51210000308038080229d00638080061921ac004608012af258708805008024a10006b8801c24c090002008113e300073080fcd7c9d80078080234502079880dc080042500435080240816dc5001c38814c094ed001f20efffc00d80ad66c007e5c6fc000040803daf009648807e080258100c33c80303a5fe40006080050b51921080060805cd100dc14801e080051508005990061f9001808033ad000a68801808115d90002e88006080545f019a4c805642e05001da080366d001eac821c10e3a4001001cd04000c082c5870007a4802045d1b4007c080139d0482ac804a0706000010080082702022080c208122ad00037c801ed155e000be,
  0x80c0470053e0803a0802027062afc805c08465b300019c80125da75000167dc48402f60803413071ea880128f9d2c06e431d2dc003408cffa900002480122d3a80005009a3d3b000020806c02c2b8003a0801337001e0c803e080121d0ea7b8800a078dd400320801ca30211608012080444b0121dc80240806073000634800608009e307dac88016d16ed4000c5267ac002408000e91bbc648014080df8700161c8016080040703f168801a0821cd3000344800a434100003c82fcc8006e0804a45001714823a0e93780216081b9bb00054480e8224e8c007e059c40008409d188000828ebc8002a0363c4004c59af6c018208008e900dbe88004020250002405fb3800305fb54800c801b388003008052190002f8803c085355500032080e80800b470063f08134080029502a4b880400824ba70000d8800e01a6fc007c222d5c01dc,
  0x6cdec00120800e71017070802aa1add400442516ec009a8d678000aa5c4bd4019eb1a07001fe0816399000b848016080003b08005f3061009002a0800f250010bc808001cb4c01a8080544900572480121aa00000120804eb5000834800e08003d7322b40801e0802bcd007ebc802438dc7c00041d1f54000608028bb07b8b8805005930800167f35fc001202fc88003c08001c104a4c0803e070d6c00c6080a04f000fc881ba11d11402b20803fbf05aa20807a08016db005edc843602ce8000b0027520000611365c003c1089a4000a021d98007808001fd15d008801204623c008a1a8560000808476b30001d08006080083f005a1c80360800185042b48802e0a281c0008d20b8400c408c8edb00009c801a08005950f22d08010080006108bbf0800c08047e1000978801208008ad006414802008010bb0021ec802a0811a73000ec08030,
  0x80359b01e920803008002390107c080040e3fb80078080aa150024488006080136701ae8c801442fd4c004608774fd000078808c0800509079f90810c332c580048432a3801761139fc01c80dc6540034080022d0800313019d050020080e0f3000944850e08002ab03a428801a36a52c000a080368b022a40804a0802beb043c3c80223b647800120800083725a2480260e6798002e019e84007425006c0048071d5c00d017765400c0080348b002d24803208023e3000ce080280816547000990806e08010e707ef34803a0802d61000f0080b40800ad90065b8806c5e644000320800745068194817808053ff0203f4803208877c70000988042394e8c0154126e34004e08042b5014c4080180803611005a90800208002e700f5248042dd4c0802700400a8027c08006d326db30801c081641b00046880560817e9700108480180b1f34004808011a50a729c80a00800a851034ac800c,
  0x82235b00016c80541d988400100c090c006e4d6f90001c0802543001ed8800c13e4e000448142e8001c6802e0001e5ef7f40012076b00000e2ad64c00a8493b940028495f8400d20800a57bb7e20802004fee00262080022301ef8480de01a820028408017bf01874882aa03b39400a808003f500a58480420810d81001ad0803c080485b01b168804a0bf3875000004804608028df00565880383326a800221bc1a4002c08040a300eb6c80240800a21aa794c80481a2534001ebe2c380028083796d000348803009ff18003e080feb300240480ae5963500238080121d256e00807e04959c0020080be5d00035c80181e889c003a0800a930085e080c00840b770000608078023010037e155a84008c082f6c00de0841a1100046081b008005b30191808010080323500372080ae0811b6f000174801aa07b300018,
  0xace264001813b8f400360805f770032d0804808016d9006de0801a16c22c0016023f40006c080062b739998800c0660f003bc0804ed70008a8800a0800ad913986c8002030ac0000401ba6800260ad6bc00760800aab04f38083420574d4010e0801a7d0c1da08014080003508003371c1cd9002e5de4cc001e0800bf542a860806e341e1c000c0812779001d548084245114001839eac4000a09cf6000900993c000aa03694c001c12bc7c0078a2da64002c0752d400100827bab0001a48014120bec000ad61cd0001277b1c400c85b8494012c080432700fe44849c05fbec00060808e150009c0802c308318001802a35800b2080094320ac2480680804d27000404833008021b3000a3c803a08044290005d08006080a55b00462c803208231a3001240800608035dd000c1c8064080033d184fd4800c0800175022f2c8020,
  0x8020ff00168c800c080043f0866dc80f0088bba900003c8080080049d015f1c806408047fb00c1a480c00801271000e4c83509ad08c0070082e19b0003848066080a511001260800c568e78009ca96b90002c08034810005688058023778010408005a7297b00800a1177ec0048021c0c00440803eb904b7fc802a035a80026a08001a5080033b00d72d01c008011c5468f84801403aebc001c080469d0041c4804208003fb18e4d8801e47952c000e0814b4b0001108018080bd9d001b40809408000bf080010f158179005c080273700c6a080100803b230330c08024023aa800780808cf30018a8805408001919f01208002080002f1c9e2c80047f6f8c007202e5f0009008001f300ce70801a0c40fc0108082ca050002a4844a417e68011a080281f000d1c806008001e700df648010a53c6c00060806be1002c8880fc080043f07c0e0809e0800133027bb480360d3df80004080179502f070812c08003e50109388006,
  0x307a8003c06896000420837db90000dc800a82165800086407380154071fd0007a08023dd00148c8018080079f037b1c800a5ab77800800800161080017f11c6a9007e080092f0018d4809a082880d0005e880206f9458001e04a134039c1d152400dc09366c006608028d9009c908168ac63e000c0088df2300006080600577e0002c0807219002428802a45d214003c0b2ce4000a08012bf001e48803c080185501c1d0804202072402160810b61001f8080bc2aa348004251e70400105ae24400a40ac6540060080040792382480b802dc0c00560421c002c40b171800fc1391c00162082034001e09c440002808018c1079a70800608009fd06d28480b0080083300e86c802a02243000100800283131df0803c118c6800320815145000f348010acd37c00240347c4002008036f7011b648010,
  0x897f840096082533d000a80814c0a7428004008d07ad00001880320820c0900072480280806b93010e54803c080015103c3b4804a080394d00117881b0081aa3700144883e40806db1000280823a0802cdb000dac800a060b5800721e204c00120cec10001e0db3cc00560806f2f00056880460800617290154805a102b5800140fbf6000600f5ea0001c0806079002598801a08bb3db00001c8028083cb150001d48048669234003008001b7080032b00e4e500cc08124b10000fc802608048a10086b08072080d2fd0021648024add874002808bfa1100003c82ca089bfef0000c086f8973ed0000a0801349000c3c80240de48c001455629400060805f470251c0803002a6e00046117b1c00020342100096080bfb9002ddc801208087cb00368080400801669003f00802608068630015a48016118ba8001edd9b5c003208013af0774288010080043f0065e8800c0800e6b42eeb0802c,
  0x322fd400120c4ea8000c039a20000e080455503ac5480282ef6140024166adc001e072a50024808000b5190ca08118081002d0001b082840f474800280802a9701b70880740e90f0000c0800595004678810c0c9a80000206c7dc00700807a69000204802408003290a232480480803eef000b04800c0804445009e7c808031b334004608116590032a08018081429f0033f080860800a81040c948018077bf40142080319100f270808608086410001b4800608008dd0047988018080f8d7000548803608000e31eb60c805808001078d05f480bc0790ac013208010f341def0807622f85400ba08050e301cf5080f0080024102c6d082940800c0b003b288192080086917df5480d40815fd30000ac803a083ab6b00007880140533e000182b71d000120824fdd00037480060800b150014c0804008007c30041408026a1a4b4004e0800c250a3bf8807e08006831dc984801003daf40048,
  0x804fcf0115dc828c9901ec003008000530c363c8066080032b071ac080320828657000e74801808008c30109e480064a696000460803401001fa48026064d0800181959c8001223e45c0004080037101f014803008013810044dc8014084000900020c8016a9c5a80014084782d000290804c0800493009c18802a031b54003208007790025c080dcb7ba180026080568f001874801e0800251011300801608007d30386dc80a20809bb100111080181cc26000320805cc90008e4808403cfdc00820801edd0861f080fe622364023a087346300008080b808001f7017df0803c080c11500652880b408c95e100003080a40813c910009e881a239f2c40032091b4000d208de5e10000148084031b0400d20b70b0021008027b3000cd08036080e2d90028f4801c080220f0033e4800c0a63b9700000c8042080165500fc30801e0e7a2c003e1c7f98008a35a67400e808029c300072c800c,
  0x825079000a248004084022900051c800604b7b000360801b05164484803602c98800800801039012ef880520800d4f345bc4802a080011b08001f3020e81001e0f82a4000608421cf000168803608001f7029fc4804208002b31e28c8805408006f705f52080061866cc00123b8e30001e08231010000cc802a0844e8d0001e080120801a7d00471c80fe0412c0012c0a05a6f00000882f408010f1029d8083ba0807033000b7480460804255036a808024123618000c0800a6715c660802c31c178000a02070c005006bc8c0040b725a4000c5f841c001810998c0054a0e1ec007439040c00b4067954007e080457d040f8880340800cf10643b08012b0b65c00780801e89004c2c802a080022d02daf88006da70540048080060700380480020803ca700191880420f9f04001e080ac7f00ac88801010d9280060080006b1c324880320802e370093bc80761f3a28073a,
  0x382d8005812f048000c03be80000c0801541048e2880120800a31007c44801e078cd800786a98d8001e2b4ff4006c08003b952a814809e421a3800280c6e28004a0802c81009e2c808e082107100157880cc080041900b9108018aa1300033670d99400389d63f400dc10953c01d00c045910000048126080004904dd8080e8080018d08002a105d391000c62a768004808003010793c8802c03b4100036080110b34dc5c810e080017502ed9880a2602d64003ad0bc30002a0995ee900002480380801d21066c4c80be0850f830000f08008080aa71000620802208df26b00006c80bcd754ec0046080015b42d6c8804e08020b1012fb4803601da90004e0369fc002c050624002e08017f50c3780805c08012af0ccb4885344aa52001080803aeb015a7080160800d3f0d41fc805081c914001c0853e4b00014480023441580028c05148004a,
  0x8005931bd9c8817408002590b65b0803c080008b08000c5037cc9002638675c0084080914f000e0c84de080139d2d5028808668d9d4003608008cb5cfd70800c0c10e80004080045d01a2b08030080011508002e7083f1100d8080026501290080540801d530447a880240802f4b005d9080980820c7d0000a0804e08086d100892480d6080268f0676c881a6050f0c00fa0214c800249cf270004e04544400b6038248001808005cb006698802208017f31e5394801a08029ab02ffe0804c03c07800e4080007f11e2008002080080f17b4fc80120808e8d007c288022701f7c002a0800665005340806226433400de0803ec9002fc080042c326800200800cf1002eb8811a08014cb02a8bc80280800989038ab4804809f280b00000c810a0b009001740800c73007b2882aa080004f08001a333990d0026a532f8004e080005308000653478e50180080732101bba4813209c428006c171710000a080051b431d0c80380800649011c848012,
  0x80001d75cdbc800e18a7b0002420f1e8002a5993740084718654000a08097d3006198800e87d7a400b408003df00613c80280815db700110480329899c0005408000c7020e2880243c9cd0002a080973300094c80b41152c4004ed8aef8004c129ba000f608005c903797480089267340006032cd80018080033767b9888034168b4000980c9a7000169bd984006c3e99f4000c08009f500471c801411344400100803e33041ab48032978e98000a046f140014035e1c01540582b400c80a38f402d036f31c026408010035db44c80600b5b2c008e01a8b0009e14cf2c0048080149f004ccc81920821f0d0000e0805808001fd080033701ae5100540805e0d000fd8805a0800ab5004854801e163818000e08002233d802c8052080307d0005288012080db430004448036081be87001548803c21dcb0003c,
  0x8097d9000478806008090c1001948800a4e3624000e0760d8004e08020e7011abc801c05796c0038080ac93004ea4802e080fa25000ca8804e080f0d3002754805c2582e4000c02b0e40016080048100bf108090902f100128080591b001e8080180695b00154175a8801580804429000d7880649d61d000300804c67003ed080140800509037f788070080085f1a404880140805f6300a660803a0b4654000cd7ed64002632232800ae08571d300003480fac4a4d801bc080003b6b8b00811c02aa2803662d4bac013226af3800420828ca5000a9c800a04b300000e01a024005a080313902fbf080040e2938003808078610112788016201d2c0018080109d00273c80a808024d70253a480266502c0005a02c6140028080215900db2480c6989df00162037914008a080007f061d2880124e66fc0006cefb68052e,
  0x7cfd1c001410241c00040800fad0b6cac80720b6d6000363d43dc001e0800905014088809c08010c140c8c080980806a910027b081440800cb9002b8880040802add07fe008164080033d018b18804e08006cd003d8480100806faf000234802008007455032dc808e30f1e0005608001912cc7ec828208024cd0978108216080032917f48c813e08011d7001058803a08001eb1019f4800c0801343060444801201e258000225a59c004689bff8002a08311cf00009c8012b87a30007809dfe002360ace8c00fc01aa7c0022041658000e080042701ba3c802e6bbb00009e15a2ec000a1362f000aa0800f2916c5ac82b003195c002a9ab798004e024324002a08000f1080011911ff8900600804c7f000ee8800e068e540012080010101943880d04a03e801c4080de8300497080400818b1d000ab08392b9464c00a6049560001215dd040032,
  0x150d38002c5996e000280800b891fe030802608019a30009d4802408009fd4c8d34800c152e94001e180000b80d9c880a808011ab006f28800c26de0005160800e4b0013e4800a08002bd08004b10078c100027e14b4001264b9e8000a083ee670003cc8002196e800064080016f0273d88060053688009808001cf013a7881b014a5a802b00825f91000108808a01f464001208000df2f6310802408313c90004f8801e080fa3f0000fc805a080189d0484c88032bebd7c00900800ac17fa2fc80481269d402640805b1f0235ac80a60801aa707dc10808405d048026c08000a373e470801ea82e4c002ab61d00003a08004a32bbd4480502d931c002208d317700001880086d48d800880849ea70002e880361406ac007ebdc7e000b6080132d01267480d0100003dc9e45480560237e800d20f48a40046080364d003ee8803208018550192c4800408001d30144cc800c,
  0x49750027a1403f400c8516a64000a1bc0780006181b54004a09dd7bd000008801c4a0ac0036808028bd049c3080224fbfcc00200bd4ac003c0800251097e8c806602a6c800526b3cc400a8057ce401b80804a5d009a04806a19053000740acb3800040809749000c0080540807c490015788024080017b0a1070809c598908004408003d1015f5080a80800223192800800a08006b900990c804a08000bf080016706b4f90058080d5970009788152180c04000c0841b01000044800c086dc9100011c8046729168008a08013f3000f6c846a01c5e0001e080038b037f7c800c6878bc00220f55980048080121f1c0098808a080047f008e2c82be082148700043880180802c590008888072080430700939c802a080006725224080440828bcd0001888064080c685008910803c13a658000e080413f00088c80300807db7014924801e08000e30143c0804802fb90001c,
  0x4c6c0015c513268010c0308700006ca200c00540537e4009008268c00600804be500f35482cc9f9b8c001e08001b7035d98800408025cf096a80804a05fe040046b66ee00032176e540010155bec00ea9ba228004e080fabb000f3c801e2519d000540802bcd02a138801a25c9fc0058080002508000ef136a1d002005f26c000c0801da700deec801e0800f7f02d3d083fc080064d083618802a08118a3000fbc8028080892300b76c805427c174000e080062f0065f0800c085f7a1000148804c07800000840803ff1047628806c0800abd014be080440801e07005c3880a03e2ed8003c08000f108001bb0f6961004a13721c001613f62000ba110f94008608752000be0a81d400060801297021228804a08022db021844802208001d32898c080180f3d50003c0de528003c08001cf080035500ac21000219046c0028080206501041c80ce,
  0x80026500d228803c080cf4d005c80807c616b4800301efa38001e48efdc00300519b4000c03abfc000808000ef00f6f4802a0800a930035b0800a0800b03021a2c80060e409000840800bc33051d8805a085050100003c801204e2d000060800125017c1c8140081014b000cf4816c05820c005032a2cc002ab77258002208004eb0736ec801217b77000a82000003c42c0081920806c2b004d4c84ac06f8d401c80a432c002408045d90085fc80120840ee90000f8800a08005bf0033848006047e9800420802eb7004c2c801879a3dc000e341d08000c6b918000160a445400500fdf64002a0800dab028f60807e08040eb02371c80222b4e20000e08015b515b3fc807e08000470372c88004247b0000200801de102b340801c080743f00bda8804203498c002602cbe800a80802ea3004d088016031c5c004408141b900058c82fa,
  0x80017508001fd01b71504ac08089ef001724816c080062f043c2c808017e0e40030a0aa4400280251c4001408006df003e5c801608004250054d8801408108c1001130800411917800540800b2300d6808006080166d000b1c8062080b26d00179081f03e6310007808005d11d12a0802a080026901e1a4805c05687c0066dd4448007608004a30031d4806c23eca4005c0801ca313da6480d208010bb02c24880e809e5c8008a1c016402d00800e1d0198e4808008c177b0000148004038c040024080a55300021c8048087657d000024803e49146800100804e4f00034880bc03c1d000180338c0004841dfd0003603a7240016594b88001e04a39400a8153c9c00f208005f3021638819eae72a400182fb8ac021c12a8bc016208f27f50000408264080085300aa6881d40807be9000350804e05f1f4000a04b1e00012939dd40002,
  0x51189c00a20814329000168801407f3a0004608000d357fc9c803208b8d00022080374900696c801a0844fe700020880346e00700048080010f13710080560809bb1001054806c080020b18575c834e64c7e00018cee270027c0802ff5000728831e3a886c007e081c1ef00008080660bfcd4003a28cd40001e08079cd002eec80720322e0000c080017508008f5009e29001a08001df8c8f348064080031d1937dc8066082bb710002408006084bc4002430a4dc0036080100f002b80802a10be04000e08127df001550803a2dd4f400420974e8001e08025d9023acc803c0801faf0027e4800622ebe8001a080cc9b007bd480040801357063b048006031fb0003603321c007e08000c7094818803e0388fc003a298c68000c04d220002408001df02bc0880320538dc02520e903000f604b2ec012408019a3015b9480260a67b00022,
  0x8006fb252058827630a7240078243064001c080067f399b948036080c2e300022880380811645000d48801608002f5008e2c80069d6bf0002408050a1005718818e01c07c000603a0000010080c5c30004e0803204249c001e08001330800529017e41006a04b47400960801d2113254081f43631480090080963b000628804c0488a001ee080060700a2ac80dc0800bc303a7048036080c3cb003ba0809c106c08001e08027a700ab9c80180802dd300a6bc804a128db800301384b8004e0e8acc0004090414002401b18c006808274c700014c803a0804945008e0880f807748800960800b9b275c6c80ae2b68a0039a0d5f3c026c0803995001bd4822c08ab54100003c80082579bc007208002690c07a8802408013c300194080181c0810000a088b24007e0802f45007980800608023e300d0bc80067d287800120800f1701ff8c80188a6d140024,
  0x18433000120c3ebc004c080089ba252d48006755958001e0805aa100072c801e0808bff0006f08060083ecc30002d0802c205bc8004e330c04005214d2e80086034f7c003c31ce1c00060802737006e48800a08016f900c6b4809c08000d3029bbc805a0d75c8000c090707b00003080062c08d4001808007f70d215c805a0800025072c0080604e8dc0004808011a700375080d204c11c01ec08046390071dc8228a124c404f428b6740006081eeef0005908028104ca000840800c25003b8880a89b032800322eea6c006008002f50c926c803608002ab022af88018080109d004ec8802a0346e4000a0d48e0000608000c54ac784802a08028c101494080023562840042081a3f3001108801e0dcfb400160813b79003150807817f6a0003cce6568030808002d7429ab8800408000df082830801a080c893004f6480d8121c94026a,
  0x7785c0084080080f003c3c800837a4dc002e08044ad00d2c080061c571402c48b173c016e080fde5002730806808001f7007f00804008002f9007c80808c087728500005880580834255000528806e080006d080016f02176500343f57cc00b028ca84002a0802395000640808e0a0a4c00204ae93c001c0accfdd00000c802021e234008a08066970004a8803a08095050001a4823086d2ec01420800aa91a4a8081520843e670000648028080085313e2dc800208045ef0039e880240209c0007008006bb004ce08002b4f70400060800d0307b5b08010091cb0006208001f305d6f480608d9d94001e0802f57055010800a0800e090329dc80a40800a7b00694c8058cf768c00c6080554f0279a880ae080031d009a2c815e071cc000a0076680044c08026ad00bd0880d8083ae610005d8809c0df1000114080047f080070900359900340800e3500129080020808867011a2c8004080004f08b374801a,
  0x245b7c00060237f80012081b9fb0008b480103a3aac001a086a0ab0000508018088a84700010080462d4644000803e5640012081459d0024408078dbf3d00094be9db800320800bcb00f164806608054b300fde8806c026aa0000c080013d0b3c188064177b40002c080080f0021f880100ac0080018080002f08000610627a901801f429800920816b95000844804c087654002603671000109fefd0004a0811eab0005fc8006080315d032e70806a0804bcb003714815e491ec00102080142f02c3d481f8c62aac0066080455501c18081c05f2500000c08007371179a8802c041ef000340802cdb04cd88800c034d100012080001708000fb38bfbd00f008baa7b00003c802c0840361000074819e0b6cc730000088066080c8c00401ef93c0042080d9d3000438805a75158400b6065438001c53c9100020372bb00024378d48000a,
  0x57444036ecd7620000c13ddf8002a75608c01720800dcd02949080180313e0002c0800167012328807e20ce240006026d8000d89c6c1002b60318b400060dfea8000c080cd31000240807408002330610e8802a03b4d400fc0805c0500297480062a8300003c021398000a04bd7400b4080160f28e954800c082f40d000294801e01a38800e617c6cc024608032b301d6e081fe0804c9900790c80e8080006703b9648006326bf800e603fcdc00043193d400421b8cd0004e052194003c081b953000594803c8f0a3c008c0800397004924800c0803ed702b28c80120803749000490810e080e4550013e480a21f1ad0003ad516bc014a0595f800180801b731e7128800808003f5037a788048080db550001e8817255d75404f81dcb8c0030080100300a764800c08002230da97c802602a2800066,
  0x831469000284810c0800bfbab46ec806c040f74024206cb2006300800b8d029c00800c080065b05dd28807e0827f35000064801c080150501d4b4801e1784e80096080664000680ea4000a808037610008d0803263b954005205adc8000602556c001408014a107bee4800a20000052e76a0800e0640f4009a01eb7000185b9020000c0dbb88001a080eacb000424802819b5f4008401d5bc014608006d3020d10829a0804613001b74805e0804faf008100801e0805f77000b34803c4cd7fc016e08002b3012bd0807e0808e75007c7482300af244001602dfd8001a2b30fc004c181e6c00c60807385008670809c466d58002008004cd00a0788022d4f9ac002c0800977053a6480180800b5708a10c804266f188002a3b3bac001208003cb06c17080040807480056085f5400dc58dafc000c08004bd00675c8048,
  0x82f99300027880a852b3e8002e0854217000324803c2116ec009c8d9ffc001a172d48000408051a10181e0801a220114006602b12000164c5a8c001ed454e800782d805800360795fc000c08725ef00003c804825aa2400c6080035b0075a8801408001fd0184c080400800025108840803234366400a60800737355c508048080002b41178080024936f40004092eea500000c80922108f001262c27a403167a485804b60807703005db4800e7fec10000a08000f107e024800e23b1e0004608000ef3f066c801a0800b5d115fa080640800955084258806608007c300693c807808000892678ac8012076a28001a08098c300a724800a44ff1000600800059163050802611b814005a107d1000061501040022080142106f42080381e11900006080017558d0cc8016080071f0272888014081721b0000b08078823d200066,
  0x80050b0078a8802008000e908002dd00f669005808022630d1388810e01ee3400e60ad260004c080fbb10007c8803801c6d8002808000b3080958805a01f98c00322f12f0008a080c6cd00039480ca080ba53000258803608019b10018fc804a01e058000c08003b300aff08052538e9c005c0847c65000034803007c15c00960eeca802ee108ebc036c0836eb7000134802e577f0800540804a450007b0805a021dec00b6b0711000040338e800060811227000f3c80180802b1307b474804e0803cdd001a7080120800065092bbc80444271cc000c0bdb8c018408766ed00002480f205afa000220801ab90008c4801a0800e5700bd38803610b7940058080a723007ca4800c6db7d400421099b0005008001b7073190800a1b3b7c002c01e28c012c080010702c4f481026e9cc80564080008b0800283029801001c0dca280048080391d04d4488020,
  0x800989381758808808000ad01972880368e809c008008019c7010dec803a0800511003eb88056080fe9b00425c804e0800065035ec08042b5c8ec001033285c004407b434005a08e7193000020839a080017f00c144802c08011c302674c8016049ae800d208a67230000b481ec1d47a4001e07e3f000b64b4fdc001813430c008e91eee801f8044718001408014e70053e080181ab31000222da95c006e0801d1b102670801e23543c000abb0c80000c0837b0100073880260601040088083ec7500009c804a1dbc88002a62495c0004080357b00285c80b66c7a50000c0818ead00038883160e5c8c041a081694900055880020c616c0004080397900bc7c801408000bf02e33c80480ad2b40084d22fec004204b30800280803d2d0076088050ab20d80018085264f0000b8804e09465030000148018a131c40022,
  0x2ccd802026efd3c0024080002f05421c80320248c800e2080458f01674c828a1038d0000a028f14006608010c10803d080bab2bd74001808001070800305087da5001a021cb800068cfb1c009c052c9c00480700fc001e080003d0800047268319001608224a50006b48012029cb8008c080043f26eba080ac0801d4109e7d8812c08208e7000b10807408001b101542880125103f4007e080016106f1b8801c080563302e9b083080801145008560814aa813b402b88df3bc003a407358004208021f504f5cc80786bc09400fc2872ec005c0880a9100001c80b20270600014081ead30013d8801e080939700c8148018080ae4d001c54801c08287c9000444802a5aaf800014205618000a16283400540a0af400240801237004adc803008012c1067284801a0800cb505374080180f8590015a08007cd01c53c8018080aa390002dc80e4023d0c00b6,
  0x7bfc180032080021d00c1b480061901c8000a0b417401ec04ca7c005c080b07b00a82c80240c223c000608002e7014f3080040801ee30197b8802076b038002a066f2c004c2f885401be08010a502c620843e081fc990015a4822e058b680028ab793800020803701040b14803a081104d000600800201f784004008007e1003234801e08023f300114080080823de5000b3080a002ac90002408000a30a90c8800e0800b7b00bb84801608001af080051b01e2a100240225d8000c080016706e700815008002bd00822080320801e1300bfec8010080025f0077ac803c0804fb700123c804eadf0b800060801979000dec802405bf5c002c0b853cd000004802ecb2d4000fe08002b300b7f4802aafad700012151eac00b80bf0ac00020809d5b000218804c1d664000448ce138000abac93c000c0805219034b0c802c0801093066154806a08019ab0196e08284,
  0x8688d9000148802403113002020dc734018c0803c1100179480ea0bc220019a080293f08ce9483de063b30008808005030e83e080420ff21c0002080828100cdd8803c05a6a0001c081d9cb000258800e080194902396c8006032780009408011a50b33e8800e08056390007cc804e08ad32d0000a08048bc6590000a1207a4001e0810a7b0009c080020800b0305c3cc80100800bc3011ea480a8091c5c00fe20ab3001ba080c46f008e5c822408002cf1cebb4842c080108517b2a48016a0eff00030080004f0478b0802a080637700150c803e08000fb080010d0609e10004080316d02f20880140413500022024384000203023800d6080065300705c80360801ad7004d108008080014b03d040806c080241905c9a8803c080049d0a5a10802208021e9000c9c804e08103e50002d0800e08010c1000d9c804c21465c013812ea3c0318080032b0348fc80600800a9978daac80860fca90001c,
  0x8012730c0b5880023b8d3c00180802f0b053efc8072081a0e10000b0807808000a3126d0080060803b40024080a3f10001cc80a802ce9c00161e2c10001e0834a8d0000b4800208003fb01097080640751c8001207fe540012044be0003c0815fcb000e588098851c180028080002b08000a3b08f39009e080181d01fe2c816c08c19c00d40670c40046025f200074b88e68003ca4a4c00004055b78000ea0d17c008e080007103570080123e139c007809f2a6d00000c84582e57fc03340e3ae4000e02eaa8003a080092f06225c8026092338001808000e508003a1019dd9001c084bbd50001b0803c08006d903cd08805c0800c6d0013a0800a060b040068b06924008e0800a81862c2080540333a80006080051784f1d4800e85e47000600ecf90004005fb50007406fba8002a02c89c001608003df0be5d88068,
  0x54fcf800180800a7f00342880dc080b9ef00a47080480800b1501f2c0804808098e3002cd080021cb4e4004e08001d32417f080ba0d119400243878140024081bc35000e9c868e195330000eb9dd1c0028080017f0465cc80740800c070af3cc8052080c42d0034f8802a0551dc003208003d1d9a0c080a2037d9c001e0366400046107784000608001a336eb38808004a55800480805cd1005708802808000ef0a02a8802026bd980168080064700a7c8802a30859c005e10000252b78388048080d97300124880a808005d54746d8801e0810c4f0002f4800e08312dd000070802e080285b00750c80483c12fc000808014e700a93480ba84c28000a002b740003c04d118001a16dbcc008e08001b1080030500b9b9007e08000b5067f44827c0806e03003aec81b2080b1b9000da08082083931300008480d40803707007864805a407a4003b808004190c1bf08014072cf80010,
  0x807b3500bfa08126083ddb700039c811a0df7a000c608000b503603c81aa08000c1029a0082ae080052f059d1c80180800ac1001f0c803608022bd014be880f00804847000358800c080033b5c297080780800fd329e1e08004080433704d6888072a95cfc00682f4ddc000608025ab0d8688802a0807fc90002e480905217d4001269ac40001e1296440064080018d00b574803e08036cd0020c0804c0b65f8003660603c01f20800b230022f8804e08001c1008d5480aa080017f030e08808e7071e4013e031650048c08026ad00d3f880540800c4124a47080c2081cc7500029c801c178464000e0f36f8001201fef4003c08006a3007dcc805a119a3800240877a0000c0327f800540801f4b003860801808001a5067e108048081923700082080700282c000660385bc008c0805e3900e48c803004dd2c00280f6e9400080801c3302b78c802808034d3005604804a,
  0x95298001a0a53c400be08029d5000858802a0804a87001cd480fe080082901748880580800b2900f588800808e1ceb000028803a080b5af00024c80421dfc10024c0839b8001e08000e50a274480200839949000194801e5fffe0005a820934002e080006d4515f0803e0821107000664802a1141c0006c08001a30800209009ed9000a6e3a3c004808000b5056904819a02515005040801ad7001e6880c0080046363dbe8800408002e70646808042081d71f00012c80020800053dc2278803a08003d7ba51e4801835f0c40014033ae4008a0800aed0029c88034080008b062e5080064c863c00c81a782c002a080efc500634080301c4c60001c01b1f8004808000592e06f880540805c2901f17080ea0811be1000b4c800203c3e800304a2028001621b31c004e01fad0003c08186590020b880660db54c001208004bd0049688096087354000c15e0640072,
  0x8032770011dc80060800a850e3c1080c8320b4000660c12cc1000004801c086934000801f85c00a297af18000c081013300277080240800d8b001708800608423410000748018085cb1300011c8052a8b8f8009836d9d8001c028140004ab1bfe4005a0800061085438803a03a38c001e08005ab03454880260800137039db4803a100a28000208000d308003cb014bcd020a08ff9003f4373938023002930801b40800295044340800219831c0046080012501bcf08030240f9000120803eef000954800e44a0d0006a080082101beac806e141ce0000a08016cf06120c808608082d50005c08042a79224005e0ae300001e08035c3016f2c80922415a000a6087046b0000cc8038080986f00328c803a080154900b430807a172a8c002a07d968005241ea7c002631cfe8004c0800eb96d63e081141db9c80464d51f300004,
  0x80016708003290128f50036080010101ff20800608003b30447b4800808021dd00078480060492b8003608009e325163c804019f0bc007467f45c008e08007eb005118804e104a5400023207f801e4080035b0064e084040802dc702bd38801608003f100543c80064d3820003c142f08013424f50000dc6e3358001e562f74003808004930121f4800408069a300033c80b6c85898000a482b140018081c30300018c8012c803400092082de4006a08007090573d880a802437800440800455023e10803cddc27800483b3f4800060b987c0004080421f02b20c806c08000e5080015d1b3ce5002c17779c001008010e700434480d282e420006606d1c40008080074b00224c803003a9dc001e41b858009008020330034d88024080065509580080b8083430006608029e90cbdfc8120080184d001cbc84b0215f64013850268c012c,
  0x80007108000d3141f9d005c08108ad0018f480a08a1b6c000608018550016088002080234506703c811a0702a0004c080035900f168800c04b030000208bd3c004c08000433af2b4806808041ef008e348054128a4c0070080648d013254813a08008c3056d6880220216fc0096080099b01270880d43000005b9d7f0826e080aa4d000a7480b0092c2cf00001c801002aa74009e08010a5000f9880960863863000224802e33b7f0001403e45800c408000970e84a0802c08003fbc694d8803408002e36313208158100015b03abd08096c382fc01e61d6b180144096db99000010800408007cd09f558801a34c37c004c080774b004efc804e08001f30800241007381001808000e3014250809c090fa23000018809c52d22000c80e741001ea03d14c015802747c0004080009504bc0c804e3d024800141cac0000185e43f0003a08011f505829c80260803c5b0113f0802202bac40060,
  0x7efc000380802597000af080284dd000003c0800c77047568802c135310000a44718c02481d11b40042068e58059e0604ec004e0801a890bd5108030116a30002a08005db0111848044b37944002a080020b04e7a0800a080010fae171c807a4f4518006002bda8002a0801bef00ca948016080486d00211880060a889400605d6264001a080afab00b8d8800c0803e570011c0800c02a638002e85d1e400a801e7ec00207fab0c0048080ba790002cc80780801feb02439480060801e89027f7081003e5e30004a093bdfd00001c80f4a86ad401e8096c9402f208004278c3280800e06652c000c08029d503005c81560801e1700326081e03f0da00012023dac0046080043f03def0801e09e3f4004e03ae180038080215b000878800439d26000840800e6b0c6e5880361d7fb4002408011150026ac8084,
  0x8001c90158ac84020572b802d86e5aa800580821e83000348812c08001c1012cf080300801b050045f081800d4a90002a01b09c0086458410001e0806da5002584802208009f7006d508032080051562d91c80a82d8d04001810240c00122a0e38002801f18800b6080644900680c80360f67000006861b74003c080327503556c805e080c34f0006c0801e07d43c001a03b0f0002487a258002a224e84006c3369040078d43ec401b60d4c80007e14401c0018b2d5dc007007fa94002a080277f07b360806c236bf801b60405fc01e6080118d01e51080ae0d1dcc007208000fbc2faf0801a0809f770002ec80ac0801b2300201c806e0cf238017408013eb01ef80801e02252c0010080043f0746dc800c0800dd520d834803e3408b000240bc858009c04b650001cb611f8000c,
  0x1c6140060080669b000f3c80140800e4b007ea480040a4286900000c801a51e348001c039480000208183f5001e8c80160800557071f108066081893d00117c8030222dbc000808133e7000b2c80d00853d5500009c80a208005d500933080300803a2b01aaf0801e0807589011ed4802a08009350038408018050a3000061b7b3c003e080fb17004a488030080091d124fa880303ba0f8002a2aac4c03c0a350ac06660899d0d0000f8800a02375400182c25e400140858613000254800c08047c3000de480420236e0006c32d0f8009a01bec400060801993000d68802aae95340012080335b0044d08032043d0c002a080015d02519880220803f0b0036e480120ca4d000080800283053f208004080007120446880140800f0d0d3af080880800a31005460800c1dd4f8003208024d700671c800c16d06c004c0807aa5017a8480480299ac008c082c840010,
  0x800e710015388004080b3ed0004208006080016f080023b024c3d00380801b0501453480060800b29001e28800c080092b12c20080340800185017658800e5e85540066083f8290002308046080058f057e048062083320008e479fdc004e08008dd145518820a0584940122080036d10d47080dc08ac44d000078819e0804819022d7c802608165650004908238080003b3b20e081ca085174f000134802a0388880036080a9390004348064087670b00005480300800503355d948014031e0400520c4698003c08005cb57f2a0802c77315800044fc380001233633c002c08020ed07549480120801e4d00116080100800af10018c0803e1497a4001e09d648008e08000470482ac807a083152500015883660842f9d0004f480360c33400040100004977124080260809e2700132480a0080227501e38480a2080077302ead080140a9333300000884ce0801ab102ab74801087a8e40092083b42b0003f880060370640040,
  0x800a8b00c14480260800137483370801c0816a6b0000d88068382118001c030930002a036594002a08004076653e880088980b80012080035bb82f048052080016f0708908134080022d0926a884260804de10051c48066080042d0290b0802e080033b060d7480780800fad00a974802a9cc690007808000e908001670515a100320800e9b0122d483300805f3b000494800a08002d7024f4880380800a390032f880040801e4f0241b0801435c1e80016448f2c003e1ee000002e2cc1cc001868d834009c0802c0f02889c800608050770382b080240650b8005c093803700001080660800d3d0021c480220804789000de0804a080044f162eec800a08f04b100004880b40c90f0003e0800af3023144803005a55c03e819e9cc00420800551014d6080c8127750005e2f106c00841a166c033e056e90019e23b3cc000a08007cf2316c0807accf524000a0800115011aa88008,
  0x805029030f50810c3b0b6800740913503000010800c22aee800360802033000b44801002583c001207a628001a1ec2540010d280340086080391d00042882d40818103000ba083a401aab80016080462701695c803002e6bc00182ad3a4000e0800281005cc080700802d65080ca080d4080041b922238801208771c000a08042050421808036080092500c1ec809608055ed011268806808029030009b880c4059f7000b0080214900f7d0804e04984c000c1e001400340802ccb00051c801a6643a0002a09f13c01200bcdd8d000004806408000df080033506017500ce0803b9b017ee880286b7408003c08002830068a0801808069010018f0800c080017b0182b8802c080020989e88081c2025dfc051a08020e305d9a8800807d158000a08189a1000f54803803173c000a080021d08002c500ab610026080483d000494806a04d40001380801b5900b130800e7017bc001c,
  0x807d3b015ec4804a7b22e800280800a315b7328803802043800283002e8001a0800151022d9c807e08002511099d880be0f639c003608000a72fcca081bc02a9d800c20b875c002e0800f4d3a69c880243893400008080218507a4d0807802174000106c8ee0003813fbb00076021c84030c0802afb00057c839e065210000c080c21100a7a8800401edb0000e102d9c003406b9f400c20801633024848803006b5e800120800fb50fa1a480c0080834d00438480e8081d219001c8c804a08a2200016080034702a06c800c04c67400200800283c89384807c08003ad069c5480240c2d9c0042370fc80008082fe970005a8804208018d9008984802e08004450160f8804eb521bc002a08000c10c21788102080184901875c814ca738840004081275b0005f4802c045d84006a0800727c6e898808c0c31d000a808019fd08fa808228,
  0x81f435001788831e08011ab0095c4805cafe46401661ceeb8024609357fd00000c8150080153700bfac808c0312ac0024080489b0028c4801804483c0018081b331000254805a0ad9c8000c050570000a08003b903c1d480060807e35005730803608058a9003b348032080170900322080182d5030005408006c515dce8802e2a543c00325a587800480d97d8009ac7094401d602e9b801d408fc90006008af10007c372d3800562246bc001809f6f400763fd3b0000e03ca840006080014b146108830002795801740800727652ca08040489de000060801127001b6c80481be094001208049970005a080480800043080019107d671000c080283f02fa48803c60c6c0006c08016bd012a6880140801efd026ec080e420e0180174100000db23ed0820a0e485c00287694c4008a080cdbb000f18805a0564540024,
  0x22eb840030085dc8500010480220725b800146a6cd0004695fa0c0006080002b34ea6881200805243000a6880ea037bfc001208017d51c03e080184415d000140800419010d688012d90b64001e0812ac1000f9880280939505000018801a0800b9b002e0c802a080004f0e0e70802a09734ef00001c800a30493800aa02230401b60801a4d0076e8808e11d89406e6080205100c200804608004553ea69c802008019330009ec801c6babc4004808093dd005244806e18ff100004cfc078004204455c002008043cf008b04802e080f269000108803e08000e5080059f01d18d00160db3c0000c09b59800124fc50c0012080035f52bde080084455b0001e081f90d0001648016b911f8004825d688001e0800b6f0372cc805a08008db7029788020080026518c0f8801808dc68000605b3fc0028599e2c007e0811135000d20802a0ece2c01c2,
  0x8b95fd00001c80f403c8dc01ee0735e0006a09174c00021d8418000a08009e3023154800e3d30a80088300e58005c080074f00397080160801d7100e16c80300800c77060e7c80080490ac000a081177f0001e0807a12c41c007e06be7000040358c800b0080b9d1001438800c034850005e080359900066c800611a738004455202005f20805ae50023dc8108094f84500000c807e08008c30cd5f0801251143400060435c00092056fa4004e08005db02f680805a08061790007dc805a0b22d7500000880d2096c4c0016084558000e94d9e4001e6edfb0005e08ea77f00006c801e0800ae508e60880201472d8009610a504001e08005093739d0801c08000830800397069f1900360891c5100006c80142635c4001608001c900b808801a080013306b56c80161b6078016e080125f001fbc825a0800d693ee9288502065f1c0014,
  0xd3b024001808060bf00213c802a08005990028c8801408015830dd2c080180713f0006a08000ad080061f01fd4d001808523f700015c8072082401f000a6880500800c6d84a7688052080189b13e35480fc07af7c00020801b7f0171e88022340c14007a9dfd500112083f7a30005c4804a094bb1300003880460805d0b0286bc805a01e9a8000e047e6c004e6a4c8000700d66e001640816c670001d88034080819b00087080800806d7b001c108064080f0bb000a3880d805e518017a021e7c0074083d37f0002b480820803103009a9880145733b000360800329050f9c817201e2a0006051b160002c080300d033ff880c608011f54612fc8018112e4c0006080003508004bd053fc100040a012800187ca1d8000e039c34007008ddfe100002482662a28c000840800841002e18810c08007eb00552081e2080055d7a164c80d205b1a800400e110800544668300056,
  0x808f9900089080240800e7d0239d88064080025f9c5d60803c080021d6ac548809878c3f800460801e17080754800c585b1c006e90c69800d209b34fd00001c828008000b308006f1024565000e2cf0a8001e0804a5d000c7c8016082f500026129a2400b8080038f148074801e08152d70002888116080a4b9006af483281dc94c02cc08008e9bda52c802e276528003c298a100008080c1e70006a0801e080076106dc9c8022080051106fde080480800067281910801a01a4dc00041ed2cc001e0c27a800300801da51b0948803c0800eef01e300801e08013bb0cf92480c8080568300c494808a0806415000e6080520807fcd0004d4809c11c9040086080be75002ae8807e0800b1b040b34803c080a0ab00263c8036068af805a608017ff036e248156080033b080052900c621001603473400780d958400c8055e7c0016025308001e089d6c003208476e10000f880580800a216e07d88066,
  0x800b3f004754800a0d8810006e08004b104f22c800a03b100008411a318004e1c4184008a046638000c051630005a080026b271794808a1361e8000c076e30005408000e5cd6ea8808a33242400561aeef8009a7d8a94043808001a3018abc802601c7780054081c14d001eb0805a65caf4001c09f0bef00000c804e0800c0b020d78807ab357b40280481734003c3706ec0014088a29f00002c80c6080ea89000c08801808004bd60a168805a08016d300276480180832d5f00004c80100806efb000ad4801809d1b1b00000c8024080cc9b00147c80360802975000b70819a0801bbf02393c804c0800859002d5480e0081e20900064c819008c3d730000248194080179f006a0c838e0800d0302286080380806c05018d908010033930001a081fae90001cc801e08016090644608004048978007e07cf74012008000490a69bc8018be6014001a080763f0071a88024,
  0x81abe50004b0805008016d90118f0804608009250345e48036080015d1782d880f00712f800621b81d4001205af50000419cf9800300801af3000b5880200851a2b00006880940800bb9136e00818e08000ef03bdbc80ac080050b3ba8048120080010d212a3c83b608014e3096fa081de08f78a300005480c8082d08f00019c802a0804df90017c08018a80770003022c370000a0800409080076d0069cd00022c13f800108059f8000e87f094002e0800fa3000f00807a02ffd400a64d064001740eebd8000e080059f367444805a03e10800221bf3fc000608008c3025188801a0800a750e22ac800408020c505b80c802c080b6d700083c800a0809e5f002eb080b00f727000be080107b0508a48042080005908000610689710026080b27b000634816803202c02040801e6d0373cc80a0080820900333c809e7beab000fc08340e100042880a808205b1000d588168081930900056880f62711ec0084,
  0x474d5c0044579fbc00100829b87000bdc808c0817e3700025c807e080009503171880dc0800d850011d080020e8bec000c0801dc500c77c8004843e94003c0801e1302cf64803c0802fcf039e4c8006691ad000080800a3100b6e0802a020264006c08062270007848166080016105827880b43e670000a20800bc318bd54814608004bd0097d0808261a3c401dc0801877009fac82c208004eb051bd08014080ac930020a880540279a0000a16767c000e0800251638e30807e02a1f400040806d5d00042c801e08022310007508078037ec000fe0804679007ccc80b418946400be080469d031c2080b602e5bc000a0802615000ea080780630f000aa94af24004608010854ab6b08008080021d008d80803c080358f013f78809402bf2000aa038d4c00180dacbc005e0812a0000201ae64002a08002f901e878802e080551b009384802c02104c00b2,
  0xfea00001808000fb032bb080020800dd3373e4480a00800cb902f97c80300804e79000c9c80020800dfd1c72a88016681c3c00240801a2300617480688b0244002e691188005c06d5b0002808006d90caf80800c492b58008a100000d4c5fcc80b60800191b22a1882a6241a4400160616b000060260f4001e080251307c4b8807e2e5b340006067f20011a081e04000c0817e33000234800808006ad0525ac80660800d1302dd28813c064c80002a643e24001e080139f0089708024080068500328880060809037000354806e2e3340000a080037309f5348006080006b089ee08096080016700aadc8008040f7c00d208000612e094080240ccf28021c0800dc9035a40825e0822b470008d480040804ad50008048018100004712ff6c819220a648031e0800edb005bd4804a0801d3500faa8802e27cfb4000e080026b006a608016333f6c0044081929b00014c8094,
  0x8014cb001224803608005fb027138801a08b5e6b000034805e0800097080023b06ee09003c0856efd00024080180801c13000810801a080080f00a3c480340811147000744805c08001e709b66c802873c32c001e080014b166650801a080856d0001e48028172c1400e6952a6000de080012513225c82921a940000903d63200308080b50f003050815a080359b0012e48078086a2490000fc802608003fd00bc60801e08026c9004a54804c08008f9b64774801a0802f41014dc8802e0825e010000b48098080004f080062304cb05007608001bbbbf9e08026082159b0006948024d389a400300800b4707328c80940806d0f005d8480480801e2b05172c807808018e50381cc812002178c00d408199f3000bbc80600c54c4008828b63c006e0804db30053f0812c080013d031ca880d20801af3000c7c81809a85cc005a0800bf5048280825e695e34001c08025d90af56c802440efcc00ae0800d010243188066420abc004208024a10f0ac880cc,
  0x2541000ae4ab9bc00380809809001ea4804c0834c070000cc801420b5f4002e0237a8001e56787c00b4080006b023fdc80120806d2b0029a08476080013702c5c484c66f9048002408006a30980a080482667900020084db490000d0800c08000df052748801008016ed017b38800242330400060800167016a38801662a0fc00300805c090011dc809c35ff6400e6ac4818006a0482c40012ac1880000e66591400420c80200060080010f0cbae0803008006fd7db0c0800a08006d9834d4480060801ad7154920803202ef0c0010080021d01413c803c53b224006e080006105667880dc082af970001b080e60ce834000a01ca1007220800cf1007544802208006cd003798801a08418730001f4800a080bd190001e0803008000ad096900801e08001f71560248036080064d00bc28800c0dd1c00012080268f0021248030088b7c300003c800e7457e00046,
  0x819e2f000090800c055a28000c080253d05ed40803c080d28b000468806e0801bd7000e14800a0803fcd00e838808c08d54630000408076080071f2d9114804e0804879006738840207b3fc014608ccacf00002881ba085eed70000548002473110004003519000320804b65000c348010db3b4c004a070ca800220801ce100884480d480f164016e0800a93001a9080180261200046081784300144c8032577b10001208945c003008022a30113b4800408001cd00849c807e08005110e49a880487f5ac800020802cb300613c801c0801633003d5c813e0dd9a0012c08050b7030f48834a02273c01ba0802ff503ae00804e080048b034a0480080802e5b0099ac802208004c1346dd080140800095080052905a1d9021a08046c7000b1c8114c7227c003e0220100030082bdd70008b0801e78a844007e0800fd302e7f8800a0801bef00a5e480120804d830005408002080365302d2148012592e8800c4,
  0x843108006e2a15c401b40800061080007102ad8d00129de3900024ab1ea8004408d9c3f000040801e0d0dbc0136593a7801a06f7a38025e0800cb900142482f80800cbb009f3c805a0801ab90149b8800882cd480016084345d0000548006042630002a43c1f4001a080120d000db8801e0d04a40034080037700f3fc801219fc2000060861b730000cc80140314e400540801fe10045d4805e080055d007ea8805602e83401247be2ec003c5dbb14000cac18140042080028702d6c080386b42f000120805945001814801e08005810389b080b4073718000c0ac9f003a20be8c405280800c91019f5480180801b830d200480541c52e4000a08b66290000908012a196f4003c080007f05ca6c800805fefc000a0eb2f000420217a40018225594000c06b184001408000a708000c55e5cf5009a081e45500178880cc,
  0x80206301a7e880be6b3064007a0806c2b0119a880580461b800683eb208009408003a99013508060080078d193b908038104ae0005a039f7400067fc06000048c61780014081e4d900017080b84026000164080062301d2a8803c01a440003a08005950599f48032083598d000158802a2d054400041f422c004a73d128001cce694000aa080d5910063ec808a082d15d000268817e15d34402ba0800737153d28800c100001da14d70805e087e34300002480180806817003a44804204c92000180507f0001a08106af0003a48022094a69b00001880720856be100018c8096080065301b1c8834a558b8400240802cad017f8480340800139028704802a08014e3015c908008413e0000120519140030081e3b90012f480246d523c0010021c3c00360bd4680108398dd80002753dfc001e1348b800e40f83b0004c,
  0x82fd5b00016c80060806ccb0003d0807627b1e4003808123eb00011c806450bc44005a128e6800206d5ad8003008027a7000928802a0810ae90000dc800a070e9000323a94a401fe0414b002a030617000e402cee8000a0800fd903843c803c0800815064b54802a5b1e98000c080018500fab080900281700002080043f20d1f4801c080249b000bc48084080044912ef94801e2e2b10002a080011b0720b481fe08000a70b16608116080dfc700035c80520836e99000090807a0801e2f003874803608000e5066a10803c0ca8580034080ef95000870802a080ce0b0015e48002acfc1800120ca4fc010c080124103a764806c75f264001408066b5000304806a080092f4d03b88122041e84001cadc40c01020e107802340801367001800813208008ad0078b48002266c0800240800493080067f00563100180809dc30001a080306e5b40013608074ab00021c81d6,
  0x80a24d00525c807a0801511013fe880100800949022038800208000b50c589c80060ff338000a0801a4d000f5480481823c40002087daad00004080304c0ea00004080028311b4e8807e2ace3405ae0800287527800825c0803d03001668815008069c500b688804208039b3001c5c80144cdf2400400800f7f0027e4804a2d329800520204cc0014080e4d30060a4800c087ca4001006fd5c006608116c3000258800839ac58002a24d7a4002a66c46000064b1924002a080049d0e2400807203491c0060080a5f7003fac81305bcaf40054d53ef403a893d0bc00247bf5ac00c208173d5002308800408006d9011cd0800e08005b3007e1c803cdc8f94000a08002dd019f688030080050b01cf98809808a1ca100006880160802467000954803808000e909c37480520803631001cf880208c9db8011e0827d6d000e4c803c0804e8503ba248032080206900122082e2,
  0x801f91006e2c80580e211c00120855003000060800c3d55b8001e080020b08002d70341350014080f7ff00058c8036135cf800040800dd51191f0800c08416b7000168801e08007c367643480020813fbd003148801e080c28f00a61c811819c5b400080800409003f34801c080d5f500018c8020085ecb10000648028080116f01188c80300800ae79d01c4800c0801931008dcc80260800829002c30803cabfd780064081012d000210803c080509f005a1880922f855c010803a9ac02f40800a85586a2c85d018d5ac00520910e6700001880120acb97b00000c801403b134001c380acc003c15408c001e03e1c00026081c4b30000c4801e080bc1d001168806a1b9bf40056080349d00b108805212c09c005a2c1120002006d1e0004c080188503d2488014087aa0005e08001a501f074801e07c2d800360804c79000444804a080e585003c38801618de0c00c60ea5d000d2,
  0x80b213000624801e110b3801220800d0f00302c80a80800af3855b2480781dab1400544160240054049ce4001808043f10031ac806c081dcb1000104801e04e89000520be6d4001a0819db300018881300809287000d68801e094413100000c807e080010f0168c080380a1f21b000010801c0800097023bc880120800f0703c3fc807208006852452508018080220006e08008e15693cc80fc45c43c003a08006238ff8f8856a083e1af0002f4800e080850900042880a6154b9c005a0803e0900bc288006080031d5de10c801e08004a3003de0800e8f794400220801bd101020081081aa390002006e17000043b1d680090613c3800f808009c710385880160807e2b00027c8008bcb40c0036080022d1c6e10806c2c3c48004e02e2d400760803fdd003e10801a095d5c0024080085f01c4bc8028496074005c1099dc02140800821b335a481b86336a404e0,
  0x80874c00de08040df0029708044080e2030003b881f6080007f08002e302d8dd01a4132174019a08057a10207a0809c0938935000028800c0337f0008a02e1bc003c03befc000a0800a496caa7080e008059db007070801c080119b0ee578800608036cd000aa4801a080082702bdd8801e118bac001c08055ed00045c81640288a4017e080007f18a7408020081384700080080a208252df00032c80040801c4b02661c84a008018fd00308c802a08001c1a668e080060abb6c000a66210000200802221082540806c0800e350195c88030080010d34bf8880043c7680002408004cd4c60688018099af8000670c0bc001a2b0058005e0b7c54001803b52c00e4080044f26163c8012683130001a61b884003c080b23f00031c80f440d5a400fe08001af026fe0827cbf6578002816129800fc08010b1006ae080b40d4c8800b408003296148b0800e08015bb02363c8058,
  0x6170400720800e210699a8801406ab70011e080014b00abe4805a042d8000080807d4500059081c005f190003208126670001cc80220f9f7800062df6cc003618903000262cb61c01e61bc9380186080090501970c840008002a503dadc805c08034810042d4801ec00638003a25680c004e08013ed1de908803616c50c003c08011590064bc801a081a1f1001e50801c24ec28000c08001c1015cc0800e2e15340024177a3c0084080c8ef00034c806429eecc004808002f50069fc807e080023b0fca8081c25557bc027e8a5900004055278000326d378c001c08620db00021c8036082bc0d00028880080804e1d009a78804208002390800281007e8d0072080009508000c1417a01000a0800209107a9c80024aa638003c05e2b00078239c8000580803ec50011708038080531d000c20800c049598002a18baf400280b9cc4012c,
  0x8000d386e7f0804804a180001c1028b8001211ba04001808070910176f4801e08067ab006708803e08031ff009d7c8022098b40d00001880380800c0b03e138807cd1037000a2080ea6d0041dc80de473cd00060743e5000ba03222c00aa0801ae300102880040800043038100807e08027730e7b64801810e27c0006abea4800720855df3000054819203804000e6092edc0012080015b0800301077951019c035688002c0800071080010f1a72c100045fbe180078080e369000468801e03687c001e080b0bf000750814032a7f000280800047080006130f001003c04ccf8002c0800af100e1b0807808000fb026bc08010080ad650031e0804a0817627000634809c3c3fc400349397d4000208003b90044a8840e05d41c009059f714002e08017b300cb70801e08018df053304803608001af9037f88026916384002e050100001e0806a4b000f24801804d19c000c,
  0xa82c9400784c197c008c080184d014d34802208024bb004f80800e17c09c00180802f510091948012035c50000c080147105d8d8802408073bd0076f0800a1a36c4007a0800251282b48803a080059501f8b4804206d5900054218868004a08026ad000a94801c0808bf700c42c800c080060d09a56c800c113c4c007441d05c00160800869060a98802407cb3001140800191168108832a958fec009609ad13300001881f80800be900ee688002080080f009d1c804608afb73000078806208044db0049248036144ae8015a08001190204fc819e3b7af8001408214450004c08030080d5b90006e0801e080098912410c801e082d96d0002a8801c080003d080020b080c71003202000c00160800b5101f4a0800c080018502a52880021998f400180800e1d0087f480484b9f4c0354086624500013480f0080406d00268c8282765f38001c1000007a6bf00806208005d501de84800a08005cb00f8e8808c,
  0x801ebb03030c800808134ff000104800403dc8c0032080b6830019a8804210e3d40016053a18002a0e190c001a08008cbcd5aa0804804ef1000340805aef00aea88024080069d222ae0805c080034702b4988010c96b88009608b53c006608074a70013b0803e9151ac0042080220f00403080040ae10800380808465002fc881001084f805d2080247f001fac81fc0ffe6400140826ccb000074801c080062b007fbc801e2000003080001d8b4ca1006e36e1ec00280b5554000206d2d0001001a01000200802353008390802808008836090008002080254b003cac803008003970097cc803c73e7cc000a031bf0003e03beb40024080094f6752d4802e08038e10042f0815c3b90b8006008012b502f928802c01daa0002e0215c40050080061fb3ca4c825051fb9401760803d73008c1883c0ccc758002404fb50007c0637080006,
  0x44eb94001c091728900003c808020f3ec0024080115f017a1c8006111d40001c08000971699688038080031301ad28808805f2f8001208cecf90000248096338a1800986a14b803e821b5380332030e8400700295a40030084df050000cc800e2007f8000c65c560003a0fd3bc003008000fb05f94c80144c1404020208047c300dce0804460f09800064721cc004608189010000c08048080004308000c554afb10018080251905a900801408029c3003dd8805408722650000b080880bb02000420809631007c7480020c083800102ee6d8003208016d9002734811a0605e00022080cb7100216c8078080919d003f2480aa01b7e800ae080019114db8c84bc01c444017e0804e0b00df68807a080009508003cb07b9d5001c0800fb3146dfc80120cb1d8001e080119b002364804e93afe000600800c4103b820820c080550d0107f8803408009f70234608066,
  0x785c28003808056830012e8803c08003f51b4d608034080128f01d2088084080d661000330801a08005c900a244808e13a52000420caa3400060802a4f04b270809e29590c001608c8de900001880f6085b6ab00003c801e0800043080008b1d880100180801a2f00ef708024086178000e08010c10019ac802809534c003c09fd5cd00000c800608008235b2048803e124874005a1ea6a8004c08016af146070802a0805d6501aacc8032080098f00ce18807808032d100048880180ce7c8007208112270012f4826246671000060850bb700015c8042080002b600540807208005e70c71c482f645d6f0037008350dd000150806008005fb0c4170802008024b50027b0803a0805f950020f4800c0648fc004e08154090007c88020642d2800c64674c4001e080316d06092080180800e8f03521080124624cc0016080016701c4a08002080c5d700036480e2054678002a0800d2b0814ec802a1cd0100152,
  0xd5b25000380517c000fc07bb78001c080003b183990801408092150001b8800a080ac1b005ba4800ed98da8003c0801069019e4080541be3f8005203b31c0096080da0b00034880840825d390000c0810e3097bc00665f78b80054080a0f30003f0800608079b100a95c80380530fc0030b45b34002a08001eb042e00802a0a8a940048556f9c002808001fd362544808c02a07400220854949000030801a080163300b00c803604829007205c61d000ca0818a310006fc80ae080019908be6081940800557183bf8801c3e0940003e08002cf0053bc8012080188f000aa0801e08001bb08654c80120db8c0001608006a19642cc80180a53e4005404974c0036025b30000691851c003e069488000a0800fa3079284800c081c6c70002c480260effb0002a01e494006c08008f9045a4c8576080009701d5a8817202184c0006,
  0x20168001c2bce00007acab9140078023114004608000b3080012504c7d101e6080006508000b507fddd0206304fe800906dbb98000ad9adcc002638be680090080038f0ef4c8809c080006504b46082880c27b00180080463300c950802e1c9dac002a0484e0000e02aba400b208000e5500ee08006251e5c000608001bb03b5c880242ad8c0001808013430b11b080ec0ee8b8001c080412103f900807e0267cc00aa087610031e080455500119c8132aa9930001e3b14b4002e7e1f3800ce04f31c001c08007090112a4801ed7ccb8001808007790272e8804e0800529276564801209fd0530000188078080004708006a3036af9007e080494500033c82241cbbec005a092930000608014d509c9ec8022080ab89005f40807e080006d52c494805a0812785000330801a080002908000530a8b450076085e42d000270803edb7b7401a208008dd0051f08480,
  0x8f73e4003209c1ec7000008802a080250102e28c806c08004ff0062ec806a08046c700964883720e69c4002c08041cb0072dc805e08005cf041010800e080281b004d7480060807c930005d8802a3004e40022a7bd7000080801da50028c0801e03e1bc002403943c00904ed8f400d016dd8402122e57e8005a080c17900a0b4806608024bb0020688016080010f56ca6c80320a3b67f000008801c54d3b0001a0803145028fe4800a08009f72f6ec8803603a25400920846beb0001d8807208032f3003d4c801608001c9267e588026080836500061c8042080074b0028188040082554d000d08806c27588001f2080048100735c830208047830070288082332e5c00c01a7c3c00680802a0100da2480280803fcd0010bc802c0803b9f01e61c8024080340101e52480221334700024080606b009a0880140d74a00028081430b000e70802608000c718adec8006080028300c398804808ef5a90000288018,
  0x803ebd014fc4800c08005d13924cc80440821965000464801e05aa180012ddba6c000a061350005a080071fb17b3c803063c36c00ae3466e000440800d1f0b1ff8800408000bf016c508006080bae300074481384fe8dc022e0800c411fb91881c271091c03aa020f60000c08004c108bcb8800c7e4d500024375688000a51768c001e0803c110014b8803803a97800280800071290d78801a05e4d4003c08017f30b6e0481fe08001e726efd080040549d800420800167014dfc802a1d72d00026dcb7fc00220800737029dc08078144bd0004408c5b800600801163007d388040066b2800140801af3010d208078080025708002f9048231000631a87c0054080b7d300871c8052080026b036438806c0801d1b01224080480800ab5373710804a254a74007e32cf600256080fc4f0062f480840504b40144082255300042c80fc0ac1ac00c0,
  0x8021f101836c800c081f7590000cc80061a4fa8000e41e234003a0503e8005a03bb8c002c1efa4c01e40814927000d4480140800f4d0012bc8006080259d0010d0807608010210b0724807eabe5f8002418ab600042080028d09180c8018080167509f30c8080080021d080049d01a985002e08004cd0e7a50817c0808bd90001d8827008008330037b88240085c899000038810e091181500003480606c2b34000a1594c80008080456100cb7880280802c570005b880560793f4004083f034001e0861c0001e0a7d84001a01e1d00034751728000c0800ec30056108168063480002690dbac0064089697d00003c809602c4c000680250f004ba1670f4003808007c301fdec80840630a4001608020e30758888014948e300040080110b3056d080143a0828002406f4c001480803509067230809208036b900046c80ea039628000a,
  0x7f6cd000480816c0f002620800c0f9ae8003c08bf503000070802a0819e770000c4803a29518801b00805a2f000dc8815c6445500062080023b0507bc83e8081434500201c8018080003d080007f0d128d00ea2ba238000e08027950019ac8088080545f001974803e0ca0d0002a1d53c4005a080c7f900029880780802fb30581488048080128f015ff88022080035bb97d74804a0800bcb019df08006080022305fb3482320801597001c20802a08022db0a761c8002bd97b80018640d68000a082ae6f0005f4801e52b1f8007a0800be10015a48034023394001408002c539d7cc808408002a508004cf01352d006c16bf7400e2080201b0301e0801804ec9000c601faf400e60800eed061c88806608027d102da3481ae085291b000390821e08136490004ac803a0573c000300802b970749a0801408001251bdca880368c2f2400ee088e9000967b5f1c006208390002760d89640064,
  0x803871008c78802a08008c300c55c80d0348dd4002c078f3404c201cbc801184352e8001a081188d00199c802808021950102e48002080011501f7c08012c2c8fc00521d47c8000c0800761114a2080440800d038f46e881c05600880050b05e0800103443b800322e71ac0046024af8004a1141ac005a5b80200016083550d0005dc8014080015110ef64805e08003775b2ff080381545a0001c0806727017f88801e0960e40054082427b00024c803e410138011ec7fca400e6080092b00d0c082d402c2c8003c0580e000c61349ac007802d77400261e6ba800125979a400480809c9d000adc808ab03e10002273eb7c00980aafec0024236a7c0058080076d3bb614802c0c0599500000480060800e214136c0808e0800c071fd9ac827e08009d908db988004080006d0800115072a210006033a5c0032,
  0x823210009acb60940044080421f00b054801e08001f372d288802a20996c000608029f3001208805e5174c400480216b40014080b309005e54805808032e9005cdc8062021c50029e0801bf70015cc813a080008903388080400800bc300c60080749666c8001e08021c1006f448030124a24003a590cb8004e080071301c11c803e080055700c5308228080fd310004a0810608031c30008dc80960b40a8003808082b5000488806c0920653000020800408026cb009f48801e08020ed00129c808008002f50d780c8054080374f001e4c80280719ac004e08022bd01b8e8817008023c50227188276470414016208d3727000038805e080038b0c51cc8050083d5610001e480160800551d213b08002080094d00f69480280800cc705eaf48012080ee7300016880a22df48c0056a868c803600801c1302afb88076080da29000dd4801808054c503455480720805ebb006078800608086b7001d7c800608295610000f08014,
  0x93b95900003c80aa0801e13002a58801c08060ad006600809c026178005472b52000603e466000b4082b4e70000d8815208039b30011ec80341b6a44000608008e1016da0806e0803bcb001d9c8016084007f00046880020801981185c7480225f2c500020921fd0003c32ee98003005b1c8000a9ad04c004809702c01ec02cd540098080088306ea2c80ee7a6910003e080277704966c8012040570008808000d350994080680937909000010801c70735800800a6df800429bf57c00540806b87003a4c8022081b97f000588801207335c019a08049630043d0805808099cd00024083d40800d13310688805208001a50a763480620f10d00034473bc8001e127014005a08158ad0017e8809e080010f0bdbbc804c02cf040272080042d02666080220802cb7000edc801a0800b1b00f93880040a00e000a4080501d00e608809c2323600018,
  0x366480062081646500160c800c08004b107cf54805a0877d8b000088805e4a3acc0024632c4c005a08046a9000360803608000ad07d88c808c01e4fc004c05a84c00182d4c8c000c0716c4000e15cd600006058da40052080aceb001110802a0800047065154809e0805e8500386083640813969000168800e3784240028042f6c001e08b8a95000030802c0ddd68000405adb0003008001f301db50808a0f39cc003817edfc002808111eb00057c806808011ef1039b480481efe740046081b9b9001770823a08010bb00198c818808060bf000a1c809444325c0120080032b48dfd48006080040f0a6b78804a2208ec0064080cd5b000624800e02bf40000c0801169198b188042080ded7000334801201e68000ae080023308002a50198dd00a20f092000d801eaf002e208000fb61b08c804002ed04000808000c52ff684802208024c510d3e88006,
  0x800115025fec801e08001c9cf9d6880c605730c007808042f1001fd4803e0803af30005e0800603b63c0058080fe1d00069c807808020ff02f4e48002080143305cad0814833846002361c3a4400300814d55000cd48610801f0c000e0800f5953b0288004081e10001a0803f790343ac801e0608e00010080062b0267c080269654dc00101745ac000601a68800541d5f20004808004ff50d75080080800f0b009580800c1d50d8004e080d013001d8c80061b0d40000a068bbc0018ae267c00960871dc100003080500802ff909253080360800b930ea1c4805208080e100312080360800955036f6c800e08064f9000788802ecc9504006e0800f2900332080a2080075700a8ac808a08000830839188132086467b0000348144082287f000a8482948bd714020208009ad1c9e30804e080155f1f2624802a080325d03e88080120707c400660ad6d0008408002ab0d31e880f0,
  0x81a77d00023c802408005cb0f13c48012144878001e08001cd08003ad03a6dd001e097f33f000010807ca18ea800801dce2800220801e4d00570c807408068ef014f3c8432080510b008218806424d440002c0d72e800060800d7900d58c802e08000bf94f9808018080df550005d08042255c9c0062081692b0004a8800a08002c5080031d017365000e01de78005a084294f00031480c008135c500028481300427140380033b0c002e0799c8000c0800443a8cb10801208022b700576c8020b7a2a4005a0832f9f0004e8804c083910f000060805c080107b350818800c864fb000b20800ceb0042cc804a080406d0537988004080026b080035f02163100500921100456080163300127c802a8590d0005423ece8003a080e4f5003fcc801e01c9c800780810ae9000678801a080d23500011c800a093de000062b68cc006e0f91e800880f73c8001458250000d208015051c71f48004,
  0x8002c56a910482d21698b803940820407000ba080604b7aa000363ace6c002442482400185446d4000c01c32c00de387fd80002080615500e8dc80100bc64c005c51df0400060805400024031fe8013c08000c799e58080d4086d5ef00005880a0080017b08002ab024d99000cb82780002c0748a8002e0c816c00560816399000fa08018080048bbaa670800a0800c415f7f8480089a894c002a0f62c80024080049d0f2b7080220801b37000f2480360803037004680803c26ce08007e0804729020fc481f4080016100a8a4820e0810b8b000438800e080e0e30001e480ee4c4bb003721f350c014479038c0032080aee90004c080701dbaa00036291d5c0054080052f02a69c800e08002933433908042080135d22a9ec80181fb20c00160b5a100006100000d080002f80f5d5002a0812e4100351080120800097056d9c800e146c90001e,
  0x35edc002a0809e330018108048080a3c7007d8080b20801fe710c5fc82f608e4257000070800c1ad8a8001c0800c2f001aa080920b43f4000a0801069012d3880387055f8005a87538400220800509ad3dc0803c0807705012fa881280c8d9802e6081819900045c80f60800c31076140801e0800b233068f48002080213506ba8080b80801fff006b10809c38164800322920fc001801d6ec00300802ab90028f4800a080f4bd00303080143c41f8001c5dedf0008604657402160404c802fe080227f000d1480c65b2ab0000808001cd00f6e080540f8698006008008ad011648812001d0c800b408721090000d08024080109d002a98807206174400460804937004c08800608001af71d354803c02f91c00540812bbd00033c8042285c78008c08018351347d0802e080274d01ece4800e084851500005880c6086451300002c804c03978c000602af48007e,
  0x8024cb0038f4840a027590004c08004072071c8800c5ca72000300801763040b00802c4914380006080017f080035f0191a5000c2bb97c0114080b6a50091fc81961e4a70003608006d90023f48066b7eaa8009806afd8001c085d0950002d0803e2c3cb4004c04584c0014a6777c001802c794003008113c001c0806ceb00e5d4803805d5a4000608b3edb000050801608000e9069eac80140737540012080004708001b1034fa9008a0406f400d619cc6803541735b00038081a1310008c0812a08004274ad504824e2f9d70025008001390d22d0802008011d10123d0801279dc2c0016094c20006e097534003c080124704f1cc801008047cb00105c801eda6f70008608001a5344c9c804c08082f90001d480240808fad0048b480060801f0f0540d8808c08000bf161f208030c52a800018090547b00001080580803e330010e0806276eab4003c,
  0x30c30054808003731aba808004080173300c79880aa2e3064006c020d2c0028080009708000b30345b5001e21a440023a01cb8400060806179000e40802408f37bb00001881be0800655005adc8018050044004e0803ffd018f708028083af21000060801a0804879000c3480160800a850b9a00801e0e33640018080663b002ed480241353e4007a4fcad80024025450001870496000e403b8a8001e0399a40054054d64053a0e3740003a01b0e4003c08033d30123cc802a0800059225a8080203f7cc00108ca009000721000029501ba4803c0800bf57d4d2481500812bad0024c480ac0387fc008c459f34007033a86c000227ce20002e08a00c005a08003050112b080da0d4fd4004031c8b400060bac300036d0eb1c00062c90b80024b94cf00026aa145400341014e4027c,
  0x1c2cf001aa0440340192036ca802f408079b7001cb0800ea89154000a08006470f15c0801a38fe4c001e3028d0002a08042e3001414813808005930313348114080d9810007648004080035b01cbcc802a7e13f8001808041930339d8801a0813c690007fc801008004690039e4802a0809ab700cc3080089cb8a0019e22df3c000a0346b0001e0800c2f11391c80b0080157d0be154849201e05001980cade0004c080a8c7000a38804e0d0efc003208005ad07574880100804b25002478807209d4ac001e080c6cb0001c880e6245ac4016e1a4620000a0800067080006b033b4d000674d840007e08156610003fc806c69fdec0020080655f004d44800c10b35c00520806fd700cbd08030080300d003d5080600800655015870802a208c4400080800d3d1db62480100555e4001ec7203000561a86dc004e080044f311a88804c080011b08001610590d10090,
  0x256588006a08093d70032c4802a0802f050012c08020080191b002e0080d85ec2d0001e0315bc001002e0d4003615fc78000608026f5001d1c803c04d8a4000e08007c9009878802e37d9ac00380800f170e287480b808008413f3984804a0800dff0cd768807e3052fc0210425974056408536401c2080594d008ef080a8040060000a5fe59c00123d3c98002a2e737c00200802a8b00865480581d6b2c0054c5c46c001401ed54001cd55e7400260808e790001908064080243d084468802a496f44004246e090004212fec400120803a6d00058880082000005486e3880180f6688001008002415c9a18802a01c6d4001e0808ab500277880060801d7b00afbc801e08077b901aa30809c08000b5080051503f1f9003008093e500682880620c010c0046080a1ed000438809603a49400aa080084100813880f0050c08007c,
  0x116ccc032408062e901d4dc81b412da340006080cd67001a88802608018352731f4802a087eb4d00003880060bf8c400b208545810002e8801e020124004808003050168b4804408006550b8b04807031c824002608005b3381ae8800a08000df195bc480a410456c00884f7454001a080036da79d5880100801c330061f88002080040f058a9c806a080b9890055b0807e09fd2c01b22124d000222fce44000cdb32ac002cc24fbc003414382c011a02550007267161240002032030000a01ad6c000e08029ab03a180801e18c364003604d3380048080aa950065f880060754f4001802a674003006a184002e02ea700020097130005808026ad05c6a08014026fd800420e31bc00180609d40042169c00004c0809c350007f881680800c91147198800208008e124a0dc80601cd3a40036,
  0x8a8ec005a706ec8003608395c3000184801008007bb306bac805009018b700002c801091e7a4001408096cb001f54801e0834eaf0001b8801e08005cf0b2624800a0806ebf000258801e08004fd1f42448036a05900003806c4300022601644001a080711500264880b4080006d6394d08118080316709c18080a808009a30043b0800c08002839b1c48805a08066e30192e480260381b80048048878003402c82000200801583016ea080880e493001f208001b10d2d2c846215e208002008022db00086880240824ba7000220800c0801aff082348801208021c7005cd4802e05e8180024080013308002ef014dc100325347c400ae080031d01d800819807f6d000cacf14c4006e32cba000580618900002080547100059c802e3bfb50000808071690016c080480d83b0002808013270eeb6080660800293127a1c81160944a270000288066ce01c4002e0801c450015c081d6,
  0x262e8001008029e30033a880082687a8006c0228d0005a099ba7500001480583f2e2c00140220fc00043d2204001e0276c0003008000350e51a08030080006bbf4480801a0c80a4000a0800c5f001b48803c080004908001750d4f41006008012cd000f0080143d33580034059a90001e08005cf07f434803c5b173c0084082d0a70003cc850088ba7c023e048e580006080074b07dbd48054a2ce4c003210ffa000543c783800780ab2d49000008805803a188000e01bd0400b208018eb0031f880c60e80bc00021d60a8001c3363f000360810715005844807e0825c91000348800207130c00160800f5905398880060887340026072620001e0800481073fc480061c1bd8003c972820008208025cd03e1e480f008001bb44a4a4821208005d1002b8882ec0800f2900a200827290f9a400407e5d540020,
  0x8004cd19773c803e0828b2f000208805a080111541972c8102080563900cec0800a080018508001a302fc7d400c24543c0036080775f000798804a53842c005a08d1233000020802213005c00063e7810001805a720002a080183701196480240e8404002c0547b40060080079d01309c803408011a705c64c801202832000e00284e0013608004810056ac80da08007c900344083dc0800829002c8881762de05c007635c49000260b6224002808005173dbc2480361634e800300962e9b000018801a06416c001808020ff0015148024080215f08c6448040056eec003c0800119045f6c805a1d0910005a0342fc0050b19f5c00660800bdd006a30814a084ab3300011c82d0081307f00069480040804ab10039848024080478700207c801813eccc002a080a5df0019c883c808003d7080043f00cbd9018c0492200100080013701b4e08018085c005000090801a0801d4b08ef948012,
  0x80008b01a5a8802e08024bb00279c804e0802e6f048ab0800605bf44000e0800133024db880820b71d40108148a64000801e6f40034087f0c90000848044080014b080039703212d001c0801cc9004e6c805031c22c00040801807004a7c80660800b3f149898804204d01c002a06e0100014080ad6500276880060800a57001ce4809c066f14007c08009fd31cb8481b22ca5a80058080b0e1000708826482cf5000c608025f9077a9c8366080025108003b900ac09007238c16c0068083907f00046c8088bc87c4004a01fa8000102a28200032066c9400280800e7d001d6480320805a0100adc880106cfc780002083a24f0000bc800c0814e750004b4801e08008710036508024080652101ae28805a0801b2f0697e4801c4d41d40048086813d00012c801410c37c00900983ca900001c802e080db550018d880bc08017c9005d50841406d61802e05b83180128083cb7d0003b88022,
  0x8000251e2030811808000c5088e0080020802a8300177480825b441800bc2339800036080079f1c28248006052aa80022507b94016e0800f17001068802a080020b00c7d480382f06cc001810597c0094c0ef7c0044080260b06d0848024ca057c0012869e1800a0080098f08fb98810ebeaafc03aa038a68014201a73c015209a100000c0803cf702810880160800455018f3c800e0801229034820806005c4a0001008126a7000b40800c08002e3343b48806ec9391c001c0d73ac008c08003477f682c813601ea500020081816d000130800c080481d01611880643256b0008a080214905e5e4801479a68400940800a8105dcb4801833f33c00aa086eb8014a080a69900dc3482522f8070032a0800e210056148004089798100009c807808004cf034614805c64a584002e2ee0f0006608002511274ac801a29be500024,
  0x802ec30029fc802859862c002496dbe4043873467c0032080629b00031080360fa88c0036061678001e080023301f84480760800cfb003750821e5454c400dc2649b400021c271800360800a9f0027948018032d640076080079d0197d0806608052ff00c9e48026758938012a080010104b17480c8082b853000a6c819608027b9006a08804408005bf0038c080600811737003500802e08005b300332480a408054530003948028080050911370c824e0958cbf000010800a0814a29001ca480560800c0b00adb0802e32c18400146c72bc005a20a50800b816e34800240800407012fc080120ef094000e08000ad3a2b80802408008e116322880100800061080020b16579900120a371c00261df3a80054026b00038e0cc29400f60800025080008b0f9c19003e08018d7002efc802426b124019608010fd00208880420800d0101935c807a025f7000126a38bc001e,
  0xa50a9500000c8012080055d0095d08008080064d13e700805a3e0e54003a084ea7b0000d880140807d5300511080700806b57001b3080323b24b4001801fe74002e891660003e083ae770000bc8034080051b01ab748032058fd800d6080cd1500018c80784dafb4003e083141d000280802808109030000f0803c08015bb02569880200807187004b3880760800773b8428c800c0800a61015ad4807e090e88001408013f9019570809a08025b10ba6b4806c0806b870019148036715ff803e40800f4d0b08b08264046c3800f236eca4000a6ad8500074108268003c27c310003c08233ff000fc88040100004723cc28802c082a7630004a080361d1a6c00060800be1012d48804265c42c007e08000d32e6eb880fa844554002a0a6b60003049b60000020804aef00a87c80160aa310008c08013d5049dc880360bc7399000004800a044358002c159b600042,
  0xb5200001a080b69f0079e480d604c620009e8aa3cc00ac0a8aec019808016f90040ec8036a5d1d0003802ff8000127c02dc0010080031301b54c800e08001cd01fbe0802a0a75e4003c0801b59000e9c8046067098006e080991f00024480940805a8500192c80140c6330100000480f401bf8404b8080163d0708dc800c0264ec004808011ef00533c8046029c1001c20238ec00a80c26ac00380809df100019c80049f1374006018134400aa080db430025108018897c80006608eb1e70000348006080016101dd08804e0815f67000124804c0800f40056024298001201f33400d2080052f088d00809a07556400560807051002360801612dfa4002c034f3c00120801d1b00164880060801a6b000a7c804c38b80c004e15e2c800c608000e9112164808031c99c01680808893005bdc86b413f6f400a0,
  0x803229054e34806c6560ac0020274a5c001c09c8fd300000c803e1ab4180052047634006c085680900030c805a08086a7007e18802c0803b450009d0801008000290800265060db10008080983b0026808048080295d02ff30803a08184670001bc803824fe2c018408000f1067f44818c080102106062482e8080059f06ede482e20800c950253c88012080071f106e0c806608033cb0467588156084a0710000cc804e080183705b86080020808ac700205c801e01b4a0000c08de527000058801e0800e5700293c809c080029500607c803c0287bc000cd8301c00240926cc0048083e10500008c801206866800602934f8001208006a10061b480300800ad900562c801c37eb34003e33ef5000160c8b4401d4086971300003c804e4078e000140807b77005e28800a3dca94014008000c7080015105785d0078080095f00241c8150080026b0ebc648252109210003c02ab7800241215500058,
  0x80134308ef388294609e40005c09d28800482ecd38009c08001a3080044300c2c1001609b4240020080f60d002bb4804859b91c001808000a3824fb480040c3e04000c04038c003cab2c3400500801feb002474802406d90c0096080bb0900534880360800ed5004c84801c08214750001ec801408009436113fc807e08005a7002a20804208001c10273348166086539300015082360eb96c002a080025f0131f0804608000c17cd724803008020b901008c80140bab31100000480c0080001708001b11393050028080049300c4a4805403a1dc00300c9c9c00b60529d802760b21a4003008029c00e408013c301d27c8022085c3e3000060804208008dd0023dc81345b6fc400cc080024b0065fc8232051768003c02cb800008108e900010080006708000d31a451100480803841001a40803012e22000d208748c00d22388a8018808049b500039880660800185033c04801c,
  0x3bccbc004c042594000e080055d011668805a67f5c400460800985002e088038480158000401aa60000c0f4188006208056f3001384800601dff800660802d1d0006048028143c64001e08007cd024ea081402eb9e005fe08003d7029b8c800e0800371047e58804202f27c001c080010d080026901cd65001e03e070000208034d30071ec8028080062f0901d480081347bc00520dea980068091df80028080007f29f778805003d718008808012cd098e088038132a18019e0805b1f0168d4817a0800c9d1df138801c4bee20008408049e50004c8803e08004c10e032480be080374f001560804a18427c004808019fd00233c8046080158f01a310800c068fb800502c798800162c597400bc0c31b40034057c84003602028000560eeb2c001808002a529c98482e61eb6580078080016f08f0e8808a08adec0276,
  0x80063d214928829a0805171009194808a0801871061b1082080594000026203f3c0034153b340024038364006e0800301044248801608000670800089050605003608022e1001dd08014081689d00047880e4082f0750000e0803a0800047080017b10e38500081e0de400900803d19001a2480480825ca50000d4815a0800617047bf8803e05a4e4001c08001cd251c64802601dc38000a080bfcf000f24824608006d3024888813a02e97c00e408007c908b8ac81ae8cb08000f00801faf1433a0818639ba3c002a080f4a3000240805008006df006460800a04fe2400080800bfb008834805808002512b929c802c14296400240800ffb00305c80300c931dd000004803c080571300244c80a602b93800ec08094e100947080720884a0900004c806410538400320817eb50000e080d008001c909d680829408015c11a8e1882f00b334800eaabd36400280a3c4400c024f23400a40e99840120,
  0x8024290169f0801e5ee2fc00421e5590004c0800241020bf880260801607014164807eb2f270002408030fd01a878808a080a693003e0c80063cd6e8007208f238d0000348084058e04004208030d1017b8880dc080022301176081221a89ac012408021970244ec80a208000e9018ff081c208000ad138b94802c08e91c0004086078b000174805c08096d3010e44805a080042d031f4080400803127009840801a082fe4b00004c80120628a80012098ae9500001482ec080082759d57c801a080ba0d000278802208001b7051a5c810a028520001c0fb8f8002a0dd4540062810c50008e0802e7900225c80b401c014015c5c5bb4012208061e1015190804208007d300598c8036057a600010318600003e080077326b5748154086f4c000e05fa40006008002dd0cda0080d01c0c20004a08010c1021eb4801e30c7f000160800ae5035394803c0800685a1ddd4804a,
  0x1f35c000e0800abd03b5c080a608001e7014db480548fc814000608011a10813c0803808069710007d08040bc1a5000426dc4dc00cc08455f50004d4800e089f1b10000b8801e0800cb5014234802e03d3800018080077900bb5080ae471b9401ec0b3d54007e0801f75002760809e11738c001e080524500252880409ca57800d40822577000880810c2c7738001408001b108002510601410012080022301b4f4818008023c503163481680a088c019e0800c31653cf08004080919d0022c8803e0868f1d000044801c075474001a08005db1d43a08006080109d00db6480240b1e540022392e3800380b80d800700800a130271f8802a2b3d64005a08002830079b0807e0801241005154806eaf3138010608924402e208002950a6d8882460aeb4c007e0801105161100809609097b1000024814402658c00de08033a3003ff080182d3f60004a0807c9300022c801e,
  0x816b1f000728803c084b37d000070803603d00c0084dc861c00181798e4002e082465f0003908006080181d002e2c800808041cb0004ac802a0800095996380800a08000c1d232dc80840817b0f00216c806608017ff082f08821808188cf0014c8838224de3c00de0802011006c488054080015b080035f01260100500800427035860801e7a423c0082080008b0316e080420a3fd4000e0800d2101ee80806408006fb006468801402d530001813ab60001e0800cb3008294804c08006b9399714801e082458300075080380800fd948ca608012083b4c009a0803941025c088008b6609800be01b8640072080064100e38880cc080a057000a808006080c3830001bc80920802c810061d0800406ff48006c08000f1080010d08a451002a06d4c400240801a2300dc8c805c094864007e08003fb01ada0803c080afbb000718801e0219c4001603cb400054085ee950000a8800e3a7f84000c0801eef0068248004,
  0x800c5b62f73c808a0803c4302e758804208018b90834fc802c080125f15a5bc803c08004cf1f09f48006122828002e0800049266de480320957680066080cc4d0027448382080030100d098805408012290831c0804204374c002c486cec0018465e0c003408060230008ac814c02368401a208043f90096f080980253c0017e12a5cc015e08034450013b880180836ed100006880040280b00002080585b021344809a1c35d8002a038d24005a0803aa9001ef0802605741c002208001eb080052700af81002408002ef013b4880b6032e24003002943400405bd4cc003c08000e52fe404800608025b1019db88038088b4230000f884500802e85002db8802e0804c1b00eeec8026080079d0f46d080120800425181dd480e80800119014a548084100008b1a445c824c080da770013448096515430006e080013758bea4801c08029d5016b84808a080363b04e828800e05dd34021a041e380008,
  0x802b970020ac803c081d18f000c9c8038b119540042093530001c13bd3800242a405000385765c00054080006b05e2f880b27166ac000201f85001485f5920009808173210002b08036080380b0076e480dc089c7c002c08001510142cc815c0800101a5a5dc802a02fe7801540a7ac0010a0803b5300461c81420351d8008408002e7006de080d8d3c7d0002c08012230d3ca8800c374f8000100801ead07206080140c0ff8005e080115900fb94819a08050ed000ec8806c080d7bd0001d082fe08002f9d29f3c800c0836857000384800e08d58b900004080101130a0000c371178000208009a911367480540cc29d9000004806a03385800740c3e6002920efc640228cbda2c00020805cc3005db8805208b34c10000848042080001108000171ef00100144a3a08002281a944004a082bab9000700801e08c60a3000034805408034970187b48058,
  0x8070bb0003308030080f79f000870800813ac2000cc0ed62800420800b2db2bbbc8048080121f00bc5c80220c3ab00042080d4a50004ec802a2cd52800440800c6100523080481800011080006d14008100a8d72fd0034008024fb0012f08084080015b050238804e08000710f4d34808406707400320ef5a000400805c470007e080740802ce102b2b8801001de98000c5e1d000048080024b007590801a4f40d400b40a2bd400f004b15400460808dc5005c588026093024700001c80420819489000248804e080f12100106c80f608001a308002e702b011008e08004cf0b80ec80c208004bd003530804c7df8980080080137b01c018806a0aacf400ce0801f49024b088094abbf40031808000b50537f08008060d00002a0800e2100727480180801a170d43a4807c0800f67003e04804a080146f0679f082aa080044f0fb91c8074080001f0bc78c80160803a5b002a488002080164f0d776480b20800377011d608042,
  0x81fa35000218806408007cf70449080bc02a568001ec3671c002e8f130000de9b292c018608007610107e8800841826800d8081f1a70000888198100002b080004308e02900f00234e80064177ba002aece5ae4013c08012c100adf4801a08023c90a278881ce9e6954001030b94c00025c438800120c47f350000048088080139115c72c8006081317b000168804e09c3fc000201f388004005dfd8004208054530018248018080023900c27c8150080c55f0047f480a20805297000420817a08006df080071f00272500500809ce30005148004080035f00438c80260801aad001468804e080023b0076ac803609b420d000010800608000e507351481120801db70758408104082293d000838836a1446cc000208000a703782080ac0d88280006c7b864007408465f70000c480902984ec005a14b9c0003408006fd03c52880bc6dee200154068d180218418508001c,
  0x89d690009008002810efc10801ec91cbc003802c27c003408444290001bc808002ec3400280a107c00200802239003fbc801208002f506a3d8801e087f6c3000104807c489ccc004a1caaa0008408a98d7000028802a917fec00120800b2301aea0801c01b88800020822bd900017c800c0800b990186ac803a080009503766880f20628640016138618002c0802afb048af0801e085d33500013480066f73480004065fa000b6080629f027844800403cf84007e08002770089d080b60802aeb00277c840c2afcfc03ec080ae9d001dcc80ac0804879003234801a032348000413ed80001a080008306160c80300800fa10434ec805e080121f000cf0801e0d1064005008082b1003e3c81020813cbb0023f0801601e69c003808009590023fc802201ad90000c828ac800241a4c3000128c2f2c00200800c9d009704804e0820663000070809c,
  0x1bed7c007208008f90023a880ac080127302019081340f365804ec080045504811082560542f4006619aec80002c1865c00940800aab017d9c801a08079cf0001e8802408004c70056b08018080d87300088080180824ddf000e9080120801c810074cc8016080014b080020900ae0100240804ccd038358802408017b30181b0801e1dee0c01fa4ac2c0004008d9c0003c04c3f800180802cb70706f881ce08004555f8df482e808013572fd684809e081ae510001f080420803209025714804822f48401241f5b6400020800d871a6a70803a080031d09c954806e08389630001c0806010f000008406cf98001c0809397011040801e080098f01080c815e0809a610001788046080193102f934805c16d474000c0800fd10280ac800651d1e000a0035ee000500411800028132210000c080aa5d0043f88048ab64980650b192f80040080160902e848801e11f304004e,
  0x800c5f00288c8048112a7c012c0806b75006714801a0800623006028805208008db010eb4800e08028bd004be880060801efd005e4c800a209b08003c080042d036510804408c9b630000688006080b08d00038c8012800e88001208cf14007256ae30008201f92c00500c9a08100000484e608000bf3067c082f42a980800062900a4000a08004eb0b4e88803208a73c0072161530006408001b131a5988012080e311000cfc8026085a0a300011880640ac170001e1369ec002a0800a810022e080260464ec005e0802acd026c58806c0800971011400800c54d818003008000e3018888801208018b300434480201113c4001c2e2da4000c080051701baec80620800fad0016d08046080022d08005110146f500800801d7b045eec802208006bb004a40801e03b1cc004e0803a63000ca8803c0f00f0003c0dc0c80012080040703a4ac800e4e9298008e0349740068,
  0xb7c381000004802e0c0c7800240801acf000bd0803c081cde9000df8805621d39c012008046090020b4807e0800cb54e7610810005d93000a40800377065218802223550c003201fe20051a082a4c005608002a12a0f80809402d918002a080017f8a99cc8002c9e90000102152e0005c08017b9004358801c0fee50003c18a2780086080025900653c80760800a6f00168080da08008a500b4f48136575d60002a04ead400140da1740096080179f2a0ff8800a17de6400a86cc66c00060805b0f0002b88032d663cc009688b158008228932c001e0fe3e8005a0802e250009e48014795b5c010239cbd800d050e3f8028809163e30000188144083c9e500006083360800ab500609c802637fb88000c0809f91000df080ba0800da32204fc8064080146b11f544800208021f5009af080160bc76c003808172790003ac8028,
  0x80048b0103f8825208003290208d481b002706c001a0808bd50039808030061720005a03f2ec003409296400500fb11c00d208023bf000dc0804808039bb03efb0803a08002b3005c94809e080008305b580801e07066c000608028d90022188018080020b00ec78803608003770095e4803046553c001e08008f5315100801c080821f0004f8800c0888aa50000f0801e0800053080008306ad4d002602e25800fa77b68c003e1c3b0800300801b3b005af8811a080010f270a2480e4080619d003fa4815a08000e967daa8802c0c8cb000ba0801b9105fe64810004bdd401e005e3bc00020803e05016528802a0800b9b001994800408021af0331748038080297501dbf48024084bef30003d4805808003f50062048108081c43900023480420801c3d005f4080540224b801b657ed9c02c0080075500b084801201e158000645551c0016028f5000260801ca305e21c80060805dc70059a88012,
  0x9f75a000100800061052080800e08fb58d00001c80120e7340001c084958b000438801ea3df04003e08022250cae10806608341db0000bc806408006df0035f480c6080092b005e508014081ef130007d8801208008513c8c8c80284e0354006208001fd08753081ce258e9c0028080035f0bd5c4806e091035d0000288094135360025a0800e3501b5bc82a00801d090065b4816e080079f0067908024026a6800420802e9300b554800a080030501365080260801da7110cbc80280805c77000ad480960a168800f637b7bc00600899e5100003c800808033fd000f5c80400800f670027fc800c4a271c000e0805c2f00465880048ca51000120800cc7001464802a2d4d280030080055d07528880c608096cb00e004803805be040024080d1690018748046080c0f1000ca881e208657f10001c4800a08050030011108002c2a4dc0072124f780040135a6800e4ccd44000f012cd2001d4,
  0x80763f006b0481080b424c00422cb4280024619e000014084a1470000c880760800191008fdc80aa080013d00e0a88006089ee7500002c80040324cc0032089da77000020805208015f700cfe4803c08011d713c8248032084a5610004608052080195100126c8074081f7f30009348196080028108002c5007db900124d59d40062035c00000c080098502934880d80ae00f70000088064160110070208002a5379a64803c080118101bfcc801e0800935745e188020080048111a368802e71d9b40018080032910ca7c8006081f69d0001e0800808000f1649e10802e08004430152f4805607f5580018613738001208043c703d55c8028028a0400300803aeb015e64807a204e90006c08005e7723a58803008001b72c1aa880220801db70bb1dc801e08008292dbda880980800059045bf882080859cfb00013883d404ff90000408026cb02a43880c208fb5e100001c80a63a6848014a0800b154ffe6c808c080260f000b6c8006,
  0x80920c00a208008c301612080cc8f05a803d009f2b8002608047fb00627480160800fb306423080200bd11000704c8570000e0800199023a1c804c024d2c00241c0c8c00e0566d04000434cc74001aadbaf80060a07468000a8d2c64001208093c700b460800208010032e389480d20809faf00d22880e80801d21005da882a808000f1080026b04c85900060800abd1e95cc804c48983401b2080052718eb90825c08116290001f881c4a5da30001c0800257008dd8805c026f600010080149f0120c0802c0800b290023688078088ef61000088800a03af8c00da08298610005b080840a352800282da248001e0821277000084803cc3f624007e082e69100070881c208006fdb66304800229ff20000a25701c001408049df000fc4803c63107c004e488e1001440800d13013558808202903402ae1d4458016802fc38005e,
  0x8019c7007be4807e30b850004e0eb764004e0800223483f7880680801e95036a48801c03a650002608018e500094c803a0801247003a5080180800a3100b6a0803c2950f8001a08023f3008b3c801e09dd953000008802e0800e95025af48018080062f10dc34802c085b867000094802801cd94002411ca3c00060801b3b001170801808006c5008d0080aa08038710007c48052176f88002a04ac64004e081a99f000168808a286a64001a08072170002b080968e639c0082a2fde00044080042524f05880428b3ccc01440b168c03fc0818eb700023c811808012c10114848024061bb4000c0465b4002a080b659000b70805c083d62500005880e2080006d02619c82f6185638003c06aa50002810f5000020080119b007940800a0b276400129ab318006808068c500023880a6080f0790003cc807e6258f00026051fc4004e08002570070a88012,
  0x3c9ec000a080062b0075a880020829f110003648006080261500786880366ed9ec00700800301499074803008041330008048008080037104f4d4801c1559ac00ce08043e701e95880ae0c86ec01ba6a8678000c080033b005ee0804808031db08355080bc08025430048e88078080028102ebe880fa0b925c03780800d8b003b4c82d80237ec000c0807a1100026c801c089a4770000cc803c080006b08002690aaf35000e2c9e90001208009fd00a744803c08004ff2b94cc802204d13000060569dc000e04b99800c6080015b080044900c0d50118080905300194480a8080082300a5b4803e0802f090030a0801208f59a5000014803c038c5c001e0801cc9008138807c2667f0002c01e50800be1ed17c00020bb918001602a23400e6065380000c046e6801d40d394000e42ebf5800220800283042264851e0809851009ab8802408063eb0122f0805e08005150260dc8054,
  0x608b20002c0323f8006a04314c00920806b75004e10811208000df08001fd03315d002008006bb003b2480f4080a2b300450c8050266edc0094689d3c00441db1a4013608007cf024b5882f008796800662229f401780801b31000d5c800c08011d1017a9c80120801a2f02cb50801208130c1001b84800208002694842e884262347c400240800823003c4c8028a7d084001404912c000408183110007d481883f88f400cc0810823003d24801e08004d52b3850802859a900001e082f74002408003d1060564801242b2f800301290a8006e08171f5000d34800c082e19b000164800c10f0640042080019901ede880b215407401140d43ac00d208002f90147d88024044f7000b6ca8c8c01185efd6401f234b93004a40803481003e28801a08391d300016c800a080185514af60800e08004e1403b448006080a129000808804237dfd4003c,
  0x80074b0026f880309c52e80018840898004c09a56001bc0800b7b00cf188008080055759d5388150020ca8011254cef4018e080026b077df8810c0800053080032b036ea1029008026cb000680811e0fb2d4001802211c004e01e76800120fd854002c0804f6300031c80d8080683900337c801e080107b4fa6f0802808083d700a140808461dcb80008c5b6d8000c22c0d0008208006d9011fdc801a09f4b80028111ca8001a1ef6bc003608009fdada218802a02e9dc01365387e800c6081be9900036c80560800665010430872a2ae334009808d9a75000014801608049030014408012c778740002080035b03a7a8801c04bd200002024bec017a096c23d0000288036080044f0757848088080f595000ce4807808004a90e121c800808012c1006a6c807c020fdc005603d198006605dd54003a0813153002dd88060080015b036d988054,
  0x2697400060800d1300eab0802a3db11c001c082aaed000384806c085f6530000fc804808004d502268c809e080485901f120800c05b74800460704f4008c0391fc00540804633000d2480463042f0004e080595703093c803002e7ac0044a4b39c001009f600f00000c802c17fc5c005a3a04c000280837ce10001b080f0313830013aa6579403d25309f8019e7e6d04018c087a69900008c80222cfee0002408001f30630d8802a03894c000c2b6df4000608038e1004560802c080205f001268809408078350007e08146080d8fb00505c800a024c000006276d14008c0d996c0042080082300f898801c03f120009c0bea88008a0818c01000edc800808001a301246c800a377670000808029050c3f20808e7da924004e10eaf800540204c000240805deb000408805c08037030053c0805808034af00435080a4,
  0x22cfd40006c72498000e07afb4001608008332b11f0802a080011b03723c8084387aa400140801d950018dc800a0314280018080c0110005588042080245f030774800e0800ce5002068803c69b330000a760194009217add8001e0eeb7c001ed5e560005e37284c005c06262400cc12d40c001c01f704001e0800aa90035a08032080636d014d94806a189e28001802c568001a782e3c002e0800c831194a882ae0800b8916b50c8234d24dcc009072afb4002a074db000041926780006080017b2f100c80780800067080019908a535018808009ad009824803408006c5029a0c84d6027758001c029310002049ce7000a2080073702776c807c0c81240024083b89700015c8060080429d0083048036b9346000120f2e140006080028300d4108024080026519c6f880240800043073aa08012080061125113c80b0,
  0x8037f7000e98804e0a256c000410fbcc001e08001e7060df8803c08000e908005bf020ac1001a16196c000c08991400ba08010fd01fd00805e0800107017a6c80020683c0001e0800b1100218c807c4ec39c0020080026b17a1c4802a08003736633388006d39754001e01e2b0007c0c2c5800f23773e401ae08024a10029e8813a080f01700038c807006903c02dc253b9c00321000049305a6880100800e7d006a9880480800503b255e88018064338001e0f7bcc00560881715000140801e096981d00001480180800bcb33d3fc8078081a5690000d48024080008936ea3480400801dd7000f0c80d2080452b000cd8806297d06c00100da7840002080aea700037080285d69c0005a041a3c0044080587b001cb480f40dc89c003225e59800b27cb1a400620802a550258b0808207af34034ab88d7800ac0800f950daa6084ac314a680082,
  0x151f30002a1a47ac004e01fd60000c08002934b162880240804dcf00c74083e4092f50b0000388006080138b02298480a052119c00623f8038020a0800251008b24801c0815d1b0001ec801e0802ce303636080182eeab0011608117ef0013c4822e08045bb00c1b8802e0800fad2ae40c80aa5bde88003a080035900f0e480062058a8002a0838e99000294805008006c50045ec804607825800120626dc005404155c00240800a75704844801e09c188b000018800c01d0100068157cc0014a08051df006ddc80b802c43c007e0800083096840803808017bf04a510806c56f9a8037c080102500e10080540495d802de08000c10dbb5c8006080b70d0001f0802e080052f003cb4802a0806bff01092080ce415c3c007807408c001810f10c0012080010d03a7008016080072700438c800607aef800d808007b53de97880740e3e90000a080f13d0005dc8002,
  0x1d9da800a80800095094ae88198080010f08001cf018a99023401a760001a080145900a6b4802408016eb00448c801e080ce470017d880121c95a4001032f2140038035a64006c03dc640048080067f0aa75c80e2038838000c02a6300006080aaef000dec800e0800a31001bb88016080095f39d64480443651f4002a5dc7c00096432ab4008208145b70005d080f00aa79002d008004d504539080626c0d8400101fbd440002080b91b0007a880122e263400be08c62d1000048807408009fd0017608024080d6e100020880723a2364008a16e26000840d5248004208bed4000c20f6540024081272100056c8070026994021c0908ac700003c80200800ffd0c1e4c8060080099b032554818a08016390010c8803c152790006c24c4f8003603e28c00300803d9d00225c8026080dcdf002120801e749a640096403c8800b4,
  0x800d81022e1c805a08002572b459080640803f91035aa8801a080dd350018f4804e0800f4f005228801008cf871000018803208013ff032bc4800a08558fb000240803804d0b00012060e5c00ee0805b01004dd081b813a560001e08005db39a45480300800d79037774807e08001bb5ceb388466566c4c004e080006d0b0460806808008cb0885b08010082ba8100015080540806e7700088880060806da500abe480180806a7500072c80500800b513a26ac8010080473900824480060806ac1000cc0808a08886c021e0802ba9000770806c01cb08017a454ebc005a29e870001c08005db0143b8802a065d9c00720800377034b00806e080368f0065b4800a02ac3000080800d010aee0080460dca340008872b84000c440c6c004c080563901eedc805a080044305340080a204563c0044080427d0027a4801008008830028bc801a0800161080052f00bea1000a0800665008e448086080bd1d0005c081c80800c2544ea308214,
  0x8794b100004080e20801d530012b4833e01c400000c080686300ae3880820800f25002ae48018080035906a0d4801e762048002608047290016dc8058080003b03e5bc8068cee66c0022080035b00745881bc08000df01e75081dc0cde5800040800c89221850803808003a9065740802492940800a02186e8006c081208b000120804808003b3075e10804a0809caf00950c802a220678005e828f240014080083325b184801c43f11c002004bb4400a808103ed00079c80300800f29010144800c08b546300001c803404f7dc0056080e9ef000d70803c08020ed008c7881cc080087106b76086300ad040008c1e1648008a081fce7000134808408000d301d03c802806caa40024080160705beb4800e5a8fa8002418d5d000360fc6dc001803c5740034082aa6f00030c80542d8964002c085023900010c803c080db17002dac804865910400160adcb8001a,
  0x1a67c0044080f2ef0009ec803a0800e350068d0814a08000d309537c8014080293f0019fc80240634c4008808028ed03357c80500800eed007c4c811205830801c8080078b1271b88068294f6800180800a75004aa88036080697100032c80100296dc004a08057e5007e88800a0accd40056086f2330001d880b4222dc0040c0b503800960800a8500546c800e355ea0000c0801d230011a880041448400012048e9400300835da300021c801208306cb0001f8802a080995300cd14801408008059b2d3c8036080094d002390828e080035f08004a90146b5006008107690003c48022375d50003e0803a2b0006f4803c0800269080032b03efe503a208ed780040081dcab000dc8809c19a820004808085fd000f90800c0800269008718801208064390218ac805a08002590074a080387b9d30003c080eac7002518802e0aa6c4004e080007f08000a70270c100660462cc0032150890001c10000a30caf68808c,
  0x801ecb0021248014083c19d00019c80060306b000520a7664014c0806b8700ad54823e035f28019a0cebdc015a08115270001b08026053ef4003c0c771a5000004801608000e50cee20801219077c000204dd88001808021c7039428804209bee400040801511021bdc8042083efbd000108801a08007c30751ac811a080006d52561081fc150e280170cea44800820326ac002a08001d3019aa0803e080091d3f51a48028080024b5c5c5c82600b77640118080002f11ebe480120808927000480804808031f7096ff08138687d8000da040aec006405bb6c005a3000003d9aad08008021640003674510c005a4c102000107cfe00001e317454000c0804ce702baac80080803379002c44801e08181430025a0802208089b900243c80141987fc019c0816a6b0000cc81980800dc7046df48140585f64013c43104c002c0800397093b448028,
  0x85066500007c80a208000e9080027701ac99003008000f108004fd013c5900a2112204005202d1b00020080035f0338908028080260500be208086ca9c6c003c08055630055c48078cc014c00460803d7b00e0a0837208007f7230ab4813861b54c001e0222f0009e0803d190077248052811170003808dbc000100800c2f028f20804e080014b557ba4802005009c000a063570005a080202d0008c4805023ac4c003c2ab65c002808005170c16d48044088e1b300009480341312a400440264dc004e08000e508000f102c601003408017330820f88002028c2400900801b4f00630480521cf6b003ce058f7c003008053b900d72c800c0800287008c6c801c081bc3b001044802403d86c0002080cf9d0001b8803a1dfb2c0002080e323001f40802a03ef0c001204599800288cf6b80068080123100425880100c541800020800de700182c806003908c0010,
  0x80630d00039080240800a1f01fc9880c20bd2ec0144080080f003bd4872c080b4430078bc809c11371c005e080001f2963d0801e088ca4001808008cb004c5c801a09af70002e46592400020521b00028081dcf30002a08006c4cf2c006070a6f4001408172490001b4800408643c00de084bd63000078800208004a300fddc800621a2b800540840d5f000590800c2b8b68004c080017b6c084080c6080084140866c800c034ecc003c08000a71641e4800207cca000100807d3900030080425d8b8c0006368df000620801ef7000bd4803694fe40029408007f7002498816660471c013847c1b4001e080079f0040e080a81644f0006c080118d004698802a07d7e401860803fd3007ff8804808029e30430688038080a8fd003478800c08000ef023000804808018131d98f0816e0d4a4c004606d488005c03c5f000820846a9f00012c8008,
  0x802333004154801209e930004e080429d001244800c0801115014e9c8066029b70044208001a308001a5016555008408009e342efc48008c84e9c009c05771c001e0802d1d000ec0800c887ae8000a0800bb77946f4800208007510241f08060980a500036085082d0000348016042258004e08027a7004f5c80020804f7502d838806008000e508001e70e3469008e0aaa5400c808015d71d57bc800a3ff768000c08000896c4c80804a496f940010080787900084c84708aeef40012500db8002e080085300ad94803008013490e4d44802a0800e1701d74884ce026bbc00c603b07000420828b0d0006fc800c144f240048582594001a0b17d0005a088f98d00002c802a099c2800580b0b68002008005c99bba18801815f20800300673a80024114ee0001801a350001c0824139000078800e0808ee70009d48022080e219000198800e47b8c40016,
  0x800cb50f284c82ca0807b8b0025a0803406f94800420800167080017f03d20d0086084dcd70000388036c95314000616c2b0003a081c049000e7c8026082a9eb00073080160800f17001a34802008005510035ec8004084fbc10000e4802a0801a1700e17880440a0220000c0800e75012cc880660473bc00ee080018d014be0800c0801f9909115880d4029a2000a00801e2b03b5e0805a025ee401461eb860005a080cd25002b84808e0826f6500015083c608040a3000ccc82900802b990006d4801e0ac40800361b16cc00224d878800500805639000ff8801c080180700762080181cdd3000080893a510000208030080007f0800089037dc10018083b30f00025080540804b59002a688016080161b0594fc809e0847f2f000080802a0800a311ab60c808405306c000a080207d0efd908030080181d000c308012080da3f0010d480ba08000830263e880d82a604801620801517000f8481501d453401260852d170001388062,
  0x80018d1c55fc80407435a4004edd04a800f2082a13f00007c8082080c775000120800653003400aa080004908000df147081003408008e10975a88020085f8800040800bc3032a3080242830c8008c0800a63005e90802808007ed0067e0802ccf0dd8000c2b499000220442bc0056080040900eec080220802b3f00108c8008cd5cd400060ad6e0007e08ecb4001e080009555919880461acbbc0374,
]

theorem S0 : RSFrame.seg 52999594000000 52999594998134 0x410400000110500155040114111050415411055410104545441451551454410405155051555445410414510050440414450551414151550515411515554401415551154454555555451455551415515555545451545454550455555455455555555555405555555454555555555551155555555555455554551455555555554555555555455555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999593991808 0x0 D0 7521 = true := by decide +kernel

theorem F : RSFrame.finOK 52999594000000 52999595000000 52999594998134 0x410400000110500155040114111050415411055410104545441451551454410405155051555445410414510050440414450551414151550515411515554401415551154454555555451455551415515555545451545454550455555455455555555555405555555454555555555551155555555555455554551455555555554555555555455555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999594 * 1000000 ≤ n → n < 52999595 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999594000000 52999593991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999594 <= b) (hhi : b < 52999595) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999594 52999595 RSData.cov b hb hlo hhi
