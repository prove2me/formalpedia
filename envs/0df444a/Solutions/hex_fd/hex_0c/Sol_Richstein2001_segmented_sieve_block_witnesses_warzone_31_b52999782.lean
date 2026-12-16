-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999782
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:24.319486+00:00
-- url     : https://prove2.me/submissions/4e699cb6-8cf6-4bcc-b336-a7a7ecc90372

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999782. Every even n in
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
  0x687c40000a08003a94eb76c8024080001f0e0c7c80300908c4000e2309a800581028b80002080052901334c8010080b2690043748018080762101506c801e0cef8800601a6c28001e4f157400500801a3f02e99c8048081546d00170c800a08066c50006188002cbcd4c000a2c64300048080002b06abc0806808015911d7230805a0874ef30001b4802e080010148bb208924080e9d7000408801208013190078fc801210001c10129308020080062b003cd0801c083677f000348801e648e94002a0804dc9002388803c033c90001a08039b303806c8018081846f00190c8006080007f01f12080180804a4501481080105ab9d0002402bc68000e02a53c002a080013708004bd0200a9002808000a70605b8803002a2580074080748d00e1408060080009708002bd04b281005e662f1c001408285a70004fc803cc049040018083ea8b00004c800a103e600020862d60001c1787881638,
  0x3a73ac012202de380078080023b021f98805247da140048034464004a0800c2532bd80809c0801b6b03845883a80bc8b800460800ffd006144800c068004000c080227300dc2c80060257100008080377f00142080360e62cc01ce08005b3053fa88348063e3800280800e870135a88042080d53100012c805c0800125c524cc805a0838281000718802808133c3001488803251268c001c080051102b6ec80200932fc0028080c3950027b48084d5189c006c080090500465c80a20822963000a08804e12d9d4005a0854d8d0000488030080481d029568801808163750002888030080111552dfb88002080ebb70001b48004080023300b85c80842b9ecc002c0a352c00a8080595700163c801008006d30a851c80661200c0019a03c76c01b6046660004003f060055a0805fc50176cc802e091ef000ae0f96e400120cc330002608bb740042,
  0x8000df02652080aea47d140014085cbff000094802408012bf005f14801c94f5e4006e03a24000280808209001e30800665c9f400180811f050007a4807a08028bb0b2840815c080a7fb000c88800408001b7085380803008001750943e080084b263000ea0804db10004fc800a081056b002bc8800c08000e9080010d1519b1007208003590339cc80142afe9c002435bf84001c0801fe1001104805a0800907adcc108012081d8550000b480360ed3c0001e09c744100000c811c0801aff02dae48028132ffc03c0035064000602271000e61ae37c0022080024b08004a900e8e1006e02fd4c002e0800d21127338828e0801d630008dc8014085615f000034810608013ff0dcc08802c08002d708009050058010088025530002605230c00c001edfc0022080c4d3000720805601a48c003408316f100006c80122ba4a8000e0802b69003d94800608079f3002a80804e04d6e40022085e3730000608012,
  0x8032630009b8802e080013918422480301c356c00020802d71004d6880640813ef1001bc0800e08001cf00b4d4800419d1fc00240d68fc001e0801fbb00d068801a0801079003cbc800a080030100f03080363d64ac012c08002a5b344a482ee57a830006e08006170dd8e48072080014b09ac10807e081a6ff0006c4808e0800a570016f881086da3b8001a11efcc00340a9794003884823c0024080031303550480a00ef81400ba0825ad1000b40819208007eb0260f480a20820ed90000a8800e0816541000fa4802e0802345046c20804402ea7800100864a8001a08015b500c334803c608c44001c0802c39001cbc80141fff64008203c3d8000208018eb02f0a4807e0802f570634e8801e020b340096080007f0544c0801208371210004648018538eac00600804d950031fc803ccb5c2400607f1284006a080214f0b14e0819a036fec05d6080032b082f408010,
  0x8006bb007ab884020413ac0002080039713a8a080fc11b11801fc1deef00026d76414000a23ebf0002c0808207004e28800a08009eb001d34801a1a7bb0003a01fd94006e080026913906081ba0800b512c595c805a08100e10023288048080014b455c288026084aff50001cc805e08038570340e08006083df2500003c800c0800a7b1238dc80080803e0f009164804e206b30009c1ee55800125c9bc402820802a01000bb0857471c208002008004550201b8801e67a33c00340802e070524c4804a08006f769d0308028080050900dbc08018080264b001830804e0320640014250db4003a4bf01800180843c8b0000d880420800fa30209ac8014086c8400f404d3c4002608001a504959881bc08058c100197082b288f83400222a42a8005a03345c004808026dd07254c80620999e0000608026ef01450480361375d8006a1d46540086,
  0x80addb002564802e53c640000208026f503b4ec806608002091498f080221061dc000c053ebc00500800fa102353c800c023084049803c1e40060082a3ad00005c800408001d3016584800c706c14000c080008308001b1033565000208105f50001108042080514700071c801808000df017234802e0801541045ba08050080064701ec808018083a07b0000b0800a08035330063b48012d9fb18012c080011508002a50216c103862c4b0c0010081406f00012c80300800d2100147c806e0800fad0216b8816c03438002000e708001500805a0d01b3a08028080136718ed90801e08003d10a5dd4805a08007eb0023a0802008032f30312a080101641c0002c081191b0021b880160802861083c1c8008085b2350002cc801c08011a704ecb4803e0242d8018c0860d13000260802e0800cbb5cd1448086b21c08004608072e3000e1c802a1c3608001408008bd49a6b080041d8578009c080658f000c3080fe08005150a06b48046,
  0x1ef70001c0eeae800324cd7f40036050af800247d852000400802681000c6080b03a9940001603ccfc002003b94400dc03fe340006039b70001e431e4400180a4be4900000c806872c5e4007812a4140024064c040028080ce9900705c846a08008dd012e3881500802a5f075ff881a2080037300ba6c803e05d1d8003411c2b000780803571049ec08030cc5a60000808007c3002c908004080076d0376c880c608e56c00140800c83038f54800a12408000aa080c433003b24809002c714004e03b410002e080315d0103bc80020612b00022080083f009fe480b407299c018e08008a501d69881360745440014080085100601480780812ce500022c802801d0dc00a21e93f0004e08037750025ec809c2cea9401d60829baf00007081b41b4a2800ba1dfd6c00e6910c580036,
  0x26e90002808124970006608044080016f080028d011c39005e08002570740c4802408043cf00e0c4806e01f38801ce081356100013c80060a44f67000010802842a380000c04fc6800c617630400240802d650009e4812234f390001804c06000e208032f900a0d4800603f750014a0dee0400180801237032cc482ae2a643000721548040054c45a64000a08002dd07d4f0806008027c5002f108024082bfa9000258802609466c0048075904000a0434b800300800cfb0272e8809808012df0fcc388058080084100f04880060c215400f6083cda50001e0805c2698b8003a080063d00b874802ab35aa0004808013870030f0801a08000df0e257c802808000a704af4c8030080fe030007a4800e2f8ab0004608004cf0035dc812259b48000be0801433000d8c808071224400840809df100b96c80104aff6400c20ae641b00000882e008106c90012188194,
  0x8005cb8ec5ec8012083652f0000f8804601c164012201c7980016d3818c005a068da8001808001f3270a98802c080166900dbe080b8080050901cb9080de081312900066c8068d668bc003405ee0c00e03c4f04003c080775f01a65484a20800017186000803c0800595037488803c080060d01b7b0800e080018504f2ac804208536270000508048081f54100016080e4080006508005570398c90034080b07d00045082240815f67000118801e991984001608013f90021008080065e000028080025711b2f0805c1036b800fc54a7000022340c14002a083ef5700025880309d3a88003608071050143dc800602787000600806fe9000210805401b7f801fa0f749c000408012af3d67dc81b2080010700fc68807637bb94004e020f4000900800ed146fce0806e775cfc021a212cd0012252e69400a8131c3c0022871f38003e08055ed0321ec80c6,
  0xf302c00100800e1d0c70ec80360800ce309b5388044080002f5390f08076082b9630000b480540801bd1001a1c80060810639000e10803e07241c004203955000fa08011270c054c807213ad18000208003776d3264803c080d6c30001648030507994006c27e3a401ba0ac83002f0304e100012080fc9b00127c801e8e8530003a2029d4000e059720011819d8b0015c31aa480188080088301c9b880180824b6f000bf8802a090329700001480280816b400260689c8002a025724000a080035b008160801e080152b019794801e08005e7051e288026080eef1000d5480b40805567000674802802223c036c0803a3101676481160d7ce0008e993a8c003824f98c0052080a1a5002a90809c0a83d800143528b0002402126802ce0800ad9743b44802008002f900f404803a0890c4d0000488032080260f000c8c80587c6cbc0014,
  0x5d99300038080098578a660801008004a9011f4080600ead8000ea0807e41001b248062c93ce804ce0807b1701933c82b80655b400600800fd9003884807c080047f0150248024084d90f00009c803208000f10122d8802808000b302911880061e954c003608004b10edf90801e0818181001c748072087f80b000090801408005810257088090082cfe30001888012ba868c0046080001d080002529c689000c080033b028f80803c2115480012080013d08003fd03a7dd003e63cc68007819a728001e0816a1b00167c80c60803e87004c9080b8080052f29ab4080cc0801b3700b7d881b2080069dcce18c80ac0680940006080013905f820808401da48003e08363230000ac804e08005cb254bc0807e0800d69199aa480040819cd3001d04806608001c1080038f0164d100182c10c0002c0855525000128803a0b9334000c080428300089486b60853c1500023080120587540048164f54009a08000470747d880060809bcb003444802c,
  0x8008bf8e01ac802001de9c0028080039701e9cc802a084948007208009350201cc8024083a5a9000054806c0808a7700267c80149b5184001006d134002c54c40400160807c49000498803c08033fd000600802608053ef00c95c80e2032430003c03ed4800420805b3d00a32c806c86901c00b033095c00ea0cb70801320803e8100365c802208013ff00a440802a08009d9a9260c8092031ee8003649be14000a08006fd006a9880180816fa5000c4880488248f8000c08010af031890800c0827121000b28801e0806a91015804801e3b30a0019e10340400d208009c7003000816e080150b01949481be063c680066a3e664002804ca34007a080f18d000308804c080014bb44b00800e0801e170456ac804608026ad0cbdd8801e080592100096c80680c7ce4002a57dd48005a0800b150157ac80707eb24400f01c17e400500c7ffc000a,
  0x6fca70004008004551051b08018080008908000b301f9e100fc080017508003a10384790018350b68004208029e9006f54807872c84c0102080eadf000300802411dee8001408053e90008f080b408007db00b408801204fb7c00102ad404000602fe3803780d4778000c080009706bf1086fc08091db000c18800208018a708245c8018088e0070000bc806608063b3000c0880040801d0901191080628c5b14000a87ec58002a5fb0d40036082a3470007c8801a0f4a3c0030080373f001e04802a098fe83000010806008000b508006bb01dab1000408017d50067688014034660000a06b7e4000631ac4000080802e37014ef0805a0290fc00280800dd3002874807a2249f800dc01f68000f8082fb630000b08208129480009208029750037f480fa72f7f80032080011505d4fc806412ac74006269375800de08c7f403d808041770021f480640800bb90117cc800c,
  0x7b2580020069248000408002b301b330802a0e9304005a0643980012c34f8c0128344f0c00220800239076cb0800e09a43c001e0804ed70021f8802e30000038c3824800207d258001e0806efb01a23480120842b51000068802aa4c89c00120800a1f008ce0803c2f3eb800841307e000040803c110440b8804408009e304aa5080ca0801cf90eda14801a0800c9d05e628802a0515bc000c0cce1400a008043930005ac80324be2880012b6824c00423eff9000341399f800140848209000140800c080361101a128801009f241300001880661014cc001426041c00300f0b0c0060084878100039480a61f501800bc080c55f007c908246080a88f0002bc8456080254f00b9c880780802ccb00a898800c0c4b10006c0800745038c98803408071c300759080ba036174000e48cfa00070439bc000140bf1c80024,
  0x8001fd009f2480020802fdb001348806c1c3d60003c0815f350013888274100002b975e408374c49058004e081cc790002448048092dfd900002c80463dfe600030080193317bec0801e08046df0393b4800c08003f101bc84805c08cb47f00004c80240a0924006608e2e0023208006d9250b5480440800b2915ccd4802a0802d4300086080425178040018080064d008594800a08003fb130e18809006a218005608084f7000afc8028082fd4003c0800c2501446c800811e9c4002a08013d501696080b46a7d080060080011b02267880ea09730400e408017d502edd480d805d164013cab14c4004e12cdc8000203745c006a0800af12f79c0800208009ef1ad9648010080059f0038dc807203064800241821f0002a5eb384007a0800e210087f8806601cccc00540802831001ef4800a0800b47057d208002058bc40076054ff0046208183a90000b482fa,
  0x7dfc401aa0800fe900156080c83bb63000fa0800295239e44810a032a08004c08094b500087080200801763000df0803c080206501ffa8807608002f521e01c809012468c003c08029d70ad8ec8014080170f01693c806c081a1230005d4803a0800f53474b4080300800757002be080c80801f0f000d90800c0800c95003688801e42935c0070081d04d00024c8026080006d0f0b9082802d3cf002fc07cc880064182250001214accc00de090570004226a354001870214400c608331c3000810820427db18006662b9d40018ba19d4002c080b57900059c802a08488d1000140804e01b5cc0034127974000e04ea60001203ec6c004c8b68b4000202fda0001204a5cc0070089272300003c801410dccc001802a2a401b608022db00f698802a080042712167c80be030f18019e49ea74002a0806155000258801e,
  0xb08cec005a080031300a818803008001df0800493013759000c08000ad21a170800608002ab0bc0ac80a40801b6500083c801e02f5c0004208016bd003fac802208043270005b88024311af0000829c0e0000a080074b35d1a4809c080404300f63c80ec080023300c10c86227dc8c80048080061fbf9b08800805dbd80070020e38002008005cf002cc8808a274b8c001e08046f9001e88800a132bdc005c02b60400887cebc4000c0482ac000208008e103a3f0802401e75800460905c4002c01a794005a08000a31dde50801001c6b000540801f510023b881403218c800303071f800580800293054b2880120803feb001d7c801a08261e30005608040082860005608010a300316c8058057b94006c08468dd00021c801208005d501135880360ea774003c0814f15001d048024c656ac00060801a05018bd08018080f3410037208002080412101f66c83f4,
  0x1e76f800065589e40014080417b0081ec8030029a8c000409d5fc0026080033b00ccb088400803b0300df9080de08d8a40010aeecdc0054041a540006082451b0003c0806c3e94a8007808004b167963880420800de50058148006081ac95000168804408013eb02cf20800a8115fc0060080446f02013c80180804a570106d4803608030e500201080560854ef30001dc800c84515c0036026e40004208001bb00ae4c801201c67800460802beb059a8480a208001fd2d0ca88068dca458009a08050830174fc802089ecfc000a0822b8f0000f0802a08036b9001c4480140b914c0010068cac004209d6b00054886908009008075fb001e4886741872a0013612a0ec004240425000540f1998006208018e50034dc80100801d4b00c8ac800c2194a4006201aaf800180800eb710be78802408002f901d450802a0804c010018ec8040,
  0x800dab0018608012085896f000174802a080094d0f22388012060c6c000608e9053000018807e2e467c00e6023ff00138080adf5002e0083184b1850004c086d495000078800c08006f1201060801a03d4d400160378c0005a0807fcd0028148008080028700736c803c0247dc002401eea4004e08f8b3700002080161d3e140012080860900c810805a08011ab0014c4803c0cd674000608007513940c8805a0810d3f00026480060805917000cd880aa0802b4f0008ec801008003cb08004cd006415002a3b91f0006603006c00e00230a402285c635405aa080013d1e7da080264bc82c002e086f011000048801e0800425005acc806c38e644000c026e74000e08001c901d570803608015430022648016117408004e08ab6b900005480140450440088228654008c27a94c001e0800a9f0268d0802a02dbcc001813535c007602d2400084,
  0x1b85340318080062b0a157c80180810c87002254800608071ef002a588084115b80001c0854d7f0000788084107040001e080170f0063cc805a08005fb02b2908050080033d02c99081b65c6f0c000c08005b30d71c480100802875007824800e08001c1bd39b08094080016f08d2e880027e69c40082080118d009b40804208020c302336480900fa8e4001e1f81e000120ac8b4003e08006b99a99c0802e08007e117757c804208007db498660802608119e1000194802e5c329800360800c6100f3cc801e0802da9000b70804e27cc0c00cc0589a400380800137db8f6c80460809de70005a0813e0809665000e1c803e08005f32d77d8800a0422ac0122080040f038590809a0822b110002048006080161330147080a8080003508001b10bfd01001e21d47c000e1396480034025ec00036342864000e080014b00e4288082071e74010a1359a00132081ba390006c4800a036cd80024,
  0x8007618830ec806608031c302c1d8801e0959d19000024807408001fd01a08c80220814aef00042080600807f7900e9a08060080004f080006b046861000e6a47ac00647a3d9c001e080040f00678080785ef17000382a2aa00012a166b400125cec480034b481300020080124701c63080a80a53a0006c1b7c1800121ddf7c001e4dff18002208003b3018c8480b4080222100410481642bea4c036002322400be080a0b7001218806008016e101c99880064d331c0072132648002c3ccb3000588d5f4000d2081e34000e08072fd0069808064080009710d3e8801a080058f5659b4803a08002814433d08084080148d178f6880123c0c24000c08cfdc00480800e210873e4802a0802e3708f118804408002f5024ce0808e0ba18c014003124c00540bbe64000c25691c019808001b18910448022083701b00033080a2103c5c002c,
  0x8022bd00bd60800e0801087001f3480122c15e0002e0800b572352cc803608f13f300001880021055bc002208008510135308036cb757c0060080006d09b61c8018084f6df00009c80060934c800840b6760002c13b128007208139f100269c839c137cb406960800e210a4e40802208024f501644c80120809fa30021488008023b88005e08144c1000c9c800808000492204fc80040800f4f04992c801a7ce5c00016185e2c00200805d95001a5c805e01b768008c0800c07031a008016080358d02bb248018080860f015984801404acfc003c08027d10010ac805e0411a8003e0806e0301d77c8016080410b0109e0804e080046313d5bc800e08064090021088004080bea90049e0802a18f27c000e08106af002e10804008013d501b4b0800611a8c4013208066950025808422332ec4026808054c502915480120800ec30032888062042464003c08006df00251c807047901c006c,
  0x80f7bb003b88801208033ad002d5480921aee700022081666900176480320802c690019588070080221b00bec88036080024100ac748006100002f2ee0f0800201d4c400240f437c006a0801ea100489082660277b405fe0809bb100022880e404f1a0000c080003d08008db043639001e0800611094d1c800c01cfa4003806618400120800199087a6080060d182400180f844c0024081ca0b0000c480b85f32740042080085f007098801e098f7c001824eebc003e0800407057940800c0f8528003c08003971a8eb0802a8fecdc001008002ef03a32c8008080040f166c1c804601f560003808005f30b71f0803a03309c0048080ed1f003dbc80180800125080017b07548d408c4f006c005e0bed28024e2e9684000c0805eb7000fbc801808104ed004bec808490f16405320801d750b6aa8808004be48002a0806a8700060480de0b4e5d50000088006080148d005234808e,
  0x31fec05960957680166080512300ff84807a080ca4b0020a88058080124703886880060390cc001a08108eb002008803003c968007c08013192963d08026080098f002d8c801208a6a0002808000b303aef0800e0fdfe4000c0803fbf00344c809608009a90911f08058a40a0000240842589000048800c080057706bb20805caede38001c51ddd0005a1c8504000c08015910206c4800c01d9040012080077901ab68801a080049300430c808e08000e5346ea8800802054800be23780400068a3b40000671424c009e080299b0009588006080cfa900052c805803e3f4005c04a58400100803ec3000a14810408003050420f4873c080fd9700057c808c04fad4002a080760f00b25880120800d2b009a1c8052068fd0001e080024b1e9bf480500800bcf0137bc800401b9fc005a081c225000e5880840805117001770802a084354000808049e7000e74800a,
  0x150dc800e00b6348000c0801e7102f9e0801e0803401000604801c5d1a0400360800089b85fc08062082664500017c811aad85c8001c0802dc5062070808c69f1b8017e08001c1080052f00cec50032080d355000698806a08004ff002d6c80840c54cc003e0a48400204080835100335880ccccefe00070aa2a40007408001c91ec878803a1faab4001821d53c0024063a440078080a283002cf4800c2c220c00aa5a9a1002be0801feb01c2d4815014406400100e55b4006094389c01407c432c00b81f592400080801625000a54802408043bd0006c4800c075b5c0028080f35b002c4c80188ed0c4003c0801e250009848054307d4c00ae0921aed0000488012080002906ad4c8030080763d009594802a36b0a00026080112710628c8022106dd0004408a26190000288054048160013e3db1f40066080021d0b75c8806a,
  0x23d4e00018163a70000601dbbc003808004255176c480040d380c00428df0180008c1f528005e8774c401500800a970092dc802a080038b01579880020806f17000734807008000a31dedac80620805689031cc0808e3f13ec001a033770001e098d591000014808a14ca2000a0080006b08002950eefe100f208006cd016ef4801e0800c5b250940811a1cea0c007008003d700548481520c9b680166080015d0800727010b6d02e20800f7f484db880c0080017fad446880145d0070000c08018c1006688804608000ad5d13a4801e03fa50003c0805a7700c9a8802aa2ccfc00c21057600006083952f0001c4801c227d6c007a080013904aff880241da920006408af7d700007880443a48d000fc54e048005e4d811c005a053028004a08491d500005c8024087dbe100007480120806c2901cf88801e0cb7d4002a1114e800f00800ed50221988280,
  0x80036d08004b1004b7900361f515c0006d4c6a0009608001eb012c3c80660804aef033ac880082c567800580801d09002cb8804a05534c005a2c0020001202623c000403e1240024030b4c00023b8e5800e21fbd2c0024100000dc783fcc0360bc0d00114080a8970012a880420800d4f004f748372080022d080035f0245a10486080bfcf00012c803c5134d4001e08001851e01e0802687a6ac001e081868003608006fb110794806c12c2e4000a062340000e080f9b900505c8022080044301dd60801a0801a4d00367c8018029d14000c456f8c000c0800737008b1c8010080102b17838c801a45f56800d60970a9b00000c805c080090511095480fa08031b1002ee08012080080503e07c8002080074f00570880d21fa6e4019289359000de0805345000dc484d20b4b7002720801afb002b04801e01bf70000677d9a400160803d0d01b888800c,
  0x81052f000194800a08078ad00b760800e01b12400400800d6907b114800c08001990add6c804e080a5970009f08032030d0c000c2cf93c002808008ef17ddbc80123500a000140806227006d18802e281fdc00140800e710426a4802a080353b0037a0810e087c93f00006481ce8affb801d4080094f0a2d00831e081ac3300019481aad28fb000220809f770013a4801808010392e427480320800c3100861880460809b8d003b64800c084234001e08002a506b6b8803c0750c00030080401b05c2e080f0080078b02cd0080807dc800002249620c00060800f3108f61080080804f1901d0e0800408029870238c88050ca9808001c2790c0013a08461170000348100ca902c00800546f406d20800aa9009b18803c080076d0046d0800a72bcc400300a6c8c00200338a4004e3d1a20009635cb4c00060ad3d67000008804608049d300942c802a07bc780078,
  0x4f4b800189589f8000c0800ffd001290806e5e7ddc000408032cb01dea4800e080153d00a150801c6d2888008a0a5cfc00500861a450001348106155838001408011ab0a7ad0800cc70078009c029b0000160800f4d0060548012080a91b000bd08014119368000c415e100052080269b004d64802a12dae801860c99240162080307d0708d880e0082aa81000698809608055a9001c1c812a0800a7f04aad882c608009891d95ac804815f50c001202dcf800b229c4cc00200800b03033ff4803c0bc5ac003405d90c010a0802c39000bf0800408016d901be88807809df680030059628007a086a105000094805a2c3dd0000c04dac800461fce3c0032063cc800b20b3184002602447800d6080021d127fd481500800745031bb482a0213024001a08005cf364e8880d808006c5acddf880300800329019a68802a,
  0x21ac80050080eec9005f6880580802597001848801a080328d00048480705d906c00480f126c0014a3588c006c08080ab00058c802a08049e1007fa0803a08005fbdc0c4480c2080b281006c2880880462a8011a08128a1001a9480420800071080043f0aa521006808043f900367080d002ffd00014523d48038e0b75ac01f2087e280038080b5ab00065880466851c4003c0808a5b00027c80080859040030bacd040040080f94f0031448062204ca00060080080504c3a0802a8d96f400183ceabc0006047b30000c5f15a800840800de7004c308028c23820005a080036d007bcc803c0805a8500fad4805402535c015808043a50233e48078080012501706c80240800e17250e4c805e08000ad08002d7015e59000c02e830005623dfd4003408003290822b4805a080970f00c1f88278080834d0003588474aa3c90001008005cf44d450803c18c2e80030,
  0x8049030032888030080006b0552a88020bc5ac80010082cd29000408800e08001cf14bc04801c08006cd009024800809046c0028027b4c00560b9c1802e20814c45000fc481240812faf00063c8026094e20002a96eaac0004080564b009b3480661832880054489ff0002c0829cf3000a8880a60800a6700c99c80ea7204080338055658005a0292e4000c0800bfb9020bc805e97a4600002116bc4002808005150ab324800c028b8400624d2ab0001c0302e80024080206300105080360801ec5000da480021ee740005e599a3c01280803b9b03cb2c807c04ba74004208004eb59b1b881b2100024b02e63c81ae091db8006201b19c002808ff283000024801a0803a87000590808808017092be7e0808c0803b2100488882ce09d995900000c81d6151640001c1e1d880008080082330e4e880065ba1dc002ed334700054,
  0x803091000750809208042cb005474805a08018b3003728803c051220003417ad08002008191ad0001d8811802779803ec08000a7060f10809a08003f5306dec816a08014d50fff38805e0809f730005ac802a080013708004a9034e19002c0518800006100001d436264805e67fe1800366414cc00060801c8b0a1dc080420842ce90001a480202c14b4000c03a3dc00c603435800163ef31c007408000492d1c0c80a20d8f80001c0800f4700250880c610ba1400d4080100f00a15484c6083d8eb000048802a02de9400420775b0002c054ba800240f785000160ae4a40078083537d000204830e072458006c080063d081e0080060800a9f00598c80b8089c877000054802a034410001a080044904bdac802a0803581052808800c09027bb000010809613477c006c42b00c008e080177704e510800625bcb400080887d99000034801602f2380048,
  0x8cd26b000060800c080031d08f598806e08001f7561134809a0836e7b00019881b8084b05300009881360801ead0008f480308bbe94001a0808189001da880720afdcc002e0d636801be0801253000efc80360804ee90007a0808208023ad00345c801a08009ebdafc98802e528e4c0032039a58007c4c39b001620800b6f4f8b1c81b00cbd54006e080010f2a0ad080300801a3f1470b0804202f68c00100800161049854806201b3f8009002c428002808015bb045798802057108800061f13b4000c01b14c004c037914007a05cb48001c2356b002ee0932a3900000c800e18b8180186080467b002fd481d412346400460800af3005e38802ac49914007a080157d007db0800408010fd0202c8800e080c46f007b7481480285b40018085d655000174804e080ec2100063080500d513000120349cc001687d56001142f62980024,
  0x8002810060cc81341376cc0004041f7c0044c23f6c000c0b6524001c40f3bc0072083a9af00004880c60800abd0251dc821c080224b00de9c816411f3ec008802f994000608073e7011490800e03563c00120800d79006d3080b208021a100738c806c0803fbf0005f480ba258ba0017008893f9000080814a0d5d1c00b20778f8000e080217312c254806001d0ec007c26eac400680801159026c5480180806209006ee4804c0eb6440018200000b3a1cdc80260802d650226a0819824697002080827d370002a080740800cb9046e68800a03ff6c004208011631a9fa080aa08010a510c2148028080110507074c802a310c9801a0080b7ef000aa8822208034d302df34802e4c579800140809467001d60804608000b3c31f2c80620968af1000010802408040df04a1888046082780f0007ec800861634c000c080d6030016ac80040803775000f0c8018187dac007e,
  0x26e24010008005a7089b14801408009a9002adc80c6080021d1f7bc08166108ccc0116150e480034077a600020da8de00012080074f0278bc80300813e9100173c80540510d400ca0801d690b86e0801408024cd0009f880c6dcc0540168091904004804498c02b808010913e34748036906a90001c080059303e5388030162a3800141dcd100034b7b898001207aea4001202f400003c0800125080030501aad9012c0800e270239d0800eb01dfc001608000590800407049cf9004e080974900bebc80a2080a1e3003cd8807408095210037a083f008018ad0009408016083391f00021c8098d0df84001608012c13709f8802408006bb005910804808010790241e0800c08003a101a1788008d62c08004c08008ef0377a0812e98317c007c080098f014c7c808010b8a402b20800d4f005a0880dc08013f310179080020806e77002354805e08001a5030c90805c076d18000a,
  0x8bd52000060834e4d0000b48012080b7d10001b0800e38e62400760800b8d00bce8800c083f4310003f0806608073210004bc809602509800180968cef000018800ed28a74020e086676d00003080c0080007f080011504899100200f3d70009c407e4800be04517400901dc2a4000805aab400a0080049304e78c8072082accd00019880620808b9300f3a48166080010700f61881e2ad111c01320ba370008408697e1000028800a01c76400147befbc00520c2b98000207306c004608146990002b8804a02acbc0072085314900010081c81ec470009c0d2d5800dc0810033000d8080780803f91001fb0804e1b210c00380801d950212ec80b862835c00260ce7e800400801981000948805408020e30008a0814a0805d6500921c82a00804d8d0005dc801e080dff10013b080e4081b937001d28800e080127900112480427fc7380022414f540038,
  0x237a4007c080052f0205ec801a0800f6740bb308034084f2c50000788026796b04002835a4a400a2080235102f508835c08000f131321080780805707000e6080941a914800323d5014001002364c00781a3e440012a9d0a0001e080050300375c807808718c000201c0d0000408009890ba76880183010c8000c0804045002820809008000c71afd0080560803a2b000404800409668d700000c800e080762d0002508016aaf79c00180804eb300561c8054d87fbc0024037d4c0006080025f063be88144045450000e47e4d4035e01be2800080801c190029c8803a0800e75004704800e3b2ee80028080008b08001eb0238f9000e3e3c54002808003d70b08bc80e6124190009a0806faf000c9c80c608031f70004b0800e080019124bcb4806aa293600194080b249000fb88366080416500086c80180801669000f9480180808207001604801208000b30800269045b790004,
  0x801a6b014718803208003cb005d94806a08150f70009f080fe083cfb300016c806c01cafc006c02f5840052038040005a1577dc00a2080a5df0023e880f80802f05022ee880ee08e59490000548302080006b032df88054444770005a08627ef00007c821a0807d770046c88014080003d080017b0634c1007008001fd2887e080020c97cc0054029bc4001608002bd01588880020807faf00b444801095ba04000213a060007c081afe90000d88024080652f004920802c0803aeb00f29882160375f400044ff1f400de12cdf80198080008b13bdf882c408002411d7ae08126080004f4102d480300800455009c9c800c11b56c004408030e5006ca48046082b2f70003188024968100008408065b90007f8802c714be0000608006df0722cc801e080062f376e2880660475ac000c080032b41d5ec80721756900052080127107047c814c02798c00a2536090015c0803c01000878816e,
  0x8006070210548050080061100ef6c800a08018fd016ec0800e6b8f04004808012cd0c375480120803923000830801213612c00a8080034700e5dc809608051a3004450804026c9d0000608012c100f6b480181ac33400380b303c003c0897d400660804aef01ac2080161cddb400060935617000018803e0800f95002f6c802acf22d80028080d02100013880304c4e38000c08080ff004050807a08116f500467c800408022e1041afc80382fa98c0060080150b001d748064024cfc0002080006d080022d1554590052d9b7a4006812436c00049f23f40014080008908000ad06cc95002408001a5014b3c805a045db8003c0ecc0000ba08013d5006ddc807608c6a6d000060806e021fec01b0080dea700084482c408329a500043c81e01e0b84001008019970840b48048080015b00b96480540800c890bfafc80061aba58000e0827a5700005c807608000671e23d0808408292e50001088030,
  0x48488001e0801ce1004a8c80ee2452e0024e08800db00010c80d05df3cc02d28d8a8000c008000a708001cd039b0100180325100024211e3800100828697000ca88014080361102ef40806c4e06b800043734a0000c12e77800320387dc005a08009591d6210802820000036c4020c00602fd3c0090080892700108c80141263ac00040801ff3044acc8006081ea6f000b88801a08001d317ac8c82bc538e3c0018044b5c022e8ee9c003a8081afed00039080f00803d8502d990800e08020ff001db4803a081bb0900168080120800e71001584805a080da7b0008b8802a3075b4002608000350698d880100801051006d98800e08531fd00016c8054080042700533c801208000251130008030080b165004be0800608000f10b386480100801ebb0d12a48098080a9fd0011ec80340362ac00321bc11800245e2c70002a0800329025d9c81600cf984001e08016d90074a087b6,
  0x800b93077c1c805a080080f00262880e6081114700266c826808001df14f604801e0801c190031b080a808005e7080091d0026a1001a0801ae30039f480900820d250000c481bc02dd1c012a064140003608071c3015b6480bccae574000c080a46300041c8004300e340006080002f08001b711f79100540813fb7003558801e083ff550000548018163734002408078fb0022a48006081a6b30000d8801208002a5024da48060ba1f74000257e4a0000c05f968001e08001e700ba44802a1f5868005e0803b8900f39c80740802159034f54803a41f2e000600806c97011e2081c408014212db1f8830c406dc000360807c81001fb4801281f370009c08036d1004a4881740800c910055f081263911b40076083ce590000d88006040cec000635d8400054225b58002ad7f7e40066080b0530004088066022cbc00c6910860001208003b90246e4801808021e90018b480240b5d4c0086,
  0x27a050003008000612b3590804e08003a101a10c802cc556cc006c080007fb8694c828c0800745b51a848014081d2970008e4809c557b6c00b40800eb74395bc83ca080066507f7d0806e08001390d4e0c808e08040310027d8800c08030cb00e7008060081ad43001bc08002080da5d00071c8124c408fc0032080980b004990800608009352b0ef48010080b2c7008cc4801e080082100f798800803fad8012a08000e508006b90232bd00682a0734000a4db320000876db700076b2050c003c145884001808008e100d80c802c0805b19017dbc80520774c001760803d9d00c49480045a1d3400aa92dc980126086ca9f00002c81c80800a6f018d6480b8057cb40006080775d001920802a082a6a10006cc80e005afd400220f8da800200804409050258801608108c1001224801e0819c250016e0809267232c001e080028d01484081fe0419a4004808018e5002d6480644fe2dc0018,
  0x5c577000ae0821acd00036c83d408055f3000404806001d104035418a7a4013e0adb180064080d40f0002a0805a0811fe30011f4800c2838cc0036d71198003c08013671795b0808a033a5c00260250d00046080022d04464c802a0802b13046cb08020095390000a77f97c00124ae7e80024c134100002080084161795c80364410400058096930003c080026b076848800808000890200f8800c1abcd000160237cc0096511bd800249aeb10001837242000902bc680003208099530048c4800a08046d30046388054080045506c1e0803c082b5ef0001c8807a2612bc02ce0803a5104600881ac0bea0000045819880104077090000a720a8c00aec3fa8000481ed6b000b4030c7801580317d800300ddca8002e0c87b40002088992d000028800c080016700e3008028,
  0x8851f3000030808609f14c0070379d1c00840811d6700027c8350121114005409738400d625f098002ab25cb400da1d92c0001608000e30a0f8c80a4159cf400120b3fa80028080031303d5a8802a08004ff00438c808003d4840016c51a38000608004b103663c807a0800565011f388012051d4c00280801e0b001dc4808c080dd9b000e74805e50313006f2046a24000c0803ab706b2848018080131900f9a4800c0b174c001e080095f0405b080c0027a90002e080146b0042b480920961f0003c08028ed012d58801c08d8967000060810a08003df1b55dc804608072f5000840802c08000c108001c902d7b90006306554005a08003fd080062f004b99003408005f3042cc0801e0800599004344801e080321700ebc8803211bda4002208006a1d69da08036080065b26a7ec801a05900000120802fd100a9e4803a0800f59032d48800c0873b73000030801202286c004e,
  0x48786c001e080006d08001cf190ed9002608006a3385e048010021ccc000613380000143fd10800461192d40018080273500c27c80248c99ac008c081da230002bc80540802ba303c3ec80dc080b82b00051c801e08345e300006080ae23a27c01fa08ed30002408001df0bf108800a08052a5032604804e0800b6507e0d882fa081986700012c80e40859b250000fc81640a2c1401e4080035b00a9a4800ed2f3b0001c194358000208314510001e4801e0800f67002948803a08000430379748030080490d002694808608050d50009e8800a0a15e9700000c8062080871f011440807c0800a3d013cf8820c080019102bb5080040814e9d0004f880062e3c14000e0800ceb002600800c21f24800640800a9365d720803808318c50000508078114f40001c08002e300abd882483779f8001208189b3000794801c9314c4000e080180710e680803a0802a1300648c801e080016187af50806c02c4d80024,
  0x8002ab08581880260b84533000004803425ae2c00367fec780078b6a408001e080002b21b55c8060080485b00990c802c01fffc05e05ab99400320804bb301681080ae06a5bc010602dfd8010a0a25e400160e31180032080222b00686c800c20073400181e10c400040802fed065afc8008080006708003010244650004080076100cf0c801e0800035ca28408060a6860000124c4ae4009210d55800e203f264003c080008308000c104365d004e4502a0003e081b8a7001d2480180e80c4005408004a900be1c8052080050b3be27880181e0888000608011392d0744802c08012d100962c8028080dc750048b4808a084b3f500003081289f046004805d3fe0002a080038f038cb4801608038e3002d6080140801f4b071f18806a02736c001802ec8c00365ef788006008179bf00097882ba0800313477a1c80a60802f6f058ba8801a3047fc0010,
  0x80356f049b548002080127302a1c08030158fe0002a6ebb940040083cd3700039c801e24e4f000180805d4101bae0800e082743100097c801008007798f6064805008007f7092a94805462234c0024100634004c0801115036594813e08000bf45a2c0802a080050b75a08c8030023a840002080f4a9000268803617bd3c0036a57250001c080028708003d70073c900a4080010d0182b080360849bb90000d4800608b7ae7000088801e77a4dc004e08d3e000a6080092500240c8188a583a4030a1794f00338080d76b001d80803a0ee58400680c45dc000a0804465000498801209b0b1d00000c804e0804c93000708800e080979300050c801e0800b1501099080c60857e3300004c80a20800133012640804208003fd186dac80a2088138004c08002411463a0800c080017b8231888036bb3ac400a40dafa40010080003d1738a480300801cb71b291c80127c6f5000086d41e00034,
  0x803d7b003b7480b4072c2c00280802fc3080e44801e080007f76c140801814a15000300812fa30019b08024080c46f000408801e080177700564c8018080069d25692c808c043e5c00240801c730014bc800c0801b4100085c8070082491f0009cc80f00a1d66d00000c80068a69d8003c0d1040002a080245f008b74808c080020b084db4800a1800005ac0bc0821e080071f07d7d48148080004791c9a4813abea980030025fd8002100880b670000a0805a0815f29000154803008008dd00796c800a2f34780006032a84001e0801127011f70801e180000d6d57748032095fd21000010800a0800883084f848060078ec40054080671900239480240801741006324804a080044f0a0828800406e430006808007b51243608060080021d0108a0806a0800d692455748008080410b0193cc80fa300b28004e2d84e4001e081576d0011d0805a080095f232ecc803e0800a39015f80802808004b105f8b081ce080043f01e23486a8,
  0x800e6b00f75080746fe66800b808005ab011a1883c608d323100003c8120080394d00aa7c81e60802113049080801a0777a4001808265f9000284803604a410003c0800a21aeace880042fbd70006e5fa99400be042a9800020800cb93659b4801808006070c1bac802e3bdd6800360821b9f00009c80d419c094001208011f50064108064080402b000678812608004e1017f4c80084a223400360803b45054080800608004fd05fb548036082b40f0003f880583e7288003c080344507ef60800208024dd0029b48006080242902bf70801e08cde6100001480e80b544c0080080109d4333fc81bc690dc4004e08017950dd110846808004438948608054185a9800101204f800860832a070009048198728c3c002808570610002ac802408010af00eea4803e041ed8009408027b9000ae080141bed580064027a50000619e2dc00061254a8002c080782500f4408006,
  0x21534002a356118002608001a502777c8094082d8e9000114803208005cb0daa10804608024f70370bc801a70acf0004e6376dc000a08002d70059408074b294380006495224002e09b73004860803b9b00cffc805a0805945000ab0802c044f380024b8f430002408026290d7ea8802408000c12843808018081a4ad0000d08024057aa8009a6ff12c000e080577d0034d880c40ec3700054081594d0010f8801a2ac7ac001026217c0098082344300027480460804e910012188056bd0e9c005e4dadb0006208000431ee7a480d6890e20003629031c000e081cbdf00027880481d0008002408003010616c0800cd6d4880084036220009c080045d11b3b880520ac379b00000c80f2080397900116080a61bcd44005008006c50ab7ac8066080ac27001c88801c01f770000202f50c00e80803cc701302c804ad8e248004c,
  0x805d6d01e8608010081191b0021c080662d5e4400200800b932bb724801e39905800103347580018081556f000f188038020558005e0800101012dbc800808162d90000ec80100800aed0044c480c0031614000e09a3ff30000108082ddaef400180418ec001e01efc00072b6d9b4001a0900b8002408091ed002a20801c08002a5005bf880487c2d68000614292c00a40803b8901391c803a08001192ca030803e080becf0001fc832403082404c60800869bbc3808018083817f000630800e086621100007c800ab2aee0000639960c000ec78838000a080010102a63c8096080571f000a3880024555c4001c1ee91c00484b3174001810b414001209ccd80002abb71400c606a0e800a20802fdb0016cc804e1294e8007608000a303ddc48080080015d0121f4803c0867a2d00003480220816009000180800219307c0010,
  0x800e752609d88040021d380092080499701087c803008c414001c080015d080050b0192e5002c04f52c0040029e5c006004f41c003024c6b4001e080564b00c6a88012080f409005f648012270c00000c0b2908001e10000a72a3d5c80300394d4002008041ab03d43c801226ecb800c4051de0009c193ae800260801d6900d4a481fe0807dbd000ce084f608004cd0694448204063f3c007803c6e4001403b08400240800a8101453c804e08016db0012d0808e04fa4c0012204990000c08025430701e88008080016709dac88004080004f05ad8080980800097112d50800608000e304130c805202c460000208023c90013dc80042a25a4003cdd6754000c3d3434002008060e90093d480dc2d377403b6021b2001aa0801cb7039f8c820a0800d556979b8816803a68800521fee94006c02d834005a0800c917bed78802c,
  0x9615c00560801145002120802a0e899c0010080098f0495b4806e968d70075428baf8001a0b2e1c001c1933d400140805bb100031480e8045dbc018e103988005e9cbab4001e08006cd050a30808408007792da908802631a6a4003c08a48bb00007c80661752e8001c0804bd9000420800608404650001d4801e0808b13003b28800215467c00400810d0f0038c4801a08035d50029e0803a36ebd400200233fc05e808011d7000e0c81b00805b1f00056c802e154320003c080103d01060880ea153d740032029cf0001c0800c0b1eb148800c08014a10016208006b9049c0054c9aa9400b00811c5d00062c8022086459700013880360801607003f9c804a08008270188988016025eb4003c7937dc002c080061f010f0c804608004eba9488080c0616200000c085deb30000a88014202340001c0800bdd0034f8806208015670258ac8006,
  0xc2660001e0db69402462022b8012a080bff30011f4801e08000c72bb798802c08086c5000490806608025f7000e0c8094081f55300008481be080038b08006d3006dc100a2080080f030b9c80a261fe8800dc08004c704f680824e5edaf4001c08001c1007f44805408197690016d4806007dd0c000c44a4d40002074558000a08078950054e4800e0801ec100144880cc08974170000208076080022d080037300972d001208079d50003f0800608087b300171c804a08036f7000f1080040800481013a5880020800b7b005074800a02db70001208001f70b12f481a608049ab00256084ea08003f10169748012072ee8000809149c500003880360800dfd0018dc8006080079d123ce0810678873c0156c007f8005001de280168080e893000ae8802408020b9013a308006087282d00013c801214860000b201cc140002080098500b2b8802e1810d4003e0801b47026fc0801c08003130bc808806686f2a40018,
  0x80004f32c1c0803608013d53e7a8c8024494c4c0012022f68003e08012d1012cdc803c0800a9710ca5c801c0337bc0126080013705a33081f4dd6518006010001a300a7c880e24dcd3c019ace82100024342308005208001a500ab3c800c0803d85058e9c802450391c001e9608e800960c51fc001e080715d0010e0802c0800eb9002bd88054080993b00b4208066080149900b48c801c080015d08001d30d0a6500740800f5300a624802e080085d79a1a8801408005db3ba650803a72bc04005c08041ef00044c80be0800049080035f1585390504080686300ef40803c08001370fa278801a0538cc009007ca8400128f71d0000c0a7b56f0000088018080e045000968808408061c700a000800a020724000805303c00060804c0700de1080462499fc00380801051111aac8034080510b03962480380886d9500013c801e41f2400034145b1800500802141084e18801601e00c0056,
  0x8155dd000398801c0514e0006ea8c0d4002a0243b0002a08004630800509004a0d000608009f50693b08132027e440130080088300c72c80aa43f1f801a808608710001c880a837b4c8007a0861ec02bc91947c000c175b6c00d21090b0002c0a178bf00000880700800509009768813e08014cb00b994806e1177a00048080020bc3e5108058138ea0004a7cb43c00660800d2d005680804e0801b551bdfc4802496b584007c1d6bec0050080c69100433c807033900c002408001a500ac44805a0800e2717db58801208001a305763c807408002f501185480b2c6a6f803ae0800107021b1c84e208199190000b8801e03465400304cbe9c00120801091006ab880040e39d00060080025106b670800208012370bc4d480340953ac004ab5825000280db0c0001a0c9fcf900000480120803a630090f88016080028769d2fc80680b68540016,
  0x2d4bc00544fa8140012080080f008c2880720ac92d500000c80060800acf04b258806c083dd590003608078080008b080011907b211012801c36004e62678ec00d8080b38100aa54801e1ebfd800c448756000963098dc000c080765501074c801e080067f44b0e0802a0831279000444806e370c700004bfe038005408001af08001c102bb01007a2068c400400802fb30126b4802408000bf5621ac801a080024b30f7f0802226376c000e080446f000a90806a4742f400e0081217300041c804808000f101ad4c80ac55542c01f4080038b49462480d008022b707cac4808a080b80f004ea882cc080214901c600809404399800300fab1800085150a8009a13cd940150080856d0004a480060800fbb006d08801208016d914073c803208012310980008012080160f088f548018080030102b2348064093aec006208009c7002ce0800c0801273003938802e08006651c1a2480a4062f8c0006,
  0x3a125c001e08c178007e131c94003c69b8ec019e8a6e2807560800bfb04c7dc80080800b1b001d9c804e08014b107f640803408000d3105108802608005816db6748018081f4ad00022c800a080605f01eb288032090134003a08107630000f08126a31b5c001294698000080807ef1001310801808433450000408018068b70007c03ab18001e08c6e33000084802608f9061000050801e080ac1500977c801e080028d0077d880160802581001134801e08006232ff5b080bc0802e2d00b5b8801c0800ae501830081041eb578007260a67c049808029050035b480ca0800d69004dd08012080067900489c800208042dd00f6b8803a028374000e03bde8013e020bfc01fe021b6000120800ac1101b04800a08181430013f8804a08018370264048052080463300a0b080b408001bb35c748800808a4f11000058802a080006b0800175022dfd001c0839a1500006c804e0eec50002c08005b32d73588022,
  0xcafdc001c0812f9b00030c805408003d143baa480140800cfb4e4a8c804c3506c400c8714ecc0198080ef9f0004cc801006b964001e08000d30706b0801419f7680024080026506c340812c0635d80252080012510b154801ecfd9580058080cb99007c988066080002508003370f20dd001a468ea80300081dabb001078805a084270300005c8036080051b0090988034030db0001ed0a04c00a8080127d00fd2c801e08140830013088006080132700800480663d25700030080085d00597080600840ba3000150803601aa9c0036271ea8006c080021d5582a0808c0800bc309f4e880a801ac7801125ecc7400c8078d24010208004eb0c9a40804e080285b000d6c80ca08232690011d08002080689f00068c80640801f970e4654808c0804b5900293c809c2034a4002a4ffa6000ac080a29100127880060805da900060c80060802fe700a2f0802c045f980036081f040034,
  0x8045ad000538801608006492857148074031e34008e5f5c68001402770000482c2c1000060800dfd007bac800a0800ffd0026708032080050b0141f48022080264b0023b88062084dbdf00014c802a08000834cc6f0806a093fd5100003c803008005a701b1a480960891f000720800fbb1ce39c80b60804a570387e080580823de500009081980800aa9025800822e01fcbc01dc7f41f40088080020b080031d0156e500180823add000f5480060800133562b60800c08079670001f880ba080146f035d3c81e60807de90133c8801e080199900261c8038080483d00062c80a2082cf750000e8802402371000780800f07020fe080660800283393794800c47b67c00120803df3000a7880226bd90c00260878fd10000b880840c4d8000b80800139080017f0129f10248100003d4fc58081000800d8700498082e493d1d8001008004eb013668801809c70c5000018803c080d7830003f080140808483000748801608008e108918480360800e5d46f5908062,
  0xef9f8007c354cf001ce082cb31000a44808c080374f0070ac80060793100030080022d01a5f080160817383002544804a06e8d0001008096a10002d0802c3229e800cc01a2a000540801ecb13c9a88076081cbd90000b4824e03985000220ac5eef00000c801a5a2a58004eb2d63c00342bf50c00187e6ad400c608006852d8bf880602a28680570099138001e08913850000b4800e080051530f680803003d8e0001014e500001e0802ccb0559448036080065300bd488020189208009641e244001c080db55007d1c80380b702c000c08004c1035354801c080195b04d2d4808410782c01bc03ce64002c0e9824001857ea4400300822b6d0006f480180820063000724800608006d32af2b08084175eb800100800b99009e888522036354002028cc1c0010d09c7400440801f49001a24823a0800185080028d01b0b90018,
  0x2f46c8000408dc600008080012502d7d080d00813aad0006f0810e3a4d6c00fc03f78c01260800e27553ef080140edd4800ea57b9fc00660429c801ba0803e4101245c8138056ed4000eac1998005a03070c004c02226c01140cabfc002a891540006e08022b70071cc802ace13d0002251d6ec00200827c1f00026c803608012cd01762080a05b60200038a714d0001208004eb0800557003d95001e6c763000900953f001cc08057af01273880de4c3d4c02d6080388f0089d080201444f00136075c8401fe09c857d0000188156087eccd00008480960802b99001e30801a02c86c001e38000020800065b72d71402a0320bc002a0810049002b188006080122b0cf01c801208361450001d8801e17856400280251640020081f29500008c8076080074b009bd080d2080aae900a98c8146cf284001ae92853c000e,
  0x8001cf00af6480e43896440054489014079e32a688001608009fd29865c808c0803259001264803a08002ab13f3e0800808002410138d0801c0800a7b012e88802a044994005008630f50002448012080011508001b10f340100100803feb017e2080180800b570046b0800c0800a311180c8808c08000e309b78080160254c4000c0801ec712c504804e0851bb3000060804e080220f0c7f74809601e258006609c5d8d00000c807e19155000140801837007928802413ca600018073f70004c02dcd8006c08001bb0abc0080da080720700cc4c80c64b7f4000d808408610003b0846e07199c015a08006d300b28080362f64cc001a08006490890e080b2080010f792d7480321d0cd8011e0800c5b0139ec800e08010fd0031408012081c9f900026c80a00800a930be17c801e0dd220004e06018c00240abb39700000c8038080006709a4fc80520224b800bc0800251112e70809a0a1334004a,
  0x8003d79401dc82f40805a5b0010748008080188f000cec84e40297e400141819cc00120800c410025d8800a0b5b0c0014080cbd500043c809c59bc54000a08003470971a08048080006713f0b080c803a34000160805413022b8480061d1a38000c1a31f0006c08003371c7508801a0801d3500be9c8012086fe53000040802e080121d0cd34480f208006d9baa900807228261c000602ef900442019f8c006211fd08003408005db00a6e080bc7d730800e808005990164b8821c08000830e51a080080800a85016ab080220c52a400141fb71c0048084a93f0000c48006080087107e92880a2129d2400420800e5d002e00805a0208c4004208269ed0004188022659a840018616d1c001e46b768001a08e285900001c808208000e301ff2080180314d000bc08e9f7d000028805a080a3db003d0480042f47ec004e82332000f60800bfb0a64ac8098,
  0x2e8f800b4081424300016080fc028b58003608020e7004b5c8088080228700af748006081ba0003c4c90c8000e73a554007c2f697c0188080189b0191cc81240801b91000da4804e0ee7a00018657810002408040a9003e58801e0803c5b049fd4801e08062dd006db0801e08042f1028104807a080009d026440802a12e1dc002e0801237241530800e080ddf5004d2c80460800359048318800608000ad03519c807204c54800900802a55000a98815805b08801d408000d306f40080709316e000142ed97800060b1674007e0800c912690b08222080017b00975481980800c11044b04819608084910077d080140800b93001bb8802208a1f3f00006c800c08769190001a4802626cf80004c02d8b8006c08001af080022301e8d1005cb7c9c8006a08000d3083f7c8030080a2d100036c80e601e2180028035028002a575c4c00260802c570017a880660800f6b0128548094,
  0x1004740040082b5c100008480025edf980004089b9990000c0800208000a30288ac8094080020b1240d48056032c4800dc08000bf0c1bf081b2080370303b8f4838e080064da51d70803814444000280800c4104f59080302c57100060131e50003e0804831006be48012160cf000bac9cb3c003c08407e70002fc8028080039707a22c803807fb5c00780801e3d00169480a20800de5014110803a7405a4000c0800a67015354802a0b3a30008c057248014e04a5bc01401c1864000643faf0006a080f1fd000834801808001af00b8a4800608002330800755007da1007808000170b5ef0809e089e25b00001c837008034bb001e0c808c08016f7015e0c802e08002efda2f2080185db43000020ae7cc000408002cf017db4807e02fd78001e08129d3000474803208001cf080036d019c59010e0800cb3028c1c8256081c279000a8080561eaed4002408242e9000064807608008dd2441a0802c,
  0x802e33000924802a08137c5000210801208023d5001824801258d4a8001808014b73285a8800c080013908001512498a1001208025f900ad4c81a62b45700432082414300031c803c3ea424000a081b635001c80805003c5e0007009ab00001e080003d0656948048021edc0272080b40b001390819e07d31400280a92b7100000c804e0807f8d0090d88014b36f000018085310001035b29000540802e9d000558802408006bb0021c0805408001150338288008044ab80048588328009aa10904008632c42800e27a229c02660d0dd800841fba60001808011c30180d0801001b33000240800d134fd5f8813808001a304afb8801227c144003037494c002a080035901284080480e9b5000ce2843ec002421286400ee08124070003908120080022d0185108294080004308000972442a9000c65673000140c35a8000655c1bc0078,
  0x8014451de4d08026080560f0017a480c4080bfb90041ac80ba08012df005c58837a080260b02213c8046080af5d001068801208000ef76869c803e0801ff30b0108801c0900751000030803c080015b01f218800608006650066fc80ae0bba10003608afd7100006c8066080006d08000e31260a900560bd59c0036081c7cf0000e080180800557aef37080dc0e6ec80038111128000408010210400808078234a50003218fb6c003607934000841ae32800100813843000ca881da0800e215fb1648044533c8c023a080285b00090883124535ec003c081e185000a0c802808002a5213bf4801808024f701f104801e08003a10ae210809203823c01fe0800dab0055d080100801951001d70804e40b084000608001f35d48a880b00425d800400488e800740804c0d0003a080403bade0000237b3c400180800e57008a648082080111501c2d8806eb1d8dc003c640bac0010080024102934c8078,
  0x1223d8003a035cdc01d041b6fc009a080399505c04081a419c6f8018622832400f2080283d000c58812c0800a49004d3080848e77980034179040019808021dd0008108026d9100c01200c4c473000004804008010fd2f463c804208007c3623a0080020802c350020bc802a23e83800060855ca90000bc803408010c900d6ec8110080314503815c803c08006ad004954801c39d62c0002553d2000a20803ebf0078c4805404263400ac080010d02117480e483738400200806b5700409c83cc0fe35c006408069e300033c80320803dcf000530802e2b2a5c006608070790009d8803e08020ed0009dc80420eb658000a0996ec500000c80c80a6afc00460804aed0005b8800c080001f08000491946a100ae080006d34754480321260e0008205988c0176081631b000310818c0804483003298805e08003c7d3896c801a66b3a8006a0f42cc004a0db2c00088,
  0x80227506729080068153ac00180827f2b00006c801ab6a34000240a70e69000008806c080040f0048a0808a080074f2b5584803c08011a100349480580804e8b000cfc80ae0269e8004e080ebc000808000fb080029305f92d003c052cf4005e080060d0562c8801a28c21c004602ffb8004a1975f4001e0801c4b1837a88006080085f3b54b4801e23171000100760b0001a0800f3103c5b480360ae0700040740610031a03568c008a08001331f92f881f8080010f080015b0386d901800800617097918804c6f5ac000241ebce800020bc51c00c0021a1c00880800e57081c54806206c820003608000c10800101070845000a08010f1157e608084080259f0007c88072c6dc4400e604091800ae2e9b14000603d880004609b3a5100000c802a0800e3b058b60800c01ca580012080163907b1ec803c89b3a4002a5fe1880024080026b29697080a4,
  0x800edb060b04807408001b103477480820802ea5001c98801e0805c51001c5c803e0823da10000808012080096b0065a481c2086ac0f000028803a080011908001f701e9cd000c083f76d00003c804e0809e6f00831080140382b80010080c911001758801a08022e50008fc80ee0495d801920afa6402101f437c00207abcb4003008002bd00b79480280800d8b01608c8050082c84500055c809a1470f0021ea84a8c005808096fd0006e4800c0800757017c04800e080c97d0066b0804c08007b50888488060080856f000708801e72b9c40044110ee4016208000a705cc5080600800397298090800c11e018006c229820000c08000c50800815013bc9003408034570008a080240db4f800200800bdd4afa88816c080139303b04082c60800851006254800638d448002a35383400242645b40022080316700d788802418090000aa08095210009ac81a80ef76c0006d9bbd00426080069d01890c802a,
  0x804dcf002ccc800c08005f32092dc801c080008308001250337ed001a080a6030058f080780800a970074008084080a3fd005528805203939c012001cdf403200827f1d000154802a085b80003c0802c41001078800a0826b3f000864801a0d84c000220801fb5151d7c80383237c4007208030a900875882f806aa2800200800dbd001a48807620523c001a080f6670004a88106aa36c4008a03a938000c1775a000f8080ecbf000dd080e8085f20004e0802bbd0a955480de0800c4116a50880664e174c029c0800fb30016e48036023588001208041bd00835c800c0dfe2c002808030bf004cd48032080097711eb38801008018b3004d588030099113d00001880020cffbc003002281400529ac0e0007a080efdb0045ac81060f4b60004e0336b400d410a2c4013e0801cc90287e08096053c44017e080051b035e38810488b650002239ac140024,
  0x48d680068120cb8002a8994f401320b84c00072b11eac00460285900054081bc85000138801a080047f0417ec81d4080127d00cf6480f61919200022987744002608020e703e530807c01a20800120ae77400240ed8c400140815aed001534808e0801421000bb88012080706300f8048068084ab6700003480a808001a303a28c8016448998002408019ab008a3080c00803c85000690800e080191b007ec4803c04f2bc00280806fbb00d3448042116688002a02667c000c097acf100000c800e08005ad04048080701a54a0006c0800f590017b88066089ae4001e069b40025208005510254948360082db2300005480c00800b03041e74807812bc04001e0800191217050800e064edc002808086750002dc808c0803a87000e14800a080319f0005e8801a080bf8d0001cc803008108950003ec80a2aa6540001e7fb05c001808132f10019548030,
  0x8028bd00d2fc8068080092fa69eac805a04a620057a081e4db000834800e0805db900bd70807c02ca180006087d28100008480240808e75007cec800c08000a70377c48038082715d00019c803c01ea1c0042034280000a086ec2300017480861dd0a00034080038f0236b880260548540006030760003a08000610800071040be5005a080004f2b678880140801b2300289080d0080146f021570811c084f87900003880d2082a947000b4480360808acb00a5b8800616915400460339300086574c9401540801357000d2c80200452cc012609a81001a2020a3c000c37f68c00441214a400b238f56801220804bf7001c0c80520801aab01e660802a025a04002604c3c0000a08198170001148146138a6000520800d030083f481ce08000f1b35620806207c66400580208d400020800be1002788803428b000002ab1bd6c011608eb80031c,
  0x8005db003bec8120080037701ed1c80360800853004540801084a6e0006e3b211400160612d8004e080c0b500339c802012e65c0120080bee700022c803c0801c8b0a6684805e080224b0885d880300800c11086358806c8c76f0001454d2980112021d5c00a20809aff00330082660800a1f01720c819c95b44c004808016db08373c8020080153d3231048028283644003032511c006c18000111205348048087973500002480920811317002b10808208002a12a1b3c80208762fc0046162ba000b60804a8f0066d4801c1a4a8c00020808243002458802836bc2800140803d0d01a500804608027c509dc5c817472bae400440800a130d621c803a08040db000a50801808011a519dee08038183530005205f4fc01344a64c402f208011e7043b008042080060d00477c803208003770e13e88018080195b1328488004058c2000020b5b1c006401d7540018,
  0x21e10000613db2c000808020b906397c8058080394d0040ec8032080075110b760803a080005915ba0c80680bb3921000004807622515000cc0801d7b023598804e08011272c6544810a08018490dc058817808082610113e880d2ddd4a4003230d970014809b1600242d8421c0276061850001e36b65400483e3d4c0006080094d025978800c1aaf40004e27abd400641539b40024080015d1904ac802c047d1400b865685c000217be38004c080508301527080321f64a4001c0804eaf02c364803c5e281c00c008133c30021fc801208042610079f88090080808003808013f300114880ae080017503100c800a0800a63014c2880de021fb4003008cacc100002482a0080baaf0036e482e217191800ce062f14005457b8e4001e08006a30ef45880100a7898002c08181250003e0806c223a0800720803761001624809c,
  0x8008411257fc801404cb8c0006080049d00f218801edbf0040046396600001408019a3021bc88010267708001e486a5c000c080017b14fbbc80200c3944002806a0ec00e007daf400c408030cb001b0c806c2f11a400440805989001a2c8070080a5f700c17480260800d13001900801c01f578001401cbe000ae3075c400065d02080072068284001e033d480058771bb800b608078250188cc80520802d710058f880b40802527000e7080a408534e300038884f0722628002615d40c0096084d78b00005080760800355144804803e08008e9dc250880160654e4001e080001108000c1290e8100980383900004029d180098036e48003008161710020d8800c0804be30012208046080be5b00a62c800c03b3c400320800ce345e8e8800a085d34000c07da2400620aae1801742804c0005a080058f01d594805e,
  0x132830004e0449a40058080790100576c80440801ab102a2bc80100a2786d00000c8050347bcc0030093344007013c44c008abb44d8000c0800125080078d0146d10062699cbc00300801d9508339c8066080510700a2e0825e0804d9b002c8483b8080585502fe2c80c20ab0d000720802abb023efc80ea0d056800480812907000a58804655e1ec0006100001dbed070802608002dd1bfd0c80361bc74800161fa58c00141abebc007e0800b2314741880040800337013800809649edd40012024a50001a0802f29003074803408168dd0023dc80081a4404012c08015c1005c84800a059958003c08005f310f7a08020081f415000460803a08005ab0901d480420800067080016f05a919003008011a7044e988212080285d0058f482f4080ac37004e6485020812365000f78800808001cd01fca88040386ef8002a3574bc002c40df9c0088276d8c00060813ccd0001e08012,
  0x822009000448803a0834b5b00012c800e080052945761880a00894c2100010882de40631c01780815f9b0000fc805414cfc4003c071fc4001438759c00184c775c008208031030004e0800205c2dc00065e6af00052080ea4d0005ac8012089b88b000078805c0ea4f001d20e024400de0803cb5005190802cb69c3800243476f00028080434f000780806c080006b08bc088038166468000a0957a4500000c806e1270d80096045f1c00106bf27400143c6004003008555df000074808e080085f123c48800e08000d3096fac8022080032b020388801a0802bcd00211c804022e21c00320816baf000b20801007f5c00054c0dd88002a54fbdc02fc0436c4005402781402bc0800edb089ab481e208006fb00a6b8808208086d10010a480fc08007d308411480d897601400240c675c00180800e7500158480067ccfc80014,
  0x8fce88001808001850259e88030b8976800700c925800d230ee5c00240800883306c5480540819b4001408c04b700004480e208001d30120488008c753b8004c080380b0015c080240807b2b001f688002026464001c1a5f2c003e080cf0b0004c08042082409d000e84806608023030561d08424080006d0a5d988032079f7c003a0800ad9092b50802c0abad8000c08033a30043a080061672cc0030085c5190001b480b8bb1d6c00660434580086837efc01d2041aa801b608db34004208000d308001390a7629001a0800c9504576c80d20856ad3000040803a080004908480480120800e35015108805c022e50002808000651aa4e080c808da3b10000708268080302901404080f06661e00066080026b01f9148014292ffc002a2a8d68001e08011c33e00d4802a08e6275000038805a0801069209bcc802e0eca1800020806d7f005f2c802406873400ea,
  0x9635d1000020802a04658c02e8081199b00147480060800943013b5080465c9d9c009008018fd1b8a24803c08001a3324e9480440854ee10001848012082b8370000a0807c080028d09eb0881ee601dec012c1e6efc0016da8068000c08011830012308008080082301342080460853bfd0003848072254d30009008002232124f0802a025b84004e081972f00012080d403f1d800c60817c5d0004b4807c2eacdc001208349610000f0800c08055fd002028800c08014e30208e080ae097b6bb00000c8018033dd4000c132c9c001e0800a63004440801403057800120ae7e4000a10eea0005a080263f01c53c80aad2d8c800f0080399b003d2880480805f5d0164988238022ea800060801c4510f404801e118470007e0332f4008a1d2aa0005a0800a7504ec2480ba081d4cb000c7883fea155a400484c907c002e08014cb0d2db080503f4cf0000c,
  0xcdbd50001a1f3144005a0801247002bb880064438cc00766a0f50000816364000400423c0002c08157c10000f880a208022ed000dac84f002d51c004201be4000140800c8300c8c8804008009050bed88801a0811e1b00058c802207566000aa082188f0001ac80300803b9f01db548046a0d2e0014601d294004608015971a3118801e088f5c003608002e30127e080081a8510009403b7a8003833e678006a0806ebd00bacc813408f1f73000034801e080007f807d0080360564d4007834bc7401f0a2108c003608017d50051a8803208001250596a48064090ae9900002482c4081126100155480f208005b3b27cc0801c026d180158082529b000278803001b278002801d2c80002084f07b0001fc806040b6a400040689dc003805f924007c0805a010039cc80080fe91401cc080040901afdc804808285f700006c800e,
  0x8041ab00d18c80b804b4d4004e080120d0037c8805a084c49500003c80080800139010f9480102251d4006025236c002a0800241010a7081520817e4500017c81ae0800035202fb0821608006ad0672cc8014080ab4d0024ac80063ea2b0003cbbadc8003608002b333f454803c07ceec00c6485218005808000c11116d8801e08017ff000a1480d208020270aca5880860800251080033500d9050022081f51f000198802a080353300adac82a601f6c80032086c90500003481cc080060700c11480b0080d3930004e4803a3d5678001a0812ea700010c8022d63200007408005f300e188801e37fa24005472cbfc000a025aa0004403af4800700806d0d00040880b00800a63183f38807208df1c00947f380c003e1b2e30001c8466d800083455c80004087564700018080384140d000180806e890093e08010446340000c080026b0151f880de080238300e5a4801e,
  0x17b194007224df200038080f0bb004af0805a0808153000dc48030080963d00b384802ab111080036084487b00005c802e036fc000080801591006c10801208090410017d481360800607424e6080140800e1d2ef5b8800c814be00066080305b0005cc80100469ec0036da27880042080a40f00030c803c08002e3792e94805a1c62180008189ed802d00346a8045a633b1c001449c27c0016080141b0012608036841f2c001a080065307d600804c0800265080092b0078790036026fc4004a084a903000088804c04a1900014424e0800400800293011e38c0c0080214f008598803e02538400280b7c240096080102124b910801408000ad08cdf881b608601d3000104803666c430004c080002f08000e325df2900c2080094300482c800608184fd001bf8805e08010a3008de482c008019ab001a448046081bc37000240803c02c56800aaa51cdc00600eb06c0090,
  0x5ae94001466ee9c002203f720002a0650dc002c40aaac000c040de4002a0800b65004ce8803a1f2da4001e0822a8002a0800989004dac801e0899e8001a083a81100072480de055ca8019207d42c017208be9000aa0800fbb001f3c80b208000df6ea078838602d6ec000a0800aed9c6a98801a037c9c001808063050019f4802404e6ac004208019ed004018801208007d3010214803408009e303966c801a08012fd043c8880520800ab500315c8062106ee000583b9f10002a02a594006602a0f00008d2be0000ac02641800740574c00006084c1ef00007c802403262c00282a077400300814a6d000d14801e08005ab02898080060a964401820836b21000550817e087c94f00009c81e0081e67f0011c4834ea8de48009c0800065080009704662100060800905474474805c053dec001e0bb0a0008e,
  0x148398003c08001cd05ac00802c0805345000478805208017e9033504801808068ed000264800610c90800320804d29000794800c0802f410024ec805a5316e80016357e7c01584c3d3c00340800043199704820c075b6c036c08000b3c8869c811a0838f000e2080092b1f1a548122054ce800286d636800604db338001e080015d35b5b480560801ee30fd570805a05f1040058080534b0003cc804861c95c002a01e85800320800df3002474802e08002b346f7888072083f235000144801208085a50135608026080ec4d000304808208000d30317d0801801cfe0001e08001c900d10480061c0f080032080179b0012ec807008025f90bcfac801e0261d8005c5a3be0001608008c30086ac809c08006a303c5dc804a08013bb0c16b8845c08c9d8700005083be023cdc00020da57000660eff8c001608012290c37988014056f50006408006554f1ef8819e,
  0x349d400420809ac300027083d208b734001a0800a1f004b58c01e0805c050002d4800c69f15400dc080091d097464807208039830054a8800614652c003e08006fd00580080060801b830019fc8034080033d5344a4804a0801877006ae8802408002ef1bf0d08070080b6a50072f0801a0801835266ef480060802d9d026470823439dcb802ac23f830000ac3125400120228a8003208026cb01228c80d02592cc002003c53c003c080038b0042a48034080022d007dac800606f9d8002a081f33f0015cc809008035dd000b64807e080f65b001ab8805a2a53dc0086907d08000629f914004808032cf002c0c804e064f00048c08e618f0000388114083105500064080c05275c00024080e7550010d8807c08008db0ec700800621ff2400064a5f6800d80a88b8026c082332d000320800a080005308002870cddad00480a14fc001eacf380006e0800be918413c8016,
  0x8006cd1f9668810e01bb34000208d68b90000588076262b540018080358f0042fc80321edd7800a80803a6d010808801008c6dc3000018804a03af7c002acc6520006a6a7124000c08027530016d4808a080025108004a300b9a100f0266100010edd20d40294a761240002080004f08005270842c90012080177b07b7648054082174500057480ba19b0b8003404ac7000061463ac0020080083313b58c800401f44c0032043d68015c2ac7a002323c170400a4058aec00361828e8002a08005ab003b3c804e08095f9001058802e0eca9c0014080160f001ce480e8076f5c00e62b1128003408008150209d0801a08049df000314804606e1300002093b5c0036b6d56000b2080048bc64ee480b413f3a4028a0802cb3003500800a084e5350000e48006080128f0fa3e080240535f8008601ba34008e0f98d0004e,
  0x2911680024080565f019e008026080c6850002ec806002d284008e0800bfb971058802a11ef14051008013d90326dc80384203dc003a06fa8000620684d4001e08007c3009380801e0800b992a3bcc802a087f0e70000d0804e0807e47008714800a0803b39000b4080140812341000988800408005fb01f1108050c04970015008036cd021f7080120e6e3c000404566c00068c6ad80002081dae9000154802a8b57c00024080009d2bff78c0a60343a4007e0800685004a10805487d1e800fe2fbae4000c50713400460801eef1224d8835a08002bd03d2cc82360a6d6d30000088082086a2dd000114807802016c0026d14bf80012909cdc0046080009d08001010333d9001e3d4c1c002008d8e6b000044802e18fa8000603b5bc000140a311800240800f17174670811208122d100149480e002750c00780803f37012f14802a10000131334688028,
  0x8010f1002d848104080a75900d6348046080624101267880140ec3e0001e01c364001c08003e500fe4c8062080217301e728805408ca80002a0c1e34001e085688700017080e208b2ff10000b4808c080015d18796480cc080759700734c84b60817fd10002308034d732f80002ccd154001e04f648002265b1dc00780804b1f0015fc802a08004455ca4e0801e03177c001e0802911002058800e0478dc00102abdcc000e479450005e13b48c00480800067080027725a63500620800ec300530080220800f3146f5cc8006816ed00020080c767001a9081ea080440b0008ac800c2cbf74002a08001cf08002f505b0b1002406aab80014080089f005140805a080150b1c000c8018092f0c005e080033d042ba080660800269039d8c82dc080760f0003b48020082760100040c805e0800071080042504a821002008001392f40e0802a08005650884d4803c171afc00281b189c0026080d15d001ec88058,
  0x85e32700017480660813621000108806e080572300fac480ee080ea5f001f20801a082387b00034480160800ce345c54081ce231ffc002059264c00106bcc04004408007555ea974816201f89801f20ced7400040800b99014d6c80240f882c00e61b6bd80186080848300060480721f12e80058081ac0b0002e880425f2cbc0050ddc68c00f604d948004c032550001202b62c0018080d3a500450c80a208088210081a8806c500f40001a0800089052dbc801e04db30008e0805a77001194800c08003b96b700c80241a49fc002a08000a35a2d00800256663c001608001338f8530805039d330010c433c6800bc01ac200058080336b0023708036082c71f00006c8084080059f017ae4815c080a76f00020481500801b550012cc81ec08000d374b29c805408003d7080049d00672d00146fc604009608435e50002908018080035900dae081420801e3d0eed7c80c0,
  0x8006fd06a0cc8016aef8b8001412b2c0005826d63001082ef9800024822dc800900df99800e608011591a7664804e3850700100080006b080015d09fb7102962f9fa401300809e27003b6480449de2a4007608005db008430806c4a28a800ea030ce400f25e79e000122eb46c002a284978011804e168000e08008e90036d4801002c76c00420800e2104f7b8800808005cbb80348802a9a8274002a10000ad017900803c08005d10036e88070085b86d0000a8800606ffcc005aca5648012626313c007408e8129000064804627e4a804a0081297f001778806408007c90047a081a4080031301ec7880c20839c7300004c8004046efc00140801eef13969480e40802d43001d2480340800cbb00e1548008089c7400180800aa903ebc48022080006103099080c80809b7700026080340b2cc80008080116f070748801e080415900154c8004,
  0x8002c50200d0803e0535f4001c4c4334005a080227301303880120800209066e34800e10659800ba0ef5f4007e0811333000fb88088080003dbdc2e8800c075e7000663583a4009ec7f288007008028970007c882f4080337f07332080de080774100cf3c80aa080194500593080280db78000b008071330009e080040933513000018806c0847be50003c0808008004e1039dc0800c0848aff0000c881de170c04000602e32001ac0800fa110502880640809f3b003b40800208058c7000ae4802408001f31cf28c801201ccd00028080e663000a80800e0800f4d00587c806c08011ab010bbc806406ec94054e20a9e8014e595b54003e080226300b930806008024a10643708004081307f0031c880260ca67c00ca5d4638006c0801499010bf0800c08248ff0001f8801206b7fc003283fe3000608733d0001002d3f00014080345500cdb880a6082d2e10004748104,
  0x3cd5b4000c09e1d3f00000c81503393fc02060807b4f000c5081ba0ad6c400800806ca10024c4802e08018b91e98408006080010710a07c80a4263614003c03c9bc001c4294a400480804b3b02e7648062081215d0004b880b4082cc0300008080e408011ef2454c8800a080bc5d00308480c002d5f400c6082481b0010688026267fa4006a0800a3d32fef88038080010d0ca7d880300453680006ca57f4007c08083ff00024c80920800c89005f8080fa95b0d4001e080019108103086fe22601c003609e98ed000008802ab0ded4000a08000ad08000b5ba798100900802e0d03e6a080441ca0c800282e2ac8000c084e8510003308024080141b03d608801e99e3640018080165500d77c801809a6d4000c79a8740008d590ac002208003350fd9208050083264700008080300801297001d60807208011a7120f2c80360800d2d0182b0800c080b82d0002a880160801091013734804e,
  0xdb0b8007826a71800060800c3100945480300832c630000bc8042080049d59282880423862b4007e08003a11cac78801208000e90c796c801e115ac800240303a0003c0800c910b10988006080042d004bdc801c0adbbc0074076d6c005884fd4400020800acf07bd788094080326b00192080080319700102080022d03670c87620fc9c8002e0800d55005f7c80060801cb7001860808408c8d4f00001880bc09db20009604fbdc002a03c1a00034080b713000198809008001af0376988048080028305b068801808008bf101bf8800e0b9952f0000048052080fc79000ac88012bda11c000e0219e80076080070902ad148020048764001e08014450013f0806a46a9940006751bf000085e0000003428b2880018296ad8003c0803167012ff0802c080b44900149880e2086017900009c8068082e04003ab37810003005e77000ae,
  0x3b064c00420800397006c30805008004491294d08120080e6810002b086cc0803463002b2882400802fed0008d880401e50b80012080016100d32c800e2723a8002208003c7a9cac4800c0801ad7000b7c805401debc001a0804ea1001540807c09382cf000018807208007571b7b9c80240801237000e7c8008080014b0bef9c8006080260b0d5500800a03a374000c0800125080046901d39500180923640006080c0050007f8802a0f8cf40062080025189cd808036026a1400100205bc0048080202905d8c4804ed408c8004a081c8a70001e48018082b68500005c8004075a5c006c08297400c608018b3000c78800c2e7e800048023310006c0800959017a48820a39719405b2080109d00f1e080b408000a308001b11dcce9004808008dd202d88802408011c31283a0803e0800fd9013a24803608df13b000038802e0800a6f01ee4c802adb91680030082f1950001688032081751300010480482013ac0006,
  0x800029080008908b1c90004080021d4e1d70806208e1af300007c801002cfac0036080092302e3e0800808c6073000050800c185d6800480878779000058803c0804a2303bef0801c080227f122bf8801a0389bc005a01cc7000043b20080020080944f00cdd880b405c0e0006408a978009e0281fc00d00fd32c0020080038f008fa480880806d5d000a448020b6ebbc005808021fb00611480f008023510f8f7c825a08005dba2096883a01cb048016a080156501214c800420ed9400065355c0002608018070031648036080458f01dc0880340325e0001a08003c7005b04804e788ff000402ced70001e08161b30001bc8042205ef0000c0800827007788805cddec4000245a88780046080010d05667c800208000b5080033d09b849005e08066470003548006080ecf500096080500808c53004d808064040308001e08011630704f480202718640078080025100755c804c,
  0x9aaf7c00b0bbfc7c0078080321d00325480160801079023820803e082cafd0001c480420803e1d000ee080221c149c001a107e48001808000c12df65880100736c8001a080031d06415c80460807b5f01645880540ac5900014295088006a080108506dfbc81bc08005d102f76c845806f5cc000a08002ab04b348802c080366d0025a0801009024000020800acf00892480520800cf703c678802408019b50ec3108026080055100d3e4805a05e2700064080026500bda8800e080011501069c8066097c6a100002080dc067ba80312044fac008a08001f7561390800c021a980020080587b00d7d88058136398005062a818003c048fd0001c080076104aa78807a0260840040081b149000174800e1004f800060bef56f0000048024080007f0800269114d4d00dc59453400200800449014ca480660d41b0001e01f394038231f710024e081330100010c804e,
  0x80163d0bc00c804608068e1000f7880e0081d41300072880182bff18003408003730c63908096080010700e1b4800e0816a890005a88040977e38000609e109700000c800e08300e5000400807008000f1080021d027f6100020801307000c5c804608132d900111080ba08eda13000024809c0663240036105d080084080033d0365108050100001708000719c6711000c1b1148005208016af07322483560801a7d00c65883e2d7b85401a608c1e8001c08000c1037860800601ea4400202dbaf40066541cd80046050b1400f013dcac001408030910021dc8012084272b00005080040819f85000108805a0808f4b0006fc8006659e3800140801f0d000fa0804e0280cc000c261a24000c085b7c0052026c10003208039a700c59c81ae2bee10001a08001990664cc826a344c38007e09f5bc029e0b1ed001221f213c005e13b5d0000c08008cb0c38e880de,
  0x8000d307de74800c081681d00075c803e08015370146c080ee4ec48c010a08005d178b530800c0990e8003c08005cb1f52c0803602438c0012080279d017a1080285777a0002a0815b1d000cb480240800edb1fb68480140fb39c004e083fb1d00008081b40802681053a1880c605dd8c00f20800a7b349268807e039f4400820805c1d00124882e208001cd09acd4827c80373c0068095ee4001e247460000605256400ae0806485000da8800c08206170000a0807808003cbb6fcb08016080305b008f7c8002265cc0004e0b55d4001e08739610001488034080033521000080240801fa5002238805c080051543e50080120800c070caf6c801c0800347005874805431f14c00622078f80022080236b044b4480780800b9b04ca9480ae08001eb009a98816208026cb01731c843a080106900a810801e080899500043c80badd6e400030340de0000c082856d000118816c083b8f100015080ce,
  0x1fb37c0198080050305820480f6042b480114d36930002e0804d2704185c803683b1b80036b406e4003202f99800fa28fcec00720800b3f02f2e0805a0805077017e5c8008279afc005ed4dc60005a0813dc900015c80320c84e800220806a0700bf9480188a83f4003207aef0003a0875dc005c0803d9d01d3d4811e12e1a8007408000bf1506a0807c08008ad0a9ae8816808005d5a4eab8812e08003371f8c04804808231d30006d482380873dd70001a48296099f50000a08001f7009d2c802a08096ef005c8880060807d3300056480080800493054e5480481f956400366fd75000900800133013c7080400e92b0002a080059300867c8056061c1000521f587c0014031a0c004208128bf0000e080340aa7a800cc08015c1071fa0825208067130031a4848e080001f080026510c06100361373d4001608003130063d8800e0a1d7c004c,
  0x8017c900594c80320b31c800d60802cef0054fc80622dee780148184db800180800bb710f5d880080800aed7982d8804208852d9000044804c0800a39da28cc8060080153d046e9c803eb2dd50009c024c2800163c5064019a0800757009ad8803c0800be1024220808a1f2c2c03a60802abb000a80803e491534000a08036e30013508024080ca25000528801408001b108bd8081b602d5a400040800a7f2c777480200800c2f00d094802836327c0072100002f06c3d8807e0805123002afc807404dd14026e99523800060806421000ef4805c04ec64008eb7c82800061948d4000208010210d72a8805207428c001a084cc630003b081ba08494c5000294800e08033c100088080581d08b000260344a4000a08002dd008f7082420800bf5042f44828e0809b630006d080161d33ac0036080042d042588801a08bd3b9000034803040117400340260f40014,
  0x80427d00193c80640803dcf00756c804a06d120004e20e304008e426498005445c00000360840b010002ac8056677c18000407002000660806f7d00453c8096080042505c838801e05b1c40014080370700ae7c809c0809d6100051484f6c30d20037a0801faf0041b480463a872000e008c9200006852e740054b9ea8c006a1a6058004e26043c006e113120001e046cb4000a2e16100006207594000e08193790005d8800a082e94300060c801e0800ffb0d9ed8801808008f9d2a218801e3907a4005037a134005a17eb380166084798f0000b481ec146ea40366038418018608006c5004a7c803e08018710022a0800608013910717dc801c03cdec001a5e0eb8002408b43d70000a0805e080007141c12480261630880012080f827000c94802a080023300d120801209c2fc001c08281b700009c800c,
  0x80082300b6b0807c041178000e080040f03d3e4801ccaa2ec002cb6a9bc001865f7bc009a0805c0b0089b8803e384b6c0006083381100014080400831e0b000240800849aa100084080c2cf000608807c0803f41015b7081580801d4b00df0081de01a07c05520800fd9008a6080027e07e4001808002bd49b314801e71c1b0009c024e9800420800251396ebc801c270a5c00067aa4b00044190598004e080109306ad248004080059fbd419480329852e000180800eb9005e908040081ec910001508042080094945ff6c8024080002f095f34801e080023b1be628800620fea4009e4197a0000cd7886800662cb9cc0184ce886c00e008031c700851c81e60802e93069fc884c2552f34001628000039b5de880260800be90033bc80700800923020814802a0808d7900073880020e46a400400953dc000208001df00a6908058081e99b0000c08002,
  0x8000c71368fc800e0805617001af081b61c102c00120b6440003c0aea88000a081ad070000b48018600e9400060f72d800327acbb40102087650017218696c022a08e0da700005882387c1a78015c08002bd01911080aa083aa810001fc800c080701f00ba04800a6e4e700012085ecc00a40801a7d0292548034080038b0049bc80301b49bc0020080195b000ebc803c080049db6df94805808001756912b48044080c8cf001414804e08336ef0000b0804008000c7080023b02c8b1003ea8999400a60a0848027eb9dfa4000c0857ee300024480c69374780004080002534980080600803ab700054080140801ec7009c38802408772d9000070800608003ad4f872480ac036c0c0012ca5918000e099266d00001c804c0b780401200801e3d0068ac847408023bf0009e48036c3f30000260813f2500060480120c9bb0000c086890b00002880340bb7700020,
  0xdd2af400300800ce3052ecc80141f255c005208013070011888192081e64d00084c838008d6bc002a0802c2f01b7d0800603586c0048080006b04a45c808e25d8f8006c080dc2700186080e002276001c0059520017008001c9080020909448100161d7f0c005a0800f4f1e6ba0804448f3c800540801d09003a30803c043bb800286ca78800360846265000054801e07fb00001e114924005c0415dc007008f1cc0182080279502c4088024305560009a08017ff05a80480e00800f5300349c800c08009775309548030b42cfc005a08179bf0004c080e8d509f0053c08002b3870b0880040f07500054080008b01fcc8805a080100301bd5c8002081910002819f5c000507e6e6000220801b6b03cffc802c1646b40006293d380018297a8800a60800b2309a7c4800e15f0a000100815c65001140800c0a3db8001e,
  0x8006412186d4800408001f33e5e3c80960801b650cba908002080004305bc0c805208022910247c8804e675e1c004e08006c507a55080d40800119c05558800408dd3db0000608018079fb00038025d80002808006f7002250800863a2a0000c1d9e2800281800011458e98804408021c700077081020ef2f4000c1ab7e400644c194c0014065c6c00700805b0100060c824008002bd02b5fc800e08020ab0132e8861c0801549003810800275583c001e0803d2d006b30800a0806b59007c7480840804f0700390c80020202300028081f2790000c0803c080025704e0788026518e040042080285d0007188084080025105177081023ec134000408020e300858c80121791c00080080095f2e1cc0807c84c4680008085dacd0000c8800c063fa0004248607c000c4902640030231bd4003c08002773fe78c803c0810da500013c80d20800c5f003e5080220802239000d14803c,
  0x55e024000c08020b100bdfc806e025a7800520800b510eda2c80d8db16a4006c01bce4001e0800ed108f4f0804208b057b00002480da0801d5d1986f8801008032b3045fa880383f4c28003c7b257000b255cadc03fc18530401aa080009508003ad07728100f00801ae30137a0800e08030fd04a684808e2e936800566d41c4001e081040b000c80800ac8058c0002172c18002a080c34f000ac480640827c5500042c800e0d37f000188f330000640800f3100157880320fc05c00480800bdd00fd248120081e92f001114804e08018d100d77880180345b8000a08017f303459c801402dde4008212eef80054087998d000030800c364188002cd28da00612032af401e6080010d08001fd03ccb1001c08a3925000018801e02283c006e0813e6d000160801c08028750018d8800c036c30003265ed1400280800d55005694800c1bc03c0050,
  0xa1f1c4003cc5914c000c893834003a080059912c7b0801e0801bd9005214801801faac002a080016702b1d0801217b0d4002a06a18800e402af9002e20804e53000ce486303778d40018080033d00fa5c8050083e78f0001ac80224052e800200a42e75000008800407f0500014036d78001631fbb40012085d1eb0000a880020922d6d00001480460d6d5800440888e000065d911c005403d1d4000c0806d2b0002e4805410002b300a0cc8006080226710ee60801e1cdaf4000c43334c004601ea800008267910002a21d54400480804c550006c480d00e2b0c0122842f18024c0e4bb001ce0800fa70078a4806c080e6390028b48246091790005a1d93840042080017b020a68800424999000420800e17027b04805402e014002608005ad00291880347449f000080800713822260800a,
  0x49e5d000320673040004d33e24004e0d3cc800740800293025b40800a03f414005c07fc9c00660809397007958827602822c04d8081cd1100008481dc01ddc40006296c680040084d221000048804808033ad0139988014080b839000370801c220ab8000c0800d2102cc408054052ea800120829b930000fc8042091bf000740802d49003ad88030081c0e1000088806c08000a302107080580839ee700006080382f3390002408002f5bf3b28807008001992826d881340800e9b01d42082f20807d5300de54815e0960800060080015b00f640800a0800c2f27c6e4812e0801e950019d0801c0ead0800440803fe90200b0806a080009d8ff22c81640829dcb0006f48102113ad00006080c91f00028c80187aa25c003408571990000b4801e0800013900330806808000470bf8c080820800a3102d0e4800626d090001808029110021008008058d30004c08033250029e88032,
  0x4176c000e080316d0012c88046080185500e1fc802608009ad0295108034080061fc517f8802408000e30b23e0807a6b6a4c002e080109d100dd0800c055de800020800107883e648006080069d002f98807243e9c400760807f61000bb88062106024004801a66c000c086a07500002c82288309fc00640802ff5001d948012080c635000450805008008210e5130803a1c72bc00200fba7400102198c4003c0695c40072048ba000122d62ac00480802683001fbc80600800a6700278481e6088dd8500012084fa01f47400100800d7900194480180816c0f001d1c8002080011b2263e8800c08008a501c600801e03ccdc00e408008bfb7c44c8012081963d0002188004080c4eb0008d0801e05bd64001e081ba87001ae8803c0804bad01b7e0803808003d1010970801016ffb000542c1b28002408001f7080056500fea1007408090730011a8802208001df009ad48012081662b0003f08030,
  0x29ec4001807c8ec00845617e401c60800b15001488802c0813d4700070081cc0cee08003c81d950006e7d01ec002e08000c502a3d88320080a3ff0005a8810808001e72010f880160ac68f100000c80060800481014550801e1df75400441d79bc0028080103f02c814805c4b48bc0156b1699800780802923005338801c080058f01fef080140801e4d028e8880642cfe20005a0a431c005c08068ff00436480300819f03000e748016085f60f000198804208001c1142524801e91f6f8005608383e100010c838a080028102aff8830612637c00300810c4b000164801665b0b00054080434f054a0880360c4ecc0048081a0ad000d8c80060803e870376e0809608040670041648036080016100b8c8800802ecd8001e0801f3900086c800a08003a1042af8803c080008308000df0317710012080005304617c806808016930a7b6480b20802615002a18805a02cea4002a2a2af00006,
  0x7ce0c0036028200005022a7a000100803857065f408162354d5c0206080683f000650815a03057c00c839d8f400240800de7011ee4804c02f544005a33d128027e06a7a4000c08041bf0028648036080ec51000808803a0800a495578ec801408001331de0f480460808b07001410805c087fa83000148815a0801d6900a8fc817a0801c2b005fd0801829b320005a196bfc006e086a7f9000070801e0848eb70001ac801e0806d0f0017a880240802f0b064d3080160800133061e54800801d1d400280800b1b00593480b603a22801480800a6f97ce1883a2029bec00ea08267c50007b08174080003d851148801e0801afb015cb4805608000bf0b7160802a1a8cb40024a82aac000408001014d81c480aa08055b70016288042d6d284002208033fd000ea0806c094188002662bd0c018c0803b530052b480c408001bb9994a4806210bcf80004020010001a,
  0x4697ac0012080033d017ca0821e6f46dc00ac22cd94028e0804327045d50807222110c011a080b01b00c438801e081069300330c802c17077c0006080004f0320f88022195444000e38bac800600800e170108e880060753940004330e7c0174080266f004b3c8122080017502334880ea080be93004804802e04864800140800c07a09880802a0849987000254800a080020b08002e70082690056177f94007808eb45300004481560efbf0021c08c848026a03083c0060080032b00f7dc804608011c50189a8803c08037a300090080360802f570474e4800e0610e8000a08011fb48495c806620ffe8005a082a3c100033c80c214a9e002048817980010080529d001608800c225ea0001e08032d10006fc804808a75e100009c809e0800a8b002ed8803003a8b8001208001b723b60480220800e8f52f65080a2086ddc5000024808604b400006440b0480066,
  0xb283c0004e080cad9000744805008021c70067348018080220304427c805a08071fb014060832ead70fc00360810a030001c88192259f74048608012b3087dc8807a24ed74001cc55e0c000c0803c65001b24801a0432b000180800a57253600801e080062b0045048012093d3fb000020806c080073788619880480a2ffdf000008808a6aaa04000c0802e93014af480520800151080098f00cb890006086b64b00003c8032085e9f900002880940803983031ef08024020e080074080150b000e6081cc08003cb77fbc8802c7bcbb000b80800cb5820ec0800e250d9c000a063030003e0454b40090287524004c54543c004e31854000f6086d66f000084802a08006b9960f00816a0802ddf000af480241e2e4c00720806f53010d00800c080143b000b78800402bce000d20800133080041b027c3d00924b4748006cd8f5c0002e15b8d4005422aab4000c37953c0030,
  0x641d44006a08000170800067231181003620e434005a0801337007aa080320800e9522468c814e080048100c5a0804a0810f0700016c801008002ab30567c80f2080018d020fa8805255581c0032080017528eac0801c46ed0800aa080170f074edc800a08000e506612080260389e40088096dca700000c802c13af140178080363503f684801a01d0d8001e0806f1101ca0c80acd357bc00a20a15b000143ce9a8003c27d130007205a5fc003c05c114002a06de20000c146788005208000e501d274807e423b28014a08009fd225a748162080103f284df082c00800ffb00547080b8080077301032082780413f0000a080009d2e7a2480184e11f40002180448000408008bf67f4a080260804d95037ff4804e080b63900039880a00800043080032b1146a9003c0aa64000329f473c002a0b0d5ad000008801ea25c54001ca8a3a4000203a4500028,
  0x801511000cc0808a020cac0002080267b00180880048186a000780801ab900b910801e08004bd020b74800c080015d22c11c800e0800c9d0016c08006292b4c0018080d6e100115c803a0801a7b192390810a0847e3d0000ac806405a3b4009244eed0014e080085f20c2748600080253d0028d4806e081c6db000c28803008014bd000e0880160841b07000504800e5a4a50002409cdf99000008802e080adf5000744806e742f70002a080364d00055c80a81f22b4003a08050fb0005b8800c201840003e080491f011bc4801260e960001ed55ad4003005b9c400220800329055ec0803c1e739800e4080028d135600800e02cb4c004208016931bb3e080ea01c67c00a839fc3400940801b55001cd4805c080023b03e78c808e0800047080010f041f410068359b30014e0de2ac00140800aab534f348492081b3b30014088028080dcbd000468804808001c103a5a88032cd153c0078,
  0x818fc1000e9c800404ecfc003607699800fe089abb500001c82a608001a3030c508532045e3400140800d1f001d9c803c08115e700017c80041efc0c000e07d9c8000a0283bc00ba08004eb2de8e080c204f994002246c848005c087dd65000020808a0800185172754800a0801fe1005a48801a0800f5b00257c80160800c6191de0880a2080c48700105c80060800083036af880060538440030b9c66400020b6426b000008805e6cef04006003d1f4006e56264002e20800d851f77c48142785718029c0809a0f003ec081e0080099b011b0080a00800e2f007a40802418ccd8002a0baf54000c0800a97014ebc800808001fd0b336c804033c864000e0803e23005f20802e3b7d5c001208001cd06d6e080aa12e494002a0f8938009a08020770011dc801e136038000c0912300098080022d00ce80811805c1f0001408044450008388034,
  0x17aaf000f004cb50004e024f04004608001b10347888008080008908005cb055509019e8c9384019608010a3024f308014080ff49003c088096080007f147ed4803442fb9401d4085dcf700027c81140d1cc4005a02f8b0005020c2700060c0e63001fe989914007c860d3c008a083c3a10000a880265204cc00ea01f618001c08005170037b08008080018508002e704da8100640800305007a58804408051a700cef0800a079efc00aa08000f10159b880ae080360500149c801c1881fc007808050ef000564829608090c1000928803c0800cf10012a081e6020ad40286034638011408005cb007620801230c09c016a08007451930e88004c1092000240f02580020080089f02b288802808001390dfd88806e081f609000d3c80301b556c001c0800c0b0a730480360ad53800380800ae50f951880423cbc6c0022021e70005c08001eb61eba88096,
  0x562f700022080425b01298480080806b570004f4806408015c501857c807e08291c7000c78801e080059518e18480cc0a05a1500000c8182230fe00204086907100006880c62072240042085eb8900003880880816f690000d8801414359001da2e495c00460802683008c70801e08057b50023048032022b70005e080024b08002930070ed0008337d54002802a86400120800125024390802c0806bbd0066c8801008001a3011e088024c626d0005603cc1c014e02ac780218080067f00c9688106c8d1a403b6080051b003680802e08003d722098c800e09c668001c06a1d00018081da4d00042080ba08009f7130c2c800808027af040ffc80341771a4005a08000e36bd0008002d7b604004c0bbc1400a4080baa300082c80241a1fdc002e0fe028003603e73c00325959880018080103d025ce8803a03cec400260805219002c68800408011470db2108050,
  0x8195df000b58806208113bd003efc80b4080e6cb0059d4824c04516400343be254001e0801807004fe0808a08645bf0001a48012081568300076880240ba2a0021214f1ec01b6080bee700031080c4221cb80020080026b03b498800a0834d830001a480480522840012080f17b0003c0800808bf90007e0800ae50056bc80889a55c4003e0801a3f0d1908802e080e68f0002dc805c0800eb1015b44802208007510554d080120a6adc01e2b3eda8008a0801d9501a5dc83d213e4300030080120d009b908024080017f0800239021249000408002e3016e00800c080001741f2088048424ff8000c08005090e2bc0803c081b22d0000d88030050e680014080303b002cc080a20820171000164801e0800c5b037840805814bad0002a01e96c00120800067353958802a2022b4000608003d7055fc8809e082e7b700019c804008004b101a544802426b67400180e06040030080636700030c828a,
  0x1613f401b210ba4002b20800f6701db4c831e2af6a0008a08008411eb7d4809601df60000c08046450183388016a4a95400321a3c380004554730002c08007510ab4d88034080094d4c62f0804a9f44a4004627cab000367421dc0012d19ac0007accd61c001608000c7090660805a08003b30ca1c4802c0a1b54001601c63800363b81c40006080023b4ba7d080440800f590c0ec8806408001fd01dd60805401bb28026408067ab021f3083a808026f5006360836001cce000ea13a6ac003608002652d6a208060080931f004860800e98b5a4001e0800f5b0ac2b8800c09e92b90000108006080ab7100611c8016060be8002008014e70028588042042acc004e04a45800160801e6d0e739c8030082dff100006c806e069530000c177cf8000a080035506bd3c80200801df9003b0c8048080085905c37480300814bf3000ecc8106,
  0x43d9c4001803eba40018080016f010fbc806608011f5005fa0800802b87004aa18e6b400760ca71000960808821005c94809808007e100300480120805a9d001bd0801c0805d4f00c6a8801a081e5470003dc802e20c268002a5cd6e400500aee9c00120801e2500c0d080bed8f75c000c4c09d400243ed4140086080044501d068803408021410412e0805ad851b40062085a103000098809c961390006a081c28300026480321054a807fc0801b470e1540800e080398b048d4c802e2f5278000208006850ec554807c080305b002cac802608002ab009b8080122d1edc00549167cc001e0800373004988802e04734c001e0800a81005820800ea6ef5c006c0804955000de4800c081823500095c809c08000713d15e4800a080033700e53880120acf1400020800125080015b0a4f6100166ec34c000208038b70187f0812008003c70ccc5081020802a55033fa48064,
  0x19cfd4006c024bac001e080019101a8c880440800557096aa08090080014b0b060080460c8e2c004208001250bc4308014080037702cb28800c080383300aa9080460800f4f00903c806e080ec1b0042f880580802d4900b0b880bc1e3aa0001e08015172120d4852208060df000ce08066029fec014475b6bc00162572e0000208012790023fc800a0801f7b029b9880122c856c00120803347023f40800c01f33800800802cff000d788048024f68037c080013308003d1029761000808002a103791080be08060ad0017ac804e18601800480800071035868803e1cdce4000608000ef3382a0801085284000ae0818e870005ac8018099d74000c0800755022d7c802c0fb6fc00c026bd6c008208003dfcdbcc0809062382001d40baac8008446c6b00194077668001008033410558a88026096f10f00001c802a0802fcf01f13880600cd5c800660800b9b02fcbc8058,
  0xd6a430009c080075708ef088018080587b0099a8800608001b108002e3041b2d0036170e500164107f98035a083c4130000d483ba110de000280800313014df0800617787c0048080014b011b5c806e03e7380034042e700012081159d0023dc80320204b80004cd2660001808002c50051308018080006d08000b312540100080798b0001c0800af100367880380815f43000508805e08018b31312ec80fe0dd8d000065c9c24000ad6c350003e08004c700777480a00805c4b00684c800c0804c670077ac802087145400760965b8d000030807e08008710356f481a430f324011408005f38846ac80560800c2502ae68845408331af0003308036082966f0001bc805a365430004830240000080e0b90000c080074f008c9880b20e1c54001a0218c0014e08007b5019c14802043e9ec006c07ee840082080017f00f0d8800204d8ac0042061d000022,
  0x60032c002e0807dcb009ac88044080009708001af0267210082080b3f90003e4800c01a13c0038664edc010608000d3053e38825a2290e4000608ca7590000288076080035f0058bc800208008dd003778803c01a720000408022730006d8802602698c0078224c0c000a8b45c80026080058116c5748004731b14000608347b7000078803c08005a7011c10804e082034500023480140325e400663f56600018080412100cd90806002a850001e13cc0c00c0052174011a08001b7080025f01ca81002e0800c910041dc813e01f9f801221b1d8400ca657390026c18e278004e080de19001394818a03ba48011608055f3006874802208002830458b880740221f0001608102170002ac80846c399c004a0801e4908fde8816229b154000c71f8b4001008000e509036c80306760bc0056da4e20006aa3e42c0062201158004c,
  0x894315000060803c0801327007fc8804208001cd0095dc80360455e801440800503003ab080aa59fa4400300800fa302d10480180784f4001e080268f005fb0801008000e9080041b01bd51001803198000c208089ef0003648046ac9410000c0801da700a1b88048064098008427bac0004eb6724c00740db4b40010080025908008e1006445002408002e76c258c800c116dfc000c0ef6f4000e0803ffd050d88804626b56c01460800dcd01259080e2049d0402e8030dbc001e081a2000128befe40056067670002808009592a798080200801cc9017840805255239c00320800cbb75b06880060801085131404801008008db0478d4801a0800551002a588076080043f0117fc804218d7b800c608008ef0ec72480020800fd100120880180804ccd001e68803c5660b0000a0819907001a9485d216b7b80018080032b313868801c0771f00008080668b008800801e,
  0x4faf8003c1ea9900010080016700d2f080120800a631f7c7c805c10499c00720801f0d005dd0816604dbbc000c19dc7c006e08014592ded10842c0806737006cf880060ac49c0010080138b01413c800e080b795006dd0802e048e3400720dc290002a08018f5148b248036080dea7004b90803614c6c40032080015b08002ab0300a100040838f0f0000a8805004cdc8004e0800f0700161c80f03b494401380bddf9500000480240800955506abc801002004c00e4080015d04f2fc8024557bbc004208007e1023d90801e0802e6f0a9c7480120ba0300024080040733262880060800e2f01f2e48030024fe4001a080bbf900107880f008301d50001d8800c08ae74900005080220a9b6c00180f636c000602259000060eb7940048080775d009444800c08002871d66ac8032170648000628146404920852ed90002a8803608004c703a4d48040084530b000204801e,
  0x805a6702ec40801e4a9ca4007001e1ec00c2046520003484e658000e67a83400760807735007fb08096083ef650000548096043fc8003208011d10026ec803a1ac700000e0356b40004080281b001d7c8006361710001a080664700e63c801c7b755400fc080092f0084e48012080044f51d338800c0800209080028d00d6b1001808a600003808b8175000050827a2d27fc01d6149b30003c08041bf000658807e080017b0cbd0480a0d9c43404760801f670393b0800a0e0304001208009550516a8801202382c001e1d9a78001452eeb0001e021f7c002e1ddc480014082825f000e30801808009f700a7e080160559ec0050081607300015480ac02d81c0042084618007a0800c11037e74802208046b1025a408072085512d0000fc807ea36020008c08162110002d8804608005cb7b0e4c8108080009709318c80f001e4a40092,
  0x6125000360800bf503c374803c0248a400460805bf102b74080960800b5108ddbc805c09bb5ff00001480481239ac001603726000320b46bc0054080b7a900032c804802d67c027408006bb014fac802a08000c1088608851cd1eb9001b00800d2b001ef080080cde20003c0bc438001e057334001046c074001a10000110800097d63dc90048244948002408002c5005cc080524390a400720800abd003fa88050398d38005429f470000674d5d4000433ce0400140801c8d03d7a4803627fe0800f008009250022a8801e087e44000a08001a30220c8802a726444002c09f28c00100c4e54002c050fd40078d2295c001808003ad00741480061f9198006008000a7020818801e0fb2b4002e0806673002490806208030d70015ec806061a20c00ba08018eb004f8880dc143340011602348c04aa,
  0x804b0d00154880980516c802580d9948022008012cd0159d8807a08005570a13748034081209b00018c802039724c001e01ff6000463145bc00301ed71c00303801e400140801223006d4c801608004cd03f900802608002b300a94c80660801a2f00330881d83902e8027010efd8001e08164110031d4804208001df0ede28801a0800013080010f467a9500040801025035c0480260aa95000581ca8e000ae08342890000e4800e4d2898020a08013ed0678f4813608251c300025880a8080aee50005b8801e080db8f0029ac801407dd1c004001e15c003e08145030019e8801208062210021c4806c0915eeb00001480960df7f000160800df330bd3c806208001df186460804e658bac0022080008b09a2c08026081e6e3000154802a0804511004720800608282970008cc809c808d1401d20800071080010f0c84d900ea0805bf30002f481280bdb14003a02aa200006042b340032,
  0x384f0000c2a25680066039e9400c206176800f008003b908004a3010a99009c080038b053170817a0b669c00c008050ef001f0c800408076b50011ac80ce5d8168003a025a7c000602878800560be01f500000480400800053080008b04740d00de08256e10004b0803208014bd04863480820805b0f001f68805402b620007208014451ae0bc807e639cc0001e080050b0c0a5c80240800a3900362480140812373002ecc809a25f0e0003008005d501a88080560800b8d002c8481b0aeffc4017203cc3002000801dd7002150802e08008e100cf84802408082490001ec801e0802e3700303080140800eef0094a88010070e1800084a20580022080dc39000edc803201d57000120826081000064803a080748d00103880540349b00006082201b000d8c802a085af950002d08044ab12b8002408093950034c0813208000b30acf94801c777b64012e08428c50002a8808208079cd0064148156,
  0x37b8e4000c080004906953c8016080091d02f3e880301d4228002c08013690131c0809a081f4930000cc8066300000377c7c080e00804c4b0005808094741618005a0802ee7003b94807a0d2f700448083c2630001e0819297b0b400b60805d6500151080180720e0000a0800d1f1dd504804a4d2c28013e03226c010c08001155ea1cc802001e67c0018080a3a500112c801c2c0a0c001a0801021002c4880100807fc90007388074113b400046082df0b00012c800805cffc002208016eb0034e081500345c000382545f00028080004708000590a0e01001a08002813075dc800408002c50f167480140f5cec004e0800a61001f0080f6080215f0015d484302b9134019a082c7530002808012080029590790c80e2262e18004202844c01b80b354c0048080015b080022304332500067f9b98000408004d50fe700804208014b70179dc803808040870026b48004080f2ed000864802a,
  0x803a13015508800608001af6fe954808401a7ac00040852f810001448032082734f000c988004080001d080006b42a141000608004c1017814801a05f500001855cd90004674ebe4003c08020b900267c8026027280008e03a4640062043be000fa0d08b401e8080489703866c82fa082746d0009e8815a08049e500377481ec08005c906d164809e16d8600022c9924c000c0801e3d003dbc8024244e9c00362f1150001e6600b40008080bb690033ec801008001c90da784802c08a775300003480240251740084117c0400121122f8005a2c728c006a08525d1000030808a1d061c00620f5b18000a080b82b0025bc8050100001f4a914c805a7d4bf002e80800e3b004840838e1e072c011408004d506e6f48036081cf2b000750806248958c00c661c9c000460800bb7110a6c807211dd5000083259c0002408001eb007b88801e,
  0x80f8b3000188805a01fd5400a008003ad199824802a080341b01fa10803c02c2f800609b0028004808028ed003be881280b20780010080ca37007098808a0804f19000414804e080a1050018d881100849ff10000b881180802965029148813408020510304d0807c9aa238042c080029505e9e0802a085cd2f0000cc803208f7f33000038800628cbd400341b84cc00660800de5006fd8804a07093c00160802dc50007f8801e0533f400200870441000184803483334c00263cbdc8002a025f9c008a19a590006408005e70053b880b408005ad5ce92081560800f670018cc801a01f040007002cbe0001a088886b000074804208003a901b728804c08062d502445081520802d6108e6cc803c044e04048a40b1e0011a4e2f94002a099a9bd00001880440801ab9035fb0806a1dc0640002c66e48002a0804261000634811e0800e3500121881a408008590265e0802c,
  0x800db70010f080a014d81003ae057a2c02ea080013300e4208076058f44000c080015b026d54809e3eebe0000a08c0e23000024800e080263505231080784b5fc0001e08032150067548028080044f0107dc801e0802a2f0237d8806c2800003930da08050081089500028080160800ab507cdac801a0804b3b0017608048080222b00965080666848fc004264fe4001e408080030004988062023a64005e705f1801340209b002ec33f3d800080800265080041b01b4e90072080010701672c806a081b1b50016b0800608122ab001704805618000133638c8800a08001330fa5b4801808002f90e0cac80620801fb5143a50800c03df88007cb887200050081a915000580806008000f102a3408058171630006e2887f400e40801f0d03361c83001f04bc000a041e68001e0bb9bc00c208061cd020ae8803408002330a9890804408003fd0b08a8800a040944010a0801f850248808054,
  0x83091c01a60800fef0606f881240308a0013e0808d79009a748188149384013c2a599401bc0800b6f01445480740b281c0028087c807000024801a0b72d8000a0ce3340026d35f08000c080c4a5001340803a080ca4b006b04807a0e7cf80030171b68001c1cdf40007a283d440066080062b014800801e7c1d4c002e0dbb2800c008003730316f881a008ddb804ec08eee19000010810e09cd5400040800e7105edf4800608087590044a08054080467f005298803c1b0d800008083a5ef00023080220800f25004464804e0218d00002092c9c500002c80b208020fb004c08803c028e3000120800083080011b0843b5004a08005e700a4a880be07053c001e080006d080017b0228c1001a08031f7025864801c103794001408038c5005e3480341f395c00b60801bef000cb8804c13be40007e0809fa3000a74800e080976f000718800c0800e350014f080c0,
  0x2eaa98005a0803335001594815c080a98500065c844e08003c71d1c60811428f84800022def6c001e031658002e08003a1308c0480140c7b34002427023c0036081fc7b00010080100805a8500b760800608938d100003c80540800fd905466c8006080074b1013a0804a080049d07f60480d608006a3002820819e346c5c008a08005b340be10802608001b70665b4809c0840d6b00047c803c08000a702ea74801e08011390025b8843e0801a6b00215c8082080571300e088801801a5f8000e08016ed08e5f480181d7b1400160804c6100051080560823135000334808403a69400062d15d0000c080051100548881360813b0b0010a4808608001d30324e080d0084b78b0000c08002080074549c904802e0ccf6000540489a8001a080063d32bbbc806c0800fad020bdc803c08008230237c4801808000950236bc800a465810000c080059f0c5598802c08103990001008070080413302526080a2080010d08004ff01c9150114,
  0x802a01049fb080260800b23a38a1c80344625c4004417d034000a0800071080024b052a41002408003f5006ee8800c08035990067208032037eec007072159c004208b0f80018081d8e7001278805c09d9fe7000010801cd41708001203e184005ac66420005408086630041e8809612498c007e78a41001405d06b0038e031344001208008690d2bd080060398c4007409970f90000148058088bd8d0000fc80720800565007728813408000e5075b2081ae08001151775dc8020080088300c434802e787f9800780811eab001ed8800e8d785c0012b420a8004e08168df0000d480ac7304c4004a08019ab01f61080400b6af000023caf3c0028080047f003ffc8012214518005a08eb265000024801821ff9c011401bb94009001df3400600e523c002c080694700034c802e026a780002038dc400660800a9702e95881b0,
  0x80bdb30001b0804276eda40036089e800056cfcddc0102029390004e038b6c00220f039000600802329006630800253833c0010364fa4000c4b1f2c00122825700060080c317004590806e1de4d401180229a401440439d4002a1cda18003c0d2ff000084f35e0016c0fa9f8003205bc4c012a13713000f208001a5080026900fe850132080176300776880b80517f8002a084d1a30000548042098580007a3d3fb400461fe300000c08006410860e880500807c930009688036086b98d00003480f64aa8900076213f240062080186718254080908df2e000280279f0004a078fac03e4080122300d16c80240802c5900178480b81169c4006008d324002c0802abb002ad480e4090af4100004481fe082c933000220803008001f7118780803008001190132a080340814c750002588054,
  0x1a57400360801ec5127278807e080013d00bdb4808c0805aef00043480782a896c007c02985c012e172ff00022a14054001e32d870000608015c5004f74809608059b101240882580800f5b004f3882a6041fc400b01466a40024026e6c007c080008308000b508a235001e0800e35008fa0804a46afcc007015228c006208b0580010080058f391008800e0524ec00f4081f295001674806c0803f8b004d1c803e02e070020a9f68bc000608008e9007990801e0836de10001f4805408004e1004bec80280801fe1005a6c806e080021d08006fd006c81005406c838000c08010e700244080d0136020001e196044002408ae34005a871b7800080801e4d00d2988558026cc8001c05fb50001e080062b5f6274802a0ebaa00032080015b1c03548022080137b0092e880360231e40032080085f05b5388294080017b0fcac0802409df18b0000088004,
  0x82d175000054800e08019db005ba880520f489c001e080968f0107288026080026b02c80c804e0806d3f000500828c282d38020a080a0fd000f24816207335002ee83a4bc001a0800c5fa08d008024730898000406ebb0003c080030500a4b880a41061b00004bf2158003e084669d0002a480300800cbb8beb6c802ab3cb280028999fd8005426cac000020803edb020ecc801c0800a2193d8cc807e08011632c5d2880da0800aab063ae48078183124000c08014b10034f480ba08000d30ad818803c083abd70000a0800401bd0801c2080f367001494808c038bc4000402a11403f2054730014a0802db3007b1c8070080010f08001390788ad009e08091850014e08066132e8c003c0804771005dd480a80800ce3004dd480040a0f740006169f98005cb831c000700800251779220802008d14a1000020805a1542ac004c08335b90000b4804408abb7d00001c804c,
  0x6a8fc004e035760007e47c1840096080002506c79880b6151f940250026814007e080352d03699081740800d873f8dd8833808012290667a8802e081e21b000bf4808408010bb2a3084803209157000240800175080085300ec0900362ab01400480249ec005471c5cc001e08041f3000ae8800c17935000a80801039008a40804808637e7000190804608258f10007448050084deb70001f4809a040f50001e080010f0df83c801a08147830006e080160800c6d00669c80420835b0002a08033cb00e4fc808cc9b684003a08fcc3b00003081860807d3f00291c81ce08030b9007d2880aa23902400b807562402300804f850123dc81f2073c600034020598017008184c9001d1880480a31ac1000008801c0a3f50003808311cf00016080ac11a918000c08011ef00c4b0800875d82000520808e750004bc805609a678500001080ac0802add02fb98805008000ad037028803a,
  0x719ebc0026776a38003a0311dc0048cf1fbc00660800b8943b648805a49c1dc000608002e7083b08802a18605400d202f7300024080d0cd0003d8800c08001eb009ab0800e467324000a08001376b4600801406578800060800e17003afc803008006d936d1b482fa02000800be061314002008010f100119c8066080a8d7005db0800a2444f4001208004097522c88006403d7c0006082caad0001208096080006d039204804e79942803aa266bb4013024c36c0140080035957a9e480ea5c60f000162e24bc000808000e3080040903afc500160dcc08003008ab5800c20d48e400e4021df4013e0803571000a4080d8b46e3000127a53e40016221ac000361a8b84002a08c280001e080148d0eb1f480140801981000f64800408001cf01116c802c0800f950afb9480160804b1f022bf0804a6f32d400a0,
  0x149d040018c7e86c004608135f500244881760855add00004c8034080436900066c8090053de400140814d710006148006082354f0000b080240887f1700002881240800011180000809e0803a030490ac807015f51c01be04403802e8078d88000a080078b00f75c802a0801cf302bbf08038832fc0000a0ce3c4003c04ac7c00480800481499074803e0ac4379000008801e08006f1011a5c833a080207d001608805a622014001e4f7b080066165c840008081f25b0003348078096f4ed000014802281577800f62e4ba40062080e35f00071880340800abd076b608018080238f08bd10801e0801b6b08df9c8014088e86d00011c804208075bb0199d88018076e3800120803d910006648028021e64010218a56000622e40ec0334084b1af0000548002dc4470001c0275b800381193f8013280a674030680fc6800d8701cc80022,
  0x800139080028d01a9b102500812f8f0017d0810408004e1a8dbc8815408017950096c081440800f590361f8805042a64800040800223023c70805c0803e41003fc8801c0829e0000605223c00020d54d000824608fc02b206e89800ae9d70f400440858bad00002c8078172304004e200f08006ca1ef6000180801bd1002050806001e7f0004007239000920617d4002208008e19e602880d20808d4001e08044bf00103880f80801c551dcf1880c051cb98020a080052702daf480040dcca4000c0ffec40072080b6b3002520800e0b510c00061c1e5801140826b6700019080d00d3f50008c08001f7031ca8806408004d50032d083a4080018d052c88801c08018f50045908020080b0b1000410804008016690076b08090080202d0015f080a2084dc8900021c80500486ac003404836c001e18c8280042174f9c002c926df4000c,
  0x800a8b0a292480140835b310007f4810e83a82000c689b1fc01a2080019118957080720ce85c0012b859d8002a080080f01b5c482e4080908500198480222ce03800680800e95661da88094080159b0068108020087944700007080760804f6702bf5c80080381dc00d20800d030a6b7082d4a34ad80030080328d000ac8806222bc640004824afc0060460a7c000cb91c8400120802b33000900803e49118c001e080006508007b5030e0900721e0f940072030f800016068cf40078122c1c005a079ef0015e08007ed54865c81480a4a0ff00000c82cc10e1ac000a8cd678006205df7c01b60831ee50000c882ac0844a77000170800a080065306d92c803065ac54006eb20a60001608d35d300006c80060800989006d388026086cfb50000c4801e0377200040a27da0006c06de4800082e0e6800100e7a980044,
  0x90e1010000148034080010f00d68c800602a78000140800a970e0f68801608008ad13589480c2223ef80004080b28b00042080980803c65003e3080163ae90c004e12ce88002a080030574be6c803c08055070017c48014080835d008c6c80464fdfb800c808010a3006088802e01e0e4001e04950000909004e0005006b2c000942ab59800620806c83000db480ac88269c008008059b100118c80480e135c002813caf400120801edd054af88066d79c04002a0801a9301a4188012080004f0eac54803c08000296fabe48036030ab000321c9b940298023a6c000e080006d0800191362de101b0080386f049040800a0801c7300125480ea0808af100d788802c081980027c080023b00cb088144b11f0001240833985000198800608005655fe9d4802a080c917000138801a080027701b484802a08039410059b08028d12680002a0804b430037bc800c0ebf740078,
  0x80166d008ab08010080701f00249080180800ddb00180080140800d2100e3c8808a08020fb0d0f3c800c044fb4005836a23c009c08000c508007d302052d0032080146b0020608066080183b133d3c80480906040100ae714c00322484e000460b67e401400671bc008e0801639001ba8822e0e979c04280800acf002f9c8024081bded0004848042accf00000a080055109b844802408000a308004a902529d0078040704002a08068e10004e0801a091b733000034802416573c00181bb0a40004081ef770001bc80200621a400180986440042080a9c10015e880d037324800560a30c4000c03f0ac000a4536c000e004b0800028043a7001640807d1b00c7d88148455898011c0800209076d60802e08d42bd00002480483793bc0020c3df9c00104131fc00860804d6b001c18806c468430013e14da1c00049e7e64047c,
  0x8002870b0a10807e0800755035ee48018bc923c005408026150008ec800a08168e30001388032080069d8cae2c805a08006ad08993080280a9fe00306c4254c00140804819003784802a073a9800540812b57000590801804e280003a08005f30f25bc802a08008410090a8812008001b7213f1882700804a0f0013f8803608000530fd53c802c10ec2c00300ce5f400280854e6300003c80ae0495a800ba04511400200801ad5005234803008032ed015af4807227adf0001e0697f400127725b000483ddb60009003ea400042080cd57002a4c8012c6de0800120801df9001b1c802a0804e000300800935014b40803a080065b0047348002bb0be8003c08000c5a458d080a2080003b08004e107648501d408001cf020b0c80700802e79012054804e6f5838001408003971b10c080841719b800060807fc30065b480280815a0d0000e4803831cdfc0082080079f002448844c,
  0x800649db571880181f1a780032080c29300145480d0154fa400320800e9b00fcb08066089f0c013008016db012dd4823c0be514018a02c5f8005602998c00120880b630000e8800a0800139080063d012ce50018080009d20ff7c80200810b1300403480720270e00310084d9830000c080f202aed4004e080092500e8c0801e0f70c4001008093400e60c0b780066324f740058d17eac002a093288000847972800400800a130068b8803e0800425725a448054080135702192c80d2080279b03049080526e76fc03720994c80032080668b00fe2c801c08a489f00003c80320803aeb003548801608018ad01c11c80660800a853a1a30801e36da04001a022d8000d6080575f0016a4801a332020004601de5c003e0801039018ab8807049a1a800e008127f7000368804808000430379d8804e0baf14010059ecbc0248030b140006,
  0x8159010009a080e23a1604006e08066950016c08004072138007a08004491b34e4800a080ca070026d080bc090238006c0801223002da0800c08502cd00008880160802ff90104ac800e082e8cd000100800c022bc8009a080017b00b2a4803c027a8c001208000a308000bfbfb48900320efd8c00060816f1b000958802201bedc00263ac7a8003008001190159088096080507700c41c80b8080100f0bb254804426f44401260801a17000ab8812c0801933009230843202e6cc01ec12c884004601f6f8007808022ed0bcd188020342758000a01b1bc00241b69fc000c080089b093abc80186857ac00140800a571d440c80220802ea303bb9880480800655150f18803c0800053072420804e194bd4002c08001b7919304801e08008a501cc7080a81962200048084b3850001d080f02bc250002827d7a000d208001193b95bc801e080004f0800061569c4100142a3c380058,
  0x80161900726c801e080036d0479d0801a080139301f44480100800f952bf8fc801a08004c792c408802253ce8c003801b544005e08017c9003d08813e08026b3000aec80aa0815af1002f38800c08254290006d080245921a800520a1e93300000c8002bb41a0007222165c006a08004275c8368836e01f36c024406789c000c08000f1080013d02dabd0090883cec000c02c40c0066b0ee18002a02ae64000808002d705383c805a0bb310002e08225910001d480d80802e1f083514802c0800e0904936c80220808fb30052988066080085f81f8dc801a08001c9008278801e087192300008c802a8e9ee80006043dec0006058e40001e05f84c0054030254000c08003df005ce48102080c8cf0004c0801605db4c00200383b400120802ff5005d70801208bea09000074806a105ac80042080006b0c842482a008023630015fc8600080013d080028d02d7a5004808002a50d8e648002,
  0x296b4000608080cb000688802a08a28c004006a2b400d80800d4f0202ec804a080007f065cb0802e023604001e08008dd2fbf98815805b958019e0801e0b0067e481680802f81000e54847a08781c100009880241c4e40001c080526100ed18802404dc4000562ffe040012381470002808002e7024a20803608c81f5000024800cc032ac006c0800f0737b594806202120000468b3fbc0008081cded00007c802a6b9450000a0800985001f2c801801caf4002408000ad68ea34804808020690015b480420804f19029b50800208007c300376480160800833002c408032870bd4008a032a28003a7431e400785b8cfc00603d02e400067e03d8027e0cece401b00f010400b8670914024e9ec27000881a27a00008187f10000c070af8003c4071800040080026505d30080744925780016,
  0x3f502800a80801bf700f168808a08000df016af481140800191080037100e6ad02720800329004c188318028468006008055070020d8800a31ddcc003c04ef540042032ad800380800f0d073e888058080175d0626b880180807591006648801201d844004a4e02e0003605dc04000c080c99d00017c802a080834d00339880be080474b00045c80300800683048abc80120800cbb004548809202fc4400100800b1b1d310c803e080112d1b4f88800a08024cb0f086480200800fe900a46c8082080034713df70804e08010a30f3f5482a808121e1003874809c24914c00ae0800233013bd082e0080008901bcf081aa080076d03372c800e0830bb30005c0809a0eefbc001a01fa080034080057701df1080d208006b93ae3b4801e0807d0300eb50808a8d690c0050080007108002a116b2bd0042036a180042080121f09f04c800c08011c507ff9c80b208011c301ba08802c081afcf001f00804008018b3004f80806608000e301aff48020,
  0x806521000728806c08483a70002808034080027726788880206fed88000408779e9000090808603b774002abdcc50007c1fe4c8001e0806efb015ec48002080013d00d1388064085c5000c221689c0060080016101070c80180bfb2ab000004804e2bd5a000240806aa300041880360801367000cc480060fb3e000720805d95002e1c806c49198400180b4a0c008208007cd0dac70806c059fb800260800eb100e77c801c0810e7100132c80327c53b000480800b65b6936081f2073d3c0072080004f080014b525cc9000601c474004c080944f000894805a08007510060c081b208018df000f4c819e08006d90839e0805802d87001ca9adbdc001e28d620002e0fcffc003c08a4c5700002480060a71c0005408032cf08f8f88030080031d0caed8800808021c7001ce880486a68b8003408ed7000060800e9500bf7c80020a76e00010080028d006f008054,
  0x2aad940192030f300018110ca0008c049df8004c08010f30bd0f0803c08b05c1000048802c0824b0f0001a080180802f29027670801e0803d3f000724806c0826c1b0002e4802a0805c330021f8804e080015100add4801844047400040800551565f8c806802ce54005a0802d71000670804c7554d800380807115000448801201fbd4003cca078400600800a9900e74c807e0807ed300ba10800a085b951000144800822d414002e0afd10003e52b41c000a080016105c1c080540805cf90007c8800808121b70001e880240806bbf0158c0804623bfbc01080800d3d18c35481862321280024902430016e20a834028e6ee1b80264064b900002081e265000b4480100800e6b0184448002097a4bd0000288048,
]

theorem S0 : RSFrame.seg 52999782000000 52999782998782 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414110414414414514104504014514510414514514514504544554545514555554504515114515104555555514514554555555555555555555555515555154555555545545555555555555555515555555555555155555555155555555555555555555555555555555555555555545555555555555554555555545555555555555555555555555545155555555155555555545155155555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999781991808 0x0 D0 7685 = true := by decide +kernel

theorem F : RSFrame.finOK 52999782000000 52999783000000 52999782998782 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414110414414414514104504014514510414514514514504544554545514555554504515114515104555555514514554555555555555555555555515555154555555545545555555555555555515555555555555155555555155555555555555555555555555555555555555555545555555555555554555555545555555555555555555555555545155555555155555555545155155555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999782 * 1000000 ≤ n → n < 52999783 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999782000000 52999781991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999782 <= b) (hhi : b < 52999783) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999782 52999783 RSData.cov b hb hlo hhi
