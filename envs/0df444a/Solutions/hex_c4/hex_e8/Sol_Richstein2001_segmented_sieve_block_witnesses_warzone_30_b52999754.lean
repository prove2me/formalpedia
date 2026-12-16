-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999754
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:49:32.203363+00:00
-- url     : https://prove2.me/submissions/51f21800-2fa2-449d-a95c-dd7e5d5ef082

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999754. Every even n in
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
  0x80132d001310810208019310224cc82fe157830006e08061e10037cc80b20800bb91ff2308062080033b01aa048022024a38001204d37c004e0808b5d00a578801408000a3c00260800a0803d9703f4bc800e1166900076083cccd00051c800c080ab11003bac806808002c5011adc803c0850f53000044800a080041b0231f08048081a64d000b40803e9b1e9c000608005e70027f8802808009350019988066045dbc004808038b70081548102081401700205881d60801c2b000a3c855c791e74010a0836cad00029080fa0847df700006c803e0801d1b0172a0803c08003f1004718804608005e7002f9480020aadd0b000008800a0802bf30104c4802008022a3070d448018081b9fd00011c80360805323001988802e080003b046914803608389a1000120800208004450087f4801812e81c0016082c64d00078080020807663000c4c80ac04d4fc001e0879b7d00004880320806a7501d1948004080521f016bcc800208001eb11519880520820f270001bc95ee,
  0x25bdc00d22ff9f00048025b2000900c55c0008808010b1010ef080080875b2d0000208040442f20001e08118a300171c80d845b82c005c0815b4100017c800a0805a1101c908801208000df2920bc801814649c002a0801d3f0a6440812215e20c00d80807d8d0044d4800a8a5d18005408003054e55b080120800043080005305385d004e080001f132f9080b632e304001008114f500063c803e0817cf3000208816c08005e702c55082582559c0004208007cf00a26c800201a078003c0800b99002a4080120849e010000648210b34c5c00f408018a700618c8006080089b0140b8806006910800da081e05300046480780bd48fd000004805a08005095a22f080b202d294000c07686c003008028ed00af1480a8080023900bcf4804a0800683059b7080fa49199400300af35c002c0804e1d0064048028080006108002f902af5500500801d99096fc480b413572400d20454a8027c,
  0x80455502861080120808b090009f480300803e23004d6c804008006a15ea85c801427ad0c013c08014751610ac812c080042d080045d00db9d005c08045ad001f9c80a64dff70001e0800b65121a1c803608c92bd000018809e433dd4003a0803c850121c8801a22357c0082080074f006780805008051df0008e08010453e400026080794b004ea4801808000a71a54d480d80e16c4003401e6cc02fc085eecd0002a4800a53e020000e8f37f4000a0807ef7001dd0801e067f44006e0839403000218801008000531365d8809208002f505d03480124e8cf004a20800133026acc801402798c00100800779025a1c80de085c98007e064e3c003603c9c0004ec5aa4400440be27ed000004808208051890252a88006845c6400146d1e04005e0483a800d4080006b029e0082a008003f100b3c0806c05bbf80030090e0800340668a000840761b80182,
  0x806f1f000d1c80ac082e95700026480240800aed0a736480ea08225fd0010508032080016f04624c80100808e75000f3c802c7c79fc001c088c1f50000cc80240801273002a24802a0a6fe00020a2bf60003ad7922c000ca61b8c00600800d1f270e4c80200802f570034e48040080073763465c807808035d5058b5480a804983c004e0800fa715646880440303b0001608001c1082014807a080952d0002b084420800029080003d1f92b5007e02c8b000060804879000c54801420f854001e0800a310029208064053f28000e0801efd00593c8016080058f12b79080aa08000b508001750fbaf5003c080a3a9000244808276d04000a44d8c78037608043c7001734808c3d4dd40034027ef40020c471bc000a51e1d800fe080280d00875c804c6362f400720975c0002c08011150ab058806002dfe80040081495f00148882f4287dc00132080016102d45c80b00256840036,
  0x80298f0144748022056598007e080025f063d44805cc537740166080139f0010688026107b6400c0083a4630005b480760f30900006c67a4c0008080078d16e6148030bbd17c00340801e130f98f48002080ef9f003388800a088ea6f000024809c08002f51031dc800c0811c9b0042b4802a080d891000f90804e5af2dc01aa85338000b0ba926005080802a9d0720308012034b0c008c080246704153c8076080263b016c68802c080d58b0001d080340adc880072080017f00f87c80ec080009d0330ec80a017528400243b59d40026080299b009a28803c08001b1141f20802e1eea3c000608012790113288030021078002c08000ef09b300800c0806cfd000bd8806008003b300c5f8804609a86c001e0f23a000080841c470002508112090cfc004204df8800200800bb70059d880fc0803071000710808a034ae400a208000ad399c0884c226adcc0048,
  0x6e07c001208001390e175080f208000111bbf148172696fd800440809caf00a48081f608001c90e8ee48120046a1c00b09933940004073fbc004409296a1000014806607df48002a8ca5d400042b3d34003e08016e12353c08052080009d08002e708c7fd00ba08070a5001a28800c08089c30098d08044358a3800840afa000028080501d0002d082fa0e6de4002022fbbc004c0800eb11847648050378304000a04fbf000684f59e0018401a5f802cccdaec0000c0800115777ab881b008002093042b8802a2e508c00300847d2300027480240801949000a0c800608019970081408076080010d0170dc80a205e5300042c105fc005a080f193000258803660b15400360cfc00000c1b50580054080008b1d97c080120800f0b06a29c800c080214f00291c800e08001af2d23988010194028003216f8f400f0080044304feec827c,
  0x80150506b97c801401d6140046081a231000ff0800e9f290c00d8159b2c014e0819bdd0000a88044080214103b5408010080009d035fa0800c01ace8003662ca6c004a0803d79002db88004080095f02f2808038080671f002d70800a080014b2a68ac801834b59400260800293118280813e2e8674001063f054002408424c00bc4b6c6402bc0804b8500f234840a08002230da078807e080a09d0006c4803c080cc89000b248066563128003005f188001608008411843a4802601c580007808015250dcdb080180800a81010c608016078e0400060800bb96777a8800e08009d90016cc8088080125f00191480140803e8104a3bc8022080008305667080683718c00006bef87c0118d8dddc00120801ac9003420804e080020b06c624802a0b65b0007a080041b04a0fc80220840d59000138804a075c7c005808009435527748062081bd2b0000d0811a08002d73be78c8004,
  0x8946d90000a08028080277708fd90804e080c8f9006ffc807848a59c00060800241121578800808007ed00c2f880160a0581300000c80140803dcf012604802407c6b4010608134b7002640800c02f0b8000ebcffe4002e08005a72a8df0804208009e3005064800e0720d001d4243458002e02337c002c08030b9069f2c801e08008bf002258801c4e0840001808014710060308096080019108001af046ee5000808003773c712c8010080026900bb1480541318740120080f72d00029481040806c350006a4801c1aa7bc000e075370001c080038f118b18808a081889f0004bc807814dbac00200c95a4000c0532e4004632b6b0003c01dbf80020080b50100180880280807c8b011cb880320801115006d6c81c608001c902dbe882c60802f7d04bca480ae080058f00f2b080a008069470015308030947910012ca197a80030035928001e0a0509100000c8096080017b0131d08066,
  0x1fd294001e05da10001c08070c7000ac8800808043c70391a8805e080a9a30035c4804408003a92e8b3c80480801c45028d7481480803b450167c480da0462100016080011b080018d1741d50134080010f0952e4831c04e95400300852eb500017480380801ebb048a0c80100803fad00951c8008080013701150c806604958800060801b5500233c803c0d717c00180845f4d00011c8030090deaf00002c8070080035900a74c8018084af9f00014480203f3f2c00901e505c00580800d87007c1480da72f830002a1f74dc00420800511010fe881300802135003e88810a0801b7f1ebb4c825205a7a0000c080038bca7ba88006080a4ef0004c4800a080002b123e28801208000e375002480a208001df262500800c0802c0f0052c880485015e801460800a39003d0480ae08002c50180d080ae087d6390000d4801608072a3012d6880ae033a7400780806079000cb48030161f040032cdb26800c0087a8090000f8827c,
  0x97761700002c805801a43c004a080009d023e00801008047510023a080960e3a6c001e4233a8000c08142bb001320801406c998001008038d5037c68803e0234c400760b2a100032080127100a1ec8048080044f00652c800401bb64001808000b505f0348056080b1f50006088018542af8000c0801237001130801609015c001a079a30006a0800a4900228c824c081898b000b4c842008009a3194d0c806e0898d800840801085015c20801c08728800063c4674001e08562001a4080210d14e3c8807408000e57089b0801802fcc0006c1935380078080993d0059a88024081103b0020b0802a22e1c40004023c0400441a6894005a0814413000158800a08005a7022dc4808a08032a7005550806c0800581341d48802c14be4000482ed4d000220800dcd018534809808020770a3304802a38a908000a0800f430055a483c80801b9d00440c800c,
  0x86cae500002c805408f59400160801345002da8801208014b100dfa48002080059f044bc080301ce9200042d437ac000a08003774a99e8800e08000a70163f480100ae8c4007808034bb0330e4812c0800427050274844c081d9e100025c82c2080051b022668802c0801bbf02c1d0802a094586d00001480340226bc0012080010f15f45080540487f800380855a0b000208805a34e4b4000c080276d000c8c801c081e60b00030c803c080110b00362480140b61ac00460804c930252d8807a080025906c3dc802808031f700732c80120800a31557940801408036b9001f18801605e3d400e6bc0920003027ed4000400800d3d029dc080420800d852ccf7c8014098c74002208009e30076b080380818151001360801e08033a100058c802206a9e0066e0f5974001608025d9000b28801e080007103ef4c800c0800239335afc801402b13c005a0baf0801660802f45006864803e31bce0004e,
  0x1b3900006073674001e082b1e10001c88006081f951001284807242b38800180801247114a38811c020cf00012503f0c001c0e3c640020033b6c001eb00068005805a558000601f29c007e08002870cfa808032134c8c0102058a7800f608060df000c7484365efbc000080338b0003608043b50036dc8064080685901c5cc807223f77800326acfe4004c1be1540042375d980116082e2730000ac806aab1ed8001e08016a901c2248024080002b08000c59336cd00360807a80030060d9801340b59a00022540fe40012081d3cf0000a8800208052c70022cc803c0803127003cc4807e0a0780067e08054410214b4802e08021590023b8802401c0e0006c0800107080013d027b5900020807897001034803c0801a210cd5d480540800ae700dc84802e589098006008000710547688068082df8002e08619ff0001a48170,
  0x136c4c000a01e120005c82ac0800540803d73000a40801808000257f3390c00608001cd00a094801202066000060426dc00b4080f99d00331480341ff374001e080038b78d368807204e51c0006084e03500007880080524380048057b9802be06934c010c038694000e230b880042080100f0cddfc80cc3a279c004e09bc593000010839408baba7000018824672a2540018080004908384480261bb5600016080166d272ae4801802730c001808002690e2d34800208011d702e5d0805a2931c40046089b171000030806e24f9c4000a0805cbf0125a0801a022b640012080d6d90032f880a6053754001e08044a100888080720fa65c002a1b59b800ea08004430043a48288080e135006c24800208007eb039fe080180383f00048080015100a96081301490400014086bad100005881d43919f0021c080037701251880c4,
  0x27b91c002001a6bc000a255d5000e07a2a3000100803bff032eb080623d7d6400e897bc9c0084080123101c53c80140814e870013e480161ee400002c0946def000038802a09cd9c002a0801ab1022900800a3dc374003c0ba114001a32e9400016080047f3b121c804e08073e70014588048100001d42c31880020807225001d0c809c0c0f4c002a0836f8b0001b8805e6c29f4001208002cf51ee08802408000df010a70802a07182c006e22e700001c081c42d0005b8801e0804f6300078c80420f0fa801bc08001bb0202508192034134037e083a373000150828ec25c1400d802d8dc00266129c8005a32e73c000c0802ac50030dc8018c243ac008e08002815670c08050055be00012793ec40066138df0002208f604100002480120809b6f0011b8806e0801a510316c4801e080069d12bb70801c08003970379388062,
  0x8008f500528080688e95b0007c72fe58002066497800dc0800b9b02ea40805408014e7015528803c0803079002ca0801e0a61640036080284901684880c0060e280048080015b06e08880ba080011524a0748108bd0834052a03f530005a28c534002208000c712526880aa0802fdb003014802208003f535e38080389b7b30006605599c002808024cd01f464800c080098500d314800208de68004202d6a4004e0800ed5002d38800a08001af00bea4806e080227300ab9880240814b33000f808004040a28001408012530b5490801e01ad7c00220800287020f7080740325a80022077b2c017a080007105db108036081489f000da4804401dd74002a080156713d30880360867a030000c4805e19c8c0003e12d1fc0082080004f818ac0800627ae8400020852f2500031080060bd224010e05fc38050428378000243477e8000a,
  0xac8d90000a11d3e4002a086928013a159f7400283c239400a408010af00a2a480eed9968000d401bad80184080335f00249082a8021980003c08064c70010b88012089f9310000c4805e0801709010e188026544e4400041cbb34003c08a3e401e60267f00030080006d08000950d1f71004a0804f8700e98c80287c05e4005006e1ec000a897918002a082204f0001ec80140cda44004202ac88001c9f9120004a0bdd3ef000004806608002d77a0c00802208000c7029064806e1845a0003c0801b550f2cc880720bed30b0000048258083a03300040c82a608034bb00467880660affac007008216b900033c80421341d8003008001330af9c8805c08017b90562c0817a0801cb70008248096080538f00a2a080dc080b165000288803808025cf000638802208c16a500002480420803a67005fd0801408004070f99c880900802eb10042f880180b9d38001c,
  0x48a5000180805c0b001320803e10c034004808004e10a171c80a85d0034006408011a705760c806e2ae0e0001cc2f5c8006e08033eb005ef4813c080142f00bcf4801a0800137078be08028192f30000803e48000460802831004fd4811a0801ea1035ac080720955bc008c0804465003bd480880800d3f073014802a118ce000324ae5a4000c080e99500019c807207a90000401e8580001a2410b4003c02c2ac00d2039b9000822f8df4005608001a308001a50186810078450710007e0801633010d9c86ee080144d008da880121b741c003cce082c00443b185c003a2beba00048080f8dd0000f0800e03b38c000a01b7e000266342ec00280842e7100008480b608f398000a0800f6b0038ac81220818c7f00020080183dfd900112677a6c001408453d7000094801c0800e950032648020080165500523c801e,
  0x520d180312768e74004810363c0058812b5c006e0800a576559a88016201a5c004816ba8c004e08007c301356080360800c25007e6c802c235c3c00ac3138b4000808000a306797c80be42ad5800140808f690001f080282a5040002408008514b7728815208027190295e483ae0807f33000218804e03a52c0006c1fd500034023c580014dcec4002140801813001cc88044b2f610015c081bf91000268814e08009fd57363c8024080022308003f502cf35000c027dbc00c608013d501eb108042082df590002048012583488000c08002c562517080060daa84008007ab6c006a080160f0244b0800808003b300a3a0800a080463d0011ac8014081947d000c2c800c1d5e8c00ae746090006a080195b1ef14480260dba90003a085c2ff000294801210a8c8002cb0cc20062e080129700c4ec800e0387580048080103f0089088004,
  0x8034af014cf88070042768009e4476f4009a0694080012255894001ec5e5480020080b131000878804e3713a400a808454b700008c80ae1a656000a60886bc0050080179b03eb8482e81415e4004608018b9002448801e08077b300090c801e080b4c7000660809e08062dd021874807875dbd40106058248020604b8b4000a0800977006048800221191c001053415c003c0802a6500adac8032291508001210bb5400540298b40024045ab400460804f2500508880480efcb8001e0384b40050080157d017c3c8046902310008c058fe8009408000ad08001b101af1100780808c9f00024080fc0800083080022d16ec49011008003ad01c7d881ae0800f5300266480f2080050b007b088072680624002808033cb0103bc802ac67e600018039ff0001a0802c41063f4c807607905000fc0801a030205f880d408005d5076130803c,
  0x89c3fd000030804808043c70025e0800808006bb08006f70044510060d891d000fc05c2d801480753d80186080017b080063d00f51d028e155b20005602a23c019c3e367c000c080015b010bcc800c05d8940006080035f0099c080140800b890017988036085867b00031c8088080018501287c800e0802c3501520080600829c47000dc0801807e4d000b2125acc00141f0994004602c1d80020069db8004e0807901007444806c080058f004024811a50a65002440801e2b078d3881fa081106b00016480365d4f1800d80ad88c3000008800408005950ca0b08038080020b067400807c0800fa7001bd880c602bfd4010e080064d005fa080a4080191b033db8815a08001750645b480e6080738d0024b8802803c168001808007cd4fddd8804a08004ff08006fd002f5d002808000c10a9494801a080187100f800800a080112d1d93ac804a080254f0006888066d48294000c05179400280800c0b008bbc8026,
  0x3e0df8001e0802da10010ac802e0800d0f1c10d080548dde78005a08017a5088bcc8062080018d08e210800cc00548001e080403f002dbc8070080742d003fe48036083550002c08048070004b8800c0800061080033d0261e100100802af100f00080728917a40008175acc00a8080045d030e448028684ffc015e080205f00ec908004cd88280030080485900a428801a076a3c001e084e253000058806a0800bb702298c80ba1378b000f008112f900087081380225c000500805d67008ae084681800011cb57f0815c02e14800100800067036ac88090080bdeb005c288006080047f084cb48008080115901481c800a080010f0a5018800695754c000e08046c7009c80805208c2ec00060e99d000aa0cca4c00280803437062dcc80e004f214002e02f2b000a8188c40000e0801a030d7bfc8012513380000a5151e400d4080004f04282c808a0800757045dd08160,
  0x8139b50009b4801e0800035077a00803c242e68000e089adc00580818f3b000b7c8002080071f67ed8880881c61e8001e080057707a7e4803c080a421001e9c805a3e7e400084020e680018080120d102108803c08005d5040e90802ca530c8000608002578a409c8040080112707662c800e082cd1300059080100801f8500afb080320340ac004839d85c002a1487d80012083788b0001f480822d0f0000e430c91804be59bdec0030080037304b0dc8040082675300018c805007505c0024080011b080017517d465002a0801ec5009e608084064df80252025f5400d608023a70a0e4880380a6756f00000880040768f000622d94840040080009508001d32daac5003c084b71b0000e480240803daf03069c80020805ced000428807e0800119080018d01ca2d001025c5fc00180801a2d13bda480020800dff001fb880348fd030003208b0695000094804205108806940810a03001200808c,
  0x8041f30004d88016080170f0c023480207846940018080283f0035ec80360af750003008000b30b99b0805204bbac003864f28c00240d30b4014411177c00a20801c99155f6880580ea2e8000e081e7f70003a4803c05c3cc04ec4f065402e2080219504e4a88018029968004c080002f18858080780bf4f0000c08013c321f70880060363b4001e080089b32517080207db310002a08433f9000044807e3d4f2000161dbc44005a080007fc7f740801e10aa540014379b64001208016190764d880280804787001548807408002bd030b00806a08010b14cf374801808066d1002064800e1f2620000409e51e300001880480f94c800c60800167010c148012080048101abf8801408002950e96b0800401f4b8005408006f707a640802c02b238028208010f1013e6485ec01b3b40014084d4250000648064086634900012c801418c0f4001c,
  0x82a3530007e480cc0b7a6405460cd828001c02cc10002a08211a9000114805420d9cc000608001df075b2880140f9ac000424277b400a00818553000bf4800208005e708007eb002db9003402b47000c893118000100800eb1198de0800c0800ad9001c38805a094e99700000c808a080011b027d80800208001e711be14806c1d234c0258080046300e1dc809018a79c004e07793800d207a62c0010080064701230c800608004d508005f3003ac90036080337900c08480688562d40106d487a00006080016f0b8fec808602511803940802f57086a60805c479a68006a08002090092ac801a111c200036d678b400884f35b400420349e001ce09978e700000c829436a89c00480a42bc0006c4dc4000200800f4f00c380802a0801c8d03d8bc80120801609002458800c1962b00054081ead3000688801025f1b80036081bf13001ca48002,
  0x800161023718800e03f83c00180ce4ec0028087f2ef000144807826eac4004408eb3450000148018080077300218c80240800f0b0031c480580802b3f003f9c805c08325db0001cc80840d70bc00ca0800727d030f880920ac4a40064080092b0026ac80020800e6b001138806606cfec00061865f00160080026b0126f0815e08001c901b344804ea22a88006610f40c00ac2f3bd4026c061784004e08103f90021e08028035a90007e0802cb300c90c81fa0800e09010a2080c62c3cfc015c080009d08000b502be1d000a05fc5800480ff6a800320800a6f0096bc805808002a1c943d4801808011a50059ac80061821a800361a5fd40056080152b0a59b0808a08004557193ec8046080ca5b001650805408000830377e8815ed2d9c4008e08003fb03369080080800e350b76e0804e0277540120080025f71961480160802033016ff8808408008dd007890803c596fb80026,
  0x4d9c8005e01e7a4000618186000863d52e400363aa48800640806073002520800601b63c0014080080500824c80640807243001f148024085837900006c80060804c7900a9b0800c0f7f9800662bf8fc01508a9d1400140402f4005a08001cd0254908016080016739dc148012084da470001e080180807ce5004410809208eac790000648004080006707b774801a080037347b7b080ac080055d03dc68810487e810004e0802a970b6e04808a08000b50154c080520800ddb00990c80f0080050900558c823a0800829002418812608664ed000054819801aa240396cffc600020080f7310023e0800c08247af00008880220800fa100d7f4801a051a3000360800b9b3aa86c805a080025168e490800603e734005804ac6400620800e8f3146b08036236c9c00f0217cf4003c08084a9003b5c804e08000a308000e50186b10010170490001a2ad5d4000437347c0006,
  0x800a850d0368804e0cf09c003208001e702c198826408028bd017980801604155c0020080052907daa480302cbd1401380356cc0010081593b0000b480120801709034e00809c0800a970595c880146552a0000a0801e2b0361748006080003508001674d7d8100120ad01c002c081db4000a080037101d9d0800677f03400900804c01007a7c80480803c170046bc817c082409d0001348072082de6b000248819e08015410016848034080c8a1001cec80862fa15800c408000a30f9360811608077cf00357480ca0802975012ba080a4084e691000038802e02874c00423e13180048088202b00010880989e745800ee0800aa902cafc801e5dfea0002a0800107032b14806e08000b5746230801c09aab8004419a5f0008e08034a500f27c805a08001f7d8df2080f802b7f000fc2c261800785a8ac8002a02be74001c06a88400a80804e6702088c81220800b3f0053488360,
  0x273b40050080035b4f02dc80ca080160f005b68800c0800ac100e700802a01c1dc00385f869c001e080310900e600800a58f05c0008080187d000cf4803c080139d1abf9c800608168c5000c2880240804e8b00041080ac036048004414bbd0003094c6f000240dd91800f00808819001bc88178080433301b648824e0800e350017848084080033b0048d48028080089f07406480320805dc701246082ee199654017a0856575000050802a3a151c001628ce300072548f34002408006170096848054080178d053c4c80cc0800859157d34801e0a32d80014080003b04c94080120800c91728044805e080801d0073208182083f04100017c8004080015d25566c800e083c9730004a8804c0813a99003060808a084ad9b000054802a080277709055880920806ebd0099d4837808001f301a95481560958a80016080067f1d7f9c800c6ad15400aa05dd6000060802fdd03da54803a080279b000ba0800c,
  0x80138724f6e48030047fc4001a0800e950057888010080141b0029b8804408000c7262cc0804c301878021c0941f47000030842c295de801ec080170f04df40801805d870003c0dc33800c008358e1000078800c0800107083d0080060802e3900329480380d83f400120801357366260806c166e580066080648d002ec4800c0800bb902063c80180806427009f5c8028b134bc000601efd800b00803517023758803c0800d2d4a2040801c4888080038023a680036d99a8c00060805f350079608024080033b08003d1006e79001815d32800240aa960003608018550026a4800a0800071080016104ed210032081941b000094801c5e7274001a080159109f4f0839408daf8009207581402e601a088006208001d311164c80a232f1d00030080089b03e030805808037f3000a208006080019908005990106ed006001bd8c00260800067098218801630000035d681c808c08001bb0dd0a4801c,
  0xcb418003c080e3ff0044d0806e1ce6a400dc23388c041608008dd007e10838808032b30019e0808409f7a8300001880080804c8001c0800209043170805485bbb800440634600058080dc8500771080320950ec003a0eb5d800c0100006122dc888008053a08005408002cf107320801c080017b07339880a408203b3000b20806c19aeb800820802063007e3c81a608097b100189880282d0d3800240825d7b0005a080628b942401749f1fdc00d2021f70028e68d96401b608035990034e8800c08017e922f2b080120cc0657000004801608013d900cf608018027ed0005a084924002a080577d0028c88018091cac500001880d2446dcc001a0807663003520800a0801a110dcbcc803c18978c001208010790fe8b080503cb8300082080169300aa4c803608003d10044a080b40257e8009e01db3c004608024af00cb70805408000e9080023901a9e90006,
  0x8002870205748002089a5e900002880340ba6c00102082515f00119481100b7a93b00000480163ede70000608000e301055480264ff9d8000c21598000c608381d90000ec80045a360c0074092426d00001c80360800859011e8880600805461006cf8803408010af0a41f0803c082179f00007880320806c5b006374815c08132d90019e4802e146580003008012bf0262e080120802f4100605480c60802a4f0468f083a408010bb002378831e086589d000164809c080004906ada4801804ff04001608010a3012f48800c0803cdf024b4080c6080add100594c800c08035d5025af480aa080074f15ee28800a086bb9f00005480840840c2d00041480180817a1f0011f4802c08ac13300004c807e1512c800060b2a6c000a080158f0014e8801a080444b0053848040073ca4003008028bd00171c803e080002f08001fd07a0d90010080e2f3007878800e0318d4001008b254001e080047f006ae0803602a63c0096080025f113ce88030,
  0x51b8800607507f8006e0c845c00580804b070005f480320805aa3000cb880100800a21421578800208112b1002d1480481a6b04003408000a3080019905555500aa08865210000b880540800cfb14e570801067e6f00030703c5000200801f91017fb0827a029f1c0014981484003420d7bc008c193714000c0af04c00240801bf7000b84800401a46c00240800dd500159c8110a1543c02da080a30100c210813a0804ded000a4c816e08000c104c9a08052a27af40030080179f000a8c8012080002b080003b0a48c9000e081a02f000734811403b4c4000402ad2c00120bddf800300806b39000288800e080061f4a179c803413ff5c0044991bc4003a56b698008614b2ec00be081091b0031e08012b8cf4400380807735000b5c812c3528ec01720812b7b0038d0804201fd1c05d81f8f4c001e0263e0001608002ef0528848024,
  0x8074b700168880280800161012f188030069ca800bc1209100078080266500af40801808026810060b0802a081123f000364801002252400980807d3b0016348286b3ec20007aa680ec001c08055c90008f48032082a9eb000490805e0805707001bcc801e01d118003234fd2c0028092a1e900000c801e2ff95800b60800c5b0046e481a40801241372424801c080cb350001448048826b0c006c08003df006eac81fe096dec7000018827238ade40016080282103fd688032060c34000a080060762e1708008083d8fd000580802a08c623f000014807608000ef00f9c0801e08007c926dabc800e21e22800843b68a0013002fe8001dc04b27800300800355029578803c080121d008450807603177c003c0801afb08db9480b4081774f0000b480183ba00c00ce080715900020880a065911800200800a81017998811821a6f802a80804c5500065880d2080173311a3c4802e,
  0x165ea000a208f3f7700003c837408011d7077ffc81e405e1c4001a080011502de1880102db838003607665c00389014ec005808000530800139031c1501b00e219400205bf8dc001614b980005409d31a3000018800e080a5fb00a814806030878c00720791d8003008041b7056d88803408003fd2c0670803855e760007008000c1013b0080e0080beb5002840800439ef58008c260fe0004818bd7000120c008dd000004809008051b9000674823206109801ee145e7c002e08085eb0019b080080802fe7000b20806a5166cc00fe3ae2f0018404de6801b208031ed0017e4804c076df4002c0806553005e0c80549e6ecc000c3185e4000c0c13b4000c080755f010a0c8028816d740038080057701354c8016080183b00a4588002027cc4005edd6778001e080020b00f80480c010000673549cc8210080a03900027c8392,
  0x800bb9892ce080a808519ef00003080c00804e4f0013b080480800dd500e58080020bc402d000004805e080008b08c1c0810801dfd000560811a3d000bb4800a03ebb00006b533a4001e08005030158e880960805219004e6c80420475680014075cb00036080383304384c805a318cd000065fdee4005a08cd700094080a4d50003a880c8080049302d278872cd71820000a0805705000594801a08038e1075698807846a078002808005fb06f888800c08365590000c0801e080c1c30002dc800c241bb4001a080b40b0035988028080230b0156a8803208009a3003994804008018f50380c4801a0311f0003c0803cb500395881b01dadd8000a12f1d4001e0804c8d000828800202e37c00120801079058f00806a080093502850c803208024c50d6cd880341e05a00090b25e40003601a7e4000c198f0c001218709800240800fad005fd08012031f8c0006,
  0x80e1430008ac80320950b450000288028080480b0043f88152081e31300016481c60802335000be88150320388023c080044f04fc9082ac254ae802440898bb7000030804249373400020a99da3000008801e08001df07d4a48046080204d000ae080320802add000e8c8034273ccc000e352018001602583c000208076800580804c7300895880320801d1b173be4800a02346000b6bd2e0c00c401b36c0014080112700fcd480ac38c19c02240801a930610b481560801d630285c8800c196de00046081a197000bdc80560ed7180028244638000c0800017735b408036080006708006c5043d7d00780a589400b408006a13bf0ac8038084c66f0002448064081828900030c8032080033703cfa08390465ec0004e09bd5c00b81949c400140814a4f001264800a080098504f9c880541407f000900801087464250800c0f4ff8001e080071f004d7c80300801d7501deec804e,
  0x8043a5001810805e08005815d78b480080d022c00d00807cd500056481687610c40500d213c4000cb2c7d4001605c3d0002640285c00162bb708001808007790059b880ba111ccc0056110ff80016d781ac00020808b09000f9880367ff00c001806867400b415d93c00840811ef30010fc8042080028d04d4688016087d0890000fc81560803c4f0096308108080224f003ea08002080290302257480120807d77009ae8804c0801069004b60804a21ef5c009006586400d808000c16c3b2480780825b5b00007480ea0a4ae80046d255d4056a08053ab0010f880060803c89039d7480060802e2d070f808026080022d01d89c802a2c47a0003a087072d00006c801a93225800a0124248002636094c001e5a0890000c0349d8002805212801140d4ee0002a01d4cc0096080028300c960807ebcefd4000c,
  0x2a64800720391a4002407fd64007816d76c00660800e2100fa808014086520d0001e8800abbd4e4005a08b9ebd000090802a01b5dc001e315c0000180802239002070807427b5d8008a080156b0587448102091eb0003008051c1016db0800a08042f10028ec805a0800277080042501b169000c134f700018080085f0688e080080267100016081caff000594806c080813b0044dc806c0801105181e9c805085d7d40058080e653000144856a1346d0022e01af94005008025f90035448042183eb00006cd50740010450c54000eb6390800366eddac000c080030108cec480820800257138300806c080039703ab188038080a52900018880060b050400580a1a2400384b36d4000a080184d030fd8800605b6bc003c080d117006b1c8002080f3d10008f080940803db500610880d40804ed70006208076080055d0dc6a4801408027af009844801e,
  0x1a8c8000800800be9030e80810c122bc803cca0b9f000980800a7f00b4e0801208006fb5e27848048083235300005c804203eb58004825a2d80030080dfab0001588034315ab0000c08026c900d2a88002452d9401b40801b5912f0fc80aa02efb80022080006b0424a4804413c3e40006908c2000160801a3503ef9480c60813e1f003be880cc08002690a6cb0802004789000f6080096b002c9c804006957c014608005d107230882ac031a80005474ee68000a0c59c4002a080dc49000e1080180db540003608001a300e2ec80b008005ad00c89c807808532610000748046080285d0052c880389e8c48006cb036b005dc02a688001e2c46d40022080d2c7001de8805a87e64c0006436ed8003c08000e9023c408066080353b00378c806c0803f3b007d0480aa08016930372c880180800cfb002848802803e8f80012108dbc001e,
  0x800fa114d1d481f8080074f015624845c08e7ac0044089f68900001c801c01bc9c008a080026b050358800608020510b8b0c800e08126d70003d0800608029d701fd3c8012085194d0000e0803a0e4714003c197c4c001208028bd019c5080740812c770003b8802808001cd010f38801e0800469007c5c802c01ab84000a0252f0003208fc74002201f728008cc99b50006a162cfc00500a5c7c007208001c90205d8801e081d1e30001e4868e079e0001a608047170011248088b6ff040018080b2c300090c805617f7b8004c48ef70007408026cb0e79c8803c5575300018bb3e2000425b9564001c7fd3040024080009d2eaf4c8012bbe948001408008054c921080660807d030001dc80040803b8100e3f480180800b0327138c80c8084c3bb00029c80280fc174006208008db0993688012505394008808000d3020e44810e080098f211578806c,
  0x8001cf0eede880e601a104030a021b28014c2de5a000c603643c0010084e04f0002c4800604ba0800380800dc90011088016044d3c0006080028300918080325118ec0034080074b003e948098080058f1dd1648042080d98b0004008034d76ce8005c08004c70702a082c81fe8d000e4080035f09b8688044080183501c70080520801675302ed480021c8ed8002e735744001e080069d0783c080bc08011a10802a881cc08008ad039e7080ce0808f2d00397c808808664750000b4810e079ba801e801e518008ed396a4000c05df9c001a08109d5000bb080361a5714008e2fc5080008083794f000088803a05409c000208006f125efa08048080063d0124f0800410001a303ddb880320823bab000214801003b10c0008078c74000a0778e00044087b5e90000288028d3c098005c080391d0011b081140801d9f000bf8806003125802da,
  0x804bbf0023e4809a0800283044e98803e080b9ad004cfc8064081396f000114801e04c668005a09d595100000c803c080013925772480a8027aa4006208003771be3d880340800d2b003f6080080800871081d30803633fdcc0018080035900514480180dbf4400760800a490501188176082a18500028c80540811fe300012480e2080015d201d808014080877f0087e8808808038b700052880c60803059010fbc80320843c1b00009880b802698800b60803577003e74863a08228c700013880020800137033d9c80460800dd501dbc8800c08005ad5e3b60805c0a043cb00000880183747f80004080326f000b7080240863d790000a880420801a11002e14801808002810800515008c4d0014080e9e70008b4809a08008f9007f38800203c8bc0058080002506173480e60b75c79000008804c072f000122abf9d40016080080f133ad08140082f857000370800a082894b0004ec80360819fd500009080c6080008b0da58c80c8080037700464c80480811d350002cc8046,
  0x92dfb0000a0801d7b004524804e3132c0007a08002e300a85c80ae08052e50015b080120c6314009407ed7402e8145824021602e8a8001e0295ec00c804e8b4027a1211e8019a0800a39027bfc806c5fcc9c000c030154004e160b98005e080230b001e24800e08fbe1b000010803c080a3790007888036080127303e9d4801008024fb001d0480360773a0000608008710605c4801e068688000e2a6f8c00120801a6b025d7880ac08005db0139808006080058f3f19bc8002081424b002530803c0a863800340800bc300261080740811f6f0000e880460851e930001ec801e0800185080035b02fd6100c2ad5c84002a0800167098848803003a23800ba0801639005d4c800651d208005a080181d000e44807e67b53802e60e196c0012080006b056ec88002081d869000254800c03e63c006a2a6b880026080085109bdf48082924ee804a6,
  0x814ebb0011e881dc08005a702cbd080d24fcf84002443e4dc01300809f7300de848042080016103eee082c408018df0206b880ce33c65c004e080005303146080e4080ecf300039881ae2e575c00c80ce05400184f283c00102d80ac000e01a440002808002c501d490800e08003ad26d17c802285f770005a0456fc00125bbfa8000e0812121000374804608085a30006f0800e080560b0005d4804009d483f00000c800209f350001010473000120206dc002402a96c0284039df4008e080098f7c2cc080ea4bff6c0392045bd802400800335027f0880ba0800c1146a71c8046499878000ea29adc002208003590c5478800c0800f47022650800e32f054003a080017f2fab40803207142c00340b19fc0042490c50003678204c00420802d1d09e700803208019c701cf348052099798001e23e08c0026,
  0x80191b00e8d4802a0800ed5370740800e139bac00a60800971013cf880ea0818a5d00153c8048080045d00891c8012080010708002090122d10266080238f03847c80120800c415e1aa08034080034700e658824e0800cb9016d5483e4080277f0e591c8010080397d01f1f4803608008db016e78805008001c901e87880040802cef093660803001e000002c08055e7014cd8801e08162170001dc801c0800133080029502eb25001e4bc49800080801e01000c5880340800301008b80803008010790230a0805403df380074080006b02c3308052080130d03a0ec80027e530800540801979003f408036080046903625c818408152a50006cc8428080079d008bfc80900802cdb0046fc802a0808c8900ed5880340800f2505e6e080140803703015c288010029ad8003e549214003008378bf00004c800c080006727a8bc803c08018b91deda4804e08000df02aa7080401ecff000060808b5700090c80c8080ebc100023c800a08009a3056fa0800c02320800180800125019ff88018,
  0xfa28c01140801a4d00182c8004035acc00020a2b48001c0800397d66590808437b1f8000c080e6bd000390802002f1d0001ea7fee4002408088cf0126ec804e08069e50010f081b0080071f021070800a08002bd08007c3006fcd000e0bd2600010080cff1008340801e1e0834001e080016f52e2e8803608016f7000fe4804a0801ebb0007b8870809cc6800040f4e30001499d348002e136c14001a08017a50024e88058c4774800120800fad032154805008dfaf900001480160800101122b98800808000490b5b0880520801b7303b43c808c0800bf5002b648052082c4d30000a880188087580054100001f35d7b0801204392c002a08000e3075ac880420801c4500d5cc800601e198001e46ca64001e0801145002c70805a0f4584004e08003cb0048c080120809ef50034448002796b880012080a7ed0003ac801c08083d7001bfc801e080008b08000c1022801001e0806899000fcc8018,
  0x80089b00fba0802a159abc00424cd358012608027b9005d9c80360950de5000030845801ac20004e02d1340006dc8308005e083d6250000cc8014082701300009481b408010870011c4808a67c5d80048084a38000608003a1021e94801408009a900ac6c8054080668b0011a4801e0800fa70273b08012d6ac14001ea99bd0001c02d3480098080c3e9002408808408c5171000020807c080017502caa881e008002dd08d04882e4416420022008000c508000fb2101e1003c08228a90013c8804e6f41f400d23e7fd8000208038b705ae5c80063c17f8001803f8480042717494000c0800185857104816213a698000408319a50001808002080120d003c8c801c1d730c00f608011a1004a2880503b9f18000402bb900002b2780c002a05c858005206bafc04e805d214001e086d02700002880a021acc8019208000f101f8fc8074,
  0x64261000d00708f0031a1450e400040800a7f017094800e04079800760806a070005dc8084080b8070003e480960807a050003a880988e30d800100800b51002c888282080f92500018c81ec2d4884000608007eb023a00800802e1b0002a080306701601c8084080371b037e0480d84499bc000608009551beae8800a080011980ce5c802c080694f00572c8046080118d0b69a0800208028db03f94481f21f5b4800100800fd100cca8801e0800853003f54806808000ef05182c82461ce1c0000a08040f9008bec804e0251d0000c6c8478003696f78c001e0419d0003208502400124ed8b8001e037904006408003e50c783c80500802755005e6481ec0801ba709d834803c11714c0088080025908002dd01136500441e3bb4007008013911a09dc8066080023b215b50815046e810001e2c7b34000e10000fb01cfb8804c1ed6800024078948006c,
  0x5e64cc000a080023908c4f0803008002091545f0800809262000348ba44800ea0802ccb0026f4800806cea400283939fc002a0854b17000090804e0706ec001e08007cd008bc8803008002e3007c3880bc1dd10000fa08946c026c049e0400ba080dc390028c08006096514005e2df048062c1d9920001c1a1978001e67cb6c004e0800257087c30803e0800f17008834800a08051f50006008032080094f00308c804e403d000030080079f0a9ae0802e0502a4003c2421cc007e08001e76e0af0800808003b900cec080101bebe00050ad9e000024733a98002a08012df0038e4803a156030001208020ff002994800e080015b010150801e08175e500025c807e0801645020498822208003370053b4803008046f9001c9c804c400dac00240fae3c0050d446dc00545335fc004c0ec9f40030278a840032,
  0x81d8e70002808046082410f001284804e080011543cf08802a2b005c002008011830715c4802a11cf30002e2df564005a08002a57c63208014080036d0f70a880520b9d24003e080972b0001e8802e080139d0088a4804a08003c71bdef8800a0804d81024cb4805a02b560001e050184001aa85b1000f04d17f000d20806317001c0c81f803c25c04ce1750a0007c3a52580042080b28100051c800e825098000a37946400420406b00008035ea0007608041f301a70c800c080006b0800737029095009c0802ba300591c801e0800469034d58802408071db000660805408004a9604878807e080cee3008b5c800808000e3116edc802e080036d009870805489af78002408006f1004f2080424a8b6c001208077c5000228803808020c500e51880280800a93a751b8802a08046d300102c80c8080010f0261ec801608008e90076c8801408009a9001ac0802a69145c0022062b0800c2,
  0x8028db0005e880120800e950516e4804e0800d870033a8801a08078dd004b04805e0800a57098fb8810e080207701ddfc80180385bc008408009fd15f3548008088b34000608007510039c88010080006d080036d025db9006808042d3001588800c089e83d0000a081800806d31000560804608031270079ec821c0811471004b84840a4c3058013631584c00cc52e1a4000c0800bdd112b5480240d8edc004801ead40008731d74001c0822dcf000594800605d600008c08c797900005880cc04c51000180828199000220800a080144501a2a4801414b97c00820800cb3001da0801a9949ac00340241bc0026080bf5d000fb88018795598006c7c08d0004e0dce64003604c3e802da083c58f00006c85fc02873c008a0801d4b01d27880c654356c001608000710800373095a91005a4c077c000694ce900002080d9d3001234805801dc34003208029d7010ee8800c,
  0x80202d00c050804e0a2d10b0000148078080cb99001ff4802208030ef00db008042080118d00d764c00c024c3c00627851e0000c030ad80060123788003c3df5b00070165b70000e2c9864005a0369e000780800c25002a108036bc45a4001e01e248003428000036248a0824e08401fb0001f48216181af8011408003fd6b0f30810202381c0006080006b08000c1042f21006a0805b3d007a1c800c1bcc9c00840800d2b48083481b2117d7800240816b1f000400804e031db400164df898001408052c900df30803a0d3a94003008001bb369804808408116db0005ac803008e29c0032022ab000820801d3f004e0c804487cba401ea12b7f004520b4fec00ea08029050873c880041742d0005a080059f02f3c4800830fd7c00280800bcb00201c802c0802e370020b4801e0800301007168801c080014b15af50805c084d5af0002788058,
  0x1377f40016082b0ff0000f08030080006b080025713bb11002c0852907000058807e092e6bf00003480060800e8f0528b0802408f252500002880ac841b90004e080094902727c8050080009703370c80182f50ac0006080031309611880180405e8001208124970023d48606047e8802b8080015d07d07880640385e00078083857b0002d08054072e580080201c58000c03e050004c0810e710007f8801e7895c4003017b92c001809147c003e0813c010002f080720c9aac001877230c00120800d4f00ca58800a817464005c960f2c0010080028d51fcb4800cad93dc00300b003400420805c0502595080cc67c6f80018785838001495c3800010080159703c06080320806aa3000ebc805208006b90039a88012080089f001a9480065d5f580024045ba0010221962402ee080038b7e69008450080058f8cdd20808408000d30179b88044,
  0x81848d0007fc800608000430a95b08016549dd400260807aed0020f881ce083a523000074801c1f58c4018e0a2e0802b60802a1d000c0c8240080419300108c8038093e6c00100687cc0066660d20000801c570003008003f521e0f0800669074c003c08448af0001dc806c08003e5056e6c806c08006c5018b1480a0080150b009ccc81883f095c008e081e6610018f0800e0999f2700001c800a1033e000380803f0d0006b0800a8d62940030081a6b30006b4801408011a713d48c8084a007cc00180800557006c1c80be080d0c10002a0802c244648001c55fb9000320cd49c002a0a86751000008817e08003f5004fbc8558080261504ea2c803206cdd8009623331400480805d6d00ce6c808a084c61f000038803c08000f1688000801007a4600020393fa000580943b0009c15a818003820bfe8001c086d3570001b0801e08010bb05793c808c,
  0x800cf100d10c81c6206298000e907d8c00ac080082709c204806e080024100a40880220800aab00a83c8018080003508002e70576cd008c0801c2b0124cc8010163b9c000c04d9f4002a1d2ad0002a684f2400562541d0000a2d963c062c0802e2d00319c8016083dafb0005888008081b1c9000208800c04bf7000b2acdd0c00261c1e00000403bb980020080011508005b300f549001e0805e3100050c806ac3b748005acb7f3c003e1a0308000a0826b7f0000fc81102743b403ca087806b0000908018085dc3d000180800c01c3680026094af5900001c800c4a338c0052c29fa0008c0800c910022a8802e080004308007cf05b71d00d201c968035408001eb00b220806609d0b1500000c8044080051700a7e4804610000532b5fc080120803dab03f2ac800208019ed1255e8800468895000da124b9400243a3c54002408022b70020fc8040035b5c0038,
  0x4403f400186d3674003c08000df134a9c800677a7e000b408002a5039dc8802c0801b31000b2080180c0a90008e080028d0800565010a7d00300806ee300d0a480669dd208000c08883000320800509ab298480a60808c5d005d60800e04ecec001e11948800b408007d37fb56081ba2a7b84068427870c00440803491001054801e08046790004608012471be4002408c8963000034801e0c633800043c60f000380801837005600809c08016c300278881380800e2f0a58188010031458000608008e9a0d3ac8056080bb69006680800438f98800240803299001590800c447a9800240800101065eb0802a197d3c001e08000890b34c08008081f8c500053080163525b4004a030910014422a168034c1cf2300038082d8c900056080720802063031cac821a10060800140802cdb010360801e0804b4300d534803a08002a10d16d08084086876700007880c2,
  0x554c84009608001a300a8e08252be52240046259b9000b60809cbf004acc806008052b1013eac815625cd98000a1438ec000618d6c8003c080210d013c80800c0b6b98001209030f3000024808c0800773005e84805e255c3000380800053080006d07d201000406f198008a0801021011f94803c03c47400bc1390dc060409eae6100000c802c081460f000214803408005d503bfac81c8080046900c594801e080821f0001e080620ac40c0006a1b7900004080c24d0001c88054032e20009c1494a800980800da30c9428803408e4e27000030801a95fb840010080b05300a95c804449b3a4002a04e2e0003c0851f8001c080024b2ac390807a28ae64012a08005b33cdab8805014bef80064d0ab80022408022ed00264881da080817f00179c810c7d5314007e54f810007a06223c01446d994c00060601a8000a,
  0x3980d000180800d0f003cc0806e080061709c9ac80d008fc82900003c801408003a123c404800c080844100181480346ecfac00381be824002a020668006a0802f4b03e934803e08171b90004d8814208000a308002dd06681d008c22bc7c0070081251500165c809205b388049206fbe4002208019cf002880804e4d1aec0006714df8001a08001b7029e6c80a60806947002aa881e830c68800060848d40046080004308000672a21910054122a18001aab303400280800061c991ec8026592f78004608078d30078cc80c834147c00d0080232f04ed2c80660800d2d0014108276080534500171c800c35e5fc01a008036cd0166fc80580e6e5c003809656cb00001c805a0800ddb0023688018061f78005ed864ec0012080004f080008303766901a407a580003c0c96a802e4080109d004c4080b20803cf100aaf4800e08000290f74c08048837df0001e08018c101040c8054,
  0x370f14003e2ecbf800167eb4b40036080049d08004eb006391002401d838000808016e5040c78803a226bcc00206f459400520800b9b006c00804e08010a505be0c80a208030bf0010208216080035f073f4481ce077da801b002fda801d60802b27000cdc8024081875d000484800a089d64f0000308002028ab40168080010d05dc148048041da400be0803b7b0167708024054eb8000601c74c0092081ac150004d88036080975d0005cc80060800d13003b6080520800709002d8480080800301086b64801c070254009c2d8fdc00140276a4008808036370044ac8018080161b0d089c860808000b3017254800c080194502eb9480300c96193000004807e08102bf000250801c7ab33800442fb57000184e81e0001008024cd001e008020260b40007e80033c0016080008b446178806e080c8a1000b2c8012100002f483748802e080051506b9dc80bc0801d7500688c806a,
  0x1253e8005403c540035c08016f9272ed88048081da3b0003e88022080043f035ed48026080098f001ac8801c080013d039b70802a03c66c03a40813b3d0006ac80ea4f8d4001a404fd6800180790580030083fbc30000c8801208c74e100002c800408e3c8900006c801408016af00226480e26e58f0000c086723b000078800208000fb08003a1015bb5001c0800067080006d6d392d005405367c009c02315400120800b116fa938801808025930b59f88026108d6c00160800c89127e9084a409067800540830391000060811408032b704ce788002080013900d85c80344aa444001a2b8e78005a01aa7c004002e3d401ca0801d7b09a0d080be34488c0134080202d0010f480540803aa501f544805e081622300082880866f6b44001094a2ec00380801d71197414807875de7c008809fb64006c0412d4001408033cb0844c4802a024608012684873400c4,
  0x80152b0018488030654318000c080059900a4a0803002c34000e40800107057fa8803008010f10042d8800e05df740070030b94004e5bcb00003c0802ee70023588056080a57700188c80be0803b9b030120801e0414e400420884bb700012080382c849000cc0807a9f00086880460809883000e0480600800f2900911480a4080ca37001b04801e3a05080028554e0800500805a2f003aa8804c2e20c001620801fbb0c65c4822a4425f80004083be15000120803e1eac84004008e884001403ec8c01aa0573e8003c02875003780e5ac0004c4483c80056c7933c0004080060d0042fc805cd859b40046080029301095080aa0810505000b5480280d58f40014080260501cf84800410905c004a110c08000a1954bc006608000a704a448805a05cae4003e0800c8319e508802e0311f4000c08e347300003c80ae,
  0x6d191c000c0803f9100174c800e0800a670134a880520801e4d04563c802c0800fe909a6e4802801d6c4001a4779f8003038d8380018080dcb5000d88801c08002a5221af082120800a630041b48070095638b00000c80260800e2f00ab40803c0801aa71447b8805a06430c01c08f313c00c20800989055d5080e40800511008ea880a208037f700d324817e1bcf180060d33e48002a0812dd3000ad4800208003e5053a10801208075970053bc806a08010a30011b88036080457f00057c803e08511070000b080400825295000090803808116f5003260801e0802c230170b480d2210640003a084d02d000084804296742800740801885000920804e08da5f100007c8076104e38004814ce38013e03ea6c0026081ab9d00020080f62e7b34034e5179a8021c0846a890001408168082458300023080460800b51002c4c800e080009d20fb888004021e4000d8080015d01c3b0802408000c708000e3362b090018,
  0x8990d0000255298c00100800fb30ad7b48068a528ac007c1a019c005a0aae50000c080115924493880500804eaf00bba8801c0804577000c0080180891e85000090802a080015b00ffe48032085f76100003880ba0802cad02cf74807608099530003a8803c3c1140009808003290117b082d0081b133000550806402cda800180e98980036080064d0023c48006dad00000144457a800286759180018080026b7f54c8802049ca7800340801511000b1080c8082ea7b0003e08058080016f06a3b080620804c0f00a62480acc88df4005030e56c00720800a99001d908004080069d221e68801a0801b2f011564808a90368000462474f404c208003d7025170808a080321d05e9a480140a0d74005a367a80001e0efda4007291822000420cdda400b4080121d0fc67c803c080062f00499c803c503e34002208007c38c90408012080043f155c348048,
  0x41e6c001072099c006e7ce3d000be0812a5100309c80660ceb08001e0811a2300297c801e02067002101548f00096080422301806c814a080b8c700015081ec080014b0217c8833c969ae0001834d7f0003c08979d9000018800c20dea000240800463004f3880145f9dd0002a080082359cc6c80340bc70c001ab0914000120800c95086e4c801e5f6aa00054080383500af58801ec3c08c000a026ec8001a1cd9d400240359540012aa5ef8012008000a30829d8801e080c5090001548040034ee402e4162c94000608001c900eb78805a080c905001f0480a208000df08000e51f150100301794e000b80803d0300d0508146088bba900006482da08001eb022290805c0813280012080250701408c801c08021dd08814c802008b57a50000648034080037700678c80020967eeb0000108036080c19700057480280800e1d0ee08c80500803f370004ac8022,
  0x8043ed005f38803601d35c00a00805e49000da4800c17de640096080238f0009d88026080cc430014fc8018299f9c0058080745d0035ac80187107540024080013901818c801815a47c005632a578004e080009d03c43c817208013d5007cc8804a0801f390285ac859406601c000a0fd72800cc080109301d64080ea08204cb0009b4800c0800a1f0b4294800e08002f9c21e18802e080017506d1dc80025b0eb800060800b110cbb9480161294e000442e01180016080673f00b7fc80620801b25017af88060085381f00012880040bcd60002008002d70152208022082ebdd0002c480060cce7000189f7b6000860201a40126059108002e080048124a50c80200801645014564801c96d17c0072080009d9c2df0802408115430014888014080048b5e68a08016080101f0044ac804a0e17a0002206189c00201069cc0018294e5c002e08003fd0068108002,
  0x8021dd0019f08012080010d3495c48048080fb4700026c802a0800b5d827cc8803a087765d00003c801408005cf07b32c8064080128f000d5c80720802419031e0083800800265036b00809099aae0001075a440003e25b16c00ba080358100353080400807e2b000390800208008f53cb81c804cbcb1dc00d208885cd0000f081220800509708c1c808a080018508002a108d03901da0d927c007071d5ac009603952800180804b77000a388056082e9430000a480060800af1005690805808046c70128a0803c0811c170005888050c8d578000c04dad00028080c6cd0005a0801e08005991a55cc801e08000e9080077901240900906e4378009c100000d1d5dd08096080037105652c8242c00fa0044205a45c0072080393d001f98801a08043cf03eda480163a11780036087e5d500002480683ed944000c08019150a4b64800a080326b03b970802008157870026f0803c0ade165000008802a0800133080023302b29500600801df90413848126,
  0x8033c1001e5c801c080040700e25c8078085914001eb449080032081b877000cdc801e08443d7000308806601fcf400a8065c2400463f49b0000835be20000a080017b18e304800c43b12c00266939f8000a08006fb011a6c80aa083a8a700014080040843f390003a8800802cf68001e08923c500004480280223d400300801b2517712c804a0808d23008a58802847a7c8006c080817f00f180800c0802fab04a8c88090080002906f37880720800737056394819275c6c000600818a9d001680800e08677fb00005c8010080dc0d0001a4803004263c0204da3b1403c690d1700282081b4cd000e94807a08060d9007258801eb7831400227cd7a800180840a7b0000d88008080080500cd28802208002e7011cdc801a080800300046080180800f310030b080306a0cf000600806731011b10802a3c5f3c005a080b6090033b880040800c2f066fc0803208062dd00e1048006,
  0x80028101ec84800e0a0778001e080038f054be4803c04852c00a2080010d080011b05aeb1002a08018851f92ec80760397b0007a0803c0d000dcc80120812c2f0000c880160800f5b05c19c80d211e008001e0800185030c24806e031070008a03208c00040802719010ecc806c08025f900195c80060806e290002708068080152500b120812a0800443005d8480aa78f66805e86103b80070609948001e0803635002484800608068450003c0801e08f034000c490f44000808001d3dc2364801c7a2f14001e0800cb500feb8801a080276d0030f4802208015f7052dd080480800029080003d6923a1001408005ab09e4588096828afc001c0804459000ad4809c1abeb40090261264002008001eb0168dc80120801a93016ca880363c198400640800c316a004480440332fc00120805ffb00e168802a17d8ec00820230a00032080ee490003d485280800329080078d0060f501a40801e8f01a0cc8144,
  0x619dbc000a080018d0b91008018022770003815e560004c0818e590002288008066068000a08017330022d480f60802c5909bd18800208004b1105964803a67cd400144080f6cb0001c8831e08004cf01b8dc831407b934004808010731c5fac806609f4b4900000880e49e98f0001c080340f00046880060800137079b3c80385231a4003048ae5c000c02335c0016392688001203609c0026118d38006408000b508001fd015661002c08006bb0ce7c8803c0804c670005908120022790004e08002dd00fea480185c88dc004e04b8480046080015d05508c805a08381b500016880541308c001620d8c6c07ac0559340030080789501813c800c08010910023548028080143322c01480300806e3b00030c8048099d740078d1bc140020080243d00446c800675b570000a08024f500102c804e2ff280005008001510f31a0800a077afc0024,
  0x1707c800b208009fd206d3c803608008211b7c08808408063ef017fd0802408000e3080015d15b239001e08032630004ec80aa0537c8031804e12800d208006ad21fb3c81d408056d5001964806608005fb06335081ba89d78c0018cfe64c00480813091000564800c042f0c0024080448f0003e4800c0414240008028664001099df8c009c79424400620800b2906b48880480800665bf12d881f60800eb1067f4480021d84c80054041dd0000a08020890013bc80660805e9f0017708032080076d01b1fc8004080062f02316c80120c19e00096047244006c080181302f0948026172930000c0cb2280018080b0cf00018880c4080000b080002b1cb60101e20803ae100d5ec84c0085b21900006c803208001a300ba88800c0f85c0003a0801d5d070e6c8032080bcff002038804208ad33900004c8004078e7c00063dafd0000e08b9c0f00002c80f60803acd01d2e88088083c8f90000788152,
  0x808e510132a8800808025270054e8806a084aee700006c800e0803b4500834882fa08006551177fc824005cbac00120804969001250805e65a35400120803bb7000ff0800e0cb93c004608003b9129948801e0810c81000204801208031f70087a880420800d2b021024800654cc78001e0cb0c4001a0801d1b061dc8807032803800c60801c8b06bf94802a035b0800303d222800de02c24400440733ac0048028aa4006a8a4980001e080841100116480060778c80044080037702b2b0802808001c101e2a0807e080145906522c800c08004c702fe2c801e27d530004408037f1049d0880361e06340052080034701a028803c11b800005a0800841008d9c800805264c00a808007517579348004c8079c005a0800a3d3f7e908008080118d00aae080fa1b1fbc00b42d186c00120801a3502f3a080260801367005e64804808016192aefcc800a08001bb00a5f08014,
  0x8076b50081c88024035a70005e0800647008484804a1b9a6000246bd21800062e0a2c005203b7d80030a8e5f800e622750400e80801d7b000c5480f008001257cab44809e080022308003a101a9f101120805197001c448032080016f08001cd0996b9004008016d3011dd880200806a93000c58806672276400060668b00004020568001210005e70317f480500807e610009c480ac080011502049c841a0800fef02425880b001f448005208000a3051dec804408004b10130fc80a20808e79000398807251229c0012080002b064c008010080a09d0003608006895014001a08008ad00ef6080280b9cd0008408001c903ac0880621a4d8400dc024dec00c01c27a4002008048cd01abac8018081b5bd0000ec8016080026920e77080da05f734012c08000c10ac84481da08009eb0fc5f080f608046a90050e48010080d8fb00492c808036e1dc005208417af000540801808012730023108024,
  0x81b6d3000630801408008210065f8805a08fcd5700002c801e0800107a56788801e0800b151a14e4803c04c79c000405888400060809787000450800608015f719574480200839f01000044804806983c00b40804679007664816e07e6d000a8086f7850000208010a94280001a080c51b000c1c800a0800065080006b070969003c06d740003e0304fc00a808c531b00006482320a125001be0287b400700800aa900ca4480cc04245c00424b81d8006891565800820870a0f0000e480180bcd6c002408014b712513c8036447060011a080457d00155482f008004a901e344801230d6a8000401cce0001a40f72c006608012412ba9e0802e091a485000024803e6411580018035c18003a08000597f9e6c81b80800425147eb4841208023f30b8cb0801a080184300eca4800408000b5206754800e080033b2aae588004080045502637080080801d350f96a0801605bd34003e,
  0xa22634005008074e1000284805808010f1009e1c801a08139190032d88004080151706084080080869e0f000230800c10b5480052b18f340032080006b080027706b09101780800a9fd304a0824808012c1003b9084c80800abd067000802a08000652d7f9480480998fc00600ee0b4002801ab1400ea3b59f800620a247c00400b6d6c000808035d50497748010080aa4d00144c8002af7e4000640e5a88000c08766000442ed7b8001627a404003c0f13bc001e080dda10001c8801a0801ec50039a4802a080136d008e30804608078830056f480120213c00006132594007227bbb000240800685116fb8801887c3d80018b983f8004808002410e07a8815008010c95111e883e0512ac801d297b7bc006e08343800840833f5b0001908028080001308002f5130ce1000c109b4800481447c8006008003c70117d880180812ce5004488812c,
  0x81e3130000c0802638c65400d846e014046208908000ac1ef1c80002080bb2d0008548012388f0000580800e8708d090808a476cac00c20251f8000a0806e4500b94c80320802e93000ac08042080044506fe7480100813c91003edc80260ffbf0000c03d808010832bda8009a080295d00f3b480664dfbc800d251f8940012a9ce60004e080008327252c80540b36f40006080006757fb7081b2080015b0436b48028084584d0004148438a818cc00181fc734001a2e72a800100d162800680286a800280800925003f7880188da27800660636b4000e080028302cf3080a0080ab0d002a90803c6d29180030080048b0fa60880080c87f8000a080098500b87480320801a3f004ab0813e0e4dc400180fc1b400ac0c6b3400bc11adc4006a0579c0008c253b28002802cb380006,
  0x3ff180084080aaab000d508036080215f0028748024052b9c00140800f4d00257c800a08033f107d580802ca1fd9800182324c8001c0800cbb0030c080080800fd10124f0800c1397c8001e0801b9d1449348036086e7290000d08054081a86900063882b8080074b00be8881d208c072b00003c849a08001eb00fe00800a0b9a0c00022617b80022081b86500009c8038029554001608014e700abd8803806cc88004c080005908000b303780100180810213003810807a04937c002a02f458004e04f63c007008002090441cc805c5e4ca4001c1f44cc0014080023b00d9f480a813c7d400a008011c32ef89c814aaed710009e0800305718384803409363e500003c80080635cc000a08004430ccb58802c0809e2d00c370801e081103b000c04807e0a664e50000088040ce1f480032082e3cd00010c803407b414004408001af00ced4802803bcc401100ba47c00fa,
  0x80088303fc148012dce170006608135610004c4800a8a61500080022a900156080028d01cda4808208007550320a0807207329c006e01e760000a08a37d10000cc800608000e90800119036d810012065fac008408164fb000b04802a0b190000240800e3504edc8803e08053ef00053c80541284ec00101e137400e40801a7d00465c81a0080148d0052248490042bf4002a08193970002e8802608076c300046c8012049ef8000c03049000280803d1901a0a0801a080008309b7f4800431d0c4000608f0ca9000018800608029750266f4806e08982df000070806408139bd002268806e080a4630001dc804608000f1080044902ba4101f40805c39024b1880240801349001130805a2264ec0034080004f053b8c80080800fb30e47dc812a07a1f0023c0802755002ff882620805123000d5c80b6430478019608007c3031c74804a146fd8001c08035c300069080201c4f50001e080242909c41c80be,
  0x805873000cb8800a1bddf400600827dab0000fc808c044d140010098594700000c808001f22c000a08024a100088880b6099a6c008808791510000b485400802b55018aa4800808039830017a4800c37b40c001e08e8949000058801c832170006e0800d5507da7c812a0800c111654e081586d58900108031760000c08230f90001b8805a0c27a40034080044900bfac800608001c13830a0800c080006d98aeb88008347fa8004235c3cc002208040f7026eb0802007eb300034080026508bed8808008051c10021e880ea3297640022394650021251560c0384082fd7f0003f4800a080130d0067b08090080c289000210801e0808acd002e5c80ba82692000540802fdd01ea98803c080305900444080061abdc40024080078d1f7d0c805608022630062c0800c0c49d800100801db7055638800c080025f261150801e19d304003c080045d0165e480120803f410033788002,
  0x800427a1eb9c804a0ef200004208ac4c001208071210032688012080013908002cf02236d002a080373f0072a080300efd80006c4c52680034080118115324080780813f870000f0803e080cd3100022c80640716dc00c0080027701a13c80148b3dfc030c1f8c14042002a6d4012c0f017c001c03fbdc002403fb340072156c30008c08093ef0007b8813215d6f4001808000ad038e54800687bb88001c080016f08002e300d1a10006080dd0f00177c80140800283012a64803403bfc4004a24e5d0006a0801e95001e3c800c0802231001e54802a08000ad70ea50801208bd7c003c1ff3a402462077f80104080389901e940824ca315e8014a0669640256081656b0007f8804845ccd8000810fd38008a080790101021c8006082e4d5000058802e08022e1001f2c808a08002331b9f78805a2dc984003e0800829008318800a59bd3400b6,
  0x473b8005c0811da1001d508256080266f004cd481e21fab40045405bc6800242047b0001a0807c310118cc8058137f1c000623d5a0006608005c9002bd4808c30288400400b1da4002c1077d4004008118c900174c801212b100001808002bd5c0610800e080010701b05c800a6fb0a0005c081628000a34155c000210dc5000100829ef100009080ec01c018004e0801b6500211c804e080039702102080343b3808006e1c01fc003a08000f102ce98800e14113c001808458b900046480040800679005ae4802a08006df0135c08026147f2c00e4080214102ad3c81363447c0000c0805c87000738809c08003f52ab1f08426c59ff40188083cf7f000364800a413100000606368400021e1e5000460861aed00003c803008095bd0022a4801e03a0f8024608002e701217480360f6390000eac81c40010,
  0xa18c58000a08006531d700c80200937b9d0000148030910db401f8080044903e7d48070ac3f74005a0802851049e00801808002a1154ef080240c5e38003209d4b9300001c804c080f7bd00030c80122985a80018080079d00982880082c3ff80012022a0c005a0830df100079080f408015c50027a880800800b290572d8805408006f11cb040803a04a2bc00240828dd5000ad4801a5272700046050a6c0090080078d03ad9480c254d82002587e7c900550080044f1b5cd08038081daeb0000e08054080030500ad08802e1e6954000c1ec0e4001208212b30003608038080c9410004f080240801639003368805e08180cb0002348018083cc4003e080052f03f980803008000899b1760801808005170101b080100803c89000630802c080277300e8b880b201ea8c000c0800445189bdc80124b5118001e0808baf0008ac8078080018d137ff4800c43c284000208c9500094,
  0x800cfb001a908238080051700d920801401c8c80022056f34001e043f38002008043cf000778800620e87400120800509d6176880040330c000060b0b140054080e0950024fc8002083032f000548802202ca84006608007e1011058802a0800139094f2c812c0805c0f00027c80980800955186754836415a134008c080250700e3b4800c1abedc002808000471571dc80c20804a57000f108040080f10000c02e09800440567b0003a08000c73e259c825ab454280168062888000608004a9080067f006f8d00280800f67001074805a02f0e80006d90d1c006e080275f0c4c40805808087770004508048025380004a100714000402f25c002a080112d0aef9080262dec3c00160800ed500e8c88036080416b02ccac80180f417c00141a2fe4001025a9c400841106ac01f80800bcf02175c81b80800161bb7c14801e080fc9b00439082ac,
  0x6b1ba800520a332c00660801a7d005538804edbcf54005002ec84010208122e7000248819c080040f00bc7080ae035154019a080018508001fd045c8100ba080011b01f1bc83e805166c0144080247f0042fc802c08009710045ac80040800dcd02e104803008016450170ac806608b20730000a8807a235fcc000a0801f910097208060080005308002e70686a1402609c43400100b8cec0038080654b0032b48040080082904ddfc8056195578002208008a50028d4806808001850800515019a850024080051b09857c81da0b066670000088024080020b187a00805e0800e712d5e8c80d2393ea00042080011921ce34802c01fad4004008002953b025c800808163d90024f4803c0800f532a27048082d372c80002a36b74003a0a44c0006c077e3800540804dc9006e408048080c3130088b081520808351001094807026619c0116080ca55001a8082e60800599077184803208132b50006b080300239500210,
  0xb706bc00340800167080024b048895003801f694003420badc002608013871f4ff0805e441c24008009556c003a08007790e3ee08014ad4aa800300800bb741d7d8821408000bf09b910812008001a508001b100d41100d8184680000e08c38c002a08005ad003e30802208020c50d4b4480181f133400147ed634002e0802c5700a6c8806e080079f098b54802803c234005608005e7745040803c0804c8d016af880340c7aa0007ac8168c016608000df3ce5208002031acc0510a1d2540012046c18000c13664000dc080ac1b001ab8803e12518c006c08d20c00540ec09c00180288640018084faa5000074800a080017f08002590470590008080079d0046788016080061700582c806c0800a2103fad48002080130d008f008024073bf8008819dbf800060800dff005c1c8044077b0400161116d8000201b84400e806240c000e,
  0x80463d00d2848002083f1800280803079031308802c0806d7b0003d080c428f75800500806a6900057880e40ede6000c006fd600192032194001c0800b990cd4c480300800de5001bfc80480fbc3400022c7550012c4fac980136086ebc003e080057700e7b0800a07a5a40042081f691000078801e0800649959c64806608000e902c9d0823c08001c908002dd00c179013010a5f800ba772254006e080038f006698804c26403000fc02cb68000c0dd460006c2edb980002080077900f28c80420800f591d7b8080a0080058f005dc0801408852f10000288084380dd0006606df7c00d6522fa802a053c6b80002085c59d00004c801208032cf00bef0805e0800373009c6c807808ad1c1000024804408004ff04c3cc805a0800eb70010e8801e05c254004808009f5014fe4800a080151700f6a8815e08022a3033014845a148f38000c0535200002,
  0x80009708001752ff10500161034e801080836a0f0003a88024024630000839c98000d6236d840692080e90f0003b0800a08001991a02a48074080009509ce14805e505788009e795b24000c16c32400542539dc00423a85c8000608b84400220800e2100d57880240800281080520801e03b22c003c08104e7001e3c807214dbb800742c632000160800f4d0069e48138080419304ce2480263871580012080224b00143c803608001b133ec48802408007cd07ec20807608001fd08003470470ad0056080560f00623880603c629800b80800359007ab880ae091bc3f000024812608002951d75d0861a45bc14003c414ecc003023babc0012080021d18100080ac256e1800425748fc000c08000470399cc805407eabc000e08153c500117880360800f17108c1c806a05b4b800fe79f18c0034028f5c002c0849c5b0003448006080013d0137c08022,
  0x800f2900fe40830e080364d001b9481b60fcde800341bc6f0002c08073df00201880188db2a80042d18834000a0805e0d002430802408000ef08002cf015f19004a0c7cf8d00000480100803067012cb48032080055d08cf5080dc09eb38001208cb64d000054803804675400040d919400140800581029e9c801608002f9180a3880080333680016080089b01e30c8108080092b025be48036325ef000542216880008080157f00872880040803b590003f0810860eee0021c0637f8019e084b3f5000054838608007d3007fa0815492c898003009613e1000018801a02fa0400348c1fcc00ae03ebe00050080138b20a700800608042b5002134800cc1a3740024082554d0000ec809a08003ada9ff2080740800209015118802e080199301e41480367178d0000e81b98c007e080064100bf78807208004eb1d2684800608000fb01df98801e03265c01000957e1100000c802c,
  0x8128cf000a808014080fa25001e98806a08d084004808000591023cc801802fbbc001201fb6000240854b8005cc331600030080036d537a408034236ec800a43a6a50014a3c52f40042080044f00746880220804603009684803ca904c4007405062c0016085655d0000a880260801dd700187480221f1778009e083d3f7000044825608000a75c9c7080080803e090004a0800a0ab5cdf00000c800c08022f7000a14800c08070a500c624803c0800869245b5c8032756a000168d802f0040608001fd1740b4821e0800ae70023a8800609e2dc000a064938000cc05e5000444cdf38003c0269300028080011900f9608026046ef4000a080008b64170080060800151014c7c800ecb3168000c7f15c0001685521c00c6093be802960803e65003c9480160803463010e90808c0816a2d0008c88144196510000c080038b6c98c8801c,
  0x800119056f7480760385e000127f689c002a080298f0009d8801408012b30141408052081ef6b000084808c0b99fc04f208016c3002320800a19a4fc00660801115007bc080ea23505c000e94ffd000280bf880000c08b308003608efee70000548014034ed4002e0800aab03d248803208eaddb000014807808000c10e908481540943f2700003c809e0800c890014c0800c1198d80016081c003000084801e4feb40005ab1f6240008038284003a087408003c08054e902f25080421a514c00320802665000808804008004cd01ff988036080da3f00033c801a90c7780060083d9b500012880d00800137017cb880480803b230547c8801e080327501f50c83241676c4045208046a901cc30802803bbe0006c080002506f708801a42b2e4004024fbc40044935c24000a0800251080067f008689004408ea72b000010805208243d70000b4805c0804307000cac800a,
  0x2eabc003c080259f001c9c8004022554001aa0c408002a187e8c0048080051b021974806057348400780c795400400804783003bac800c0a6974d00000c800e080b17900025080220800a1305a5c48026c1c5a0001208e627f00002c80d6025a7000420808ed30001bc800204bde800a022b168059008004cf580bc881627d4284011a0241d000300809bcf00f97080b8080c3ef0095a08062026ee4002a4e614800341706a0003008016db08cf4080440802051015658803a0800269021f54800208003a102d8c0807c0865d91000138804e0ae6540032aaa7d800a608048ef004cd4801e08006490087c0802a0a79f4002a2eebe800060938c400061b2a0000427b92c40020164dd4001c080606500030c804a08e1c550000108180080067f003d10808406cbd800525ce104000808001f3017b248064141a2c0110,
  0x2f156c003608cdc8011e36afd400e60294400016080042500cef4806e0800c9d006748800a5572740002039460004e548d140016404178058e080018d08004ff012ccd0038050cbc00f005d1240054437b04001c2d243c0050080908b00094480640a42ec00480800f6b0093548060080123700173480de083f533000468803201ce7c002803a5b4000203b860000a0806ffd0014ac8026081908b0001008034050088001a0800d550013c4805a08006b905221080400d44f000860804f8501378c80701ed0d4002a080055d09a3b0806618f4a4001a032b90012408000c701426881b00800b894310b8839e73bf0400ee24dd1000680800e2f0039a0803a115ddc000819572400421ec478003c03c520002e08004d5189444805a08000e908004b1025cb1001e08093d70033cc80481b7aac005008000b3080026b08cf45009c,
  0x489c0007202120400680dec5c0030181fb400180801297001d44800608010f13728f0801208012cd0314bc8018140074003c01ace400120800b1501b08080a202da4c003c08039e5001c64808e025f380036bbbf3c004808026050bbddc80083ac5f40066080390100041081c208001a543abac812608002e394a80081da08079d500c2a4802a080094f04cdd8800a080d9570001a480360800bb7009d6880082cc638015c080036d1cdbd0813e6366dc016808115e70029848034086a70f0000b4803202f3c8004626721c0030834a7400d8993c6c000603edf0000c080357b065f28802a080050900aa1c801208058c1000f608006273714003c08004a3273c548078080038f00435c803c08000530875f4800c080775d006b9480840800bfb271a04808073e5ec01180801a21057ef4802606ad0800240807ba9017b70803a08115070034ec802408047cb0113048050,
  0x89ae670000b4809e080385f000cb0801003711000e4091eda5000018801a080078d022d9c8022080493701adf0807a029dac004008007bbd43a9c803c041ebc0054185e44003e080011b05b4e0802408112cf0044488054080085d0cd7508046035fdc00a80800cc7008274803e039b080004049170003e03023c03f00801e2501186c843e6adca80036080665b0062e480480801b230ad87c8048080118301a59c801c0800e8700111c8002140e3000109cc7b000c008000a3ba6210800c08018df001ed8808a0800727368d3c803c0801e89000a14804e08239e9000ab0800620e68c00121b70e000145f2168006a09a9f4500000c800c16e48c000c02568c01920f9390001a080f70f00026c805a4368680040080bf4d000828803808086c300ae38820808005292e9ed8820a1997940330080e99500015c800c0a5fb4001803b88c0074080416b00d6c48022,
  0x89800f000040819e080adc30057d4801c06569400360482a0001e08004e101d78480180800fd90033b480747ae174003608008e9001d208010080033d33c300803c080465d000ee8800801ec2800e80f1b1800b408003e50224408224034e3800d0080a34900e17881fe73b41400680cc8fc004e0d5fd0006a08048f70024e48006749d9000149f93e800040804061001da080240412c8016e080316d02001c802a080006b080078d02431902d2051b2c0012080030103b1e0806010a920001e2416cc000a05385000141940c8000a08013bb00e45480329f77f0002207433400200800cbb0204448028080128f009e7c802c0809f890005d48124080e311004d1c850c38b78c00462d58f8000803cd4800ac08003770463b080081ff36000121ee30c008e081564f002ee080b4083110b00034880120800c2f008c04805408001eb34baa48030,
  0xd06c80020046d980066080af090042dc844a61feb80252080161b00214481c00beb0c002a0f0b100024b1e38800080ace7bd000008800c89c240004005cc400006080c031002ea48098081f8c7000544803a024270000c3ece380012080b4c1000a8c80303906e4000e01f438004c0802051040140800c8f99b800c09493f80008080006d034648804e080c3d300430c80702a9fcc0020081f3a9000094808808001f3063084804a080bd710073588294080467b011fb081b008010511ba3108396081aa5b000094815033577400521feb40003c0800f5b0037c88014080197900a960800a080050b0800751003715000c08001af1c12ec800cac7f1c001a08016cf00200880340800851591840802a09a86f700000c802408000610887ac8002080016101f7e080a6024a5c0018080026900f95480320800de701894080060391e400042ef77c006208162a9001fb881d4,
  0x1b42e0040e0806b2300cf1c83b8115164001208000c13a0890803c096e88002a1813ec000801e62c001e08003f10b46b8802a084664001e7812580048167ab8001c0800445003a80806c08027ef004218808a08366d3000054802a02274001b631d46c000e159268002a097bd4002408026b300a06480304180dc005e0800065a0dd00801208009c75442b4805a1000013659f2880021ef55c0064100001d4ca19cc0120801bbf0052f8829c080160f1a080080100800151075ea0802608008152710cc802803bae401a6437c78001c03ef40001e0347ac006c080122301cf5c80620a0bc79000008814a07e40400d2090162700001080842122a800580457080006d9f11c00443c8fa40060080cf0700022480828fe320000c2ba778006c0802d3b0242d080020800d0112e47c807008056f3005214800c0800dd3001e848036,
  0x363000032080030509a784802e0809b35001440829a08039a100254483ce21ff1000be083996500009c81820800071080076d027831000c08001df021b6880783d6138000608055390056d480520800aed0053e88030081da070000d8800c0801541001a408020080047f004a8080780a10c31000010804c08f0fdd00001880840d9ad0002644cfa40024083d7a10001dc803608008ad01ae708040080ef45005490804208018ad225d148002dd6788005e5586cc00569599800016080031d013c7481f408010af283b448402041008033a0801069556cbc805008008dd0171ac8006c09c98001e5095c4001e1d9e30000c0800a9f00a288801214f03c00164b62880012080016747e014805008009fd2a7d6c802808000a308003370adf35005409bc6400620800d6905e738801608809ab00006c801833d8fc000604ff80002408000c50f29b8805a031074008c08015910614a4805e08d50ef0000308008,
  0x1b8eb000180eebc0000608d5f4003c5cae7c00208ddafc008e0800a3954486080320808c6f003484801208000954a22c8818402b4d002a0608a3004560820e1b000174807e34b438002a03a05c0026081d12f001708802408004190153808028080377f047af08038080009d08001eb0a0b4100280800409009e70805a719094006c1e2424002c098ca4007008202810002f480561af90000361d6bac00360224780006286064003608022730cb83080fa08a5dc015608086ef0002d080084af300000c08186e50000c8823442bd80028e08008271040fc8072080018d41e280821a0803c0106b184802008079250189ec80240a750c000a024570002a084fe4002a08000b5459348803e33cb5c004618000000300801475002be0801208000e3080014b14402500500818683000154803a08032ed0008888068082357b0000688030080319f061418801c,
  0x800cf10075dc800615bd800022080a6df0051e4809e080030161b2008318080289f041d108154080010100f40881a008e4ac700003880180982b8002e0a641c006008000e308008e900fb65003c08ae99500002480081381cc0012081ae8d000230800a0800133067d7c80aa08000bf0800427023b1900362211d4005a06465800f0080716900ae68803008007730405f880660b1c1400180804bcb0327348040087144003208004c706e9f880d04a8a5800660800409549f24800c08109b700036c80d208002a1013260858a086d45300013c817833585c000201bc880028208b1800306740b8000e86cd5c003401d7fc009608009430063488012085fc4700006c80080800b510fe25480760811d77003648800e2b15e4002408008c325982c81000800107021c6c8006080341303fa98800e0805e8b0025fc8018252bd4008802271c00900812ca100431480560800c61001a00801e5e5ebc006a,
  0x8166af000204801a0805dc10016a8804e60a1a400649f747c002a0801aff051cc0803008000ad017d60800631b2f40024080230300cbac801208d8295000018805c01eb90004608008711b70748002080817d000260806a051e0402a808000356a3f0c81ce0573a001268400d400c6666f68003a0845ef50002948048b305a4011401d694010e080188f0c3cc080b4080e537003618800c1abbc0002008001b10383008094b91f18003c0ae7e0005a0802cad015324805a07fa580032080026918914c801283d61000069cc9a4003c0803c290004fc80ae08001df08003b3023751001008000c5036ed0800613052400020800eb102dce0808401a67800720c1d44008208004fd0158d083ea081f2cb00030c803201ba58002829e93800720215f400081132dc00661eda080010080044912ef58800208006f1052e64800608036050081988036,
  0x3e5948000c1e488000ae081a5f70008748012080d73f000200802e1346040014285cdc005e08001d3007d408020797d80002208011c320a00c800e1b19a000161afafc005a4995c0000808001b70837b08046030f5401ca080327700bf9082f80ccba0008a097dc0100002480a2080585b001248808cbf74d0013808c6c001780800ac14b0b1080f0080003d080010f2ee1b100420800065080024b0571bd001401a59400e2160800001808009550ca770800808056170061408058080ba0d000690800e0802b130017bc80101ccadc0008106a8c00100800f4d0315fc800e08004a3004508801021c4c8001408d62010000408040080109d0063c080f247695401980831e490007dc80cc080432701c2bc83be08100150007f881f40800a490f3250813608000b502f0948008120ecc001608000b3080010f01d7190012c1f44c002008002f90155cc802a1025f000101047900042,
  0x953f7c0018080143b095b5c800699cfd8000205ba2c003c080083f35ee2c808a01eb98004627b8bc0128080468d007a24804205ed08001c0925800068bfb310001208029ab00067c817e08016e1011250806c03f9a80104c14d5002aa080080f002a54801a081ce97000338806ac27534002612d448000c40b970001c6549180084080051501c17080e608000710b42b4808275eb20019e34320c002a0826c47000ff08054080096b007158803c29a030004405ae6800120811731000bcc80720804eaf0011e080781ea9d000280801ead0134a0800e0801c2d00c61c8022080000d4ce300c01a11171c005a08000c5080015d012b49001636f114029408fb0cf00003c835408561f500005480b60694d0007e42d3e40046032a78002608039a700babc800a0813705000228803808003b300faa8804e01f03c003447f12402de,
  0x8002e70800329007901006a0800d3d00ab24801408000f10183c48084082b0ab0001f480460815f6b0000f0803c08032c9005d48837e6c929400300d22c4006208028130005c880187e89f8007e055ba40214053b440246080035f005748808a286bcc001a080017b045370805e080134902175c800808003f50d98dc806c0805111000734801e08097b10002908090080944b000b30801e1f1a8c000628a5d800180807f13009638802408043930512f0800a084666900033c800e08043a50010c0801c08009f5281a1880120801d350021cc80ba080f931003990801a4a67bc003c8ba114005801b624003809189400060855da50001b880a81cdb780100080c997002b68830008001b72038c881f21928dc018853980c0012af78f00082080cd2500012c802601e1a0003c3d52c800280802ba3001a88800e2d8ac4001e0800305026ec0801208007eb09be24800408008233722f48018,
  0xaa1c8012408013af2e0170813408088a50009b881921c80ac000634d078001c08003cb006b408002080778101160c809401e93c002a08009231818c080fc0816307000498805006eea80160026538001408b679d0000408006080006b08000ad02795d001c0a40ac900000c803c0800161028614808408002cf011e2c8008c8d16c00ac080031308004cf00be8d00323abb50010e0800a9f0020bc82561b04c8001a0db604004e082a121000308815c0812e23000be080520892d4002625f210007008002a5010a108062083844f00042480222603e8006e09f56c00ba147ff80108051628000a0f7f74000608007730361c880300816a510005588074080015d080028106a6c100583db2d000088c668001360de684010e080002b0a5d9881ce08000c508001e713c3a5027c0361d40072080183500eb80801a0bbbff1000004802410b6940054a82ad400060806a3700061080a8,
  0x80067f0213fc82120800a6301fb108010080111509093080382d6dc0006a0889dbf00003c804a226fd80046080262900473482660801d09036980801008000c101776080183fc150007e080019900ef94811404bb7c022803443400069ccdb0000c08014590014288008507ef8001e086755b00002c80660516800048081d86f000a3080300813a3f000190801e0ddb6c007c08000d3044b2c82a8027d7c02d608000fb28a1e08096080438d0111ac801203145000cc08011ab0061b880100801951053c8880cc0800af10015c08032080035f1e40f48046080166d0074d0806c08003df0f1e78803c0801609024180800202de84001c155bbc000e9367d8006a08001b10800679010d4d0276a01bf8004a06538400041cc29c001e08011d72ea790800c080569b0318a8802a972c240008462ea4000c0800b1b2cb8f4807818fb9c008808006d90483fc81620508680230,
  0x833f910000b0811208016150061d482f608004cd080080f004601001c0833b590005e8805a086ed67000024800c420c84009808378fd00004c8024038ecc028e080e375000778800c080413f037570804c080fda90056b8803208002cf5a7e04803623388800b208006b904c35c80483867cc009c13bf3c005408007db0165b4807201ffb0002c8bb238002a01f0fc006a080003b08003350f825101920800eb9001e24803002b23c00620363b80004023a6000500804a0f007f40807808db50003a080220f000e4c837e080706300156081f204f6bc00260800481063f10801e9e5f0c011a020d4000460810f03001f5c801408083350004dc80a208521f50000e8804008075e50002e8800e08003c7003e0c802408008db007c1c81b00800af1003a34804e0815e59000c68802408002cf0b1d60803c080507700393880040d0da0000c0bfdd800120800a3901bc8480242a6ce4008c0944240148,
  0x7c5a80050080047f013288805856164800140886300004080018d08001af012829003c0804511007050800e08001c90240d4800ad5af80006608168fd00272480127687b000202dc0d000480800b8d1a8fc080160254dc01a0522c04029201a0d0012808022ed00952080cc025f48041e080330700093c801e0800305005bb080380804a1d0159e08052080137b0a60a4804808002dd00f45c8020020a2c00722af518000c080abbb000550800a06a374000e080003508000c74cf2410010049020003008036350048c080f26da18c001629067001ca0800d2b0133e480340a51e5500000c801e0ddfe80008088fc8d00002880a83770c8021c0800f0704ece080607985e0000608003d1061364800a2000007080003528de810030080586f01d1608162159f54000608405e300045080020802f41047aa4800a0800b5d008d188054080e61b002b508044084ed80058080006722e4f88224,
  0x801d4116274480140801307001c6c8028b503a400b003ab14008210660802220800035080056509b8d5000c03cffc00021f746800601e47180030080fde50001e8800606f304002e138210000c08000250623e8805c080010f1b50008040080008b033d80806e0805db900058480cc08004ff05ef0c811e080856d001cb081402bc79000ba08001e701c9f482080800bc300366c801818c3e400780803c11043e9c802a0c8118000e0802b8d0006c480946d26cc006c08006f734704c8032081684d000a7880280800e091c7c5880181fa98800446b7ef0001e0b26e4004ed7d6380040080013d012d3885942d0f9000e60805a01000e3c80300810f6100440c80120857c7d0001008046080052700410480b602249801740739a00150080124101b8808040080c2ff002100800625917c002a08013bb00c120808015d2a00024951448002e06e424002a,
  0x8bef3100003880820800595154f748006080059f06ea7880029aa284004e080013d0148488012081a4dd0001ac8046096e28004208011c300330c801208b260002459c1d800240819c3700009080240800185105a688050080f55100200880361c819c0006083bea3000550800c1fda68003008001d37b9c3880fc085bf99000200803a08003b900a71c8030080d2b300153c80540acbc6f00000c815208032cb003b6080e404d4c803b808007f704b7f8826447106000c0080af090004e08050925b4000909797e00072080016198c98c804c080015101488c803e09668890000288012085f4890000348016080071f0072d8800c080028300c3c0807eb533d4003208026f5000fe0802a0816a5f0016948018bd92fc007e08019930227e0802808003b303aa70c01e087089500012c80e40802eb10a9f4482f056bd3c00700800dc90489b482540806b410003bc80ccd5ea0400a20801c09001d78802e080007104bce4806c,
  0x6baf001e23ffa3c009a08021f5068b3881440800f53006210801408009499d4198800608664ab00005c8022c5a318002029c5a8002208016bd015e34800c03a0d400505a7abc0052080239502c7d8800c0802f2904ad60801e098895100000c80067200d80032081e8170005b480c608004d501a398800a7684d40188080035b011e7c807208008cb00616083ba01d71c023a581578009603108400a6252a800062179f0c001e08000b5015c8080849d9328001001ebb8003007d9e8009c490740002c04a2a80052080373f00ac448030080009d028a3480660804a45000bb8801e080a4b9001734801e08008716d27208062083578b00016c80220800133083e38801403df100010080006d080067f03e431003c2b627800481603c8005c2ed7700148080002508001eb18ee8100b6031d9c02aa083dc002e4080042d078c38818a168dbc01be,
  0xcca2a00018504e30002a080b0150036ec800c0a54cc000c0804ea10065fc8012080576d0009c8806608013450013f481123bdc1801260814f4d0010bc80600802fdd00200481583b3414000603c0d00022081f5230003e480440421e40012b52920000c4f0358002208000f101e084803c08035b7000444809608001d33b65e080bc30af58003c5fe850014a0801e8f0c176c80580c64bc00de082e3cf000090807a08036530087c480a02ce65c029c0c7cb4014802be6c00125232900020be10900030076990002e080245f00498c80060800aa900d81880020c8aac0076080433900df98803e081466b000f4c80160794d0003c080015d044c88808c080057700d120839c04784800704e60d8002002caf8000c080c491004cd080400800bc300cab080cc5b6758008004bb680018080074b0122a880100801163000f7880fc,
  0x56a5400500832fc001e384b6800ee080008925a694803e0802c9300a4b08046080014b08001b11339a500140805455001c8480a001c3a4000c0800527146814801a08004c1003df0806a01ac4c00361f5ab00018041ca00012086aebb00012c800803a024002212be6800420800269080066500bf4d0006776298003808050fb000668804676c3d4003c4a0b140032080867d0044c082ec080015d08001850dce1902be3e3ba400fe2e55f0002808000590b6e20801408064f9010498804008000e308001b101e22901380814e7b000168820a2ad5cc001a6e7dc0004808013d90dce10800408003f1aa26c88072080b45b0003cc8054080085302e944800804202c006c0c1091d000004806008006d91a582c805a01e1c0005808051cb017eb083780569a001bc1952e800140d6e80001e0259b40042dc2440000a701124004a08016a91d48d8801208059890055f4802a,
  0x800f950ad0d48030081604b00043c80baccccd0005e08005ab10ed74807a08025d900c9e081ce1e2eb401142d25040228024a0400941ac8440014084a84004c5da1940080083165700019480240817deb00034c8024080028704043c80460800c5f05cfb880120805e8b01290c801a08024bb0127d0800c08001b1ac8b1881ce13574c005a0b5fa9b000008800c073310002808024670008a080f603d4dc00120807f7900723080360bed64002a08007cd1d03108030146d90004880e7a0009008000b32362808084080023b72391880fc9bfe8004b203775c01080800751403f4c800434200c004422b974003c53f2dc00222fa0c00024080022d0206e8801e02b7dc004a083c059000688804c080040702b6b080080800f2504be00800a0801db7004554806008068170010ec804e080010701821080060822bef00006c801e2e2e280066080753d000e4c803c,
  0x80074f016a3880821e5f7c004a5dded0016e080556f00043c828804d6540012080074535d8608058080020b01cbf080020800dc70064b4802808004494bad34809e04742000460810c6900059482cc516e5c009608005f300817080120900c630000448082080314b0068e880de08002ef09a9ec80081defb40006054e50006a080091d009774802c080010703f5cc803608001c14d5ec88016081c58300015c802408006df0156e4807206c36000120801db3001104806e2cbc60001606738c008a081311500012080780800bb9002af0800c021378003608005ad029724813a08018c7004bf880ca7a0c34028a1089d001840810283000f18803c08000bf033a50801e4d9f6401ce0bfc580008cc2cc8001c0802b310020d0836609c8c400080800a8b021a24800612299800401cf0f800ba08001d3165ccc80122542b00014643ec8001008003550a7a788002,
  0x4523ac027023b86c00180802159001d94803c26d4bc0014058e4c001c08285f70003fc80328ecb2800a01b78a800e6080388f000b54800c61013c002e0801a2f006a0885b808071ad00424880021c49ec002408003df01eadc80121528e8001808003b3080041900c3990046081f6ff0007a480209d68ec0004081fc9900081c803207c7600022080348b00689480501cc144007e08000a304a980812408002bd017d18800e639fec003005ae0c002803441c00262dad20007c4cb348026a080585d02024480d8283cec001a08000953cadb080100800e9b45bcd080540c3738010808bec2d00001880200c1138005208ce50d000024838a26a06000d807d4900008080682d0006208012090958f00001480360801675002bd0806c080502900ac48804e054f74001608072f5019830801a0e4824002430782c000a0cace0008c,
  0xc00474043402db54002a0801337006868808208004bd127e3c803008002dd47267480360489d8000e564074002463d30400060800a9f011f0880480808d9b0002c8803ac72324002a080051b08c700802008035bf00274080be08008f5005a24801a0f55f0003a0225e400487c48a4000e0805ddd00f8f08054161288001e086adc005404f0cc004e08215170000c8802a080052906c4dc820a17b5e000e2602c64008ad0d808000608006ad61235480080844d0b000134830c13e77c021c059e6c015c0800c0701471c80660461d80012b35de4005809dc440002080775f00adc0800a080031d07d60480a2080011b07fab8803810000251f2cf8800a4436dc002408000c708000ef15b3c500243eaabc007808023a70071ac807808003cb01647c80129a61d0000208003e5004de4802208004551d3e9880b0025d780036082c2d500022c8064,
  0x3c0280016d2633c004e8360d000540800773017bf8801a0e6dac008e806d7800d415daf00004081da170001c8801808001379cbce880a81740a8006e08040db00215c8004026ea4017a0800f2503855080980851c53000260807213a2640070080721900317485d20653380072081e8dd00028c8004080015d016cbc8036031620008c17d21800660c050a9000004801e0842da3000040803001f820002e08005e707bd448018093fe3d00000c808008c5dcb00008c803c081e1cd0000dc803405dc84003808016a91f39e48082080386f00360080480eb5f0000808003b3892c608034080247d005118807808006d3025e1880ae0800905003a2c80d207a11800148bba60001e08007ed002b7c80ee18b6580060080d0bd0001c88038080a32b003718803a02994c003808089d100098c805219aeb0014408018e5000d0880f80861813000038815a080402100854481c8,
  0x827cf70003248030052d64003e1e2db80030080a6f700a2588064080017b06f810800ea908f40006080011b08001390131c900300731c8003c0dbbb0013008006cd2279d0807aa45c94002408031ff00076c80460801795191dd8805c0806d7f0005b0827402aaf80014198520002808001a503dd10800c043398008c080478300062080426e64ac006a08186290005b8807216080c037e082011d000108801408030850005c0804e080020b14cf6c803401e54c004808002650e6e14802c080112701f684801808530170000c480421fa12000840801ec10dbda8803a0895c7500002480360800a855870e8806c0810d810005a0802008006d300556080480800b3f026770803609263c003609a888009c58cc00003c080283d000f6883b808001676592088098267b9800a84a6cf802bc08000b5039c6080500a5280000c0819a4d001eb8800603ba7c006002fe940042,
  0x2232000145d4268006401b930001408001b7b481e88004080016f07c4408074023828002240ff2c000608008295327b8801a0ae274002e085f72f000078800c0805e2d0130e081220803ad500caac80460765f0009e080122b043f6c80a09893c4002c08016f706a73c84c816ba1c03a208009350540b88034080184d03390080260cefe4008e0804be5028a288018080029302c2c88014330bc0000a08001192e9674803cc03d4400240807af500a26c800e080134318a370800a25f44c004e0fc060000608325ab00006c805c0800ae50b12ec802a08032c9005c78801008152d7000228802408205570002a080060cfc240008080fa51000134814408021130008b480ba46ed8800400af1880042081f90d0001148096080c7f9000a6880b61765c4012a08b2c3300001880ba0800151080015b09884500120800b11078a80801e03024c00fc0801f0d04646480ea0800d3d0076088432,
  0x80d9ff003e1081144392a8000e02c404004814ccec002202f118006808238800c408044d7031140800e080637f004f54801604cba800540805f650012f080180825b9b000360802a08000890800295044bed002c0814cc900018480180801ad500d414802202a7800014081116d000358806a01e8f40182080532300038081c00800ceb00e70081dca5308800180b465800162652e40042080393d0009d88152aa173c00d608033fd07f54882180802051020ed880ca7125b4001808003b30db42c806e0805dad00045880120802d3b04baac8064080697100711c805c032c74003c08017630ca7cc80040328ec00380814f400220800a610b5e30802c08006df0035f881fc08004452527e0806c0800f170607c8806e0800f0d060dcc805421ae1402e2080058f63c400827a08024c50221c480b0080018d02cf9c80be08450cb0000f0800c82e6a8003e01d7ac004055d1fc001e,
  0xa93c8400b80304a4006008177dd00096c802a080d523000a508054044538001274211c0026080035902cfd880540430f00118080009707c7a08056080067f069adc8064082e8490001a481ecc2f87400e408002ab08fc64821e01d450006408e26510000188122158b0402f80720cc004805499c003601b2e80002216074002a0800265080057700e481006c5aeb28000408032ed017a6080360801bf7000a5c801a080000d225400806a08066d1003174801208030b900757880180800cfb03184880020808f690026a480128a4330006c08020ed0012e880720816dbd00016c805404f07c007208030710357b88070080222b000858810a02b80403fc020d8c031e0800be10c1b4080340701e8001408000c7080050301a591002a0800a7b002c5c80461cca10004e0800a630042cc801e93cd08001e20dec4001e080002508000c1106f8100440801a510685b8802e03d47c0036,
  0x22d1840012382e9000540946fdd000018800808016d30034588016080091d0106ec8092080163905b0e8834008002f506ee388096085d04002a08001d3095568800623d27c00b40801ec50015b4806837fcdc00a808010390349048018bb6394002e0e09e8002c2f2eb0007e61ef0400520801feb0042308050080153d061310804e0801d9500166c808e36bf5800089fb488009408039ef0022e0805ab52f5400d808e52400382675140012080374900459880ae080110500b0148012131078001888a8a800787e23d80004080001120e80080180800067093db080b40800151048d088002087bb7700007481fc08009e3040cbc825a323a08007208014cb01161480480800c31584d1481bc398f2c00ba08005ab01b8c8803008000e90c46e8805a0f799400104d2b6c0126510df8007e08003352e151480063bd5d00032080ea7d00143c806c,
  0x80013985c5b4800810000711dde14805208001378e3d7080481580a000c60801bc501f98c804406c00406780f32a40024076bc4003a7a08200002057ecc002a07f4a8004e08033ad03ac3c80220802d070017b88026082608700007c806408057a9008f64803c080298300c264800808017b30017fc805a091ab51000028801c084ea0001e8d8db4000cbca6240044a744e4007e3dad6800ba02388400e808004c124f0e480120221a00002080023b1a5904800c082ad5d000074806abe43d0028a08370f900006482e878f92c0108030514007c0f8b5c001a155c500022210b04025a01c7f800600801c191308f880220818c890003b48018080058f03003c80180801993001f8c806e080e68d00114880700498a8005a0895a40008622204006c4c912c00820807c810037c8803608074b1019e3c806801c5c40034,
  0x80064900588480b40805b3d000ba48028081224700029482f619cec801802b3fe8001601fc14006e0804121015e9080820808f15002b14804a02490800100c99d80056145d5c006408d7a1d00003c801e08060bf00a8488030393fa8001412b120000a080d46300015c802002bf84006642f500006a080011b06eae4800e080460101d110804c08084af0031c8800c0349e0004e3dd7fc010a8e19900586037d4c0024065fdc0060241134001e0800af30036608032080b54b00071c803c085bcc30001548094c6a9d4002408003ad00af7480060801ddb0039a88030080007108002e30cd189000c0f7170004e08032e9062a54803c083b9bf0002f4801a0a7cc800f4080005908000970355e1003ea5bdc4012a207ff0003808022f70f57e0802e07902c00020805d4f009d40802a34eb5c00120acce80046080473501af948008085f58b0001f48064,
  0x6febec000c549444009605ca30000c0831e0d0004f8800c15c12000240800eed523de8801208011d742687c800c0817aa30000b4802c084415300032c8042080097100d70082c45853c8000c080020b00d8e0801607fc14009c10301400ba01f5d8001e08001af04d04c803616446000023cc274007c0809b6f006dd4800e1842680052080472f0025bc80ea054f300024080064d016b488018080021d00ff4880a408000c5308ff08366080039700650c80520800f530a032080482f2050001e08004070bc7cc802a49fe00001e08024d700d20c802408006d3022a4c80200437a40012080007106bdc880220519fc00320908b00046a5dca401440801fb507f95c802a08185ff000168806c08003ad0173d0809039e9d0004e08001f70bb22480020800337d82db0801e08016bd04185480060da828005e0801ad502bf74801403734c0124080665b003edc81a0,
  0x10ced8000e08008db01620480420801a03000c9880060812c1f000f1480ae0800edb0030a080240808609000c5881ec24d180001209b9f2b00001482160800b5d007ed08004c6f2880014080008904c000803404756800080595a801fe2af6ec002a026a98001608080e10004148006d12b00002adcb6e4008403f33c00621c2820000a14b4dc003c080028300fb7c805a1b792000260d01cc00c4061fa4003008587bd00006c801208027c5008868803c52f350005402404800143b440001f8022810006aaa14bc002408029d5049854801e6b9ce8001e080015b06cd2c841c08004a336187c827603d17800604d2c5800402566680038021da800100808d01002e98803814a3e8001c138360001808b1e6f00003080120a9164001eb7def000da080327b0020fc80163a06b0004e,
  0x12f748010c080251903d950800c080082905c448800c06c720001808051f500075080740de0b800820802a2f01c014800e080063d5aa568800a083e1b50000fc800c080006b064794804e08001370593a0801a021f040024080010d43d1f4806608026f5003308860c080823f000dc0805a9a8ae400a80800097080012501fe4500a6080017b0a76d081da080102100cc0c80240a523400120c3150000236d34c004c0800aab02513480023d4b70001c351fd80012bfe41c009c3b9274002c2dc3ec000602400800600801393006ce8801e080632f00053c8022157de8000e241b7400f4d8dbfc000c01bf8400600800139010824800208ad78001017d168001e080059f025af4817408004273bcff480ea080094900318082880801e0108799081aaa94a9c001a0ef7c8005a05c26c00060801c4b00741880180800a3109c9b880104226880018,
  0x802221016e30802c080b3110009b88004389670001253e044001403280c005e3b0c58007e1aff04006e23393001b6156cd40144080009d275b7c85e21526c8018c0800ce31936008042080242901f43c8016af8630000c05e098001208051df01c9d4808a0800fd9047400801e231d740012080bf5f0071a0803c08002653e4a38800674a5c4003c080042d1d6bbc80120800a8b001f80800c069d08001e100004986d5c4802c09fe440004080152b0ac194800608004a9582240802c1a50d8000a0802b13000f24804e08c2219000078800e1056dc004c0800da302db0480a2080099b0a0d4080021d321c0006080207d001130803c424d9800400801241001758801ec0a80c001208007cf016038800c081919b0024c080260804b43003a6c811849662c0062080264b003200808e08050e3004b0c823c3cdc34004c08a3aab00003c8054080125314e9bc8062,
  0x517a4000c1bc11400540801ac908fc4c8012080249b0390c0803cc19d8800442d4c40003408000fb0f4d2880746da8f00006031dd4005e080020b08003e502566900600384d800c60805bfd0003cc8078030bf4001a0799d800062152f4006408003a10bca3c80ea856cb0034218173404d4080003b080028307b99d001a589d90003cca8cc80036080c11500016c801808025bd0211cc800609a5255000010801808d44cb000020802a080007f9e011c801008007790049d4800c35c0ac001a0800259145d608084049d680018044498001e8fee940018b1bcd4005408007eb0189c48096037a3800060bd9013000004806433960c000c080c8950005dc803e0803fe9003f40801608022250659c480140772ac004c081a02d001a7c801408011d70098bc8028826fa4000e08004ff35b940803c5bb12800a608046c902727c801e8a71400018,
  0xd8f54001e08000d302cc40805c0cd3a8009c0813099003d308018597b600010288600006e9b509c02f4080f121001bf480cc3115e4003607772800100800ce3011b38807403365000a0c8d6f000da0723dc002e0805a3b0007e081220800833093e8481560347b00094c17fe8005a12fb1c00660800cb9840a088020080205f0021f880161da9e40042080f07900106880de144d14002a03c8880024122a00000c01f848001ecb90340020080024b44dea4800402b16400500d29d4001e08004431df618807e4d77e40004080358d0226d480480d60ec00020801d95004bd080461783bc0096080234500d5a880ce1b97f40480045a9c00cc038c4401e00804b5900d95481b69ac448002a09f1ac00060800a13a05b1880660f67f4001c080145903a23c8072486c300036,
  0x80013900f870800c867fd8003e07796c000a33b388009c0800025080017f2ed5b1006602499c007e0800b8d003df880140250a00010086f0110000c0800e0801a350645ec8024080d3a500034482bc081b4fd0020ac804e3f86880006296b8c00fc05ad5c004e0804f7b00088880200818e870000c88316080d29d0007bc80260802aeb09e69080e808000973dfc2080a4120c6801f20801607180c74805a072440000a08031f7000624803208205ed0001888006b60c440022034248003c7f2f00001a0d6edc0010080092b283f2c801a0c9dd800460bc5d400980800c410013f481fe2e724001c008041ef000b40803611343c001a019fa00022082bb550006fc80300891b7f00002480300f3cb400440800db70243dc80462bcc680024d1cc4002545caf5800be0800593053e4481ec180000da6f9d4c080080184303ba748040083fb7700006c8024,
  0x23c58001e08004bd00704480180800679006bdc801a09f128003616502c006408016bd01cfa4801818660c0024370d1c001e21c630004e080138702d624813e0800071038b0880200e2808006c080076d00eba0803a25017c0294080a06100063c807a0803d1b03d8b080ac15ade8044a08000e508002d70b070d016a091d30500001080160800be906af74804a0801a6b1e3f10800c0804b1f0014c88036cb635400120801dc500cc58801c077f100044180000bd70a68801009016330000188026d0142c001e075b00004c7ff548003e08c4c40004460704000808263050001fc808e0818b9f0003d880120801723007d1c800c3a61c4005608058f90045b080d028e09000200800d1f094f70828e0800b3f006d7c800408004b104083c80061191c0005608189a1000154804e0801e010009c880de083283d0000dc81f2111a8801c20b4764002a080006b0302008028,
  0x8006b908006d3004291000808006171580e0803c55c49800062d9194005833a0d400422f66e803a46bc06000363b1b3c001217bf700058a9dee0002a0800a6f016104812c08038d50510fc809818925c00220801c73001c80809c08001f7080020b076f39000e0802b5500064c82580801af30f560c809a1d329800483805980008a0cfe8001602d7a400cc02e884003886f314003a07f2000002031dfc00106621b40020080017f012e24801e2499a0002a08018eb01fef4805a17fbe803422a6cac00220801e3d01a9d0800208026ad0082cc84c2135c580034080022d8e44608036080060700f66c802a080021d2e9aa0800e08152210000c480640800b47030384802c3ea7ac004c0449dc0056080018502eae080760801357000bdc8014613bbc008808021b3000d148012301338003c0a97a00006080092300dc4480de,
  0x9314b80008080046300b248800a3066b400480c7a1c008c08108a7000dcc80700802aeb00c17482160801223040b9081760801471002a7c80e805fc7c02ba08006a308007bb002fc1002aa66b440036031a80002a22c34c0052081a16d000648801408b411b000020801c080078b945408801e080002b080007f4e951d01b808003d1bf19a4810e0fe7e0000ad655c40008137aac0016062070000c080009d054168800808008ad004678801266a9b4000a7e8070007803234000ce5979c400a005031c002608014b716b9c88402baa8040060218c3c01bc080405d0014a480a2080037303bc188070025c08012e0805c5100b21c80e41988d4002e4a1d0800180800097080017f01ae090012081259f00021c800e080064d0381688088130c68007808000a30614b8806c0803bcb00f150800608030c7000eac80543bb02c003c0805093000aec801802712c0012,
  0x83dbd1000040825e08000532f597c800a7ccd100224080004303cba88016081efdf00021c80140825d9300006480040801b830069cc805408029ed0063fc802a137130007808005f300fd2080f8028ab0000c08ae823000028802a37c7fc000c1cddac0040080006b02190c8032080085908b348802a100004f6a5824808407e82c00160800a9f002100801e0833fb500015c805403b0dc0066020c100018084ae0006c08008e9035508803255bb7400e2080125f0033608386080059372fd1c8070080139d017844801e0801a2103d0f8803e0800e9b1764448030080016750068c84a239e028005a0328440036149f280002be95d40028081c13900176480140803fdd000824801e080008b3d48008058080e983000390811a080002b0613bc8038080d74d000b54802a0800eb102772880160802d6500051c80080814c1d00040480d20b96d800340801567001ad0804408006d32a5ac8802e0800685d5090c8072,
  0x80553d002f3480300800115057a2c800808001eb08002ab021f350036080235900fb9880f408000d31152c085fc6cde28017e74fa240012077da800140801615001b80800a0800d8b001cd4801211800800aa17d1f4002408b375500007480240804b13004cf4804608a45b10000788030080becf005778801a2d9a6c018c080003b08f854800a20d25800203dbce80046088393f000054801a0800d0f02ce5880720814ea30003648066080184305e9b8811e080214914d69c831a5ff1f801bc0356800108078650001c04e2280048d50fa800780831463000228800608011a70291b4802416e2dc01dc1001e40022080dc85000228801a08006f70183bc808213dfd00002398edc0016080185512210080361aee0c003608037a30372188008080101f01b7d88064a5249000a408004cf019828801c0800c414b3150801a4290f4004c01a58c00500661040492,
  0x803edb004638801208002cf01a16c802a030c3000242308c80002080e7cd000a648054080102102a9bc80c616b5b0000c0e26b8003c08319310009408022080446504c0ec802403a134007808002d7b599d4805a08a39bb000030800808001cf009e80805a080159101d60c813208d26a1000068800a02d7ec002a08000e503cf00800808001f3694d90802a0808b0900d73c8036080025708003e501b111001e080903100372480400800b8903daac80ba080102b022e0082a60802f7d011c04813e03b8f801201ca6e8014408c9bab00003082be09e109d00000c8014080015109db4c8006080007108001a50ae4c100e4080315d0054f880060801d95005abc80a0080072700c45c800e40c51000720807b710101fc802408012cd008ddc80100803c11006fb48008080188f0327d4800608020e708ff7880180ac318004608002ef0f4be4801a3d77e800c40803eff003f90804a08002570061ac8006aa0390002408128ff0007a8800a081b089000a8c8018,
  0x8bdcd9000054803061ee7c009e412fa802f808000250800071087f790242080333500af94801818ad9c003402c1fc021813a59c00eacf3ce8008208021f101601480300801d1b00462c800608006555dae488078082e8c1000828825291fb8400020733a00018a6ff10002208004e107833c800208064c10215d8801e08007790032bc80360a7d40007208000fb06701c80163e349000120bfd0c010a0800f0d001c18830c322360011808089cf005fd081765759bc00c0d87ba40024081395d00071c805e0835f95000240805a08003b9080071f00494500363053a0002008009eb314b608018080244306d750802208036b9001df4808c0a595c00fc026c3c00280c993c0054d429140042080058f04aa60800c0802d1f0098b880120443f400200813a5900025480e8080045d1165a4801814cd9c03361cba3800e00810ff70023f881b608d2b8f00004c8082,
  0x57bce800bc815740040008001cd5e2e40806008004193abd808032152804007008032c905538c80b6081b14900025080f61af41402e20800c112a32208004084a21b0001988026080678101052c8028080b609000ec4800c8e4544000c08002b323b9bc803014100c000c08001a30469bc804a08005bf031940800a0800977004734800e0802b8d001ff0805808033250032a08030c54000003803b2d000dc08065930016c881b8cf8e5803f00f7388002e08737c300002480560800161249680801801a71000220bd69c000608001a5017d00805a080083f1faa2480180801a7b000d748042021ee8003208010e7000f5c8070087538500003c802a047a0000381556b0005e080017f522144c03c080be7f00015c8002a760c80036169a9c00461c1be0001e0801933012a8c80ec08071c300082c802211f9880018080033d3ad5f880080800371ba371880900802327007408800a,
  0x6499c00dc31ebc4013808d1e13000024807e0801efd0137e881041ad760000405c028044c066e00006a235f7400200ad35400660801e2b016960804807fc300010bb3d7000500800c77905dd0802227c2f4000e081dcb1000e5080cc0802c57009b18803008017d52653b88022081241b00033c802408149530000b480441ab6b4001e08003df00c62880d60801ae3002d0c801e085a2b300024080300801a1704452080cc08000e506235885ae09a004025e080dc9f000cb080760834993000894801a08015c50c2db0805208021c702a68480b4080001d143ebcc020082b6df00005c80600b5bdc000a02c4f000360801b910f52d4802608008156f6008801cc52e00006808019fd0187d0801c164dd8001e080004f0800209297f0d009851be24000657cb80003408000b5080028109ba790020080024100bed8800a08005e717bf2c803c080010d053184803215e9c800e40803413001d608034,
  0x83157d00060c80324775b000421222dc000a0810573003648801e08026c90027fc802452935c00060800a750336a8802a037c5c00240800db701c2548018409704004208206f30006a88038080077300a868807e3d859c00de088d58f0000d0805808075b5005be08090275400006804cc90004647cd9c00c0aaec2c00142dd69c0022c09258000eb4e264005e08162110007e0808c080451303222882680e4fd801b811e8080252080052905bfb4801058c6ec0056b9bf28003a0802947000d44815e043178003a08062510015cc80b601b188001604353c0030072b94002601b17000180800f4f0b870080581bc2d0002a0802b69042b04802408008ef02475c80180803d2d02028c800e080002f082378803408008f90159008020080035f0b4440806a0800427008f64800c080143b07658480140803e2900053c804e08004190040d080a2,
  0x8002a15daba881d44d124000f0080119b1108e080b015d5800072080021d25fd6c80120800dd3003098800a08a957d0000b4805c75a8a400120801319070508823e08002ef03b3f4833e057bb0001036c4500086080017f08004bd01150d00420f51e00022aebf34001208006df0810188062047374002201b8d00038080004f149600807c080a4630002e8800802a458001c621240008008004c7025b408018021d700042080a65d0002d4800c022844000a08001a5017520805a080c5fb000dd4805c0815035001a8c804c08425ab0001448056080274d0b12908216b66d14000c6bdc44000a087ab670000788096085764003c045f240062080341b007eb0820a081f97900060484607cc20c01340805873000674800c0800071045cf480044c6fd400320800b5701ef10801208278590000c4803a08006650571988002072f140046080138100c018804208005950d407c8018,
  0x3dfa9400d452671403428fc8d8039c080240b001d508132080e455000b8c80780421240036bc1d70001680eddc00020800dcd16d180801c21b8f80012080024b0800293024f0d00020429a000360cd77ff000004805408473400100878671000084801208029050742f8804808017f30014e8804e8db214008a06f6a800780800829008c288020569f38001c0800679110ee0804803ce7000440801a21083ab8801209cd3c0082d727a000200852a0017e40bcb40050080d8250001dc80e208002ef08bd4080560343e4016e080003d04daf881a804162801e66a4eec02280800b891a25e4800c3e9244000608007bb003408804a080008906198480060802b6f01d678802a05b384007e8b1968008e3ac974000e0800139781f00805402aab80010086665f000048801a0b0be4001e089526900002880829cad4c00ae,
  0x803a6d015ff8804208001a30538648040080006103ad3480b060f674005a080013d0407208028086afed00009080748e3ca80046080043f6c861c81b807fd1400460801ad50023a0803e08024cd0e1d7c804e0814f53000b6880723f37e401980c6bfc030c069dc400281aa54c004e080076d168a50802a08032150032948026080035f018790807c0802149055878801e52c74c005a3b3478000860df78000608001c1080064d00f76500223bc4d8001e0810bb3001944801e08005cf00c0908024080e4d3000108802a08000ef722cac80d20809ac70011d0803e0914bc00e8104bbc00ea080e243000b108024c874c801a0043238000a18abb4009e08118270002988004080d82300405080200944037000010807e08003e501219c8016297ee8001e0802c5906d14c802abf5f08001808002830447a880b00802507010088804008415010000488002028924001e086cd2d000028803a,
  0xb28fe5000008800408000ef017d608024081b9e300112880d42c33500016082f1cb0008dc804208486eb00030080ba4f6e3c042e0826f530000b0836c0800133a26458800c0800b93005740804c10a1d800180806343000498801e08012310072e4802a6fdd88001a08032cf001324800c0329e4002e0800ed10018c080500803835012d6080460800b8d002c648020080235900341c80640282e4002a08030c7028968800801aa6800220800371037524807e080023b0f26e880480ae1f800b011c6a8007e08012af004d8c80ea0800a7f5ce0d8814208000fb01101c803208000890db7408052080a5c500d07484da0802353006be882180ef2b8003608023030074ec800a0831180018080035f020a48806640ba14005a082c921000078800e0801da7003de48064080872b00db3c80240801f9d00837c803cd1ee6c00320803071006e0080040803f3b009648808008002f5218ea8801008034d3000eb8800e0807a590004848042,
  0x335380018384298000c08000d30800175145e21000a0800df3039114800e060cd005ce0801697004eb480ae03b0b800420801d4b034854801408005a7003dc48076080206301a460803806ddf00072d0fcac012a08004931ab5a881e202fda4002e01c968005a0222b40018081ddd70017c4803c05469c00260800e590034308012893e6400284dcafc00027a32a80004080085d0093f08014080264b0fc4e8807e06cc6400e89fdbb4007409988bf00001c8156045e9803a001cfc800143cc2c0000a63eb1400060800527101220806001ad60006c08012b3001a58802c099350028884eea0008a08034570061f4800c0b3d1c001c083f9d900024c80ae0e2020000c01a62800ce0812c01001acc800a080010f00ead8802658405c000a8423880050086a57f00005880668e8e24000441e974000e,
  0x1b08a0001e08022e5007f448026080c917000ce8804c0800c4101380080600800283118140804882a970001a08001f7012af4806408033790007d480fc08074a7004c2c807808000fb01395c83780806f65000354800c080012501476c800208014590025c0801207bb74005408323c30003ec800a08023e300312080b0098080001854f5f0002274d53400021ca098000c085bc31000170801613de740062990800000601cce4007031a40c00500801e4900076c8030048694007e0800af3012bc8807c08a95df00006084343b3b88007612cd2c000608018eb006b408020080008308001010b3381004e085167f0002ec805a0802a73065f50800c09a8f8001c080044396306080020800b7b03bfec8078080062b17fda480300c4af3700000480fa0815edb0015a8802a14696400680808cc50004ac80a60828ca50008e88002132ebc002a082d5e700061080360bfe54000c08001330197e48012,
  0x8013eb002080803408000df02cdd8800c080023b2a6900800e4971740064209244000c6b04cc001e305e08003c08000b504a970802a09caa1d00000c804427356c00460800e711a53388008080113902aae882340827fa90000b082220a061c04da04e77800940800089055fb080b401c1e8000603c9540026080af9f0006b0802808003b3c09e408014109ec8009c01c72000100800161080020b09a8c100a808002e30cfc90800c1291f80044090d90001e6daf44000c04855c001e0e5540000401efd8009608001d30b0db4803e0800511011cb080222b1d54000608033b9023dc0800c0800151037e7880124ff7f4001808024dd02df54801261b0300024080076d24ce2880783649c8000c08002931e546080300802813018c008006c937440012085751d000030803e0d5adc00a0080215900480c802408004e10071ac813a08002ab169048831c,
  0x80031d02d9d88122034364001e08000d3206188800408000714200f0800e080047f009c8c802208028db003810803e030ff4001ca29ef4003808006472321b480160686a0012e080103d019ed480461b178800ec1a3de000c0035f20037e0f5e0c01b60802d9d00050880580809b2f0002588180080327501d6b8806289b184001208007bb0717a080580800049083850800c08002d700ff78804edd2cd4007a044cc80030238c48004c080052901cd70802c0800e4b0011688088039b28006008000170c7f388048438c1800440266b000300803c5304d0b0806a2914bc000e299a800022080039704d3f480e408c5b1f00003c80180810ab9001344800e09e11f9000008805e080011963918c80446c0c64002a08011f51dccb0848a1f5aec002c78c104025802a52400dc089acc00921a65e8010e05708c004e6dece00030,
  0x95c52406124b6790000a08017f509b754800202feb8004608000df15c534800c47f6ac00120802513000c30801e08061f1000a8c803210d0b001600819a6f00015080060707640096087a6870000488024080535d0041d0801e02eac4001a01ac20005e080346300093c802405607c000e04408000420800d8d0042f4800a081e83b0000788014080be6f00014080541686c800100800e9b02bae880540fb190000e0801c2b005f44801e0802cb3002ab8806a080c0d300161482f60800e7d67cdd886ca71f0ac00540c225c000e3f6820001808023b10016f080640818cc50009488002ae8b4c001c080017b00a3148006071220001a231d7c001c08051a3000bac800608bc3330000188014080626501610080101449600024514c0800680a9e5800360800bcb0eec7c80ba08013870fe468800408014a100cea0800e0800427658d84802a0848bb30000b0804c,
  0x83684700014880ae080040900485c819c58b54c023ad2744000840a0518004405c530008208002c5009f2480e02e510400a808007ed00c17c80f00813451003134802406a6c4000605ee38000403cf6000063cd1ac00360551280054080116f0141c0803008009890e73608032b7c53c001e140140001c1b0bb8002c0801d990765108088080c9b5004aa0803c06da280014073600021c0800ce5025958804629cf1c02fa08001012f569880542029e000120bf6ac00140f1b8c002a666a000292080c99700072c8042081a82b000a088090022248006e33bbe401ae0219000026080118d00a0dc800a0a4a60005c0801de103bb588034080a4f3000180802608022e1000ff4802a20b2e0006032faa000b80806d390010b080183eda8000b00804f190002e08042080050b11f6fc8012024f580042,
  0x80065384210080500800c2f030020801808229eb000e90807830cc40003c0800df30232d8806c0804133003e50813e05c9cc004e027478004801ba580034041e2000600c0ea0004204ce540008080091d11680c8046080001f08002650eee01000608001d3026d9c80240f8e74001a7833b8003622635400060800dab4c3100803a15cd7400363f26a000782f3df0001e080089f02c724800808018a7003fac805e2422f80042ab1c7400a20f2be0001a0802f290a880c804608029690dfe6080840802d1d0007088360080cb090004c880240800acf279b108020080563300ecf0808a0fa30c000c080130d06e61480660d4f3800220216e4005c08146a10000dc80d008009c710335c801a080d0210003b880b2080cf3700011480240806d0f001c148014983b94000a0281a0007a0807dad000d0c8040048eac0026080131900f92080ca0846c3d00045c8302,
  0x5430d0003c0509d8001608032cf0007d4801408009f76c5d148016b6da3800aa08035a1000d9c80ae2d6aa8026e04446c00140321f4000a08058150002d0802c0804bcb0063f880d808007552b0a48803c058390003c08028c100494880700800d2d00a6088014080033500fdf0801608064c700063c8012081fbfb0009c080da28af140270057fd4002802f94c00180800059080026903a04500420800049167b9880420b177401760602d8002e0800cf1003b4c8062080a4ed000248807e11348c009604027000b208519b5000114803c080232900095481380aa724018604cc080176a7a19c002a0abec800040895b0003008002230092708050020e7000240879bdd000038804c0eeb900050080078d09ae1080580b712002362a69ec02820b4b90001e68ee1c00641ad204003c08000c508000df01caad00180800407063ef48042,
  0x80015d03e5d0806630386c00940809aeb00c7ec822a01fa48004c08006c5021b10802a1e08dc003c0800053038c9480f2080015b02284080e2080008901d22c80c8299f3c00700800e2700968480080801ef70182cc8070023f04003857c8cc002a08001df0800359012b3900280810d9b001c988104080023b03db8080fc028f18006c083257b000550805a08bfcab000064810e57ac600054045278000a080031305fed4808c2c97ac003616c120000a081f90900095480960c9de00002021bec0054b58f2c00b8037b6c007e0806c59005fe88018080637d014a4880180801993009198808a60ec1c0084056cdc00f8038e6400640800fbb0053ac806c0f188400f6479f70016e080091d0c3c6c823cb0254c000603a5d0008e0801f75073b5480300807bc70009e4801830c4d4029081a424001e0e4b78000407f0200008,
  0x5ef3000b8520e60002c248738004e080044f0800649007f6d007c10f164003c08010af001b5480180d6ddc003c12e844008c0b49f400880267540012788478001a048cf4005a088f509000020802208000a3093d2c80140305bc004c0800e87081c84802403abfc004418fc440010020d840036082461d000480800cc8d0a800120349bc000816e0a4001208000c506a550800408001eb012a0880b41b06600386066b3c0460352a94001208000e91a4bd0800211b7440054442fe400280561cc0048094175b00003c80120836323000300804a0800397019ffc80760801ecb002580800c080003d047bc8805a0803f8b047f4c80380831ce70006ec8034069dd4000e08005ad272e408028c55a10006208012790017bc804208001f700779880640800a6700996080fc3dbeb800480800c770c418880024980740042,
  0x8b384007208004690a90a080de0800779003a04802e04a44801da080127d00a31482b808005770708b48026134288044808001af053718803c0800af3020130802c0448480096085c0c003603442000640806b2301d4a880840800fef0018308026080afd5006ecc8028080b14d0009cc80084b058c001208003fb0468808016020a6c00022b6ed0002a6cc6d4001c08000ef08001910281ad001a08015bb034c30804608018ad00c7bc801408363d100010c801e344260001e0878a850000c4803c1d4a7c009c34ce6400422aa850003406ab480062080124100364c8058080397d002d54800e043538013608007e17eb3ac80da080298f0005c8807c080b200050080008b080019902ba81059416f118003408034550005d08062080246b000ecc80100800137045e7c807a080dd35003c2880040804061011c70804e083ca9d000144808a080132d0014a080302ab10000023f0a840036,
  0x60fd8002408053ab00b3d0803808063e90071c080340800be1003468805a02a65401fa080128f22d950806001c3300010080193300e3d080aa08006fd25637c80faadec38014a08001010d866c801408000bf02c1148048085e3730000948030293704001208005cb05cbb8809a080e177000f54803895dc340498059e94000a08003fd005850804e560a6c00204c1d3400183f5744002e081fe13000e5880c61ff5fc000c08001750800469017725006c08c706900009c806608009235395e0804e08070bb0007a480140c3f807000004805a08181b10001d8804e083058100044c801c08ab78b0000cc80a2082e5a30000f081400801d5d085570813002cbb0002c0800257217d78804c080033b01ecc080240800c7301cea8802c080011b024ca0806a0bbfbc007237783800c601f854004406412c0004061fec00320807897015458802e0806f9b007b0c800e631b1000109d64d00026,
  0x803f67000a54800a,
]

theorem S0 : RSFrame.seg 52999754000000 52999754997386 0x411441000111541514450555550450415455455455555554555440550554451554555555555455454415511450545555455551555510555450451551515455451545551454454554455154551455545511501555455415555451455554455411555555555415551454555551555555554555555555554551454555555550555555514555555554555555554555555515555555514555555555515555551554555555555555555555555555555555555555551555555555455555555550555554555555555455555550455555555555555555555555555555555555555555555554555555555555555555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555515555555555555555555555515555555555555555555555555555555555515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999753991808 0x0 D0 7695 = true := by decide +kernel

theorem F : RSFrame.finOK 52999754000000 52999755000000 52999754997386 0x411441000111541514450555550450415455455455555554555440550554451554555555555455454415511450545555455551555510555450451551515455451545551454454554455154551455545511501555455415555451455554455411555555555415551454555551555555554555555555554551454555555550555555514555555554555555554555555515555555514555555555515555551554555555555555555555555555555555555555551555555555455555555550555554555555555455555550455555555555555555555555555555555555555555555554555555555555555555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555515555555555555555555555515555555555555555555555555555555555515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999754 * 1000000 ≤ n → n < 52999755 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999754000000 52999753991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999754 <= b) (hhi : b < 52999755) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999754 52999755 RSData.cov b hb hlo hhi
