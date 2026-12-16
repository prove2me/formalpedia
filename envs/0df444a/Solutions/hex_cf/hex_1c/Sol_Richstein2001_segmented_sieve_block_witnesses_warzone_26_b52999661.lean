-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999661
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:35:23.380419+00:00
-- url     : https://prove2.me/submissions/19dd24a2-9c91-4a28-8a53-0e57892fb0a1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999661. Every even n in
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
  0x4a5468007e080095f4e21f48496085a6df000030800624d074000e046aa8007e0801fe10898dc80401c2f540012023598003c08009e317eef08066038e440092080621d009a60820a079a6c004608000bf04da0080120823d4f0000b480140bc1ec001c7352340066022830004408002230092d880242e8fe0002408000e301ad38801603c504004208011a500457880660801d7d04d6ac8002081f0390006e8800c080215f062e008022083f38500015c803808004ff25dbdc81c00800737009a5c825a081d72b000c2881960894aad00003c8012082d133000108803c05ba1000500567b0007e3bd62c00180820f5f00079c805e0800f2506ceb8802008039dd003428808823ff28005008011a10189e88030ca0628000a01be94002a08008e91412708012080062f1bd314800608062e9001b6080500811bc30002c08004082698002008000530914388004080102b0065d0963c,
  0x4bfd0802a8038ee800360224a40006080071f002d70800406edd8001847f028002a08012df051a5c80186ef2740014079c6c0006080014b0e98a080b20800709072d2c8026080096b00fcd080460801d7103d19480aa08528d9000190811a081b385000284806408002ef12e51480620804dc90009108016080d72700440480120a5b40005a07dc9400360800c6d0037e080424ea41c04fa08e808010c080959f009bd080ec01cdc8000c08461c50000a0803008003c70abbc080100800e21004860805a08000252a543c801a060568001e13b014003a08002ab6c1428811a01ab44007808388370000b480200803bb900108481ea0800d1300c8d0800c0963a800080709e8001608c35d50000548018082b8af00011480021e444800640800035090600803e0802543001e44808208032a7003a8080500802abb021e20802a080156b005b2480d608008a50145e0800e0236bc0066,
  0x800209080071300dbc1000608008710f3da480122f6eb00038080146b0011e0801c037a58002408000fb3d24e0807a0801e8f007e7c812c08005930146a4804e08005a71b2548800a0806ff50002ac803e02db1800400800a994558c8806e03e204026a1f68f8005a09d25c0094080010f2c685c817001abb400420830c6100014880041d3e500002081d12f000104801c041b5c00a208313ed0000f080840807861000b8880060800a57daee9c801e081d00f000c6080b4080030100b448805608463b7000034815a08000fb14872884a008080150015f880be0811ba50010ec802603edd00058080001f080002b11ce210062081a77d00142c801e080037100ab208016028b54000e3046b8003c080e90b006ee0806c5024c80052592f8c00562fc76800460ed2c400680527bc00dc08001a317196c800e82e9c800281fd0b8000c080073700b5e0815c0800f4f01b1f880142f25800574,
  0x11aefc008a080744100249880160810f51000c0c8024047f7c002a0805dc701ee7080200865b130001f080460801db3000aec80540831b3100011480560800335028090801203787c001c1347b4021208002a50059b082ac0a8ce5b00000883f08a8c380066080120d006ee4807208077b3001b288010088cc9f00004880080d3bc800100831675000138802a37c1ac005c083649f000494801c48c4d40078080022d04a7cc80086bb5bc007c0401ac006608078950003f08036080552700084c80720805afb0054008048032430001878b1c0002c08003470f1d788046080003d9ee55480120800dbd004a888084093c6d9000030800828f5a00118080006503c0f0804419a7b802da30e8a403f8afa324020407b8cc0054086a04002e08000a308000a7506749000e080326f001ef4803a02a6a8007808bb75300001880480f3378004e08033ad01ebc4805028aa440016,
  0x7bc4c004c080363107a274800e09626dd000010801e0878fcb0000d4800608032f9076d18806c823f10003472ed18002608004a900fd5480520800f1701c6388030082c9090001088086570af400a25e5bf8007e02f77403c008024190010cc802801d8bc00480be47c003281609800a80803eef004f88805a0820603000244807802e7fc003408126530002dc806e0caa50002a08227d5000674805e087c60006808013430c4ff08016188994000608060bb0013388048060a38001a081b65f000584801607ed38002c05a2b0027a0800b6f1492748018080043f0393e4801e05637000420808a8500027c80180816a750025ec800c08004ffa3be94807205544004760800a576b2e5c80b208000ad080038f0864310054080049d011a78803c08000650d5db0801244dc0c00b6199f40000603b33c0006082ec8009a0cea2400320f9e900042,
  0x15cd2000d80801d7b000990802c0834fc3000428834e10612404202f7cd400246e918c003053434c00102d3894005a3fe04000ae0801d230012e4801e08003cb09aab88038044e48000408002a508003a9009931002a08006c50035ac800e0801ead003bc08006080332f00c47c80184b1dbc00360800199080023305ada900420805815001244802208092990019b080180ffde000380b6d10000a0801acf013d04800604c65000961216d40018080082702b314803c080009d08001eb039475001808004090228fc80020802fa508313880400800dd50862c88036039aec00060987300018356b20008c3cbbe8004603158401f2080009708006d3026c290198084f8730001388248088443f0000588010080df130001f8800209acf401200c77b59000004801008005510037d481b808000c108001cd10b94d013c519a8c00660800b51003420809c080094f0a1ad8800c278a30005c085102b000178802a,
  0x80059f00845882020227ac027e08038a700bb1881ae0800d554b3bf4801e0800035080010d066331000c084ef350000a8800e4536dc00ca0812cf10008e880120800265017964804a0800c0b001570804609ff0c0042080296f004e60800611c1e400b0073604000a0801183145e608020080023303fe20806c01f1f8009608c6bf5000014800401ec2400140801835000a7c8004920274000208f66000180ae89000c6080009508001190633a50052080009d28374080f8076d3001980807f4b00082083f0080665b003a40801608001510330cc80440800fd94fc034805e0800293008730800c2beca8002c08002e30160a0805a08102370004e480461b2220005c03afe800220800257080033b00c12d00061b7c680108563b6800266a67d40006080280700a8b08082047e2c006e05ea3000ea09b0240058080228500227480aa085c7430000c880162b60d400561981a00040,
  0x8000e3080018501f93d001c08002511279bc80422c9448008a08002e309546c80123511500030085635d000030802008007e100253080541713c80012056c6c0046330f480006063654002a083fcd900007880c80801da7000e3880b4080c98f003340802208009e32dee74803009e31c00560801459013a5080480800a2103926080360226340036c110a80004080002b085e00802a16f07400420805461000f78803c0800d8d05343080bc082b72f0000b8836a08002a5031a94809c08000bf094164806e0819501000dd0816e20c644000484ce4c001e080dbaf002a9080780800f252d96c08048080042d0154508104080048023a39632c005e3fcdf8002c2eda20004608030c701a97c8042132b70002c080883d00d568800a605a84003608001a308001c10ee66900240871a7900003080242320c8001408001d306c880801e27d39401a2080002508000e5373801005c08035ef00cc088240,
  0x802e03000858807a2e7c2c000a0802e3f0005d08008846640002a4109b400128bd458001c0802735079770812e084491b00003480e804c95c014a080131908d4b08038028960009a080018d096f6c804208013f3008a48801e03915c00360496800008080019129fd50801c3f4698008609290ef0000348072047d5805c203288c0182048740000c080bfa10006b8800a1a511c005408003970fa1c48012080010f08001df0e8159001a6f93640006086eb8001847765800640801085001c50812808038c50019c080060806a8701561c801c0812fe50003cc80146bbc34006003056c006a080544900294080680800bdd00a670800a0800fa70ac254808a08008530050e8804e08000b504f704808c06fe8c001c01e1ec01dc02d13c00dc0808a5b002afc805608df400004080a7b1003738808a048ce40002080279b00076083840986a8038a,
  0x8006170158188046035b5c000c0964a4001a08004190067c080220802a730382748024080124701eb7c80e44c614c0038433f84003c0803b3900449c80420804739025300812c388e980016179c6401020800c9d2d0ca8807a0803edb000a0c80480801c990e3744806008018c7003fd482769dce98004e0c355c025056726400aa080046303e3788012021eb4002204c290001416886800060832c890000ac8016080125f0442508048920e2000300800ffd07e900808a66264c006608000df8eaee0802a14ba1c002640268000a2080106901b0f4806a0800dfd009f48819a0831f400e208000b308000e91b40b10122315764013002e0bc002a0800377822558804a01e9ac032a01d270018a886764004a080006daaa3f880520812f01003edc80080811da100022c803a0c0e4000a808000d3071a90802a0801bbf0164f4808a0800595009e588018,
  0x8528f100003880100b48e8000208017f5203e7c80c6438a7800340800e8f4e9ab08008081c187000140808e0800c771dd6b48002080018501fe20801008003a1012c00808a08000fb08de4c804a081dbbd000f0880fc0800989001ca0808a08003df03353c802e08012fd3481b08036080238f05e104801a093eb0002a08014cb378a0c81cc05f0dc026402502c02f60813c1b000190804008002d72abcd08012080491f0123e480325ce2b8000608057b5002264804013ca1c001a080079d022e68802e0239dc00a848a0ec002a080033728d9b8801801a5c800780800869196878800608003b3170d24802c062fcc000a08000ad08001a525d4f1003e698f0c003c0838f6f000104810e0803821006040808a080273700fc0480ac0b8d94011a077520002601a14400ea282b800072081aebd0002a4820e0800dd30bd18081b20800713041ad480b44349bc006a9c6ba000300dd88001f4,
  0x8001b7595df081720703bc000c783a7405d808040a9059eac8118a27e84002a790b000002080017b01508c80641b96fc0054080046301b29480d2080009d080011501ba69002a039954001e08002d7069bb8800e34fc0c000a0804505000c788062080a7950002848006b79278000c0bb6c00036033394002e08005bf004f3880bc0800029383000809a08002ab5b30a480380827e230000d4802a079a6801a4023140058e07e59c001c08208a30010a4806601c920000227b11c00d2080269b003008801208104cb0022dc80120361f0005808000e302ac00800608062a5001674804e0918cbb00001880c89575c8000621be6c000c0808d0d00dc3c8022080017b0d026080780802d6506dc508018223a400074110f48019608901c0152082c5210005d880c408014b70030008206b43acc0028080164500522c81f2080013d06e640802a08004bd013d7c8002,
  0x57f38001e0800fa7002624802403afb4010e080107b0757488076080103d02fc648006cebb300084080003b04ed688026027884001004d9940054080041b00483c807a2cc860003c080029300d3b8801c5f157000740807ef100d2e88108080477d00faa880a6320cac00c608069df0004e080081be090001e0804223024784802a08057770055c080067fcdd4005248f5d00014075b48007634178400789fba0c002479fc4400180803bc3000e1c80484584540072dd6d6001f2080653900204c8470080701f00040c801008008cb02a114803808056d50010cc801608009f56f1b60809208080ad0004fc803c903a9c0078081938b00119c800a08293bd000180804208018d703d04481467906d000e8080030102c9a08062080563900689c800a08000b5775e4880aa08001c902e6e4801c052af4001e080188f022500801a816524003a0800959037f988014,
  0x3f9ed400d80800427054484800c02e3f4003408011fb00237c83600b5e9c0176080e8e1000278804c08032cf03d290800c08026530471a880900805da902b1e880320751b40082080138b0b78d0801a01ba1c00160b8b300020c4bd70005e0801feb0046ec8018080232f008b5c806e4f64a80052080222b00284480320803e7700d9c080a81e48b00024080134500a498801009e2fed00001880ae05fc7c04ca01d138001203a0e4002e050d78007208001515ba85c80120801bd9003750800e621b6c00280800679073824804208008f504c4a0806272a55c002e3e280003a260675c003008008230b0fac80022c21480054081e6110004908034080293f00ceb8801e0845a6100012c803208003e50952b8801e1c2ab4003032d25c00064b7a00004c42b328000208050470006348052080043f02b740805008004250b4920803a21dcbc0452,
  0x603a800140808b930062f080580800101018600803c04e6d8003e97d6cc00e801af940036085c1290001b08048080011b0d6740800c11c8c800a8080c487000168800c244d40001e0807d6300ee44807a3643f0001c0801981012fd88302037804020a0919c7d00004081ae080f0e3001ddc801a0ede90001e080082308fb9c803a0800a57005700802a080005305e4348012080421f001c6880360802ee703fd14801e027a200026070e7c006408229eb000a1480da085d84b0002c88082080165505808c808623ce88000a0cea9c00600800923004554803e0804207001798801694b6cc003248be18008a080002b08000ef0690150058080269b006174805608116db000f08801008d65d9000078804e35ee6c0006080177700525080b002ca10001606e8bc00140832c3b00007c802839663c004208000fb04a418800c0801a11013dd0800e0c4d3df00000480600800b6502fabc83d8,
  0x8aad55000018806c08016d90bd930801e08005bfa1a024818c2b7a6c0032082241d000188800403765000080800b89230140800401ff0800240800a7f010b3080022bb94c00a24465e800061dda6c00582f2b6c006e0cd6f0001e024c14003c034124004216cec8001808012b310145880160e4804003c08007cd5d4c74803e084a395000088803a08b3bc00ea0801391027b4080500801a3f01d3e08054a89cb805be54532c023a52683800b4080a0390002e0804c2fd22800061aebcc0054023cac000803b054003c91892c002e08088d300039080380800c2f002480803a08004fd0158ac802437b69c001808010c100659480060284b8008c080115f002a10805408005b30028588088080d1870003788068080042706b3188084080016101d120801260be1c00d008e4f4005c7c8b74003408006b95eb5f48012,
  0x800dcd008dec807808233c300121480122cb2d000040800329006498801808007c9149ce880ba705a2c004e056f280006106434002a03a188005a080aaef006324800e0ac13800180783f800340800b1b006ae0802006cee001000801c55099c608078225690068a087ed61000084809c0805a5b02bf2c806808003fd00478480160800095080009d0292390044080064d06c8208006262ed4002a0db380001c080070901c9c8804208009550386ac80420846c000260855a2f000274802a15b9e000127aec540066080017f080085100b9f10052080ae61000abc80ec0bbdb51000004802a08005090a366080786a0270000a0800107047acc800e0800449464440800a4bdc4400ba0801b31001068804a02720c000602f87800120803e81001b74810e0812707000478809c0804b6d001ba080580800133080035b04b15100140804445045e38805217c9ac0450080024101d1cc81a64609d801a8,
  0xded8c001408000df031664802208027af06e568806804889800ccaa1800004e03064c00660a06780154a226d00074081565b001498850408824a7000100801c0800397cd1a18805a080afbb0016bc800ca43bec0020d2f39400b426db2c004608059b10005b880cc0839db7000090805c080904300129880482e6298002808022e10d3998801a2dcd4c007001bbac00020801183002d80801c080074b14aca880300253980032088537300001c80100804453017a2480741f96f400180808759002b9480a60800007427200800c0800ef9049d288084080394104dfa08042a5af1400505c6264005a6fcae807ba086523d000024808607ffb8001c08000470575d080180805cc90033608008137c50001608002870253d4804a094459300001080180803e4100f56080b404d338000a08001610eb1dc800808005652779b480281f3fec000808046a90009ac8018,
  0x378a2c00b008052ff006c44801e36a900007e0801a3501a3748106080207705a28882360800373055f6c801602ce20014cca47c801500a617800281606380054030c9000021d4844005a08922c90000b8803c080001d189400807e0e590c0004035bd400080800c5f001cc4805210fcc800680855b800060b9b34009407ba140024080016700d26c8066080008908000fb048d510050080089b0106d080120800bcb0019fc801608067ab000b40806c081d0ff0004c8805a080452b01e39c8074080254300aaa480a808004bd0534a483d012c984028216a7d800540802ba900957080f608021d7003e9480de08019db000b58802a9e03dc008608329e30005d8802e0eb9d40014848b0c005a45ca7000e2080077303258c802a037a88006e0c958ab000004803a0800115080024b061d294002046f94003c08004a9239cfc800608000d3028900800601b3f40010,
  0x80259f07a300806c08cc013000068803c01c8d0002e6c4f74001408016250066dc803a080006b030c488038080026b04aa2880466d00bc000608036cd00c6f08062081ca0b0000bc800a08004690301f8802408007730059d08054080018508003cb00d42900260498f4001608001190711f08092064844005e04e4b0000c0801d7b006af8803c080069d0bfd0080320805f3300721c80d008000a701fb5480e688b4d007083c2960002e08000e902aec4806e080021d26c0088016acdb2c00140800265010cfc801c0ab3e4001a2cfe280088d911d8003c12f66000480837193000090807e0802dd301ba8c800208007b5033d1080a008000ef00f4b0800e6b738c000a100002b15c9608024135948005c08004430034a08010571680002008000e30481c080d278d0ac00ee080446f0006c0805a047c7c004209e7e5f00001880ec02ce70000a03d2fc012608002b335019081da,
  0x5938c0004080008b4bb4cc801408140e90008548046aeada0007417c69800220a7213700000c8008080591b00080c80b40808e25002a44805e08041cb02a54080a80807d3f0163b0830c5ad7e80002801194003c1c84f400120801faf0016288028089ad63000018803e081d33b0009048006080009d0f442080d6c64c5c02d04c60140104c4e9ac004e022190001c080229d02d52880140803a79001e50808443de58000c2c3db0006c08011e7001c28800c080e8a900020080542430c80046042bac0006080022d008940802c080011b2866d88016083b2f30003fc805a08446e900007880325179e4000a1fa6d0009e041a94001808008e91c89bc801c080043f0849cc801208068d7009d6881ee080694f00635c82385889b401a4083e5070000b4802a08015d70175e0803e0800eed1859ec800608003770075f8813804fb98039608000b3cf583c801c5fef2c0002,
  0x8000e374a1f480a0080cc0d004d4c801808008bf2d53dc80020801d35157660802895cc7000441a7c980028080062f022c088048081002b0009d880687821580058080035952e3a880480805045025c088374080082170769082c20874345000024800e08006857fa9f0823402ce18001c0800f2504dc10801408000d3080028d0116490004080018d135f008036b12ba40054080253d02d7ec803808a3b07000044802208066eb001e488006ce26bc00420815f3d000108801a0a1e42900001480941ff7dc001a081428003c1467e000222f8d7c00060810c69000b10828408fa2800f608125d100263c8312bf5e2800ae080bb090001fc8046083d4b1000510807e0d8b1c000c080366b0007a4804407b55c009a080051b964f80801edcd13c00361dfb68002a33ef6400860800dd3003a8881300800b3f2c6688805a08019810009cc801a0d33d0001c08005990f3528809e12fc140030,
  0x80015102546c80420e47a000b208df733000024803608a21000b0080cf7d0001d080e8080029504e2a080da02137400344188cc003c0807ef10049d481a608497b1000040830c303a8800e2161c7c02180804ffd0032e48078037c4c0006080c119000a788034080875b0091b0803875fa60011437fef8004008001c9017928802408116bf000ab0803808003e5006e0080161662240030d7ace4003608018c1000af8802c0548b000d2080a28b0005448022080260f03c4f8800208027190678ac801c080972500cb048066080085f0090c080900800ce5002ca0850402fad800620495d4001803d7240042080d745001ae08046080010d0c1aac8144080082900ac8c809c080280301197c828a146a40005808008f50c4dd0800e08017951fefd4803c04e61c000c2d8fbc001e080103d06c0088004293ca00014465bc8000c08006cd0622a08054019ef800d2,
  0x8001eb008d2c804e315310010e0c452fb0000048528080008b080017b01e32d00900817bcf00010c808208011ef01722080d208001b70b6b4480bc0802ed3092b1c805479361c002808c59510000248044080169701568c80100df86c001e02f6b8005408005ad1bb640802a56d1bc00086377b4001008766c001808000f102a3fc80242aef640096070f680032727bd4001608019451fbdc880180806887001c38808a17d204014ac4cdd0000c08003b38b6998800e16e6dc0040c0f7440014080010d00f8ec80060800bf51541788064038100002001dec001de58eccc000c08630af00003c82f006cc2c0286429c0000de0800d4f00d41c80a808047b1001adc803e0801253000f28801608008db00296480246f303c000e71ef88000a0800047a35984801a08107650000e0805408000e508001a5047ca9000608177b500030480060800337015be080068099a40018,
  0x80016f0311b88018037cc8001a0803ca700059c806a080033d0afc80805a73c6d4002608008e1057b8080601aaec000f0080da1d000b60814808004cd0633f080a808000e3069f00807a67736c001e0803c1700d1f0806406442800320934cf900001c80100800b2900c354806008029230561cc80a81a261400600800071080011902d8dd006e2239e80018c0a228000c08001750330b080c687eecc0006400a480064080154300c8d0845c080015b08003a9022789025e0818d750001a4801408001df010ff4802803f69c00e6080013708001bb02eec90030080041b003f88806a02dc24001e091368000694a37c0002cae718002a0bbda7900000480900801a9306314c80e8afb144012e08031610029f8801c1f22a0003e01c66c002a08518e10000d080220a5e7eb00000c800e092401b000010800a080d8d70005348038cf8594002e08173d50024f08032080149f003b5c800a08000b3089ef88146,
  0x3db514001008002392f2dc4803805f35c00165a66f0002008000df04e0d0800a02cc9400120950a2b000018800609b5c9b00000c800c08299cf0001a48090081aa5b0013bc80263f615801d43800002aa9830c00a089663d0000b4803c95a114000c0800ce50240fc801e04842000080b9410001c080838f0032888692080b8270004c48004081d3510000cc804206cb88009008001910432188012080010d1d49b4801208005db65d240800c080036d063a988092080009d05579c80060f9f28003a3daf4c003208030fd00c3e0804639714c00c038fd5400380805a2f0008fc803a0800151018b708002097e595000014802247d468005419b6c0002a08410ed0000b4804a0803857002f18801c0800bcb0874e0800208533b700004c80420395a8003c4158200016080046900479480083dc3f4004008003f51af37c80260801bd1005ee8802a0800d811a7f64801e349b280028,
  0x8009f50259088020404188002a0801a2f00448c8030314174001e080026957fff880d656028c0062080526101eef8804e0800b29021854800408064f100066c80080c9c9400060c1508005208001cd0c876c819a0a483002f222073400320c11a8005e022aac0014080016703a81c800606a6b8003a18f4740030080040f005e7480b4483dd400681ac29c00d009d11c003c08001eb00816c802a025f2000ec0936777000028801c0805c29000270801e08007c989fed4805408012cd03c3cc8050080ba25003544806411121c003c220044008c0802429001eac81b0032c74000677b528001e080305b003bec83d80826dd70000d4801008014b7026ebc800c7a3d240050080103d008d94803a082f95f0006908030026310010ea2882c017644dae800b2080017b00e5ec8012080d7d1004fe080fc03b5380086080631700a2a48018,
  0x5c19cc016a080033b080035900d781006a09e64c00080800ad90121fc806a0383b8003603993c000c02e824002a08000d308003df0135f100500955d0000c06cc080010aa188800780800a8b078ca8816808001670cfeb880f208022f7001c1c802e0800ddb002d18800c08010fd111c00812603f48c017608130cf003a2882280803cdd0486988048084cff10001a881c808049730003b8815a3ec0f40008670504006007d234002a082f07700028080400800059087600803c08001a308004cd02071900260f2c440016093c30015208ff8ad00002c800a080a10500d3088012081d64d0017ac800c0800257015114804408006bb0070e4800a080007f080031d02d781004e088a8cb000114803e080127d033ce88120b67a18020201ed44004e0800e35076908806c080025108005ab00c9f101dc0802ce3012e7883460548ac001e080048b01b4b08030b2af70000c0840a4b00004880120803d730284c4800e0800377a7cc9880b8,
  0x7a13000660470640026080106911ec5880be080002b253e6c800208017631ba8f8802408e3ccb00005080180802e930076a0806a080006d037f14803c0800b03001be4802a304140018e0ee69c006608006bb01a67880244ee2f000100803899001470802613ec340070080005308002930c996d0182080058f0125c08148067b900024037038043e0800da328cf4480c60371a0003618521400920966ad500001080480804ad5000dc0807c08ba8b90000188018440118000e0861ff10000ac801608017090146d0806008006111554f08086335dac00be064f080014164aa000062661640036080034722ec5880cc08038530015b080360801aff118b9480427ea2a000480722900072a33f4c007208043eb027c98818a01b1140044080563f00d53484b0080015b08002570cf29d00a81441cc003c12295c0028080d06f000a7480183e2b84000c0803995000f24806c,
  0x2abc400060800a75dd3c10803803fa000006095135700001480480802b7b00a75c812008003130b8a9c81c620920801fe02007c0018045d8c00328eeef8004c56ca300026ddf0fc001e080277300eac8800a0fdbe4000c2d43a40012077d480038313078000ac544a4009809d3353000014801808048e50261dc80061c545801568a916401fe0800133080049d00e50101ce420cbc00240800047080006d12ce7500280802e5b00c59480120801f75001878802a0817267000ce480124c7df001ee01d2b40378080048b02b174808408010bb01073c802e08000530800185036001002008016130a30c080360d926400100853ddd00003c8026086caff0000b8801603a67400126aa4a8003e0f0064002ac5f9980052080040700a52482a2b0a920001608001c11048d4802a080045d00a020800c08019fd0655f8802408000ad080059f040b0101949ca7780274,
  0x8000a3080017b0a9cdd00605fbb14004223c03000280800e87040ec080360554f40012d16f7000080802027060860804608000656318fc806ec0c8a8003a080be790002f480060800c6d02b00880320fdcc4001e080094900e3388054080059f0914308096d64af4008e0800821039a0880c2216db4005404b70400b898352c00663657c0002616532c03ae080135d000e4880420e4a0c003c473ccc001c9e2b2400240f98c400121000827010308802a128c94003808007ed036d1c827a853140008608002dd8d05bc8064a8de0c00c2a5f5d8002808030e502a7f880780809ebf0027488030080034705b2488008038648000402e7d0007423f378005208035810016bc8068081642f000c14818402f4fc001a0800871013be8802e08030c700ad1c8038a5553c035e085b709000090810e08001cf08002b301751500062481480036,
  0x1ca40004e03a89c003e087f98001c0800fef292bf08020837e90003c01a3a800060803e41000cbc801e080010d08001b7015e51009008f517100001080960845fe90001fc80100800fa156ce4485de0bf0c8001608003cb05acfc801a0801c4f02f37880040ac6e00030080091d2a2700805c0800f0d000f88807c38d1b0004a01ff4c001203ea08003c10000530a582080300800ab5008b40800c02e018002a0809e0b0067cc806608005e700b9f88030084cee50002c880840808f4b000220801c08029c30317e881a008008dd00c45880520841ac10000b4801808078d3015714801881b184001e05c11800b007101800042acf00023a052e3c00200801d5300161c80046fa47c003c081538f00294c803c0844a2b000054801479bbec003c0800e5901aa5c80ba0d4bc000e446eec801ae080624b0041f4829072d4bc00100ecf7c001804fee4002c,
  0x54fa400a6080782b000210800e01d47c00be080026901825880120b958c002a08013ed019860801208001b1013fec801e080097100d9808050080009701bda0815408040eb002328823a08003f5005424801208000430b3b2080743443980058080023919153880200806c290002d880060805b79001fcc8046080016f01b3f080140817d89000758801c0801ab100b97080240813d15000b58810408000a708000bf03ec81001c0cf408001a30259c00ae4902f802ee080a64b00b38480600c17de5000004811e5f9520013408008a50353f88094080013335d810807a080344500ca7c8012080079d033518800a01b864005c7fb67c00640800095023ebc807408067190006bc81fe0802ba9002cc08054019e9800100682380020081b78001c0801139158b80800608babd7000024809008e4dc001e0800371066ca8801a08031270022e4801001c41c010e08000e502d70880fc080011501a0d0810208042c50022ec8036,
  0x80049d0aa650802808083530002a0802a080162500e7548066080016f08003fd03f301008a08b7f4014a120a98001e2f8adc000e08003052ad100803008007cf007be08010080055d017b80805c0801ec10cdf78818602ca74058c0803a870003fc800e0801fbb074d288022080094d44751c806808004a30049b4806616ef98001c08b5cfd000090801a95ba9c001e0800a8502e300803465f298006c08024cd063b40805c7cf85800ac0b98b001680800133080060700c5a10084043b18002c080006b20e88080100800f4d3298e08054033a08009c316680002c0801327014e2883f4080003d08a0c0800226a88c00305c9fa4005e08007c314be6080060875dc002601c388002e669564003008051970009fc8062030cc8001e04f664000415c93c005a080345706e79080aa1ed90400c605201002e280ab2400d608000130800065987f0100120637440050,
  0x4cbf0013808001850b4e408170264fe0004608027190030e4803c0800b15044d3c803e080062b3d3b2080060800b2d024cac801c41e284002060476c00de0829ef3000260802a08007c901528c800a08008e1001c3880625a0cdc03ee2dfb58002c0800125080026902d2c1003a08163c004808378410000e4829c07b6c400129e0d2000600363e0006408173710001988018082b8f10000a880b408284b1000cc0814008017c9182d40819e06fd6400060800eb901fcb880040e1ab0001208060850012fc80800848bcb00004c800608203e70007c0803a141024000208007611e8f18809a1ff8fc0054dae53c002a173bc8002c2e9f40002208001cd08001cf00917500a808025bd0007bc8014080392301d9d4818a0800d0f06dcb080960d75a4007e08003b38556d8802c08219050015d081c217db24018408000ad08003e501992d000613d74800240b3bb0008c3686380144,
  0x809f23000d54807e0804c1501664080ac0844ec70005288072173ba400e60807bef008bb880108a685800260801aab0019348052080020b1c1bc880141e7300005a08c041b000014800408000c107a6dc8054082112d00057c81040800b5d0013b481d80800f53021354808a08009d90025508326222a3400127706e000280800f67035130800608015370c9a8c800c029ff400540538ec0008d51124002e021b28002008de85d000028832218c12c0002080055d09757080100919b0000e1241b4000604733800d208040210004c48034bc44440002085e319000238807c08000359d6500804a0801a2d0d2e84804c97be3400200f7d14018608005cf0eb5c882205434f801b21161a400a0080197900fa2c80d208036bb009c00801a1cf234000406d35c0036080da9f000228806006c858003808032cb000ec8819e0800151080033503a21d002e0514b00030,
  0x1958880042713a0c001a052e40001c08001670280f88006093249d00000c800e0801ba7062360802a0a5d3400960800fef56d2e0803a0800d210102e4800201ff1800900800223a60d688024080011901ea0080040803e090005b8806c0345600050055b8000100802f83000de0805405a7c800060804de10098ac80241061f4000608262c1000168804e08215350012cc801e025680007e080273505cb74810a080317f03c910806c08100b1000cb8801e01d5dc01e42883fc007e0800469009e8881923bce1400c2085187500007080221b4494014cc9465401d820fe5c00a8080083301629c80da087260002e081db250003cc80149e6924007808004b1018e8c8004080045d43223480b4080201d001d1c800e0d41e0003c0800d0f00186880341ec7800044055a18000a02721c005c0800f9526668481620bcc08007008048f700598881a6,
  0x80091d06c4a4802a08000c708002770639c1006608003ad07a124808c0803b390025c4800c0801bf7004ce4802208008c3018180807808004631bfa50801e0800be97e4614805039e8040060080a7590040cc803c08004252e9774807c0800cc72c4dbc802a887610003c08003d118dff884e008000fb3baa9883f86b1fc800040804177000c00800eb1456400240802ce30017748078080011b03556c806a08015bb0010c8807e12f8f4000c61fb5400022b52c000060800e8f0443a4806c071be400460800fd9289c50800c080dfb7000e88802a0800ddb007d7c803208a46bd00008080121503c4000a080eb9d001518800e08003052070d48018080142f013ec4801e08014b70ca8408006081389500014c80c6080424300177880300d97d800460b9dfc01ce08012b90074a0803008001cd02db40803e03f77c00601956440082026d000002082f9ff00035c80a808131ed001994814a599438054c08023630024808004,
  0x803c350054fc801839a1640072080202d00157880121002fc0012b4ace000ae0800355983754801208003df004920806266ae140052166ae8000227a1e4001c757e84002a080060d003888800201ef7c0010081c5400084a131c00040a0ae3900000c807825376400a887369c0144106f8c004a319d50004008005f3007890801e05516400480e2dac000803ab5c004e030d1800a80657b80034080002f256020877054914000580a1f10000808027b3018880802a080022d08006d900980d000c0265cc00883ea24c00203fd45c002e080014b0c63a8800219300c0048080508300ad8c808a4e0ac0000408032cf00f7388026080320900b15c8010080002f10b054801a078c8800047d03d000540807d0300c948802a0801da70e4054803c0804429039fb481140804739048abc80142470fc001c,
  0x80024b01ee88800e0809fe50009a4800a0ca758003c05808000860800449407ffc805e041f5801e230b14c000603fd18003a0b7dbc01040806713000674822013bedc029608081af00020081a898871000200536b000940800f31003e2880480800af129aa68803e08c96d700004c801e196000002e088cf2f0000e4803e0803001014c08805e08005c9003834802408003a90125ac804411f9e4000408006a31691ac802a08005110402c080320824bc006a05ec680014081ba010000a0805a080035500c5e4803601c1c000b82a129000320800c95020f248010080150500c17482068269c004b60800c73080bdc820a08000710466408046080006b08000d3153d45001e08002d70bf928806cbfaa200050080011b010d0080044b3018000c0801993035a60804a0851d9100002c800a24a3c8000e127cc4001c080009508001f3025d65000e1bcb4800120801cf300aaa48034,
  0x80010103dc34803a0804be5001e60802008007f70262a08028080a44d00b6d083e0032470006408054a902344880446c9d000036804f2c003619fdd80046081230d001bcc804a080275f009898804808012790017c8829a080bd3500691481b089537c002a3aae10001e0f967c0010080a17500120c80c0081fe490014f4800808007cd0cbf84805e08047fb016ed880360805f6300af2c801e0807d0900054080187263f0001e080085f1a0064801e08099cd0015a8804408007c90311f0801602325c003009445e300003c800c080a207006f6c80961e33c0000c05f0e8003008006cd08f7d8802a080137b01a19c80a40805e45001d5c802a1e99e800ca0496a4003e250498022e02f83400580800a8b0780b481e01e495c0296082a47900007080c6066f1c016608003c70134b8814c0800233011da0801201c03c001e080169702f380804c08001cd0e50f8801e94e9840042,
  0x804b59009f0080960d3ee4009608002e704ba98804e0405b4000808e8237000014806c195c6400100802911011b14800e0801edd0011388016080d50b00038480860800ab502c6b0801e086437b00005c80b20800281012ab08056080cd9f000c4c80e8080160701c5fc80b60805507001cd880fa0343a4002a047ca005ee0801a4d002994800207c000001008000e90a3b6080500803a270006408066031e44003c084584b0002ec80103a78ec002008015c1139b4c80820801a2f00c468804a0805ed9029f9c80d2080bc99000f20804c08012371edcc8800c9fc570008008003e514e3d0801e060dc4002808003a103f00c80320813c7b00014080ae04984c00120800199080041901c04140121a4f14002a0392780100080023902d13880ce02a9ec001008010910029f4803e0801a7b007970800c158b1800280b482800720804ab10008f48056080033d03b1b880100800167011aa8802a081640f000cfc8008,
  0xba59c016e0803c89002b70806c0800a97bf29488004084c4cf000090801208015cd00837c806c080170f0038ac83b0082388b000b5c81cc081700b0001d4806cb9c54400441c5e8c00060800f5933fbf080120398d4001c05814c00f874256400101e0f9c005408007eba0955481500800a81004fa48006080006d1dac90808408051d30004f880a2084a49700015c80060802f0b07483880f80800abd05b8c88016080f1e70001a480023f0788000c08009559f3040805488c168000602091400c408005095d492c816a0800d1300b350806c022cb8016008047350024488012080340100daac80180825fe500009c801a080af7f001c70800c0b2f18041a0811a25000184804e062368004e081876f0000c4832436e2ac000a0802353013530805c07b628002e4c1a6c000c0804633000a4480ba0800f074c2e10804808000b303fc008050080147500f0a08070080074b005e808098080061700d7308028,
  0x8045f5029c2880b00800ceb197578856a08105850005ec8040081d08f00063c800c088317900003c802c0480ec000408010870051fc8042080045d39d5a88012097a2f900000c804806146400080791cc001c085cfa70001a4801e07a670008c08026590032c8804ed229840016d5b3d00036080009d08abdc80360802ddf009108803c0800265009000801e0801ea1002acc80420800371006b4080243b0ad8001809f82d70000188014046760007e0800cb500c97c801280df80000a0801d71004134803c48d494008625a99800660801e2f00667c807c2e371c018208017cb00152083281f34100012088cf330000b4815c8da314011a09b6400050080118d353ea0802a0cdb94001008004a301bffc800208b678007034aa48001280d6e400a40361f4002208000e3080015d00fc49010a080bc6f00448c804e02cba800121f60e400460d5d680086,
  0x80a6d50010f880240854235000180800e04b52c0010021e640042080753b0003c0802a48ea240014036a64002844742c00420803a6d0524d0802a0e676c009011e79400f00800277075d2c805401e4440090db762c004254f990000c154a2800360e48c4007208002f50050b8804222f28400320804aed001a80800a08008e962946c80064668600012083d4db0003b4802c5280ec00480f4fe4001c081600f00039c8150080082131baec825a0800f070221c8800c08003b9339b508048080c99d0077e080e2080591702dfb48162080149900400880cc08000a703c600800c352488004a0f04540004063174006e0803db500bb90802a0843903000424801e08000ad08000b301eaa1012c08043f90013888022080771b0001ec80808c48a40016438e28006808046c7000448800c080d0150001908030180000d1a62d0823a02eb0400162e79d0000c,
  0xd9e49c007e0eae9800580201a80024080049d8026508050ca00f000100800617c3dc5080a808038050154e08020080018501e6e0800a727cd401da080010f00f76880ae08021c701ca1c8234080055101248c842208008cb001db0801608114c5000c9c8008289754000a280c80001e2a1f5c0044080056500554c802a0800d873653f88040080232700a3f8800e08cee40024080c27d00a0fc80300837f400944ebb8c00f0748a4c00f8050c3c00540802e2d00cf34800a0329700030086c5e10000f0802c080e8af000148804e090152700001c80ac798ec4004e080109d008e38815e08017d500584c80f60800463017c8082f40803ec30088d882340802b330016708042080c1730017cc8022080394d0025c880baa4b5540062080170f24bbf080520800419009b348080ab78bc000c262cc4003a080061f301500800804ef70005409d258f000008801007c2180030,
  0x80d2e9008634800c080130708e224800c08002f501bec48020080a0e5003d24801c08372d100039c8002063aa000040fdf0800780800737207f4880060833ebd00008480620801b6501d4f880be0800a3d019fbc8006080b3030092d081320823ab300084c8014085ace3000034816e7d2cd800160805c750086648032080098f1d95588006431324029a04d818047e0860dc00540714b4001808006491101cc800605c56800180898d5b0000a8806e30272c002408006b9007a74802a045a1000dc0801997007a58800c0828d05000a80801403a738001209921400401439c4004208000efa36bf0803c02d258005408004bd2673308024080ce0b0052f880bc3748f000100785d0001475615800640800061143dc080440800f0d06617881c80802e5706135880360800445010bac8028092f9400205c4fd400400809c01000d7480140829ac100045480cc080269f07d4148084,
  0x96ea001b201fce40124080023b00bf04812e0804193000dd8804e081410d00274c8034080e9b90071dc80420800d2b02b9b0802c080006d03e4e880520800a7500af2c802c080265305f0cc8022080122302593880083eab98002208283b5000144803005f844000808001af00f80c80a00801e4f00281480264437f8000c081bc710003708034272598002608087b30010048082080003d080006503ce8900540818ebd000150848e03e6fc001e0803413029f68800c0f1a00004c31fa580002081423d0025e48004caf9d4008a05ede800d409e260003a08004eb34b24c801a067ce80010080229f004cf8801808007551b193880c20859e0d00014c829e05716801280804219000518801e080364d00d0cc803c6d844c002829fcdc00fcb9652c051e080d4330013608048064d300012081d327000334800a02497800120801723017f1c8066080010f01cdb8803205a67c001c,
  0x800b23003ba88072083454f00040c80b46a1354004c08d978900006c801a02a4400052081627d001a94804208016d900a45880e0080887b0009e881980c8d980136080003b08005270549850012267fd8000e03e5fc0010089cff50000e480380808867000a84802e02535000180804919001f20807e09f98400260eebb800700c9b580020100008b360b18805a0804e9b00091c80280802333010b0c80da08025b103df40861c3000003c16ab8c0a8cff3a800125bbabc006805feac00720800eef05dfe080280804705002f70801e08002f51625f480360800ceb516b888014c3c7c000640802e85004968800808062ff000ed88048082a301000ab8801c0800b51024ea0806c11eed8017cc7f450004c080103d00712880064ea67400080a18b4000a623448008c0800841003bf0812c08125cb0001288156b377ac00ee08077710024f0801e08222730006e4800e41b3e800ac,
  0x8022a305884c802ac590180064103290000801b5e0058e50fc4400a20f5e40018c08018df004e2880cc01c0f0009408013d51ac3b880089ce648002a08005c97a41948066ab6f88000a08100b50005f4800608002a5080050300b629005608045f50003c480280801387009d8c801e1fb42000122959740008022f24001c0800e592765f4805a080006d08000fb85734100420f0a2c006e08019790bd2608030a7108001840800259009498800c031da0001e080016f1c47fc805008000b512e76481d825c74c040e08017b30015a8817011a96801a40acb700022172a7c00740801bef000a648018100006744a4c4807608011e7012ca8801a0800f0b005b1c808e0434b800622d679400820a2870000608002ef01f68c800e082c1a70000588028037818002c2259a0002e080125f437274808c08015250076b4801ec10c90006a03a0bc0302,
  0x800b2d38f00c80ea0800209015818811808034bb00e7a88168080101f01252883aeaa3bec006e080018d075350803c19ccd8001c0812e9f0000c080320800827bbb244803c664a3c00ae536b8800780800b290757b8800a6374ac006613dbf8004208031d500119480262b1a58005e01fbb40074080408703c3f4804c080055d00c30c800e020e300048080013708008bf00c081008408132670003c8811e10cddc00781b5964000c02baac063808001cf4de8a4803a08019a9011670802602542400220800067055ec0804424f8d8003a89df0c01081e234c000209198e1000010803a0806a3d001fec803093e43c005c11a04c00060816f610018088064031230003c437b380002080074500696481680804a8900051480b408c71c002215e35800180802975014ec880200808e7f0006b88018081ff39000c68800a080025920040c80140800b990207d48018,
  0x3655fc00760802029010410801208006cd0229d48068080035f01414480121b003800063f23cc007e0800d873186108012024574002e080016f06b250801401dab8006645752c000c08293b700032c808e0805855015168807420eb8002dc7d7ed802d034e6e8000a0800443006a148066080343701576880180e1588000c080503500b40080180800dd521303080080c2cc0007e08003e505e7e4808e0e4d6802d2026114004e080072715786880460801e8f07e57c801e08249f10001e08012220b9c005a082ab5f000228803c083c6df0001b0801a82ad940010a43bd400088ac43c00661271e000467eeba400cc08001c90405e4803c0801813000c3c801a080107307c01080a00801d750031b080688b23400024080e257003b388262080006708007db0249b500300ddb140036080bd610014b8800808005d1c9ddf8800c0820f570002c08058d06290004a,
  0x8221c900012c802a0801c4b008ec88038082b08500056880fc7af170001c0cc5e8001e7d64e4000c0cb46c000e0238d8002e0800a8502538c80360801459194ee080060323340048081ab4b0006b4806e08116e70003c880dc08001e7174ab080a817886003b60800bb900c29c802808009071d9124808407517400b0080074f0ee39480be08001c9080030104f44100b41045f80114080026977dbd08030080015b013b30805001b190002a0803491001b7480600800bcb178f048022082429b00019880d808009e3008fe880aa08012b50f5e24802215a650002c0805fcf0004a8802a0800ce500ac6c801831994c001e0800815682288801e0800b5d001814801c0800e9b0023048078084901500005480960800191011fb8839008e81e100001882f408010210126608156080059f015f3c800c04b7ec006e1da940001e0801c4f019fac8036085c5b10000388006743ef4003c09398c00300802b3100fed4800c,
  0x60ee18002e080006b0b0874802608040a3010e40800c080152500354880de081656b0001fc80ee0d575002dc0801e9500e4a881c8125a18003e01bea400a0080024b1f78a4801e080002908003e50c549100680801517000d00807e075fbc0040074ea4000e0800b11001618809c0802051132e30807c083b7110005e8814c02eae000700801a21001140805c740c1800060231f4000a0809f53003048805a0812ca100099c8014084a38900017c802808000f10800655018a7500620806f1f005788803c9ad180005a2343dc002208096cb0002e8805629fcb40022080356500dab880380802a1d00263880280be69800e611525c002a08005b3005b18810e04dd8c004008011e700602480140801aa70042ec806a858ea0015e080277f0310c48234047b64019e11614001388dfb30007c567d38000e0812ccb0002848142be2558000c057ba0000656a5c40084,
  0x2ad3c00b2088da57000060809c086a3f3000048801e0800aed002d9c8012080426100d488801a138f7400b80800449013134813408028510142e481ae080abc5000d20804808000a70800137030991002008043bd00097080d00805d6700b97080aa973bec0078081089500021481aaaec6c8025e080480101d71c800424d5fc00024ea25000040836c2f0006a8804e080191b0e56bc80144f357400280804dcf00c7a4807e0e09b8001408006f70080b080f4080567501c9988024029fa0006608017e9050b2c80445081e4002e0800a39005610801a1b324404d2063af8003c0826333000060803603b0640014080486b0057ec802e0804bad00c0f0803608004eb1936d4800e1f5698001e080040f004edc8096080804b001ac0804c023088011c136f70002e954dd400d408004091e6a5480c63ac060005e08008e100b2ec81b60800355009a38801408001e708001eb0ceef1003408699310001388020,
  0x289d90004c08162ef0005b8800c05352002580800bf5042db0811a13b264000808012b300206c80c60800373206ea0811808002a50374d0804a06c554006a080913d003fd880fc080bde30002d0800208cf71b00005c801e2942900010096210001a0800eed10936c80a808006b90028cc819c04bc24006802d2fc027c1e0bec00789dc0fc0004a4eb54001801a3f4006e0805fd500cc08807e08008c3001a9c80ac08000c1051edc800c083f3400440811851000334803c08000dfa2524c80b208003770081a880722fd984002a080276b003ea0801e254ebc0096080039704ca28807407ae900064080037301498883c80806e9300038880be6491c40020196f0400360823cb1000070801808007ed0081e080400804739000de080fc3729a800cc3d2150008693dfcc00062181c800520806b23005fdc802009c5c1700001c8064080060729bbe48044,
  0x803b7b000b58803608080ab002574801a0801597000ab880040800ae702700080144e8c78001e08022db00095c803a080042d024b5880140479000046469e84001408001f7010ff4801601dee0002a084d3a10002ac800831e7fc0046080416b0057f080b48ed80801280800b3f001df8801878abf8000a08008ef0040148146055a480018080ecad0002988016080125304e9b4801e51beb0008c0806f61001868801c054e400044084698005e0da7e400860bd4f00304080016f140d4880541cac40003608049730004bc8054374b2c0164080334700b09c822c1e2f4c0006080591b015180802c0800e870e7968800a08000c50158ac8260091046700004c804601a4d8002008110c30000e88042267eec006c08004cf01391c8054d8d534001e274198006408002a107ed8080420800175030c24802a055de8015608037ab01407c816a082678b000ba8806c,
  0x8007f70065ec80541b250c0066080114506c8e0817a7537cc00460800011139860801a294f4c001008011a701bc9c800202ae9800a617fed4001e026940002a35e044004808220850009548182b080a801f805441800240815c650001608016080016103bc7c80540805dd30008dc801208005e713ddd880b6823844009a0802cad0069d8801808009253384a88410081bae5000a588114066590004c0800c5b03d57880240806b75020670801e0481d400860879b1d0001788042080fca7004eac802a0800d850164308052080094300be448018027654002a42f88800120800de70073ec800606ac08005a051fe400ba080cb870004b080440801df9001eb88078080061f02de08800408d15000240897a80042083e51500008480300800fb30cd344802408025ab006e4c809808011d106c82c80180800d8100139481ae080001dbc7c60870409ea98001c0824a510002a0803c,
  0x80616f000eec800a08029e900a410804a61f48c00060806c7d00dd908016497d3c006008147410003e48038080059f87782c80040800281090624801a0b28580024085f6c30000508012080410900131c802a0840d150001b8803ccd280001fe080094302a044811808154d500191481c41db844015a03e86800d202f28c00e6080019901a548805408014bd003680801608007270035f4803c4a7444006e0801ce10826008004080017b00e5c8800e0805f270002cc8034496374006218faf00088375f60000e50950c001e081641700117880be2a1b84005c0800935005bfc801c287154013209d7e800200801529004cb880d610debc00960800281009960809e080b1d3002e848030a19e4c005208006b9bf0ee0813e0800e2700918c800e08009710051588030036bd800f63aca0c00fc08011d700760c831008d54c009608059450043c880180830109000228801a,
  0x8233830005d080323b5d8c000a0801421042ac88006af07f4001e080010101e7b0800e08000ad5c4c948010da0ed4001a080387100a46085ac3a812800762e386c006208009595507788006494d74001e0800c730535f0800408000657003f880d8413e98006c08425d500048080060446ac0002081a663000f50801808001a3080020b023cc1003a4195a4004e080013908001fd041af10032ce0644005eb1d6500008080025706d4008052085f7fb000084806008005a705b28481ce026100007a10d9ec00041165a400ec277c3c00d20800511088028804c08016d9001590803652d184001a08009ef6a5770809603f73c000408020290117e4801a080589700174880720d32ec0004080064101b9e4805408001b1011a3c804813314c06540885bf7000024801a080a9a300057881d808003b91cea98803c912240001e08036cd00654c806e0812d19004168800c08200c30000b08006,
  0x800d791781f48008080160f0024a48036080546101e3f8803a10439400560812f8f0003288018082603b000998802a02e6dc003a0810ab700333080e4080b989000ac8800c19e5d00224aba018005a0b212400a20801147084e508006897d9c000a04aa900042080862f000c9c809c08011390012fc80300e05d407400204d400180802d3b0407848042065b60003c08004690036e8804220ec0c00043b57dc00420556680012080163d017f9480060607380018039e88006608001070138e480122513e801d00801aff0d99e880c63024ec005a080059f128a68800c0800b5d07b8f0800a09f48c00621059c80064080071f005730804a08022090bc234802e080062f01eb40802a02afcc002a080030515b2c88018080279d04e3a88014034cc000a6080063d006eac839e08057e5002558801608001cd59a7ec801402c6fc004808004a30030048022,
  0x8030cb03dca88018089ea3100005881061b3e1c0164188864026a244de0019e0801afb00086c806602c81800d08f1138001e095a11100000c803002bf5c00d2080bfb900151880026c8bc40058080229d001cd4800c53141400980800cb300f55c8076080063d004350800c0841c650001c880509420b8002e080031300576c806608001190e3c7080260800683021dcc80de10962800e408527cf000320804862ce30005808002770178e0801e02448c00b40802467004ac4805c0800a310142b481840800a5736f45c808c080178d0062fc80520800acf0132c0801e309ad40056080179501eff88024cba1d0001cc6475800060800329c53004807e080b0fb00051080240428880084080011b01e900801eb2fadc02be080083f0059b880180800f47226e7880187fbf1800983ed99800ead89a5402143ce31c000c57d9a400b005cc2c0040,
  0x3f8f80036080107304a23c806408001eb10a7548012112bf0002a2c62d400483fc3b4004e02b3b0001a08017c9001c04806a086d2670000d88006081304500030c80020d77b800d008045c7000438801e08008cb005a3c803674b050001403795800220800b9309402c803c080a27d00303c801e0848cb9000210801e1ad924000c27692400081febd400647cf224000c13644c007803654c005a0eddc800f8080368f0020488070080035b011e6881b60376bc036608024c50a6020802c080010dab1a488034080c8270004e0805a1b12e4000e081b6190000d0801e080217d05a5ec8052080094d109b90804a01bf5c020e802c80006e0800dc7003674801c08177d3000324802c1c63dc01000805abb0033e480060fd8d800780800199038208800e0d405c000c0294dc000a173c70005408003fb02b7b880bc08027af003310809c,
  0x98484009c11bb9c011a0804f6d0006c080b44cbe280044030250003c100108004e0800223336bec803c0800c2500158c809a080010100eaf0804208006fd890124800608000b508003010ca501003c08002c5035268800e080011501ad2c802404b5a40010080052900326480320801ead181be0805e17583c00c8c9227c00780ccbd51000004813208002d7093800825c01d38800808ad268012c08006493efd1082c40803d9d002d28800c080098502ad70807601d4fc002a08273b9000270803c8cf688004808003d1090f1880240800ac1013ec080180801d390037b0802416cd58000c0803f4100705080140800139016ac8804623b9ec0096b2dd30003c0801085002868802434ae5000a26a9b540036122ca0000e03e17c007e8eaf4800060800a390073b4809a072f180062080d55900847c84080835d5f0003a483240447ac013208063b301ca088090,
  0x8038a702997c8008080881f0015148082080668b002ca080261344bc00480804e85027b84816e0353980018034c18001e0b1ee4001c080392f0005dc80900a1eec00243ba7a40014448e64007c080428501299c80060800125060450803e080532300064c806007e19c00040800f47020a0c80664bd6e0007e04b7bc00deb4cf1800de0800fb3006174817c0807e9b006d3c84560e9df8009408008e104f3e0802609cc283000014801608003a120c9888006b92efc0038182104009a0800d1f02218880e60e76a4003c0800e57001c94801608007452dab1880d27a1e1c0044080800300cefc800c38903c000a08002330150908030294e70001a0340f400400800283007eb4800e0806d4f004dc081780801c13001350807a0800095018c0480a808005953cbb4c80160800683418020855a06db1400180801c3d0152bc800a0846105000048801878f2e80006,
  0x8013f901cad0808c0840981000218800c6000002ab045ac02a218e6c00100879e43000024804847b5e400720803cdd00226880bc08001d3080073700fe21406625d024001e0bc768000602275400c0080102148cc1c824608052610042808072080013308001c901b08d00905284fc00460803121008fd08620076d9000160800bb7371b14802a0802185032c708006080236b00585c803c080eec1000654803c080015b2a4dc4800208029690031f08042046f1c002831f2fc00200801d23005c6c800a0800e870025088018022ff800140801f990056b0804608013670a2654801e0800ce5201a3880a4a5d8200040139fe0019208002dd02b6a480c80800e59001034807c0b65a40002080872b006d10804e0808d230054348010080c12b006d4480e608007db121838812a08005d104263c814c9a74bc02560801f7b003450802a17bc14003608005cb045cf080d401bc8800640203a000140a41280022,
  0x623558001e08071ad000c5c800421171c003008007570995ac800884e114004651553800fc08014e704fce08008080571f0003d080523bd5940054092ebc009e27a6a8017a8bf13c03160806b05000e88809608008f500cd8c809e0801b250a6300811e11508c0224084233b0004b48046080020969c8d08020080021da459908028080f9cd0025e080421247c40032176fd8002231da24001a08002a5080031d00820100040255d800a83f4cc80020024698001810002770a715880060806187000374802e04e39000080874a2b0000408010219ba000600866a000de08017c92502e485520ed48000320800a310018d480a60800599016350835408712fd0000d881140a5c00000c08011c502230880486f4548001408044bd0123b08006080009d06334c80060801a6b002a888010080101f002f5880028aa7cc007608002952fabe880202b48b8004c,
  0x461b000100801e95104df080080832aa10005c080d209792400a808004bd074e6480ee6dea50000c08059db0004388026ac9dcc000c7a7c04001209a8a1b0000108004080018d08002f9012c19000808013bb05ed0880541661f0034e8e849c00d6042fd800ae2db4cc00540801d5d000dbc805c057514000a0312a8004e06dfbc003808003a9dc258c800603fb200094081208b0001f880d26f1adc00384e976c0006047708000408008e9061410801e9d21ec00860e078800de109904027c0c722c005808004a96d89e480660804c07000d988078085e469000078804408021fb04bb60800403f88800560bf7dad000004811a16c85803e25e2e94005408002e701fc2c80c008006f10256d480aa236978000c0805a00052080025702b6d4802c3653cc001e08025bd0534b88066080018d025fe480be0320a00044,
  0x8000fb080030502d1b505c40af0940034080159701a5a480b40bdc5400085e693c00520801fbb0031b08030047c10002015793000b854ab60000e04bb9c0034080076dbb1e44800c02066400302fe734000c0801f01122c7c80063fbac0002408003c70b8b1880ae084647b00048c800e081770d002c80801277c11c003c023b7c00040804a810156b4801a08027550178b880480800259007028804e01ef8c003a0801ead0283c88036419c1c000c01c55400a8080111500c0848008080210d00e3e4800a0775b0009607d58c001e0810d23000438802a1bf84c003c0800c0b0068dc8042080378d04d08881b002005800020806c9701852c80460800ae504c81880320818aff0015bc80882cd534055208007b50064508008080003d0dd44080ae2e8cc400160804e8b008538803808003d1127a78803c080004f3076908016064704000c5fa5c4000e,
  0x8000e50e09a0802a032c1c001808ee3c00380800eed0141a4800a3c79680054035c7000360800e8f00309c8018080001f120bacc00c0801e6d0110c4800e08150e30001a080040803215006eb880380afb5800640820e000aa15b6e40018d4126c00be0dffe000960317dc00260827d8b0002a8800401ea20004e94c914004241b800003c0800313008a788018081fcd50000d88032181f9c00a808030a9004d4480780efaec045408016bd00c48c803e990250000a081dd610004748026117bb000828263a4005632a38002fe080078d295af48036080023b0d1838801a148354000a081406f0002d0804a9812bc00540837403000094805a2425600028ad14b0000208c635f000014801229706800162fd744001e924000001808000f10888908086143fcc005e0a6cc800480800097080079f01ccf9027e,
  0xd5be480016081069f0001bc8012be462800c0173f28009208001a303074c800abbb9c0002c080011b08001c1021a59005a0817b8700022c8034080352d001b9c80fe42827000cc035c6801603785b801340800257c89090844403d438025210d47c00340805ae500648c80080800cf71285e480180804735000fbc800a0802a83001cc8800c4a65b0001e0800eef033024803603f0a8003c08008691226d0802a11c93400260801aad0506b0805208000c72fb1c480440801241003efc8010093da6b00000c80720803a150017a0801808006830879f0809608f90400440817ff90003ac807002f3c40014ab7aec001c0807a23004524803008005e701218c805608011390150d08186264764015a086970000c08004b10456d88030080a475000168806c5fe020002408bff8300004880120800a7b01ccd4803e080085dba359880605b5dd804c208012c12323fc81aa8c45e00040,
  0x8017410cd2488006080003d05f7e4805446a8a4000804316c008a08002dd8ea9e0841402ef480240080fc6d000118800c0ec060005a0cd754001608097cd001980802c2bd308007004ef4800301f8b88003e080028137490c804008007cf01de4480260800607ddf120802846af70001e0801093026ed4800c080e80f001014804a080092b0ba878801601a0f400666b38b00026080033b0680ec80b4081e9f500024480160bc310000c01f48800120800083031f448030af521c00020890e15000070802808001510e9460805c09e7b800d008046f900046882a6080006d269ea48062080060d00f3c886780814d730003b880180800cf10268588018b8d228001c073f50000808010c900196080365ac0c400acca940400506cbedc0004030ccc004ab771200016080b5d500098480120567f00008080766900064080160801aff00441c8026,
  0x801f9904d5e4815c01fb2c00280800f1700aa1c807e0801f85011ef8804e082a137000114806ca4a72c004a08011ab236e30802e080ca39007ecc801808027b30230348068080077901e3dc80d6080033d113b3880120802c2306057c80841c6014008c2a255400a08d21e400600800f0b082e3c802a080058fc30ff08032080358101d6b4801e080b8cd003a70808e0804e9500078c803836145c01f608003130113288072081f59d00039c82ba0817df1000ac0803c026ee8000c13f2100018080080509dc008040080001d082f8080420f9b94011030a2140238080031d11847c80f00477b4000205e628016608000c107b8348066260250014a3e67b400480800b510ddb8c803e0802029017bf080364ec91c000a28fa10002c08006df002098800c3c57a0002816f2f00024080bc03001f688002080125f3eb93480061eca18006009f4b8010e0805dfd0103548172,
  0x2ce60006013e4600070080003d08000432850010008080bb910003b08066090b98f00001480dc08009070b9ba4804e2e77300092080763f002fa4801c94dfdc008a080894d0001e08050080013d07d3c0800408006ad055f98852e0804e3502fe2c820a01d0b800081858a8003603dbdc001e08024850f10f0801c09aa1c9000018801a4134740010a8b2bc006205b3c0001e0aa15c00121839e0000c08020e70007e8800a0fe30400d208012bf018e10805a0e861400063dacd0000e080363b03600480660803db5004e888018d9f8e8000a0805c0f000a7480868c23a80088080ac1b0058688146b2534401bc08027170009048516080675b01ad888022080bee700027c80860801a0319aae880040cac8000060804cf30003b4801a023e40001008002b30104a08030081421f0000c08048080051508009ad002df10002d041ec003a0800e17008958802a080026b1dec448044,
  0x812889004308804a0805d4f02acf480ee082169d0003a88066080275f021bac80ce22394006fc03eae8002408002b309928080040801613017d48801808aa1d9000048803e0858a3500019c800a01d3b800360801d231076ac8066037c80006e08f9e400a208000c10e40a080b45162f800a2029264000414d33c0036080002b055a40800208036e9001f6c80a608000fb1ee3d0801808001a5080023b0351c10006080b46b00210c800c0801ce1000d74804208aa173000018805001d348002296852c0006080089b0800959001b4900de08029650949bc8012080201d004cf8812c081ee23000cf080842cd558006c081118300015080e603590c015608024cd0134488208412d28028a0800a810025e48096080295d00e1c8801c08000e5010a10804a08ddcff00004480066113b0018608271cf0000948018025cfc000a15b8e000323dc36c00be15f840000c3f64f8003665d144000e,
  0x6c8cc0012050800005a0800a3109d1e4806a080b8bd00088880300806fd301b888801401bb90002a26edcc009c08051a300350c8160087eaed00014481dc080159b04e8e481540902c4012e0801069040768800ad18d640014082c3dd0000dc800408009a9439614801a0216b0003606451c000402becc0060080073707a24480260800859042cd0806408011ab486eb88008080049d0133a880cc042f800064104e08037e0844b090001ec80e044539c0042089ba9d0000388034481110005a01b24c0032080b0e9008138806c0827f910003a0803408002f5012f48811a02708400605fe83c02ae04b6e8001c0de150004e01ae14000e080384b000908803c5bee0000421ad40c0012080bdb300026880104d0358002401e0f0000808017e905eb20802a080180700869c805a08085ff0003e8800a0807d33005b2c804eb0da080048,
  0x824d07000f24808a9eb9980030080268301f5a8801e08010692c18c4801e7956f0008c0808dad00272880b8080a829000558821e09483400a601c5c001f4113848039a080ae71003cfc800208097b7009aa08018080334102f8108034080a4ff001ba8805a080524b00056480bc0800dd505f324801e01c8a000060859a5500007c802808118610002c4801a0820a5b000230805808018d105e620803808004a3024a70805e08033ad026f1c800c084519300003c804405518c001008003df01143c800e080649f000788806a0800d2d01dfac8074064a3c0012027c5800827252d4006804325c030a321f9000441d5c48000c08002951d443080702d2f10001e0e6b440066080163d031c98804a5aabd4001017a6fc0180069eac02ae0803eb900b28880d80802eeb002be88012080163330b584800a0802b3f011c70804a0800a8506469c802e08714d100006080240999fa3000018801a,
  0x80a42700167480cc08016c30011ac8002634430002a03f9f4004871b0ac003a54bce8001408019c700247080a2080ac9d0063948042267b68003608002c500ae2c81200807b19003c94833008166a500304c81aa03f9c80018080016f0c25588022080025f0670748006080c25d0007688054080028d83c5808056044d34005208000c112fb10806c080ac4500358882000814c1d00011880ac0de6000026080958f0003d4804602e8d8003c08071f50002d0801e08002dd033edc804ac50c20006c0803bff000cb8808a080ce7b00187480400805c09007cbc802c08081bb016714800a0800d810124388144080005918618080380801ca3000e3082041a81a8009408003ad02d120820602ba0c001c2272ec026608816130000d081140857f8002e01ac9400b405a6b4006208000430540e0801264db4c000a08002a57908d880501da448005408014a12b1e60809c0c68680016,
  0x48324005a08073e700f9a8803898fbd8001e03ef5400c403708c004a01d5f00064084342f000048801a7d5424007624730801be0800119860974817208008a5008e3880383cf578001c0a506000b40ea9d8005c08000e901db0080040805381031db880b408010b10560d08012222c3c0096080269b0a11c0809608005e76aa09480140803b8105afd4801c080d8cd0013ec81c408079ab00076480700800c31002bbc800e0800683014630802e26eb3c004208004450791d080140802b6f02dc58800408064c100066080080845a75000250805a080e10100082c800a02bc680048080115f3985988038080045508005d100471900040800b030036c080380806d9300aaf08070080006b1052d0809601d82c004408101ff00010483b8082e04b0005c481b002271c001e08034c90320108032080565d00aed480282220b4001a348b680016081110b001ac4805c11c044007c080009d08000bf035f7d0240,
  0x69ff002ca08049d30027e48290080091d011d64800a33b1480068cc3638002e10476c000208010510a4438802803f2b8000808026ad016328801c0800b57470e808084092ec8002a0806d2700690c80b6947be8007e080096b09211c8004080084101bd4483021e989000d0072d5000080807d45000a008030071f60000619be6c006a080008301fa40803e08013d90672bc804c073e0c01c802786400060b301000260841f3f0001ac80060227d8009403aad0003e03edbc00cc08018c102b5dc805e0801ddb002640836c0d486800380808495000c68801e8234ec001c08063410002ac803c0800161080024100adc5006c080058f005424834a083ac630000e080a80601d0000408202a50001088024080038b030480800825ed90000424af08002008e502700003880220813ea100045c803802ef2400185d1c0c00a267ac00003a,
  0x800c41201c3c802008004ff00d90480a808008f500a94c8018072f7c00240801e070033f480040f6c6c005401af6400140801e4f0013848018080019917a9dc807608005db03fde0801411352800b885fd5800380b1148000c334c40008e4449e401940b79a4011808101f5001524802c080762d00091c8016080010f1204c8805abac4ec00420801b9d0bb530800c02fb3800e408016cf03813080300fb070002405ce9800e6081135700011c800a0d912800320814c7500013481e60801ef7000758805a05fe2400d22d6220024c2257d8009a080013303201c800c0800035080006b07c4c5000605edd0001208012af2c8c2c803eba4eb001fc180138018808005b3167f3880ca5a7b6c000659c6b80054048cc0000208175910003ec803c08156d70002a4807801a32c005408045e302b144804260005800181985080034,
  0x80616f0048e880be14546400020641d8003a0801b7302c0dc802a350790001a7b055c003a0801fb5002ad880ded81314000201a5e80042080228703a744802e0800b994a4f7880441f79600034265218009208005a700fc9483ea08002770455c080fa255b4c03c81fafa4001e080008b25aa80800a0ecacc005a0806d4f002508803608009eb0099e4800608040670003c0802603e9e400160808885000438802c0805b0f0222b080220281dc0006080c065000720800e18e77c0018086df3900004c808a2afbc000363394540118080051103930c8012080010d01a700806c0255a8004a429d04000a08018c106dc8080120869d630000cc8038147e8404c608000b502c2e08440080b21f00a220801637080c002a08002a10292e0805008a4f1b00004080120801f1b02383480226eb54800120807cc0002536ef0003a081452b00024c8030,
  0x80235902060c81121f4b500416ce4bcc0028080076101226482820d41f000020802a6b00086c805e0800647011af080668e29fc00200800e210f70c4804c198414000e0803635001e7080340802e79003a08806e323f2c001e080470017a0802c2f02cb94803cb7187c00101af0c4000ebc2058001e57bf54006410713c0032080bf5f005980809c081bd930004a8800c740bd000040805219003a6880120800b8900d71c806005547c00d424d1b4002a06755800940802cb30a8a20805a080012500d5fc80020800935004dd88034080219500600080084c0910002a131d040010080035b1c929c801208061f1002448800e080a82b000404801208005cb56e20880460285b4019453aa3c0400430e3c001808000fb080019909279d002a080472f021960801801ee7000a20809a9100021c813e235ad000b00800e7d03d5b08042c537bc002a,
  0x80348b00637482d40597fc000806caf4005208004a30dcda080120804cfd000414807e0836d9d00024080780800ce50c72f080ce0810a4100097c800409da93100000c800e0806b05000bb0804808005bf0035008010080194501b12080aa092d48f000014800a0787f8005c080483d00fd40806c0a3c7800341bd38002400800ad9072300800e049bd400824b5ee0002608108b3000dac80301380f4002408054b3002824800a4180380042658ca4004402cfe400c00800301013dbc831e08001a5127f10818a9cc03c00240a938c00200807e2900094c8072080c763003c10801808013ed02bfa08082080351d08445c801e1a7120000e0498ec003a35ab10004a08004fd0312c4802405a884003a085977f0000c0801a084f26700010c804006e3f4002ac9c1380068081b2db0000b8804c159a50014c0800a97027de8802801b228005a0831cc0080,
  0x99c758000c155230000c092968004c08005b390ee80800e1ba2f40058bae9f4001a37c880001633a554000e0878f290000f880d8067318000a14b194000e08c0eb7000038802e040344005a288b88001e0807e9b000f3c802c0801271016b748022cc5250003c84f348003e0801ec5004cf480122f4758003408022bd085a708002081a7c00700272c4002408008ad05c6ac806e081ca210002f882bc080028101bf30803c080094f02adc880727d24ac00803b5624001c0856d0700030c804e0801c8b0009c080f608009711028dc8042080001f080029307daf100a808002ef00d08080aa080011501fc0480340800061080007f076a354186080041b0167888068080022d080025900b66901dadcc604002a033c2000660bfdaf5000004803c080755f004804801208027c50ef3088012386ca4004601dce8006008010fd19b7c8803c0802dc703ff9080143c7c2802d6,
  0x6d78800060a79dc00188b0014001e080244d040200808408309a900022883f01557180056080148d0032d481900801b8302fcac8356080ae610005e08012794c6c00181e651400880803b5f0005dc80021a74e8006a080067f0efa3c802408039410140f48006080febd002a3080d43490d8000a0864b40002080224f0007f0801e0aafcc003c08070750003f480061f1ad0000a07c9d4001808252df00054c804408002650800493011465004802a05c006a0800011325aa080080cfb500052080016f78891c803c085189500012c8096080009d08001c1019ed901627d3de4004438c99c008805f6c4001480b94c002808017bf04bda4803808008f500988486000f26fc000408006fb40844484c23fc228004222389c000613786800060800dcd05b464801408042c5004fc4802a08001eb2cca2080420ae3a4000a08003fb8ca0a880140805ffb0185e0800c,
  0x803775000dd881f8081ee57000098837c13f65000c808024d70017208076025d04002a0a15e0002c08005990535b88004080022d26f94080184dcfd000482b620001441320d8004802c08800080f0c68002808001df00d6c880020809b3500071c801208b2709000020801e08064c100041c8018bd4b44001208000e50282d0801607bd8c001a05287000ca088630b00003c80080204c40006080039704a6c08046822924002c02a1c400ae085dc6b000080800c080478701a9488094080018d0105c0800c0659e800a40805701000520815608000df08339c821a08001c9132000815008005ab017be0828406836800fc08041210078a08082424c440090082c7290000e4808a080ad8100091880020801885088f4c80060709b8002208b14930000848032027890002408007c3005c088064080043f1156208062080835300101c8018a27e6400de08bb171000070801c,
  0x7c719400a80807ba100052c8084178aa4008e080e3270007e0813208255401aa080079d7f1b0881dc81a8d00034100002508000972b3a5900200801223000c9880c60801e7116223c80169e48d0002608088190002b480124b62200046080001d0a97f4801208000c7087bd0802a23c184007808000b303e184803e08108df00061080420801a93000d04804c01c3bc0042080011575a1708020d03610004e1bf3dc012c24778c01b0082083f0003dc83b4065e3c007c07743c001e1349a00042080078d025ddc803c080d7ad0004ec80480800089080098901ce85002408004a30377c480200800443016bac802a0800b890c22788076333d4400da06e908018015a3e8001c080371b010c20806c08001fd026238800208038990085348018080732b00d13c805e86a9d80024367cb00014080035b010dc880220804855009cb4800c0800c6d6e9b8c801208138430000d8805c90ecf000cc,
  0x7d88b4001e08ff173000048805650d11c00300800d1301f184805a230788030408028030befb080120805b0f01e9fc807e024b10007a5396d4002a1ff0d8000c08122ab00013080720805a950013e4808201cf0800421361dc0042080013908001cd022ce10048a9abb0002a080783500e73c84460f9eb000340c73f800d403e360001038ea40005c080db8500336880700a8348007e08005518efdf4800222f088001e2aa90400181137ec000a054e88005008079f70007d880d6080011b71f16c80e60303d0014e08022a300ebec8080080042d0151e482628ad3b0009e01b44c004c2a2bd400900287340024061df4001a1a324000044f93c80018022848002008008ad0ac648803001a4080262080402b0022d4801408007450079ac80f4080062300507c80140810edd0002d4803008008bd1e0334803c,
  0x7b9528006c0803bf5000420807e0e2b3c00061bceb8002475f030004a081435d000134800451c24c002a08002ef06f3608048089428f0000308008142a80005e03ce0400560a19c80070a0f188009806a91800b208002bd8b3884808405a96c009e0800c2500e36080b4080046917fac883be0800acfc19ecc828e08005f35af2a0801a083f7cf00008c805e2ee8d0000679f2fc000c3fcdbc0002080092509a52880783588c8003a08aa65f000024800208036370048a08058081f6250001b080560801b3b00aa9c82f208005170043e080060800db70024248032080063d00a8d08018080011b75e80080840800c7300f9e8802e08003cb2b18bc803205eb2800a208005cf1475ec80ca0810bb30003608042086bb670001a480bc8a6464019231eac003480801d69001e50800a08fec6500003c80487b29dc002601e64000180800a134a3ed080540805435000cc8800a,
  0x6d30c018c06ace403040785dc0018082e16b00051c804203f1b0001e0801c55105fcc802608292e1000328803c0801c090046708028043e6000240a55e8001209e612d00000c842e031618000c281980009a080266f05145c802a0602e800020c7424006c14297c003a08acca90000a8803622dbbc009201cc48002a0801ae3003c14802808008efa5828c804e0f3e28005c01c66000d2145c1c028005c97c007202f658003c106b60004208000a708000e5245d9d003606dad0000e0978fc100001c800c2c3fe4001e0800337006040800402b7e800060805c470003848012080bc23002d488020201ea8018a080119b08dccc809e080ae2300684881aa02136403a612c13800ec0dbe80016803a510007e0804c9900a48c8006049fe800220323c40008080020920318c80100803d3f007284807e,
  0x3eb400028a8069000180ab0c0003e080307905bff4801865897c006a08006f1016bc0800c188928003e080a3870087948012080048100519880a6d508640014080079d00e144801808a9e0100001c80300809b8d001054801208000b301be2081aa08317ab00005c80100800e270017ac807856177400e617507001800802531045a9081983eb00000600965c0028c08000670334c8805008000df0121d88034080048b08005cf003d2100240803c17028038803e080a7950005148034081af690001d48012082e01b0008708072048a5c008c0206e401c60801d7d0045a88038bae19800100f8e08005408009ad09099080360255cc000601a32800ae341e5c00420514f800240802b13074a90805a080022d068c7c80720804cf30005e880ce083c60d0003ac80040800985001d34804227051000500800e5d00203080280756c000020860f47000034806023e4e401bc,
  0x4b963c000c0823ff9000594800c081962b000a448092080047f00faf08034058b7800060ad63400960800e170029d0803808010e75093c083fa1ef05400120aca5800c2080aa83000b44816c055ddc01860801b4f044c408164097dc8009608e551700001c80ae01f2d0000c0805b3d00048880b40c0ad0000c08015bb001378802a0748f4001e9e7868001c61a6d00044293768000a080006d08000e580d2ad001e1e20580044034bb0003408024d9010ba8803608002dd096dbc802c08085db00824c802e08056ff01f788809608181250003b4802408000ad0a1b44807a0800d810013c0813612557402f6080074f0321b88012025c1c001008024cb000b34801458ba6c002ec4176000440800089085b28811e08000972dbc4c80f8080205f000d6480d0081cd9b0001a482c008a1c03000074814e082eaa700009080183e53800006036444000c05beb4000e,
  0x3341d000661de58402d08ff7b4016835721c03d2080148d00309080740806553003698800a08068ef00101480422ea31000809be4b00010363f90001817fa60005c080164f0087c8805414fd4000060800a750180c4802a0803f6700f8e0801c08005bf00bbf8802c03065000a8080295d099d0080780621d0007808629750000e080340839d0d00064880380869cf7000028802a080041b00eef48006093b0801121423a4006608000ad08000e90554590012349d7c00ce080833f0003b8807e41420c001e080062b02f000806a08000f108002930420cd003c5e9fd4011008012732e2bfc84080804f2d02eebc83b4080694700a0848024258e44000406bbbc00240817eb50002c4801e0801efd161028802a081962d0005dc805cad2144000c080700f01ae7c801e080006d1118f8800a11157c00120800a39004590802a30dc740036086bbe7000090804a08a74c001c,
  0x803b9b0012a0802a38226400220800e6b0acfc8807e193b9c0018080064100375c804e080ae050001808122bf99bc0046bdd7d0018257cb740180083132700028c812008006fd0069dc83843e2ccc003a05a450006014bfb000a80805e750002a0801e085466500006c801a08008dd014dd080b4080c0b50005d880100800a3106c3d8803c028950001e0800c61004374804433178c00761b51c0005c50cf180046270a44001a081c0450000e880c40809287005c40803c08040eb005e6880080806d5d0002d8801c2a3f00009608000c708006d30189fd0020276b44003a03c960000208070c7008f14801697a850003208003f100590c807608fa30f000060802a08013ed00456c802408004bd69047480846b7f54001e0800ae5638640808c08000476c1a48803c01f750001008030a30007b080320800133080022302122500180808d5f00ea8c815408002ab135ef4801a1965200028,
  0x2b74000c60800511125afc8480080071f039234803c02868c0032081ed97000268801208002dd0191a480840b91829000004803a05c4180020080250100b038803c082cc51000080803c082cc030000b8803a08007b500218480d408005fb004034803a0801db308b6c8800c080e07b0017a08014080025f134d28800c026420001e084494006a094110003e0800bdd02b1b48076080132d206688802c11fe70003c0e0ac8004c080044f0ae240800e08fb5403165debc80038080694f0007588018080152b00ce988054033b9000060806ca9009dcc80b80804e0503d9bc80320c3890001e01f534000c0800b5d83c94480dc0802047005eec81040eacf400c60800e7102ed9082e0080d01f00015080120800a3d07242c800808005150484f4808408002f91358148034080222b01302c801a0313a80058102948001e08096e500018c8036080370302bbc0804e052044003e0912280024,
  0x554ae40012183930000803b38000300802e33004be082260800683002c94815608005add76fb8802002e708000c892b100018477a60000a0229bc000c080a111001a04800e08488c9000418801c08030a9089ca0805c01c978001008003ad65cef880720800a9f001e9c806001f11c0036080006d06ad2881160329e4006cac0684012602567800d832ac08022e0803eff00f2d482ee031c000096080042d1070a480042edcdc0024080352d012d5c803855f664001003bfc4003cc5a0e4001e231cc0012c19dfe800300963a8000c080015b0a2990804e06a3d4002401b4d400440488fc00420234800040080035bc32400800c08433fd00004880080800b2d012d48808a0e815c0070080476f000c0c8014085407d00002c80160800581d0acd080180803e41011a60807a2fe1bc00040e1e7c0012,
  0xcc8b4004e0800ae52bdef0803a1d888400ce0bd20000f00805fcf026060821c0803925002f68808208049e50068dc800e080c25300a6a8800408010af11ab4080060d5ce40006080044f08004e1004f09002408049d30005a08054080202900097880062a321c005a080138b0106f8803e085aedb0000bc859808be865000024802603b900001609e289d00000c804e28cbd80026086e84000a080007108004eb0273a9000209f73c001c0800581b8860c800c01cb3c00380473d400840800d790690648016120d2002a808009ef029b7080dc08004c7002fe8801e0801625008a3c80260221f00022080026b04d3ac806c080e4c70002f4803c973584001a8e2838002e0ac60c900000c800e080374506d5508036080013d034fb4804c08003970154a4801e09cb1000d80dae2000561746d40058080d2890002dc801ea6915800780800269102bb882c610fcf402265057400006,
  0x8075f500151c801c0803f6701e0b4801e080008b02f1c0803208f264005843a2d4011a080008932647880121ba824025403bc0c018008026b3040ff48084523ba400e80baf3c025408179590000c48034080092b0473c48008080032b01f8dc800611f7c800100800ce300cdc8803e06cd34000c08000a7080031d02b9fd00e28128b0001e080f6dd000384803208000c50194b08046d5e094003c2113bc001408207fd0010cc801e0814bd30002088022080033704196480180d335c000c34191c0072d81bd800ba163974003008079d5015c5480320803a67000d00811808fc7002000226f000640237a801e20ed06400280ac3bc004208004ff00a950806e041b0c032a090cc6d0000408156048224001602a7980012080013d05ea4c801e0d7118008608019810b9284801e08023bf078c4080060800f0700dffc80280800949008124805c,
  0x8002c57b0d748024080015108004d50175d5000e0cecc8003008000650633b880dc0800a8100c0f08002082b295000a9481ae20421000d808004810ce5e081fedab9d400841519740182ccd088001610a07c00080802e39004c4c807c081f0d50005ac80840822a530004a4817008046f900449c805a0869671000128808421f40001b416b138000c080050348e880801a4467ac007811af7c00540801459006e54801e080983b0005d8806a082fb1f00006c80900a6a6400660802b55017e98807208145bd0001d4803808936c021cbbf44401180800cf76d959c805a15b0e800080800a7b0441c8806430b7f0006008002390806d080c8080003b158ea0800421ca3801ac1014400030080083f5842a08130239a00017c7d0b280024019f4000c00800907003340800a084e82100021c802608005cf003e608154081e7ed0007988078081ef890002e88018080026b1a5db88032,
  0x8a490b00003c804e154458001408013370faf708004080fd6d0005e8803e08008e90381d4803608a174900004080400814a2b00024080660806b59005f1c8038188314004608018551ddeb8812e17426c03342dafec010438be44001c0811147001194800c413784002019330c0004080226300a56c800e080a2c5000d788076080e6110038f4801408005b315ae64803a9d10d00036080b5010008f4820603e878000a0800047080006b0b6095000805a8b400ca0846c000bc8ba4380042090801900001c81840802d9d01497c817a226488002617cecc002e080bfad000420803c0803d7b026448801448598000600801dc5013c4080cc3e54080010080023915da88803c08012290af9b0806e08108cd002ecc81a2080b30900111080680808e010001a0806003e3200160d0c32001100802831049400804608001f300bed480020837de9000070806408002814999f8800808015650167c88016,
  0x80141b012f788002d9bc0400120802ec100e570800cc26678004e08001150276ec801e7019e0001c0800d1f00160880720d557c009e097598008808000c1016458814008045ad0071c8805463da900006051b3c00f6ac5718002e0806f83001cd480020832e19000248804e0815e4700105480b408003f508004810097f5002a95f7a00006080132700e3b48010021f3c00241b50940158889124004e06f820000a0801f0d103a34800201bd1800280806601000378806c08004a30e0fa0802a0689f400c8083b5a50001648196080009d08000f12836b105a20c305bf000004801002b9d4005a1ae188001816a898002a080005308961c80680598c4000c0800133186adc803408008ad15708c800608003a9003e88802a08202ff000bf4804408bd4b50000448028030594003813e7cc009c01da4c02be080078d4fc9d8804604947c003208039e5002b1880b2,
  0x54a38005c01e0d00076081919b0005dc83aa0808ca700f170800605b69c0058080068501ade4804e080c7ff003d68802008005110038388052080755f000bc48044d47e9c010c080240b02f90483f0dd4f5400748da114002e08001b700eb508032082633300008c80187be80400240800a49050bf480f4083442f00057c80060800acf0ff00080020800905006afc800a0800d212dd3c88056082eb3100098c8004080008908006a3026ff540960803d9d002ad880803c453800783314180022080082300abb48056080223100aa78809008090b90023488022080136700a47c8020030f5c0036080016f08cae880101c57c802e2081ad40426080273505c1488216080175d18e61c803c08001cd01f88480060818d57000e88801e0814aef0001a48044043874000c2e1abc00be082d1910001e0807a08003fd006e5c804848550400180dd67400360b9540003ab3fc040008080008906c2548022,
  0x302294004695f1f000bc0801867004bb8809062154801c208018c7007c7c802a20cda0074808006df104610800e573a84001cb4ea24005a03f8b800027167bc003408021b301bf9c80060b0e500008148f00004008004b112b580800601fdac001e3f03d800840824b1d000a5080444c3a1801680800e3546d918801e08057af00541c8036036110002808a17d3000060802408008a5006138805c098260001608041bf0125dc80120802fa50028508066084d897000054802608049e5003d18823a04a63c030a0800aa9027f3082e4080ca090043b8807c6824100006080277f00d974801e03c2e80050080017b1620f880225a9ef400062f13d8002008006fd0051688028123018002033e888003a081dfd700102c80c00815c31000f8480d40804e19007e64802408001010800199033bbd0022080e9b9000300804e08004a91d307c803208010c9099e00801c,
  0x8008290bcb2480d0080285d0006fc801408031ff0014bc80060800b470036c88010080006b11eab8800c08000830800139024601003c08002cf21988880140800a49001ba0804c080a387004c3880a20821cd3000bf480140800cf142af7c80b208001af630b8880b6080010f0a5dfc809008001c908005d10126f500b201f218008a0842ccd000564800e05153800ba08007bb0145dc802a39965001f207a60c020a17d988009cad7ce0003408048cd038bf8802a08007554c662c8006080125302ce08802a0214bc00540800abd02661c8062449c48013e08000fb167204825c0826ac7000e6481f4196eac003a01a5f8005a02a84c00ba080023b058aa0804a08040a901540c800a080071f002598804e70a81400b42aac74000e12c098006c06b200003a08002bd017afc80480800c89005a2480200846993000044800608002d70055f080482532a000287856d0000647376c003235b8e000a2,
  0x805c51000eb08058080146b001f20815602702400f81249e403580800551006804803c082f8930001d48038080244d01aa7c826207a9b80084058320001e0801a050089f4800c089b40d000084801a08002dd08003e5009539002a080031305acac803c081b4d5000fec80e80804f7b011fc4807408007ed00a21c808a08001df009b8081080806f3d00085080c0080310900067080462f01b40038080037300c1ac800a0828a030001e0800e081a23f001184800a0802c1700597080602a2b5000fc6b9b6804620804f3f0008f48258080042d01fcec80120cd62000020921ff900003480d208030fb000538806c740120006a0a2dd9500000c80180800bc300b9348014051df40046aecd6800020800e1703cf4c80307eb8ac0034080218500cec4800e11b940001808067e5010910807610188c007a0800599108c5080301481b0003609e824002408072cb0098bc8228754fe402ec06318c01f4,
  0x12f49c0006100004924dfd880e802e12800a231629c00620808fad0001f0802808002650e97c0805a0802db500a5fc8020059c6c00d20823ac50006c8808a095ce401c00447b4015208005178ff3f080c008009e303241081444effc801c6080c4b700015c80c21350c80082080247f037a1c800608003d108007cf004909003205fee4005211b5c0008a294a2c001e022770003808011fb041080800a0d0bfc01d4080018d0168248032080032b0048a0801e05a5fc002839ecf4001a0591e000ac08005290118c8802019175800160ff4d400ba080341b00df9881b2029e6c0186080982f0004b8808876153800680808df700d49880cc0802203027c80801008075a70002a0800e0801f4b005224802e08003972405888080191948001601df64009c07d3ac0002080008b01da808030080181300c760808208325c00de080007111d6608008,
  0x80058f00636c803ca8588c00d208c98cb000090802c4a025800ac08006cd22902081e02594a001a6088c62100002c80e40800a3dc04d9c800a08004a351a338801e080085f00f6cc803258b038006408000ef0800115067c5100ea2df1d403080803fcd04decc8096083be5b000500803008004253a38e080062bf01c000405fea4005408002a502f3ac804401a89c0070412f14000608000534170f080723073a40006297d80002c08030e5007658801008cad8001a2185e400300ac64c0012030c50000408573ad0000a8809e0804f07007ba4806c3abe84008e1bbf8801740b7b70006873a56002fe080b11f0015848396080023b046d2880260f204400280862c3b0001a480140251fc00341a8d04001e10fb900002080143b002924802224ac68001411f7a0007e047d44001808a722b00001c80420800359014ef0801e,
  0xaf841c022e08ade0700004084740805c05001058805408000f108001bb0294d1000c080cd3d0084c8801c0815589002ca080c059c160007e08000c1015fcc802a0803341011610803c080001f08002d71db159003e0800a810016c480460807603000210803629372400060800175335ad88008143a2800603ec55800b408a197b0000e080460903b4002a08004eb041a0080a4041c7800220813c97001cbc809808001751fe794801c08037ab016e84802a080006b0800089049369004a26f48c000a080006108001a302bb910030080016f01ab50820608005a707010c849e6646e8011a0802b8d001a2482109bb12c0042085d73900029080180426e0003a08003730fa71c800802656c00280800c910027e4800e09caa3100001080342dfeb8000601d40c005408007f711e2b4805a0800251875e20801808047b10018f080660815edb001914800c081a6930002ac802a4af65800861b2d4c007e0804e79002470807650d30c000c,
  0x62baa800120803a27037f64804608018ad02776880126d0eb4001408043af00056c804208256800580800133731d7880b608020290034f4832e08101ed00321080a206831c00b4028d34006c080207d0ca8fc801808049e1001d94802608007796f2570802808005ad03714080b6081cfa30002b4812a037c80002a08001d306c03c803808059b1020b24806053cd640030071314002407ffcc001e6dd42800640801aab1c2090826c087d8802700a0af8013eba4c9400220800595107f288018080049301a508804a0800c7748961481ec1ae304000a82ea0800120803b030101c4803804a1c4001008004c700651c808a080e6d500042080480801cf90008d080500368b0009a08009f503ad94809806aacc000c0807aa500049480165981b8008a09c570300000c801e0a1958002408005c904ed508006080bee50001ec800601d44800320811f2d00463c812c,
  0x809127001680800c08008f50ce4a880f60806803019224803e08031c300190080666f82240070081e4c100011481dc0801f0d0097cc837c487c8c0078080cb090008f48024080546d00237c802a1561980050094228000467c3500068380320016c04e9d8018c080a1fb0035d0800c80c3e8002c080005308001d30388c1007e0800a851cdcd480d23340a0000a027bdc001408006cd00251c800cad9e9c003c08025b100697c800c0c40c1d000004801ec2dc800046083247100018c802408009e3008d54800232415800ca10fbcc00960804db300cf18806008932800800c7af8018a08002870085bc80c6352b18031408005db2213e0806a080016700d92c802608077c5001dc082f808001a51ee550800207b89c003008068ef010304801005eb9c00420818f5900013880084a4178002a2bb4e4000a08001af0e0850808c0800b570018b880fa1a53a4009e,
  0x3e64c0002408025f70005e8804a0802e0102bd9c80a6080124100e1a8800e46c67c000c0801ebb0b72b4801c30cb64005408000650574d480120800a611c1a60802a0806fe3007194805c080179f09f134802e0a3638004403c6700004080492b014ef88080be1c48003c0808b2100041080ac08046a9000dc8804208077e10111e4828e10ff3800d842c73803ea0f43bc01b608020b10295c8804808001750d6e48800226da3c003a1c7280002c080008b08001af0d817900180801945000d5880040251d000480801e2b018360801a0800a3909aaec800a2028a8008402a2d0000808001c107ee00803c021c2800de0800bf500653c802a08c908003c05ed0000880f6f90008c080a1a5002d28806c12a000003c080756b0139588054081fe79000b2080de080924700127c808208026ef0404a0806e080071f0029b4804e1054d8004e850cb4003a08006cd03ca38800c,
  0x454c2000060803059001284800202e2b0002a06db44001c069894003c0821f7300015c803e081208b003ad0803a09c1bb100000c801e0802da1001560803008001c94ecf00801203612c00380829eed00081480420a106800522b2b4c012c08000290b2bcc8048be449c00f815a73c0354c096f40298080bc77008154821e08001515f77d88022080c253000ef4804208008c30eb4108062080224b0177bc80a6080089f0c2e80801403a0a8000a054c8400e45e887c00260800d4f0b5a908004233718003c05ee30000e08004a3167d4c80340902bcb00003c8008082d54003c4a8304002a3f179000160805a2901392c804e0802923015d38808c0974f0009a080d82500399c800e0800b9b0102e080367d938c003a28c440049402072804de0800935007b5480180800a8100c264800808008a5001d2480ac08004bd004eb4800208001510322c08040,
  0x8e91400180838cdd000084802c08002f520ce5481660800be90124f8804408258d900095080100908cc10000308030080833f000cf0807a0745ac01f803af94024434d6dc004202a240004e08006b904683c807a080f20f000170803c0800b29320d08807203826c00a0aa29ec0018080047f00acec804803e82c00fe0802c930b072880c408007cd00f7b0808008005f31ea6708094080051118922880de16c9ec0002029d28000a3db99c002408002330215ac81d6081b877000fa08048145f70052e080ded7001eac803c08f06b900001c8028042da4003652554000a2b7fa2c00aa056168003c043630001008000c10202b0800c05ff88002a0e70e4002c08030a300b1c4800608012b3011540801015e0a000440857f9100005880542d30b0002a080279d0334e4801e0807c670140e0802e59bc44000e030f8800220f135c0042,
  0x3ec64006008246b50008ac81c20824c1f00034880ea01a46c003208148310009e0801e080494500d07c80120841b85000040801e277a44003008011c500116c80c6257188004c690180015c08197c90000d8809205677400520483000026251d6400400ebe0c003e1b01b8000676d89c001c029cc4014608a9c7300006880cc01caf00100082b3001b2081ae9d000164800c4f04d400160db978004208019a301e11482d012a6a40048080033505b5cc80360800449003888801a95269400300efc7400600c2f0c000a0d4460009e080052f0879ac81541cbdd400260800ef9001810803673f5a400100800c5f01953c80d40817437001bf4806c32878c01743504ec000a0d0c9800a80e797800480801d3f06a278801a05fef40042046d50004c08215c900007881e8080358d011fc8802e,
  0x80033d03181080420800dd304dd7480060803263075d40804e0816811002584800a0d689000061d549400240801369000ffc8030080690d01892480420800a494a12b8802c082c5f7000700800608485b10001b4806a082d6250002a08194084294f000068801008006490074288092080d75700233c800a0800377027420805cb2e488006a08004431eab9c81507126bc02cc0860a79000064822eaf0580001614d7140002083272f000070808a5091dc002808000e9086754800e01ef10003008028d9005950802e3427d400061b0078007208033b9007524802c08005d100bcbc80100802e790007ec8018a3dfc400800800a21d2849480e8788484003e33aa500150080068300fd70811208e95c009e0868f0024a17513400923724e80036094d8c002808019991d513480480803cb5041604800c08000c10800107048d2d0066080247f00244880600bab58000c080114717db10802a,
  0x5e7c4000aa4235bc00460800d55070b60811a0801f7b006354806c1a265c001a08075910026e0803ccd8c880054080015108001bb00f881009c357c68004208ab5c007c0802c410018fc808c0800683077da48084a98a9400a2025b38007808079390001e8801c080046301a7c0803001ab20010e4c82c404da08004b1008bb081c22f7f9c00020845563000428800c08004e1258dd08072041eb4001e0b2f30000c08000610cec98805e0823641000c84804a08128e3002f78804c02f070000619a85c00080806da500109c8018d360dc0024080b11d000314805e08003b300de0080da0805a5b00eefc80a008021130066e4808608025cf009a00803009a3a0000c080038b4110e88030080048b0635f8804c0246f00174080079d1b4e7881700ad198044e434964007208002c500823880140957e6b000020800a0800ae7260b14801ed40f100074025058000c,
  0xa684f0000608011e701970c80ba2c4cd000be023de4011c14bab4001e55ea4000220800fb5006264802a0801087021d08804e4b7f5c0020085866d000034803c928fac007e080035f024928805a0802d89001ff48022080023900b76080380800fb30016308142080076d04ff4483260800ad90016a0800608032170014d4802201f890000c0800e751ba78880da0808105001814802206a440000cdd28a80072080037101008c8024187c44005409e3940002035570001e0800329017584802802ad140002081b45100134080300804dd70029e0815603f4ac007e080095500b5888004080022301323080c008005f300b7f0800608020e701889480025d5aa000160583ec003008029d500867c8042080065b0039f0809808004cd02602081c64f36bc01b808027b90184dc802206552000fc080568f0074b8802606d6fc004c0dd64c003c17e3bc00c6,
  0x70c7800ca0800b9b253044801434dd2c0046072a20002c088478b0000388022092f6400421a5140001a08013452673a480102d90240108085af8300005480ce08060f50026c080ca0bc1540056206b0000a2081c39d00010481b0080cc2b002fec808808002cf06cc6c802408000ef080024109195d0038082500100008c803a0821a3100012080de0800101037e2480d40801d0903bf3c80b4021b54004c0475d4000c080121d04a6648072080066530684080680673d0001e03067c00660808a7700fe3880640800097a849e081923b99c4031e08005ab01eb4081f80800cb9001530800e4b8404005e2b30080014683b30005a1b6cec0058080013d39984c803e0816f2d000250804208017330058e480700800fd1002f1c80200802b6d00a304804e533810001e080074f3fabec800410cd94004ad2afe8000609c5d40012a1f6d8001c080035b4c14908020,
  0x3d7634003c100001d08000491911250128054d2400900805a4d0004ac8016080015117ddb08068082fe61000a60803c080032b01eff8811e080092b0035ac8032072f380252249f7c000ac51690003cbd988800080807d3f001fd8803a0801597098b5c802a0800de71d8b0080780800be9001830804e0802027000b7c802608000fb025bc880100800a97033d088006080109d039a448072082068d0000d8815c0a9c20007a069f340252080021d466678806a03fccc0042080019101f5908200080010d20807080949cb328006e4af7a400820800ad90ca00880141000011080013733dc4100e4d9095800d60801ead03aeb4809808009c700d2f4805482543c004c087efa700009c80260800b7b08983080420800ce561d1dc805ebb0dd000300393f000fe080b1a900021480060fa028000a087e4c00180803d33003b04808a0800241199c508048cd0680012008020b9002c408326a5c67c0126,
  0x12cc4800440800f9500233081560b32fc00b80801e710043d4800608000d39ac96880da50fd8c0030080015b250e2c814e080702700271881f20800bf5008c94816e08072a30026888222080c49900195c80e00800a851fbfd480360cf1580006051a2400340bd024000828b9f40028080772d00d53c801404483c00f012503c000a08024cd0743b8803808000710343a880040763200050088a0d70000408060502c00005808056f30296708026082557f00094c8018080079d00908c80240a2cec00b8080112d00aaac801aa07f080016080276b00a2b480440b1fbc00f4080028115e1fc80c20800f43016a78800c0257b00076080165501394482ac081740700095481b0182394000602c100007a0801b83002f1481660801a2d0012c0813e08010fd4a0a6c801412282400540889c4004e10d7b8008a8e4ad400164db09800620803aa504ff0c8028,
  0x7d1cb000240800fa101f3e880460801319001134800e0801acf004e808018080137b075010800a944754004e080001d0943e080021407ac001208012fd0bb0a8801e08009f52ed18c803c3264140040216ffc00140212bc009c0815d1b0001f48048082ec8b0000d48030a3b0c40022112950006e08f6fc005e08072ef0006d8810808046250369a880563a8de400660806f790118f085f4080258d032ae881bc08000ef080049d01add1000434b528008a0802a0100210c801203c6f0002008016bd00fcd08082080002b08000c10887350048b1561c005c1059c4001208018b3036140801608009a900324c80aa086b7af000040803608c5fc00540828bc500010c801008002e305c1b4802a0800af33a1da8800e04b82c0076080010f01c9508048080002b080006105c0a1001e5378c400b008017a50016e4804e3a9348000a08cac7b00005480060800c2f006f788012080018d023e148030093650b00003c8036,
  0x830580042021edc007a0804a57000be080580800e95018810808c0800d0f001268801608469d90000b48008080010720ca8c82d4084353d00005481fa31ea40031802aad0003c081d0750007a880282ff238000c2453d00006a4e0ec000202c7e000d00801ca3001b00805608ead5700005c803a08009250058e0804e16a79c002c274c4c00040800337034c2c804a02f51000160801cb7001e248108080035f0056c4804806d0740002a6ef80000633f0ec00240590a40004080a9fd000c0c801808000c105655c80420bc1300020080079d058610800a2f3fdc00da08002f901a9f8802e087bdc00060bf400008a086b16700009c814402b5e400120805d13002940877a01a334006e0386b0001c3298380014111470003008009550027b0801208004690100dc8016088fe0003008003477be7008050080642b008da08078,
  0x8052bb008fec81ae3962e802540e432002b80801369001a5080060800a810086248016080010f0575e8800c0ac86000060802065001eb4807a081f9b5000160808a0c178c007604bea0007a080848b0002e48018022ab40082080144d0032588014080173300a6d0802e01f4dc002c100037100b7c4804e3b8e800010080022302a2a0800e8f8f6c00a60c93a8000608002690454a4804204fc68003e0834703000194805808004930b511c81621489380140527d3805e253cf140190080045d7ff31480440801f67010c5480040830cad0004148002895880001e0548b40006080024b1a6eb8801c2e6500001e0801237002514801808000470380dc802608084f70002f88004080076d04a1c0800e9a8f140024080c37f0013ac80f40804ecd034c14803274c4100042080044900499c8046652f8000629692b4002a1b4f78002e080d45f00891c811a,
  0x80020b08002cf00c23d00ae080ebfd005980807ecec7ec000473ed8c0060080de190041f4808a08b826b000018805c08005d503f9708088080060701ed2080807e5e6000b8104070002408004c1174ca880380800cb50013788036089657100005c808206ac08000c2d8d90002608073e7000a4c80480807db7009f74800c21b80c003c0b5b4c010c063f2405d0080e96900015c80ec0805d170083bc809a1ed500001a080013915982c807c0800e7d12cb4c8002080e76700073080cca4c218001c0800e574b5400804e5b629c000208259d300076080120800c5f001b1c80ee023a60002008001f7080026b00bc2100580de870000e080201b00178c804c08087c700054c800e38f020001208001eb03d7d4804827404c00160805c1d0027c0800e081937900261480183969ac00060ae878002217b26c016808475c00aa08002930086008016a51fec0054083d87d00035480a4,
  0x8adce900003082c626b0e4005a01faf0002a0805b010003ac803402d0fc000803910c0004080608502451c802c080020b3cda3c802a08001e72e2bb08046100025700d8cc802a0364500056041df400060803dc1004108800408011a5001b9080ba8ede44001e020c4000240800115080017b03e239006e47ffa40298080155f09404481d6a8334003be080298f001494808c080150b2bc96480460ba42000140800ed10047a8804e0800e57003fac81da809338003c01e130001c0800f4331261880085be7a8000c08001bb0118908010621030000601d07c003c10568400060801279033360807801fb30017c080050b079c48806601c39400529d2ca8002602044400100800593037044801e08028310022208066080e2f3001a048284080281f00731c804c188634003e0800c2f00464880b408001cf0359f082440800409006e5880066822b400b0,
  0x2a930005007de9000300800e9b01177080280800443004c2080f0044dc00020050f80001c7bc55800081173f8007647451c00d208065e30015788014881180008208007ed00e0dc80985c380c0210ba63440066a2b6600180080353b012860846813e950002ab41ea4001c080473501d2ec8002080009d01a000803c12ca58001c0815e39001890803c08001610b80c8803c080280306cc60803c0802221001a5880020802cdb0004fc800a08007b50670b08042a660bc00120866fc700013881c2080933b00b6dc80240801a2d002a2480baa91898004e21261c0056312be00010080000b08003291e2581000226ae74006a08016eb0332b88002296a1c00a20b07e0002e080092f2d719480680a37a4006a080723b00042084520ca418b000004813c555654005008001c10c39c480180420d4007e080b3f9000de88090080009508001df0cf8d90004,
  0x2d621400542a6cc400060804261016b808070081a26f0023a0803e6d1bac003001a824003a027cf0000c6529f800e42c2f500020080be930016d0809001c690003008030ef002050801206287c00181249640058712be40078101d9c000808088cf00760c829e14a4b000bc080017f0f353880420800f53001f4c850803d1f4009e0800b2d0059388004080006d02f5e080060800139051144806202fab0002a096f4e70000148012081c17b0000b8800408001c10f7bf0806008a1087000030805408082b50006788008083b3f50000c880de083095500005c8084b317dc00400809f400060800b1b01bc18804a080071301e2a4800a21db60000c9a6fc8011c0875b4b00011084420556d4028e0835ee5000090806601a70c004414725c003c080011908001910746750072057ac0002a08039b3071f74802e0811989002fd0803c0800125018d088054,
  0x1ba050001e080332b0015fc806889297c002848a7dc000608032b7037098801801ae38001808062410085c8800c0800fb5033c30803c08c86ff0000188044080603700a8d081368e1e7401520800223416c20846c024d9801b008299710003d880440801a23000b608006080096b001ba4800a08000a32130008042095bb3100000c80120800dfd005c28802a080438d02f58c800e9653a800664e7d5c000405eecc003c03ef04000e0800bcf00428080281fb9f0011a08030a30008348012036c48005ad302cc00200801c81013b8c8012080013702f140800c0d2a78004803875801ae0804459012e348138080eaf5001314800827d46c016008296dd00044480180802a8b03603c80540809373001884800833fd9c007208b9d00054080799300843883400800b5114c50880a209fe1c0222080563900ba00803e3820fc001c08003e50225848020159e24006c,
  0x8034e100107c80ee0f544800540803e81002190801ad213ac00de08024cb0015e0815608047dd02fdd4825e5a7ec8003c080035b2d8e00800408004e100d5a880420800959008f64806608002e7008b38801e080f83500198c802a030d08002608067e50039948106081d6ed000cc0800c0803cb504b4f8800e02be5c00b8c578c4003c12660c000c08034af04719c807204c1b800020221b400be01f9c800e60805597014b04828ebe43c000300ae320007e0ea974004c097c440072173a4800840801d4b0c8be0806c08023d5000828804204098c000e88ae180082028e6c001a0800dab0051d080dc08002c567e0d8803c0801aad004980803609d855b00000c8006199b1800360b20ec005c1a15bc00340816ee30001d4801a2b7048000ab814fc00067e250800083b0bd800e2bcd984002c0800095be7a7c8016,
  0x8bc3800ba6b427c002c080040f2726d4803a15c4f800500b0b58000a08020e300146480a4088b3690000ac8042db8b48005808030df094758806808024a10191c8801c080092b09c180803e91f55c00b208009eb0041a080020802a9d001ed4800a636a9800380805bf1000278802802eae800aa08030b90061b481721e987000b00a8bf002ce7cb20400446776cc000a1d09e80020080bc99000d58803c1a8340008a08abf2b00006480b40802b4f0010f48012d8f6e00052651d1400022182d8028008922c10000a881c408017f50014b0800a08002650132248054080146b0154ec8090038f4c004e080006d0800283034ff9008aad628c0054080033d00780c800208004810ea7d880780823e55000998803c082351f0000d080040801f49050ec8806608017950bad74817c2beecc009007badc018a0284d0000608003e53fc06c8008060b740030,
  0x802d3b0008948054080123700aeb4801208001af028ed880260800cf701bc94801608192130002d080480c78c0000808049730005f080280c22e0007201dc4c0050080286701009c807210fe580016031b3c0030087a74001e0818f6b000270800c581268001e6d842c0090024f2400060803f590267f0807255dc7c00360800095026820800c2c55d80018960828000e080cf790024748016080007108000e532c671006c080050b00d3f881e20800bcf1128bc81ae0804ccd001ab8800c0800fad010140802a0800059111f6c800e01cbd0009608512bd00009480460251b800d208007bb09f774821c08016db004f8c802a08012df03fb8880fe0803b21001274802e08000a7080035f01fef1001e0800f4d015cfc80120825bcb0005708038080042500994080c4082f5a5000258805c03c20000240813c790025b8802a0801f9d01ab94800c81f5e400340801e010015b4802408001252b5b4c802008006ad0117148532,
  0xfd738006a1897ec00ae080128f00bf288008080a72d0005c880a2587d94003a0647d0006e28f5dc0028080008b07f5e4802a080555b0065d080380802c570014e08010a8f600004e20bb3c00063c7668003c0770a0000c7836d8002a234b94005a6936c0008a0d8fcc04a0a32f5c01780800649028cbc808c08008e10030348082080017f6262e0804a0ca754001803c7dc00601034bc00588b41b4000808002a51ecae480580804e170021cc80e608072cb001ee0801601f464000c080049300888c8038080abaf0059bc801008003593bac8480120801ad5000d38800ca541700060080024b0f2670806205fc3c000496a02c0026080001dc01c7881080bb988017a06a59405460836bab0005f880a233e2b400220803c0d001920801e080010702d8948006941c5800b091b33800120fe50c00a0,
  0x8017bf038edc80464ed2c0008a080028d03315c80960821c83000300803e23b25c00160411a800621d180c001c0e8c5c003c3bb11c000208008290341208190080001d08000718bb3c10170026720034c08018ad0042d8807a08001af031c24812a1353000080180000b170c0080461b3d5c005a08024b502cc40801e08004b10e0a9c80120800a1f00732080a46d4ac8003c587f2000100dc980000c080204702e60880301ab2a8000299094400a81c67b400665cca3800a27d48d400640818f25000324801ea706a0018608017b3009414803e0819e2300033880100800647004308803008112b7000b88803e051e8c002808012cd00ae2482a216f808031e0a979c00060800557080078d003441000a080205f09249c803231c89800ba08026290503e481800802e2500068c800408000a3020cac801a15cd78006a16c224009602dbe80008,
  0xaebb8001460800dcd2e790c8082091a100050179890001008000ad08000c103921100020801d3904065480240bb87e30000048066080eb3f004448804e087fc40042080023308c5b880cc1952e0004c0800b2d6d699884be472d3c0034b13f3c005c084f29b0003bc801642f000006e08002930a7974801cceefec018e0802659000cd0800c0209f800280aabf8000619086c000c7b84b400a20802f7d00060080ba08027370506dc80723f334800144caa80002a081957900208c8004031674004840b924012e0802185040bb880580899b8006e08006650f16e480300c0a7c00721b6a88047a1203d4002a0800551381760801c08012b3002928801808010b1002e98808a01be040110493a8400960831c2d000428803c0803f37001be080420800133015364800c31cff400162a565800065be8f4001e0380700002,
  0x80bc45001914803e6944c8010c01b3f0009004ac70003c021ca80008080031d018988807e028534034008003a103e5bc82ba9c69e8016c080665b022e0080d4033598000a080048b06c5f4801208013190076e0800c08004930037688008024698001228e664001c5a41f4000e06a480006c0494f8008a0803aa904336c80405ed7e4000608001bb0822788068da11b8002e0662040014080150b1ecc2c801e0806f4d00d3888186142b4c009a0225a800e60807d3b000574800a0803ca7049b48809608c1faf00009c80020e4c680082094d640120080630500066c84ee30e6780024173a40000a7709340008186f5c00162ad050000e080314b01a0bc803a0801bd10f3120800c09c2d5500001880b41edc20001a0e58440148080154904b9fc803c08009f7001764802c0801915002ec4804c08027170c55d4805a,
  0x8022850aca34801a0438580010592f6800120806ff1009fb48032080059500a9d0822c0800eb90126a880a80298c80048d783080024c6921000320e76440064080130700486c80362490d8015e61b20c0046080017f016b30802405c508003e129d0c005a14538800640801a05007830801a024cbc00ae080188f1958008060080844f00efc080040ca8d800440807ba9001130800a4eda7c00aed96140003208009f700c43480d21d08d801506155a8040e08076df000284807008001850384b4803c0800b570fcabc803204934000221f038c01528d7da801f008003d7019c6880029d9324001808001c10800301010d6d0006080076d1937c8800c0583600052025ca40012649878001a041c8400220801ac9027c60800808004d50073f080342b6e18007a98206c00221bdb300066080013305ab0480f0,
  0x56fc4003801a50c0042080f1e70002f880160802a89000ccc8132049008000608004e1003b1c80180801763001944803e3030e000ac08011fb0022f8802608000df0184ac84aa08010fd3c767881ea1492ec0032080103d091df08042080042d00a1548012081e5590014f8801e0800a991e529c805e03cb100008080004908001b7062d41008e0a899c00e4082ad49000744809808008bd00a18c800a080474d001818803c0803b1b0017a080301460400014da9fa800f43d1d90005008088a5001f108076080f0f1000abc803208018b922c640814208005b345534c8006081c5e90000f0802a0801d5d1810bc80240801da5103c5c80480800e71014eec8050080258107de9c805a5868d0019801b50005c42e56b8004c0848a0000202e7b4001602fd30008020ad30001c0807897000438800e1a34dc00240803c65000bcc8070080d48300165c80487393ec00a810dcac0024,
  0x4709c400323652f0006408016d31211e881a49099c000ea080158f2a1cec8336080002b134580824c08008db0056e8801407e740008a028b2c001e0b3a10003c6ec918000408001670285308014080128f07d638801c080534b03879080447009180012026b6400044dd8dc012258e6f8006029b74800240800f0d002b30800a08009ef00375c8038600dc400180800c2500499480041fdb2c001e080033b2f4ee8800ed836bc002a0811f8d00012880424dcfec005801b5ac005604c328000608003ad04066480e4080547100f18480a6081b9fd0000a880360801faf000864803c0800593008de482f4bb0bcc0104338cfc028e3af2f800b42a5a50019e0800a6300674c8024a637ec009a11b30800a2083aeb500039c80120c1cb000440802a01000988800a080035b00bf0480fc088ba770000cc80200800295016f0c8040,
  0x80006708002a103b79d021e080179f04037881cc0800709014e8080380a2850000435e0c8001a05512c00308622bc00340cd9ec03c2d343c800520800fbb0164c4801805178c0032084fef10003108010088e6e5000090809c3c52f8000e0cc79c003a16228800080800977001fb880640806e7b000ff0804e0801e3d06cdec8014080010d013ef48052234948000202f75c00240801675000fec802a01b9b800ee05b83c00560c040000040802a6b014da881f40800e21035db083f6080353b000704849e0e4a58005808000438caa68803e667afc000a02080800740800371010540800a20736c00080800419014ad48096ae4a5000a008001e706f870803e025fe4001e085c0e30000288034080580f01227080080800935019f00800a15d164002a654d380026080cd9f00017c802808009a338e08c803604e510003670e18c0078,
  0x80b2810010c8802a08106070007bc8008218f3c0016bc70780044083bf3b000080801008ad5c10000608006100002b2c0fc480323c415000220800cc701104c801e080040f7e1ef0802c09e55800180829d41000628800a4f84d400060d7fe800380800067050968804008000c70285a880320802665000bb4808424e9240018171a54005402a2cc002408009fd0346e480b207e4080074055300012c01dcf8000c080fc4f00023087fc0800b472a40f88006080024b16d0dc8020080026900749c801c10002c00320e6ff0001c1deb78000c451e6000500808209015a40808208004a9491f4c800c08015971d700c80267bbb7800180638d8006a0802c8100a26c8050080004308000a703b0ed005e1dc2080042077c7c009819d39c0034dda714006c0d9f740044023744001608043bd03e7f0803208234b300007c80ac08051b9007e248120,
  0x21c74000a080008302caf08008039ec000a8085a56500019080545aa4180024050500002a080107b00443c804c0800cf70295ec80ba0822159001260805608006df00760c804633e7a800200a0894f000008804e08009e3053d7c801878fc140012080058f0032188006081ad050005e480360874da300004080a20803bf50008148060082a3bb00051480d608005db101a90807e080010d01b60c800e05bc780082080c0b3000144862008044c900256480be08006a3cd369882360800be9118d54804009d50df00000c80060d824000060803a6d00420c807413a9fc005e2b0bf0002608010f102516c8060080802300020c8006b3fe580094080013d1fb45080063e6004000210e8c0003a1cbedc0002564cf8007c0911d000800316100078080061f0076a08058096870017c411658074e830bbc006608003130081f080266af41400400428dc0036,
  0x9e5a9800340800883823380801a080045504d86c800a240318004808000590800133041209000c08ec8730000308042080079f00537c8096080048b0b6220807208090250002ac80c6040dd000660e76fc006c08000fb080013709432d00620740c800fa0802e930021e480021b3230005a08c5e2b00001480040424a4007404c0f401ae31a1f0000e14f90c021001ec3402c4080b86700b5cc800ad4fb9800120800fad00144c803289fd1000220ad8d4003808007eb00f1b48046a03dd00074080009d036118816c0800cf1003f90801e080076d00ab0c803e0c659800460804a5d00ba54800c80c9dc0026189fe8001c5243d0000e9e952400160809041009d9882d629f61c03ea08047b10018188056095354002e39ae000102084c7db00006c80140633f4000a278340006601a0dc001a041140003a082118700057c8074,
  0x8032770005e0804008450f50002a0805408007ed12c1c8801205913c00301d02ec0018080d9790067a48060080527303416480b609458d10000288030023e4800725d015400160803eef01fc688062082191300011c803408d5b4d00006c800804a9e4004208004c70bbf888054d15540000a0bddd4000c080047f085524804248f3f00014080078d01808880040f25e00060080138b3d086081d603c2e400a0080062b0a9ca48030080052700aa9480c0031254003208005bf01531080224eb4b4003808020e716bb9c80360800b2d0045d081aa0ad674024c1089dc00400a67fa300000c801a0800c9d0020508010080010f080028301137100360df92c0050080275f00077c802a080467b0036108004bf3d18001a08006fb2dcea480d6087ba7b0000d8811608008270057c48034164ba4004e0800ed50097c8817012e87800e402e4b00060d17af0000484fca80020,
  0x2cb64014a0807fb500401080b8083b03f0001808168087dedb0000308012080035912d53c800807aabc0028080020b019e2480f20801e070070d8800c08002a100b750801808000a3040d0080c40800a85002118803008005ad6ac1e880261125ec0030661b8c000a21832800920801d7d0008bc80120808e15008dd0804808004cd00e4808004080357d0090a88048080006708000a30581890096080017f26163c800c630c0c01d6080b893000248810e460cfc03f0081dab30017d481120b66880018080119b096288803c0877b000e6155f7400040800e5d065c7c803e0e8ae0006a0800d3f03fad480020801091049a7880e20e796c000c7771bc008608bb2000180805399037f30804c0803109009018804a0cc72f900000480522873a000440808a7900144880ca02ff1c00481cb57c0042080009d28359081280811e2b0002e085a0080082308e8e081ae0805029004794801e08005a7028e488014,
  0x8005d1a79ad48042066710000a08008cb8355cc80840801bef14ffc48006083190300004880180802cb3040848801e25cdac001e02cd00002408012fd0152b8802c882b2000600801979090ca0805205c274001e82dac000b408004a901b64880ea02495400622ee1c0002401f988001e65a3640040153924000820eb1c04a40f526401ced3781800f0085a53b000028800a080042702e0a4800e08003f50c3548803c0650c00040070ec00060192900001807bf9000240802a970b1f7880180800859052998803c080014b5f0b20807a08260b900017c804608002ef026520806201decc01b4080432702670c80080800649004c84800a080013900f9f0804e2328b4000e028768002e08045c70156e4802c08012b9021814802808082450016a4804250217000140cafa8003a0800b1504dfc4802a182220002a080ba6500027c8404,
  0x2cacc0024a82c34002408000ad03aaac80083907b4004808012313616f4804e0e484800f68ca8ec008a077ac8001684d55400420801241075af8801208012b50a1574803e08010851e4ee8803a19068c0036081077d0002b88002b1e71400420800269453490800a0800281191e148014080096b00d304802a08003770177e0806408054c50012d8801a8ca5cc00101e3144007208008f9002fa080062469e40008469fdc0096082291300009880de0809e23008cfc8096080950500989081de6e38d400f20800529022d50851a08027550b3b14804e08001b7080033b023c410006080671900441c806e0ddc3800226e18ac003e0805fd500b9c8803608000c10f7ba4800610ac2000280800337007170801e081399700012c803208001194a4c50801c0c89b8004808002bd11131880720800e6b00138c801406650c002437625c0064100001711da1482849f5ec40078,
  0x9e6e003f409453c7000018800ed10464001e0808153000ca0801608005cf008b74800c061be4000226b5980088080076d008ef880020282d4000c02331400460bf6a0000e0360dc000ac0f0f0007e10000bf10800c8006154ed8003004ad18007a0801f990024a4801e0a0d48000a605874002a0f6210000202f294039c01fabc055c080041b01ea8c803c080073704374c80864e01a800121c6edc0052082b0e10003f08060080015b023cd0802a08610430001ec806e0816055001b40800a03fcfc002409da4c002a0801273030cf0800c109b480062cfefcc0004084864700006c8026080013908003730208610010080673f002f40801e08004eb84c1bc8002080119b027380801e09651400041187040068080602f00133c8048081ebbf0001048172081d1cb0007088068080d4330026c8805e48d59c0158044efc0664,
  0x800665d21650801408a6f800220800d8700b19c80140800b6f15f40c8006023210000a022a7c000601a130000c05dd0800bc208820000c0271d8044e08050fb00048c8026080060d00416082fa0800b932b61bc80ba180218007206742c0010081ee1b0008ac806e2079e8005e088e8df000054805a08456f70001c880082401e800280800577005478800608041ef03459c805c080132d000e24802292670000180803c11032f10807a0800e6b00814c805808000b308005fb021dbd001e0938af7000030802c08000e30800295012ba900280801ca5040b488008080555102a9b8805808054e90233b8801e01b18c0048047694003e0d31c0002e08000430576cc8002080005903d9a080168a894c008008001fd24c5d480520800259013b9080aa08052810289fc802e08002f90247e0802008207e90000a0803408003130d9de88002080005911b604809a080429700df808002080258d002c2480820801bd1020e68850c,
  0x4948001442e1fd8005401cff0028e05ca7c001e0800a930a7fc88082080d2c7000684800c1a9f9400560801d210016d080b208037a306009c8036080285b000ea080bc030b3800167c47e400140a20ac000a08538000440800d3f09288881da0801df9009a3482700801dc50169ac801604aad80036068784001804d5d40060d42974006c153cb400062cd018004a1788ac003c215cfc0034c6321c00062afbe80078048be8002abaefac009e0810567002f088004084ed0025401c8b8011a080497301abc48228a7647c00a808007b541ffd480160a3c6800060801237001af480660800e8f007d70804801ce600024080027761a6e8808a080023904263c800611aac8006c080174100d6e080a2080263f00342c818004dd24009808002cf08af34800a667308003c475c200018,
  0x800209119b748062080003b55ff00800c045d180046080109113c26c803007bda400360800db7007ef0802c08043bd00086880de23f0b4007803184401b608007db0348e08348080c6970003108156080735700024480822567a00014209d880066d9d434002808583690000cc801e088dc6d000120801208008bf06237c801e2175000014080019108003cb00a4d900de2f5c84007808017ff001bc481920253b80018080042d007c48806a7fa85c003c08020ef0883bc80ba080564b00340880300802e5b03e898801e28b534003c08020b100bb8c803c08053fb00b46c8050080125f02b7248262083e02f00037880f608057e5016284806008001150447b480320266d80034080002508000ad1494f10044042e78002a2662e4007626a6d801bc08085f9000db08054080019100dba8804a08419e90000f4805a08003d7004180801208004a300db748016029c100060033570011ac15804015e,
  0xa67c610000108030080038b004b508040083edd9000090802c080013d07daf880600805c7d01e4a88046219ce4003c0800cf105385c8008080b4770001e4802a08000d3252a9080040827b51000dc8801408001374eb800802808014750048f08042021e6400120803145021e88808a17a9e400b6080187d0012f8802e0802bcd0042e4800c081994500065480a4080a5d300d724802e0884c1d0000f081b008005572411d080b6cfe1ec00548dcb5c002a08003a1103da8837e07dd44023404eaf4002808004cd4a32a4800204a0b0000a749e74006613e6f00026024784003a054ff000603e6e500006083e21b00003c800c080011508001a504e0e500f6b1d380004a4711f400820859179000048804408007c900e1a0805a511594003a0802e250012d88014080123105f17080a00800599034a10805a080011b29574c802a282cd800720802ea300f53480b40800f3100132c81445371bc0018,
  0x809b1700182c801c080015101af7c803c080055744901c80508be41c00122ca020006408010af032f58803808003370182988004087125d000060800213d7c4004008268d300080480421499e8008c080017b0800241052d01004008001b723e9808080080021d014480804608332e700060c854208010b100b4b080c008002ab01d330828c04ddd8001a02a4640016097068000831b598000a08025190021cc80020442f000480805c890074c0807e323b94002801f56c001a3c3ec0000408000e37251d8801a080011b085c54800a0802903000d5080080800aed1976e080580800139080430802c080b2b7001708805a02c1c400460833d9f00004880240b8bf0001208088610001d48024080606b007d9480e60800dd36ab518879e080260f0571b481660965d0001e056d0c006e33adc80030080259d0f2cd880049e3790000e120a9c002e037008000e081e4610017bc8036,
  0x814b390000dc8076297dc800140801e13000ac080785ce6900034080004308001df03b35900668063dc00024381d801900800bfb00cb28806e084e4f70001e4805408020a10067b4807c10170c032a08435d90001f882ae15de9401141ea7a400827415a0001a3c69dc006408007bb1bf2c4803608001c100805880564f42b40012080003d052868800c4e43f0000cbffeb8002822eee80062080062b007ef4804676c938001408039cd00695080728efeac000405ca9c00020800ab5009b00801c08011590017b880200800cf70072388046080283f000c6c8008084764000a047b98011c565660001c08007eb019de8801e022a4c009e38ef7007a80e47200024080019951c91880420810523001eb4804a08224810010c0803c080585b00f308800a08114b90001bc8038080a2f7000b2c805e08009052f1c488014080202700b32080300f0d000096,
  0x28a55001ac0802e3906c69880162e39d4003c08001855b34348098ad1e9c0042ab23600046086afc000208007f700dcf0801c080041b007578800e167c14003009ecb4001608009f5001b90802008020c5052af080880800025080007f076f2100147af008007825190801fe7c699c02b60c36600006b1d884005c0552ec004808248d5000224801008028df0035ac804e0803f37002cd08006080275303978c8038,
]

theorem S0 : RSFrame.seg 52999661000000 52999661997484 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104104010411505105554015551104514554114554505555454114511500554504145544545145554145545505515554555155555555545554555555555555555555555555555555555545555555515555555555545155555555555155555545545555555155555555555555555555555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555155555555555555555555555555555555555555555455555555555555555555155555555555555555555555555555555555555555555555555555555555555555545515545555555555555555555555555555555155555555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999660991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52999661000000 52999662000000 52999661997484 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104104010411505105554015551104514554114554505555454114511500554504145544545145554145545505515554555155555555545554555555555555555555555555555555555545555555515555555555545155555555555155555545545555555155555555555555555555555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555155555555555555555555555555555555555555555455555555555555555555155555555555555555555555555555555555555555555555555555555555555555545515545555555555555555555555555555555155555555545555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999661 * 1000000 ≤ n → n < 52999662 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999661000000 52999660991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999661 <= b) (hhi : b < 52999662) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999661 52999662 RSData.cov b hb hlo hhi
