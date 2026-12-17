-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065457
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:41.080977+00:00
-- url     : https://prove2.me/submissions/e1b3587e-b500-45f6-945d-c7bc662986f1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065457. Every even n in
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
  0xd9d90002808000f10d0140805c0750580034139e6000022f8dcc004c0809b45007ddc80780801ea100fce4806809f914014a080d56700151080f413bfa8002008000e302f82880966280cc000a0800d014116a8800c080032b0b9e50802432bf9800024a5e5c00b404fccc001e08a5c000541cc5f8003608047bf00130c803c14737c00484dd71c002a39865003cc080f5210063288022084498700015c802c080d67b000314808808004250252e4801a0813b950037e8809a0399fc000c087ad6100003c8012080006d070ab88074031a0000a60802e030076d480120800853028770800c08087c500a39880020800cbb8adcc480a604dfe8002a01a00400320849dd700019080480802e2d021860803404a4d800501e9f68005e9a33a4007ad00228004609027c006e15cd4000400df2c00060135d801604,
  0x6ff98001c08000b508000c7036ea100600842edb000060804808000a7058a70803c0eedb800f808002b30f4108808806f40800561845ac01680f051401bc37e55401f0080025903cdd480b6a4e718001c080160f0c13e0806608026050e0124802408001910bdf6c8006080044f014100802608001e70fc22c804e361348001c89f160010ea94a6c01280737ec008a0800355020de0802a080069d01e70c8012085ac8b0000e880fc9bc5f000100ae3300090080058f0222308012080563f02db6480600800455008dfc800c08001a5014dfc801e0814f9500052880300805cd700aff88096080017506294c801e0800be957bf10808c173f08000a06d50c0002039f80002a0803d43045794805a080013701b488848a47837400060802a650949f88048080009502e63880600800c0b27838880240801fa501704080440808245004c28802a02ac7c00a8289004002847ccac001a,
  0x8005e7015c30800e08008e94a00a48018c5b3240012080107909dd00807608002830114fc801e0810cb7000108802c130e8000ca4c7f04020608062fb0003a0812c02027801c80828e43000298807c080156b002700801e03752400c60801813014b68806c042420002c080038f12881880480802849006b68804608058c100602480560800923001f4080a20eb054003008009078934ec800a082666b0000788084046980000608043c70013a480d80820a890011f4806c0807b370024848008080115f004a74801c33086400b008000830359d4806c02aa0401ec04f60400b8080a65d003abc80de0811e2b00070880442bb52002b20800133051b24826408003f500a0b4804606c5e8009602b584005072c43c0046211dd0001803342000300b67c00002080095902c08c802408000bf08002c5046ec500220801b31044c708012ab1d940056080020902e06080040802b6d0025988020,
  0x83bb310004b080aa09a63c00a00803ae5006fcc803008a17050000cc820c68e12c021a120b10000208859b100002c806608002bd1e01608018080006108001c9466b71000c2cf8a8024c0800bcb9c208080b84981b0012e0800185014e3480d818ba640052020ca0001e54cc5400840813e3100162c805a0904d17000018802408001252761e0803601fb2400445d32bc00460800c7303fd208060022c20000208013d5173c5c805e0706e00012080005907e8dc810a0802cad002258823e080116f00c87c8014080139d0454cc803408018df004fa480120802345082db8800808005ad0384288004080396b0025e080540545b8005a080052901a49c80200aca4400044a340c001e0800329080036d0051c100060d14fc0008bb6e5c000a08019c7000cf08048080004f16ad008072092f340042080003505a168c08603a9cc00cc0809feb0003ec80b8080758b000dec81a060e0ec006a,
  0xc033c0054096342f00000c808c0882595000044801e08009e371bfb8804608003fb33da7c804e0825fbb000cf08012080052f02fdb4800e0800175080090700bed100766599ac00b6144c28009c08058c7000320800a0808dd90001a4800e163630001008005032baf70800e085964000a08276f10008a0801e08049e1002124812208b06ed000020812c08001c9018188857c0801ab9013db0800cbee3f8007c080079d033000804e0800d8113ef2480421b3f60000602b134006ea6f538000423bd70000c08002091c18f8801e0800115016a94804a0805c470181b8804c081d7ad0002d0802008007eb0049f08058080215f002580800c08002334515188044c4dba0000408000a3032748804e0a841400de080357b01fc8083aa5926ac002a9ee2b8000408000531c75b080360803a870020048020053a740046080012508002390114a900380197a8006408000494844a080361a1a5c000e05be880034,
  0x297ba000ce08008c3001fe480400e5a94000e080295d0099288024100008b6eaee0806005eb20000a080406d0003e4801a081881b000848805a0800175713c5c8028080279d015d748030058fec000c080038f00cbac803e0806b8700ab2082b8080154900985081aa080a18700cc2c81500b584c02ee8b7720002212a08c00600dbd440018080217d106734808a08005c900d0c8800c0801dc500108080240802069003b88800e02b99c000459d8940054080232f049a4c8062080019908001cd00b01900a00800011080078b0e66b900e00808957000568805a5e175c000409478ab000024800c080adff007e54801e0808909006888800201b71c000a080d315001f80803eb7a06c0036080371b00a8f8801008013811255088120080069d010b188006081f3630003e483ec080017b0f40f4809cca874c00287aafb4016a30a228024c0237e0004208030790899e4800618a8d000520801db301f5b4806c,
  0x8044d700bf508006080425500241c805a080832900f3508072da4a640418021b4c028e0d8d2000602e0c20003e25a17c005a08055630006b0800c0803e2f006f58802e081ab4f00047480e60812c47000eb08016080181d00f2c480240a8d5c003608000df08008290127b1006209568c002208001cd007cf8801a0c18f40070080038b08005cf006025003860145c00f0083106700007c821c02b724002a05e2b8007608006a15e911c802a0808fb3000438804e248d3c0020db928c000a2b1bc8006605d2ac004208000bf1fea98805c08006df35bba0803a08023f9008cac803256127800520d2c6c00140801e1300448480763cb3d000b60eed54001c08001eb08005f30089f5002003028c003c08007eb01129c8018067b8c00100a8084008a36c570001a01f024007611c19000f008012b9263d90830c08141550004f8817a08000a708001e7036f250012,
  0x804be5000918800e0640540012080058f00705880040608d0001827e4c0007209365a300000c802405a39c00060d687800360800b510086f4800e08004a300f400803a170994002c081242d0000c480c40d0df400120802b8d0020e88006030d5c009e368b4000120800305187964800c0800d03005c0c803c06a37c002a080a6e7003a58806008000713f045880347dbfb000020805aa100fb8c80d60802dc505fca080060802b270083c4809c080057713f344814441e05c039208006bb00e81081420826a400200b7104006a05491800180800a8b0652f8809c0800115385a7080d201f83c004808050ed008afc800e08007db028c6080420800db701700c801e069e60003c08028670059d880040829165000de080aa5a11a4003a02977800660800eef131e5c8024027bdc0008080024b02fbdc81bc08009f5028bac8010197f4c001833aefc006e,
  0x800f3103282c80140862c03000094805a0800209008ff8804e08003ad02ab6c802e0803a15010c50827809a2e000280a3110003c21775800680801597000fb881b60801d35003d34802e080092552668080603bbec000b4081564f000108800808314c30004a8801c0801de10c32d0804e0800b9900a14c8284080149f15fbfc8244030e4c001e080363b00d4b88038080467f0033f88052083228100012c800805df44002a0c337000ae0807f610015dc807e0761d8000a08012400b608005a73ac958804808097f7000ba880a80801d71003e38809613956400c447a6fc004808000c70ba1bc80ea080235102baa0804a480d1c00f4085ca290002048006080051504f938803227bc54000408001a3088df4802481cabc001a080083f017d70814e1a130c00020800f250032f0832a2e5f0404440801337003004809c02aa3400340801c3300b004800c1988ac003c1f36d40006,
  0x800f9517e3ec800691e6f0000c080016f014058806c01ffe0006e08001190d0b74806408000710256d480d4136a2400820333f0006e08016970597ec8436080154304a628800c399ff000f8080df09001540804008219130008408050092c60001008000bf08ca00803608004490046bc803610000530e2c68806e090aac0070080010f080025f044a85004401c9fc01440802e7900421c80ba085258b000068800a0822a2f00033c800e2112f8001c08000d3043080801e110db40050085dde70000dc801c0589a40024080f1e70002ac8078080c71900087c81dc1011d4021631e7700036083fe81000074805205c940002008009890fe300802e01f7c4006005a5c401dc02e75c01b68a0dc0003408007bb014e38802a08007454917b48048047b1400360dc458001841aa68001e9b59bc009c098328700000c801ec7b198000c08030c70068108036,
  0x801223109e3c80f05ecefc0092080127100d0d0802208025f90db99c83cc0808d37008c94800e0800ceb009e788018080276d0f7b288030080064d0377a8805408608a7000040802401b1480190034f080186080065537aa3c800208001b103fb78802a4bbf24002208019b1002e5080b64200f4001214d9a000660c00bc00220800b3f84b3108080184790001e080028d0246c4804ea1a29800301b34e800280800959d01478801a0806e7700103c802404a7f400a8030c44000a50f418001e0800d01008f04801a083ae8001c326a000048053fd0003608076b70107f484880800f7f00a57c80d21a51f0002a08001b101070c807c088007b000114807e082268b000078806e080067f02d67c805a0e5948007c0800883013080801ab9b3240012051cf800040803a5b00c72080300800f670164408020291b80002a13ae7c00040832e190004148024,
  0x392fcc004c20364c03a223f8b0008c08002a515ef98812a0800f5b00b4cc80120806037000f00802a021a8c003837682c0034a04664006808008e90451548024080316d001324818408020c30ec46c80ce0800223014b88801826114800180280a800240800347004a50804c080056563e208801a0807a0500a83480be08030df02d618802c0800923053a108040081799500093081563b112c003030aa6400d2088da0011cbb89c801360461640038080a0f30003bc81c80801efd10fd5c802409397c000a24fea000120804193001a648066028230003c08024d70bc778800e08000836813dc8060080263f02326c80120dba78007808ad1c10000b880ba08d4af700001c842a08004d5214f80804e43ad0c002a30633000140810673002af8801e8a5174002208002830fcdf8803838ebb8003a081a19700009c80ae0800455007cc88014223e800046,
  0xa6f78b000008802e279f9c00c208005511341f880640800f47030540803c9cf2880030080005908000c710a2990032080aba70001f4802a0800593009410845c080248500d17880b4080069d00b4b0808202b0ec02d22be6e80016080340f0005ac8006080006b080026902313100563ec234002808006410e6214800e0801ba700dd788006082e61f00012480100802cb7022fec80080800cb5001bac800a08184e700235880c0070d28001808003a10459d8801a08053db00143c810608001d306e508821e30f3ec0112080bbc90001f881da0800233179784804808021e500a704801a0c0080001e0813969000c94800c03683c004e02f210000c080c4330008d8804e08003771a19a480a0429d5c0018026fc4003619bf00000601fca4024e03fd2800600800c5b1a2778804617f6c4000e080230900071080ee13968c01d402e464001401ab6c003c08001fd0bf554800a1b73080026,
  0x71af1c00420815fc5000b48802e02fd9c0006cf1110000c08002652dfdc880740817065002c908028080006d08003ad0dcb61000e080fe8f00013c80240343340006070eb0019e11b33c00460800ce50145f8803c08009d9c164d082c0080eadf005bf0814a080002b08001c11c3685036c13c76c002408018a700605c80040803c110047ac801a080dc0d005900805e08006559b9cdc800c06eb2c0012080011908001cd07e5e9002a0dcf8c000c0805623000c84801e0802ab903cde0808c08003f117d8a880d0107958002c0800c41001570805e072a4401d6080183500e728807c07f1d0016a0859e19000214800408c10a900006c800c080d5b90021fc803c65d0240036439098004e6f0fe4001e08002dd00ad408050080051b0039a0816608016330b88e4815e080034704be3881cc06a680001804f17000080800af30052c080120e9444007008005e70220d4803808002dd0192c4801e0800ad9002e108054,
  0x800655013d40805046d6e000a008030d10004e0803808027ef0047f08034080002b057288805a20b3a400360841f8039e28aa1403be06cf300006392274008a0801d3f021ff080202001b000060800e6b0080d4808402680c000a08010694a7f48801e080100f009954800c080042501b4bc8006080ba530002588018080145900ec88808c086c39b0000808010080040f207060802608003cb007c94811a081700b002260808a18c14c005408133f70000c480520802507006d80800e047954007c2c154c0002080043f1812e8801030694800e00806bbf005278801c08009eb04a1308102b4a884056408004cd007b0c816808000e30112ec80140803fad00058c801c081283900384c802a0800043080057707e901402c0800cfb003158807c0864117000030803208007cf003064802439106c00360811b8000c553e8000720808baf001cb4803c0800281010574800604aa88003a080152502654480a4,
  0x80166f0efeac800a0804d33034b48800e0800191db69a4800a85ee88003808007eb08008290025a9004808125150039688084ba1c70000a08033d300915c80620800f4f021a588058806cb8002c10a030003c01afa80018080051b5b50f880780800223064aa88048087d239000028800aa3320c000c08028ed000e7c802608025b10018b0805e08005fb0054b480380666d4002a0800d4f0030508010080116300c6f0809c29bc98007408000e908001390cd2d107f2080015101150c80300bf7cd9000004803008124870003ac8064080067f00747c80c2055a80001008015d7021a208080080412100bb60800a0801607001f14800c86013c00268a9f88000408006df021ae08030080004f0f708080080bb6d000460800283242c94803e080073716bae88028080374500241880300804ed10021a88054c4f5f00024029b68004808007cd00a1b8801e080058100495c8096c4f3b00014080010f010a688028074658000c,
  0x82f36300090880101ea7e8004208024d9000ccc809e1aea38003008030e5006068800a0c06fc006c080047f4730dc8018081e60b001a1c804e0831300030080472f010dd0802a5eef0c000c02ce14003e11f7c8001e06a484006c080107b1f9634801c08072fd0004ec806e08afa110000a080783c2350001808001cd0800223079e81003a0807de900225c8032019ec801cc08006470212d081a60804613027fdc80ae020e2803a808e8b8007e3a4b0c0096080006b080035f08d1d10028080009d160620800e344fbc001e09ee8190000088004556bc0002408000830269e880741469f000a008005d120d4b0800e178f94001c46b03c005c08af41100001c806c66a83400820240d8000608216b90003e4802a080006d0800527048fa9005408001b7011fa080260224b4003a04362001560c2a0c0348080013d58d28c848038334c002c2d598c0048,
  0x1084ec00ec2b3a9c00101d39c40008080102510161480ca08003fd0285a8800e0800b9910400c800608000a7080030101a4b100ae4ea40c00c00893b400460800eef00868880b615b45c012408014990019bc801a049c00037c2f95380032099b8b100001c803c082f11700013c801c063aec004408002bd42286c806a0963f85000018801e0800bb90023948120081b0e300045c82ea08095b7002d088006c50164002808011270012b4800e080020b0247308018082e32d000260804c08005cb7c3188803608001b701d2448044080c1c3000ab480129c07d0006408165950004f8801a080430f00394c814a0802add0007a080220803bd100e7b4802a080860901051880900246d8002408008e102d1e0803c08009ad001ab88008022dd8002408c0b00006080011b02a97c80408ca1bc006204d140017e097e6f3000024805041f8040592080062f00d980822403bc08000c08006d90362e0800c,
  0x864961000054800c166aac00023f2a38002808058c7005ef8801a08010bb000e3c804809b744008a32aec0014a0801387382a9c81b406df2c002666605802940800151209350c0162b1c4c00600801fd30141cc80a229cee0017a080667d001d4c80680800dbd0dc28c803c080050b039fd48042027e20000a0800b51004434802a082328d0002e880060800f1701f1dc8074710a44003c04eeec001209ca41f00000880b208000a705517c802a08f3e390000308008080030507292080c0082b8710003e0804802569001a808000b30216c085520831b2b00021c806e19b7c0000a080002f06e0648002342db80042029fd4002408009f700367c800a080071f004de8801e18000138499cc8044080b4490009dc80ac0aba44004408002ef01f79c8006080539f00087880700800655058ea880721c5dec001e0580f80018080013d03e9288024062e20003808000ad08000fb01d6f1008e,
  0x8002d79527c48098083cb1500017c801808013ed003d24801295f488003a9510b400260800c61009e38807c0800347130e90801408115550029a880840802c003962aceb402640804c01000724800a0800905324138804e0804be30407948024080388f0624b48006083e46500022880060800233006cfc800808036370018dc802e14fd90006c08030b9000558800c08000bf08001eb049ce10042080c4f7000b7c801e08000fb0800241089761003c08051b90029b88020080009701b728805a19334c0016080136d01acb880260670e400ac1028c4000608013af00214882ba0934e1900001c802a080048b057a3080180801981001ee0800a0801ab900375c80f6080005327d6208050080052f009ec080a806e65000100d521000b40806db100037880e402736001e605f694010e6228780042080006d08002a5108ce5003201a350001808003b300746080d808186a3000a30807804478000460801c2d00318c808a080079d002fa0816e,
  0x8002410244408010526fe0003008006fb002c40805a55b45c005a43f1b800120800fd15a70bc802608106910056a8802e07f86c005a0801d9f00c318800e04da8c01fe08036e3009ac082d064b160020e080023301b7a480500ad6bc00280803d0d008e8c80740807b1d00e72c80460800035090ba0803c08204a1000168800cd5a5f000320801a2d00593c803c08005bf1864ac800c08000fb2cc15c804c09be7400a208073f300054080b6080033b02267c803c08283870004e4803608009f712ecf0804022c53000380800be90650808070080009504cfe0800e0ec0ec00243f9314010205be5800160844f7d00003c800e08002e302a430800608002d706c64c800a0808f830002d0808435845803ae080026513c8fc80ea17896800ec08002ef0415c083ca0895dd1000054801e13ef30003842a180000c08001fd014af8807e148dec003402b05c001e38e938004e,
  0x8003d702575c8282151cd003120800425104fb4805a080062f071b88830033aa7800040800241d47f30803008000970800283082b91003e1a6b64003a258780000cdab2d8002008139d50007b8801c8433f00012080b5a300021c803008055a900e85c800c860484003008007e109c114803207b5b000720803e0f001db4803a0800581018678806c0812211001da0802a080127309d56c802a0822471000d3880bc08008697966c0806c08318b30000e8800403f4e000120800727028974809608004c704c1d080de2bb8ac01640800977018cc4803c0856e490002cc806a085c9330000c0803807b61001ba08004d50800517009b1d03d20800fb500ba188032080226703c064805408083b100193481da175708001008000c708000e31aaac9002c080040900418080160802a6d001be4802008013af0014ec800c0914d4007e080058f75df00800439c828001408065e3002050801008005bf06e550805a0f79a4008408087590004bc801a,
  0x80371b068d78803c0800049072030801202808c00141523a40012051560008403a4a800a80828e1300030880ac0800dff0ef790809e09ac6c00420801675005530802412405802462f087c000c03499c001c26ecbc000c169b2400423ede10000e019c84003a0825d810004208012080a53b00aa64800c08004eb01914c800c1d1f840044095f1e500002c81f208091510083e081f6c6711c043e522c48005005112800160800527011f1c8036034a4000060808f9f00a8848002080bc3b001010800c599b58009a08013c30fd8e48048080100f001fa4804e08003f1003fa880060805d650008f48068578ee4002e08001071e2e80804e2893ec00660801777007428805608016130738d4802a1700380042080008b0248a480469569580048048cd800360800a670a6ecc800e0810a6f0023b08066351efc006c2bedcc00cc,
  0x80156500522c8014081280500049480ac0e80d4001202e9b00066055b3c002608007090032d8804c06cd20002008122f90028a080e80804c4b0003f083e013b8f000601a1c1002e202081c019e086ee27000070802e0800e8f3e726480381def4c000a01e99000c608098c9008a54802a879090005408c3cd7000018800c0805bfd011a30808404f518000c080081500ab30801a080163d00a0dc800a080254b000bb8802c1eed70000a0803581001d04804e080006b080013d026461000c08018a70b7948803608cd8c1000054800c13f164007808025070008ac800c17f88c0044080280d0580ac80ea08000e508001010122e100640801709001308800e06614c00220325f8003c01a340000850f5f0051601e03400d008538210000b4801204a1c0002408006fdb13dc88096081170d000174801eaf101000300803d7303c57080260806341000a6480520402c0003c,
  0x81384300018481500804c0f003a54800608001390a8fb0808a081daa3000e54800c08310a30000ec82040480940298048144004e0271b0006c973f3801222195bc00824184d0004a080107b088274804e0803437001f60802a0529c4002403db44001e08000e508002e30481e9008eb4b544007803f56400bc4b77ec003a0802ba50119108014081072900599880640800c310343e080723e526c0056088818300013080040800bcb0104e880665623d4019e080016f08002330126c101fa531d54001208064ab000418806a08384fd0001d4802a080a9a300a50081ca52c86403160471c000200800f43001900800408021af04a1d88054083ec530001508014344d98003c21685000481216a0005802f8b0000e0800a21005174800a263940001208058df02ee3c804a01dcf8002e03474c00542813ac001e0a9398006808526130001288022,
  0x856eed00009c817c08148f3000824823e08078a10005d0805c0812ca10002f8838408054350009b08016c8b8cc000608092d5000588806601ac34000e089365300007080d6080395b00810c803e3178d80004080d4830015008014080a397005858803ca3c4e000302a880000b4082743d0002d880640802f270a17908278080035b03b960806a565dc402580800d2d08a8048050080065b00553c8040080020b0800347011d250014080952d000a6c80dc4a4954007803189c001402ff5c003c18f154003c0800e59092e4c802470d1f4005a08005655a309880220800b930bab048018080756b000354800c114cfc000e9de7f0017208a3e190000e4814a8e324800900804adb027d38816808013eb0c5ef880200800f290197f8802208003a9013b0c802427e19c0050158efc0058084de33000054805008016b518844c804808006d902c59c80940801021000eac80d827dadc003237e4400012,
  0xabe10003c71bf98005a01f4f400560800c1100c1288022350c4c007e75ff180014080a58b002890803a03894c0012472818008cc2c7200252080b263005f84805e08022a301f980800e134bcc00601d6284005e0807fcf00cc18801e0afd1c000808002330991248090080283f0027448004081cc5b0009fc80180805c0b00063c802a08000950210f080e4080279500af68828a052214031201e850000408019a300820880080802b3f002af88012bd7bec002a0807ca30087a080580801d870a08f0807e08046a9001f14800609b5c8008c08008a50135b0801c0801db3005e68801801b9d8002622c0cc005e3785a0002c08007c300aec8804c08273730001b0801808031ff008400801e08011fb034c2c80060856159000198814688679c017a0801f49007b2880480801297026db8800408008ef02eb608060080010d08002d7045421000e08253d3000224801004c02c0090,
  0x8080ab001f9c812c048a7c003408000a71eeed4801e5f69280014c88d90001e04e73c00460ac96800b61e2cb401ec4ff87c009c0804627002c7482460801139009b80826408101870004588022075da4003c0826fdb000174804a79211800288f8f98001a96232c00407132a40012ad9940001e01dc7c001204a8200060080ac1b000720804e08002ef008f0480b408f6373000024803ec50de0002e0800335094674805a080009744421080807146d0000408007ed05c028802401fbc00098081348d000190804603d55402060be6e800e23f6b04000e08149a70006e880220800907046464801a080020b08004b100cfa1006603ddec000a071ac0000c080a2130001f8803c080c3c70012f0808402e5480026024e24006a688a88001a08003fb04248483e4073e7400fa0dd83800d425fd300010,
  0x9a2c0000608013810a2d2c80780ee194001468a5e4002e0800053100a40800c532e7800380800f7f001b388072080f65b000a248016d0ebb80050999f3801002db838046e080007f0acd1c801a0800199080042d00f939002a08064090006148030080060d003214804816ad1c000605fdc800061fd744000a01d7d8004208052e50198fc800e038f48005408005d50089c0801608000bf12f5ac833c019a34008c08003e5013b7c80905ccb9c00120f35c00048059d10006040d57000040803275002628801e0800fef0112148062081c1db000a28801208907400480803401000f8c801215b63000be08013570013d48054096f21700000c8066080068522e4e080d208000b52e0ddc80ae652560003c0807bfd000318802c0800a67007b1080240816a95001d98804208014b701cd8c80121320200030019a00005a080232f0037b4803608000c73860e08036,
  0xb2f8c0056022de0009008000a7080025f02aec10088028a10000c242ef8005008018e500273880160800f6b07d70c80440800c1102cccc815408019b50fcb3480960800a2100ba9080a40800e5d0011d88094562f8005d8080a3fd00a570802a080648502588c80340800a9f024a5c806e0801b470014188030593968005ad04cec000a08019330388b080900846bdf000450805a07284c003c9f932400360800773004f08802c421c00000c0800515067a78802208007ed83db7c805a08182c9002250800e08c3097000094808850c25c002c080307d026f5480ba20c04800f601fa3c00280802011041a0c8056080014b00faf0809a0800f0700c2648080044fb4026a0801273011af880720804e2b0013ac81140804d9503e4f4803408019b10471fc80060800199015288805c0804bb50007308064080b6ed00052883f6081b8bf0004d48018a3d9340020080247d001874800c0803f3d00d274802e0815f910000d8803c,
  0x6a9e24000204b5a8004c080052f003f90801e08450370003e4800c08e2ff100003c8014080146b004d6c80f0080068300779c801c188cdc006830074c0102081723d00075880660915a0f00002c803010a3240012033b680048363b480052020844043a085d01d0002b0808aba2cfc00a00800943016c148006080013302bf508060080016711d63080060805fcf001b6c80080335bc00fc080cc1d00071c81680800097091244803a0806bbd0002b8802408005c9002af080062c3bd4006e6a736801ae03bcf4004a080051b1f685880040804f2d001650801a0818451001774816201b81801080801843000f88823219ce0c003cb09874013208011830011588032080c17b00017c805201d4000012080011927eebc806608001c908517080420809b2f00024c801e088c713000090834a01d984007208a0caf000098803c08371e70003a08082080cd67002ba4803608d213f0000308072,
  0x847957000124800c08009ad002354800a0896a7500003080267a0fd400123f73c0002a020014003c0800955b22a9480ca0b562000e008b0bd30000208352080535d02994c816208069b3000d68808a08449f900003c800e0813fdb000778805a080006b080013320e1ed00040800251025434811442e82c003c08000fb08001850b4f0d00500820647000194804608002d7009180803c0843180042040efc00020802345016e80800620b9dc000c08000a7080010f01787d004e08038210345408016080928301064480b608018d705aad8804e5517d400040804b850176f4800804372c001208000650450b0805ad08fa4004e08002ef53c8008054080326306e7b8823a08040310268dc806a13d4f00372062fac001402074c00ca080044901c3b082c4080161303c258802a3b0d84007a0804aef0007a0802e0b778c000205f5c0002a080044f039c6480300801369024e448060052034002e2ce8f00042,
  0x822e400260801183001120804086d420000c024588001e080fe9500174c803c0cd73400562a34d8001208056330048d483b208004a90d4fa081b2bce174003608dcb83000010806c0369980016066da40050080032b00d74480880821a91000084802a08001672e5a68c0140a4f60004621ba2400442f921c0040084f33300018c80320821e8d000098807008028c10008288024080003b08000df163c81002a0800fb5033b648056080013301148080a60815b1d000324801208000b3014bb0803c2d1f98003008003cb00f9d88008080010108001bb06e0d900283c85c8001e0803635000b948234080023903039c83de0806947017f58802008026f50006e8800608198910000dc80580805c77002ff4802408008e1695304801a080002f080006d1f7c010004c0b5f8009e0800779047e54800a53a8e8027e09bb407000014801e0801505001130807012cab000300b6490010415c45800460620340020,
  0x815ee90004c88042080fd9f00024c8038c256dc00220868b3f000060800e1a3bcc00bab74f1003c628c18404600801b59122fdc813acb37500036080022351bd4c80040551c400260315b0002207a8d400120800df300ad2880140800125080035505a941000ad00374001e080299b00261080380a090000100802ff50514e08012080076d004a94802a01fd5800e00801ec1008038804208206ff0001e480181b8b24006608c84170000288058080013308003050243a9000633a31400720800a13001848800c08009eb05a6908066276534009803a85c006c0800b2900167c807008013f9002d8481b20801a6900ace8807e080618700746c80905eaeb401da0819e230003288198080032900ca5882a0084853900003880700c5298006202f924001c08006f15f36c4807204e528001208004d501a8bc80263851080046080d20d00012c801e73ef6000300807e61000240802a,
  0x1b69000c838eac00004082326d0002e880f8081ded30004d880280800223027948849e0835b1b00027c80207251d4041a7eb9d8001c080024b015330802a08006c5004ecc808c03f9d40018080220f00bbb48034080277300bd9c8044050c0c000c19bd9c00220800a3d00b50880148b1f80000a232c2c006c04493400120801709025e9080360809751001b9c80781a45f400141a1524004208009c72b81a8801808049e100bf988004040110002008005935500f0800c230558006621229c000404cf8c0048080696500047480020881e83000070800a09ef61100000c80326eedc800100809bb1000ee8803e36cc5c007808003d160a054813803d77400240804735000fbc801008011e72f9a84806e03e7c8004e04f75c007e420da0002208008590080c4810404300c00a2080474d00bb708024b19388003008018370015e88028,
  0xf5024006001fa2c057a0320100164354a180040083fb5f0000d8803008051470005288026093ed400400800c0701b17480604a65a400248ced4c000e6f3fe800400800b5700391880060808eb1000f8480140293fc00520800d0f0d6740815608002f904e7ec804e0802d07024f18803005a0d8000c080011b01a400804a62743c004c029e14000e080c4f7000808802e080120d004344803c08000a3080010704167d003208008290b2e808064021d68006e06df24002a056438002a0bd0511000004801c080024128bc3c812e08005030030e0839c080a0bd000178800605df7c001c658b9c00bc0801159000d84815606cb00019c41bd58000e08025d9000a8480040808eeb0025a48014037004008e0800805006120801e08017bf00b064804e09d11b5000018801e08011fb00d92c800608043b5002040800c0806863001c98802c78c9d000360820cd10000bc800a,
  0x808baf001b0c80500801e2b00086c80040809e0b0007d48096080038b05304080140803b8901ae58802a09f184001208008239ef32080780800595056050801008007098643308006090c517000024806e0707c8003aad922c0048080015d4e67bc806808012b300103480060896f80078290f0800240803d79032b9080840800805001e08802a081b08900199c800aa32720004a0c74be7000004800ca2c6dc0018080006d080029504012d00724eef60015008014cb0974c0802e08004a93b10b4800e083a9800226a8b4c003e08016e1132e788078080221b10b0f8801cac34a0000c0800ddb42aba8802008004c1015c08803c042ad00094080017f09ae488086080016101003c800408494f50001d480a4027b4400300a197c7000014800c7a8e5c002e109a880002035cb4001e0444f800f0074b58005e05505c006c2beeac00120802581009420803208006070156bc80cc,
  0x9a76e40004080146b14829c80500803599001864805408018d7000bb4809a1514580080080012500d138803c080002b08004070c12510046616aac00500800d8b1f7b9c801808028510064248180080006708000ad7f340d007e0807939001c28816c080051700eca0800c6b5b48004e080094f0045b480020801087003638801e0802e57060374800418a6a4002c080045d01235c805a0806295000fe885b80803ae50022b8801608000c7025ac48006080a8b50024908068019b20007203f71c006608375310007d080280800d21019aa080482523f00006080364f025af480020800f312df140800408002c506a008806c5ed2e0009c0822fb10000a880482dade8008cc64a8000400800151162c0080680ba4d000402952f000c8080002f080006b0549a10052a0a52c00302bcd1c001e5b506000920802cff0059848084080122901e15481900807d4500855c80140800fbb2c149c864c08005770c62948026b6d668003a,
  0x80332b000e1c801a04eec8000658fb5c000608002a508ed5080c00801d21003eb0801c056ec8008c2d2a80003007b9a00048693f70002203f48c0030689f4c0012080c73100043880360482ac00380814ca70003d480660800ddb00b660814808259ab00087082d008000252ba070804a08007e1003814801c08010930cbdfc801a215c30001e038aac0006068c380010537ac8003e085a9eb00002c800a079de8005603ea5c00420800cf1127e6880429ca52c009a0337500008080009508000e3155301000c4fcee8006c08002bd007ab0801008028310408f0808c0817d0b0013e882860dde44009e027d1001cc309858008c0804d2f002f20804e08480230001048048080a6930043b480a008024d7004f4480ba0823d770012008320080118d148cc080060217f4000a0801a69003c608030047940009e08fafab00001480160414480026,
  0x4913e8003610ad3c0036030c300030400650001e4c67c4006e080009d03b588817a09f3dc013c03ccfc002c0801aff1727cc803408012b3004c2c817608129d90035808196080009d087c6c80860ad3c8001208110930027f4804c5a633c00b6081b42b00122081440a4751f0000088234c3757000601100b0001c08008c300d938805008006b9033e188016080621d027d5c807203259800185931d8002407a9700024080006b080016f1915c9004e0804813002ebc8024080430f003c6c800608ced05000018802c0800a930ad78080040808dd9003f78805a080042d05f5d4801201e5a0003c5e8be80078b17c68004808074b9003bb8801a0800b290021ec82440801f4909177c8002074a68001608693eb000054800ca3effc008a0801c55013f5080da080078b03f6ec80960800089050870805a09125a3000014802208001bb0199c883c89dc328002a08033ad00047c801c,
  0x8005778ea0d0800e08006ad1039b4803c080b70500119c80220803b710006a8807a0800515012c6480b408003df01f34c805e08f8473000060805606656c012484d254003e01a7b001120832191000414807208c38e70000188032081a7d100025480be0800053080017b05cd19010e080370700519c808a080169302dd98802009b8a800be01e894000602c310000e291034004c08020ed02256c802464c41c005005e9cc004008001750256a4800208002570366508030081da610004f080a208001b70087dc8072049bb8001209dc3c004608182cf0024d881b858cdc802b80813b8b003238800c207100007808009f7003d90803a0c8f4c022208607630001f8823608b94d900006480300813c970001ac80480800ce30490ac802208021d700dd5880180856857000198801a08006650817e4800a9a3740000608002a508280c800e2ddbc80090085cbc9000068802a06ea14004e31d9380010,
  0x80022d01f53080020801d99004de48040305154002608005bf109c00806c08018130050788036080cb71007c5482560804bd9015690805a081d9ab0016148012080a5770025f880a408015f700e9f0804c080035b050b68812e0e5fdc00580810aa500210c805c080214f003bfc804c0801b250008648032080039709d3b88018080025904fcd8801c059d3001a4478218001297977c0002200e40001c083527f000048800e0801efd000814806c02fe04001209f673900001081da081619b0024bc80d00314ac032c488e5400dc081022300084c801a8753f8002a0804541000514801805ec9c002208073c900b49080c201c31c00060802fab015e8080b80802861007290801e4b3b94004408050b700053c803a08003df0753a8803808051a30003f8805e025b9c007850f2ec0006ca5ab0001a8a08540072080222100d61880646f43b0013e4a877c02240807e9b0011bc80be,
  0x1e72a800e010073800e802a6d80074081c4270000a08496080062f014b148012076470001a0afb94000a06bdd80054cf3060000c080024b080bc8803c0f16b0001428a6d8007884cec8000a09542b500000c80da1b7bb000e877f460000630a494008a16b780003662e3d400300807e470003848012080078d1fe93080c808032f300a10080060800067041164803008021b5001abc803a0800347017ca081a60860a7900002c80a22c2a30007604fa9400f635e3980270093108014c080205f0220408100080020bd7c1c080180801fd3021e10801a01f25c0016030bd00038080366d0043408046050994003c0727bc000e0fce20002a08003d1c0e5b480300803c1703788c8154081c91f00009c809e08026350372088004098e8000b40a0c380074080041b1661b0824c04be980046941a3c001e,
  0x1b594001e080002b080017f167e9900c0081159d001698800647db4c0002683558001c027b70000c03a5480054080001d08001516e86510012238974003208d655500003880122b8964005219296001220f1954004c080b4bf0066fc80b60be8e801f608007c9009174801a0dbaa8002e0201cc000860193400161214a000149284a8018c08746000b801aa3001ca080af8b00032c802e710d000002869bc4002a033ed8001c137e5000e408015370087a880d4080166f095b00835a08d339900004c80100768fc006c0ee1dc002a08000a350f700801e080b6e3005b74802c08221e900013c8006080810d00656080040800151010878800608004c10242648012051f78005a0800b150019bc80202dde7c0022037fb0000608003cb0169d4801806780c00480806c73017a84800c08002930316748092080015b08003010198590028,
  0x80017504cedc803a050058000e030c2c010e053e00002810cef0000208658db00014c800a08020a11104d8808a0259140012080224b0f32a080721228ec00ec0800dcd052bd4801e08021f5043af881e427066002523dc22400b049e9d4002e080438d000b40802a0800eb7002dcc80020be05800dc0805c7500ce10817a05c43c001a0818a310021c8800c46019000400802c9f000d5080a40803379016768811e081ce8900015c81e61b7560006208000e910da048028d1565c000e08009350f8330803c0ce3f80030d0f138001c08139c90013e0812631cd04005a08009230347a080b00817d29000e8082d40800b5d005d788032022564000680c8d80024080025f00a72080b4080021d0800337037ec900400bb6380032164024002a4bcf80000c666878006622c45c004608000df0800463052111003810000110800043329f6102ca239e1c022c,
  0x80161b010880808208002f9004ddc800e0800e17004460801608038c50511a4807208003e5102810828a080772d0027d4821c26cbe400cc0e926c001208001af080022d0bc18900040b184000f008145e7000120805408e9653000018803808086b3002e888060080051b6bd758817a080078d00c8ec80482c368400ac976374000c0258840030080069d00a4ac809c080b21300027c800614ffd0001a0801b65000f8c805408058f90005ec803c08022ed001954802241a3a800b4080ae49000570805ad6695c009c109fbc003008006fd02517c80f80d5fac01ba0800013759240831408003cb0085e8801602e2b4000c08011a1001c2c802c08017d501b944804c4d05ec00260802b13001a08800a71a21c00c00802ed300a2cc8024080158f001be480020cfed8000a080022300da7c805602b7d8002891a0b800c80804eaf024a8880dc590b2001b20803c0d00d57c809c085ae4100016c800c,
  0xab84c900000880161ef1ec001a35b768001608082df002484806608006b93d3c50804a0929ed500001c838a080c8b70001a881e408013df00102080d2080654d00045c800c0802b6901f4dc8002205d20000a080016106c03c802a08002650227e88042080012508003cb010555003e4a763801c008103cd00052880c008012310482b8801a47554c008e0807f150018d8811025c778003a080198100891c800808050e300553480106a0df4003802f6d400162369b8005c0809e470003d08042080044302f8b480a008000ad066fe481f208004070634c8801a082bb9b00019480f65c07380046081656b002544804a0800a7b0309e8802408037a90181a080fa080038b00ff3c815e0815adf00055081360800b110553d481a4081dbc00327f0918001c080271700d320802412b38800624b7d84003008186c001e080011966eb58805808020c5007548807e0801c5518d734805a0801ddb0016c8800e07d27c001e,
  0x800463014d6080bc4e59f801ae080028d07f044819a080320902b2c8804008097c300c2e8804a11135c0028080033b0238ec80980830e230002bc8052317b2000a208000bf01fa94822219f6680134bfed900040080044f2c8470807a087a83d00005c801c06d764000219cf40002209ae24005608189410001f080f60850fc013001c97400680809a0f0002ec8042080325d00835080ae080265300078480226739b002f081b7500018027c80000410d0b8006c023be00048092cd000b0082b7090000d0807008015cd001b3081b00f59d0008c027aa8012a73c92c00a8961134000e0808491000268802a0803091000efc802e080570b0019c8828403ac60019845289000300751700028080003508002873db301003e105ea4001008046c903ac4480540802dc700366c802a05df1800560801e950a733c80160c76b00014,
  0x819ab1000a0080280831751000690803e07d94400165b4da8009c0800209018c90802014c75000fc1e16e8001c0800f6b250b60802a6b8b9c0086080018d09a0008006133964002808081530033b4802c080273507250c800c73f654003408003555c72ac801a080059f243d4880286fb7a800480800925002f58801210529400de0801247347628800c179c40038c0806b89000898800412bbe0005a08d24fd0000248078080063d0b019c82f491e18c02a6188d48005c080018508004a3026b11000c080071f8e64c8800608056d500d504807e0800805004c30801c0803b53061ae8801408030a30853308048080083f028d0080225e1d2400600805dd70009cc800808041cb01943c801208000250bb198801cbc835000142c0708000c0802cb30bfbd080840805d4f0155c88016a9c53c001421e39c002285ccb00066080010f04d814801408ed8c00840c02c01000004800a,
  0x7290f800181f86f80030221a2800220c7c7400960800f25237c7880300801ec7001038802008029f30a10d88678201fe800662733f4004808001070c613c803ca63ab4001206fdd00084027508001208046a90006dc801007a9c4004a060af000520b6e8c0042027b28003008008f50675a88060d73cb8001a08000970800277088e6500040812c49002b44801808002e700c21c8038080957500567480ae2affb0003408003a9008d18800c0822091000cf080060225e40006cd7b380006080071300378c8048080042d1d34e4806c08003fb025d64801e3988980002035134003022e50c000a0801fbb1293f08012080088316aff48014b9a79c005e0cd458008a0811269000384811c080143b2dda3c80fa1110d805ea0805d47004ce4809a080010f0d3500800c086dc5d000048800808001f705b9b8802808004a900f678802603f674001e,
  0xd89798009c080474b045de080300800653019d4080620805cc3011bac80840800d8b153a6c801e0215d8001e080507700032c802a58b66800421f2e44001213b700002e01ad0c03007d835c00980801ca301afec81b6449c6803ac08036370017d0806603dbcc01020800c07420420806e0800c9d1efc34805a080955f001bb080243021f80022659d54000803a00c000a080006d5812e08054080997d0006a8802604cf94001208011c5014cf8800a029f7c000c08017b3007d34800603153000148191a800160c3b7c008c19a9ec000a08588dd0000f0806261254402aa080005331369880cc080f8cb00066080320c783405bc080016143d0f4807e01d388003c080371b055bf080360813265003edc80300802ff9004524814a08001e700c21080080812f05000da080060520b400060800e27027cb88022080037701b9b4806261dd400024,
  0x80159b151a58859a03ba6c001209aef0003808695150002208006080055d16f424805a08d84c70000208010293100000c08023090a04b8801408050d50005c0802e096774004a080050b013130802408d21cf00005880461349dc00f00802ee701cdac83e40a0554000e08ff2c9000058802420b6d000180e37400022080958f0001ec80140800b8d002b4c800c381bb4001c08004cd0179f4806208004431561c0803c08c4c7b000028806c080d4a500121080f00801c8101663080720800ceb0117948094080fd550008348018080ab890005ac8030080166901f9ec8212bfd250010208000f188b97c80121575880022063bf4002a08034f100057080780800959104160804e095d10300000c805a087ef0700003080620800cf7010ff480dc0cae54017a080094348f1e082d602e2e400060838d730000788002037e2c004e15cae8000a7b75b400080801a7d0d6454802a4f9d90001c,
  0x8003c70090ac800c0ac33400120ac100005a0e308c00485e26340082080c51b00013880260916c9500001c825e171af0001008005570695d080e408004eb003798800812e918001608003f50306e4803c08024d90006fc800c08078e5004e6c803021e22c00600603cc001a0808d0b0065a88042094e69f000014808e249a9801a40804ed70024c0802a0800a9769044480444e3a4c0024754484002208e8fff000018801e968c9403301f611c0110080015b0800161058a8500480812e47000394804e080015d00d1b08018080709100944080281c65f0003c08001eb080059f00eec940aa080a2a9005c0c8076083613100082880561c1d3400ca0804a8701b828803e0801549003eec80d808f9ec005401bfd4001609f7cd5000018804a08007c971326c801883ed6c0016080079f006b2880ba08001e70927fc805408003f19c05dc805408022e500314481280800dbd00f584807208002230b76508034,
  0x8003b34ce7b08030be3dd000440801b73173b588058112428007e0803901007bcc804201f158007a088c18500007480d20800acf035860801c080a7570054d88002080011b05137c801208000c70b7980817208001fd2667cc85e857e58c00320810b55002c98800c1b2b90001269f3a4006a1e3dc80014c6835000283491a0002c080a0d90024e880c408037d5005100800c11c358000c086f109000030800206c1f40006080b683006a40803c11c2b8007603a4f4000c085896300003c812c40851c0020045644000c08338b900074c80720801c09000cb081f6080ef4500012c81d40801541014ebc8006080adf5000630801208002d7008acc80385b1164006416c5fc02f008004cd007e2c81fc029ba400200529540036080c3470005308088180000744b560803e08001370144a4800c08002770201a4805e08009f7028ef0802001b2b0001808000ad8d3da08012,
  0x80385300ad28801e080019100969c800c0378fc001e08000bf019a28800e02fdf400b402d2b4007e08004c100449880e80b04a800b002430802d402181000aa080591b00fd1c802a03368800100f160800260801de100cb74807e88232000307a6680000c080582b0017d8800426cd6000545de118002a08005db002c34804208000950d12e0802a080539500039c801408000e50763b4801c2166b400968c8200008005570001da08011ef00384484080208fc01aa081a3f30000c8801c042b7000420802501016b3c803617c1c0003c05d58800601f1118003008461bf0001988008027da800462fafe4002c08039a70007dc80960f39c800c4080040f041280802c1e21580004080875900b760805a524db400ba080c5db002fe8800e684e0c00040806c1901e45c8030080006d080014b07344d00020ae4d00070,
  0xc66cc005605061800225a9fe40078080a5a3000a5c8026084c1330002688042189ab4000420766c00565009800024021388000a020dcc007e05e7b8003e3ee96c0066067c60019e0815ba10025b48016100c980018088d96d0000a880140802acd01b02080cc2128280042054f94000a0850b0005408029d7000ee88024100007116e3008026152a64006c8cb1440174201ba400de7e080801660800e2f4aca3c804e08234b3000690839222dec400a69227a000320fc38c001c0800443013014803c01c7c4007207c878000c081c3430003f0807e080091d023fdc802691100800240801b7f0091c0818a080035502b4dc80d808036b900084c80080838a07000094802e08001eb5fe2f0809005fbb0001a85669c003c1759f40036080a38006408000d3080043f03e071006208002d70100cc83fa,
  0x80089b00e2f4809088693c019e080042d62bdc8808e08000b339f774803e0803ea100e390800a693024007e10afa0002a3ae9cc00f805c2cc006a0800359a2a63880b0080004f0d0b388118080020b03c7f8810e1f67c4007a0802f830145b8805811de8802d8046018000a080077300ef34802cd322fc00640800e5d015c9c81e805f5640016080025701177880021a5a84005a083c2c90003a0803a09750c000608001bb08002b30176a100c2027ba4002e080743900e70081220801c270f8e3480caba0018002c1539d00078c5876000360b98d59000004808428f5dc00180975d4001e054e00001e0450d4003c08067bd000fec80964e1d6000ee080857b000684800c080413500039c80120800527002da88006065f94007a08001bb1ac5e880ac264e100080080002508000fb0d561142380803a4b058a4082fa080801500783c80de0854ff50000308156,
  0x8017bf0ce0ac80c0081f2130016bc803e8d4138013e14461401fc01cbfc0074086967300009480e4093fc400420800fa70065b08024b2dac8001e085721d000274809c08008a504ad44800a080774b003480805a211074003ea264f000c408043e101d058802008019db03dce8808e080044513d4e480a8626c7c014001a46400401286ac008629b270014e080572302aaec82a808f33d7000044813c080122900348c81b019f1f40002046ef800060800cb98553d4805e08012471fc6808026080357702c1648004080eb5b00051c8014080016701e5ec802e383538003208035ef00085c803a0801085353d9080020867f4005479eb5c014e081bd5100091880c20259b4000608ce1dd00005880cc01e0e0003a1d013c0072080025f9ab2b8806008019fd1fe6188174035220009208074e10083d48024b1502c007e08010a3027f3880d64acf1c0074,
  0x14895000743f69680108289b3803ee29418c0174608cf4001220f730000648f78c002c0298fc0054080077304446480302c4124006c0802285001564800c0800089080010d07f4cd00b48c9c2c008aa95ea8003408000a708000b5031831003e0802cb30018dc803a10000133591c080ae475fbc010208567d100012081a0542f2001720804e0b0194ac80480bdd44000e0c755000780801aad01af60803a08019810019d482ae08012fd0043708024088b253000098805a0808cab0004fc801008001fd0210fc805a08000ad08001f3016081003206593c00ea06a228001804d3f800b8080060d005b0880324896a4000c16adc4005e162750012803206000b2092745d00000c8030080015d2c199c808a023aa8000208010c9017084801804f70c000656060800f408010bb001020805a080314b03fe4c801a39dac80046080770500030c815c,
  0x801693292a6c803c0812739003f9480dc0800dff00113481b00445bc018c08447010001a48048080321d000ffc808008018e503604c800c0801885005d2c813608182710008a0803e0800f170027d4804c08009f714b2fc802c044ecc003a0800d8d1f74c0808c080509f01ea58801c0800e5d2814f0800e41d66400540f78ac007c080380500221480380801471051f64801608003710a066880c20802e57005a7c8064080b5ed0009cc808004337c02220465080042080090500622c812a080023b44bcb0814609cb2402da09351430000308020080130d03d8b080583cd380003603f4d4000c0d53fc0026080029508007ed00733100d808286a5000400812401c278001e08052c7005eec803209daa8000c080038b17ab0080285598900012080163d000fb48014080173325cb14804e0864baf0000f8804c08609890000308038081736f001f408040080018508002f9020c41015c08058d5004ab8812e080061f005e84805833a8cc0096,
  0x81d56700018880e2080296500075c807847f18400684f058c00b40808945009974807e2ca46000540ee8f8000a0803b810005c48002080006d08000c7030b6100127468e401420800a490ca3c8801e08000e501235481f209b6e09000018801a0800ef9004444801c3b43240006109c20003c1955e80050556b38000c244190000c0800e2f6ede3880121c5c8c003c0800b03003b7480beb47800026c08063050002f88054080314500ec80804008000b501b60080720801c2b00116481340800f075e72fc837c68acb4001e08004b101bd808020a5eb40007802ed90002219effc00fe0db1900016080062342cec48012080152b01c740801e21db8400421800007080004f4f590100140800b650050f8808208abca9000084800e084ced9000388801218fde4001e04edb800900767a8009a080b6ef000204802409099c00a446c38404600801edd00252c802c,
  0x8028c100281481b2087f5fb00005881480c892800200805827004a08807e02fabc0004080813100027c8078d3baa402de3a451800160284c4002a8ab508002a083d8ef00024c80c801cb1400760800b99003c4880120800bcf526584803c22c5cc000c080136d00d38c801a08075eb000850800608005b3544c34806c070cb400700802353008eec8042241008013815247800268b1b5400481f0b4c0034080024b016104800605cc88003c080009708000ef30543100080b8840001e7a0b3c0066476be800460809257000ce4835c080224f00c65c800c080827b00342480be080157f0013e08044385e28002a080edf50000f48012336ee0004e03fc94000c093cd4b000014814e0c06f0000e08002dd0800527013e7d00400809a5700c2f4834408d942d00001c8010bb1eec000e080732b0002b0804609b724001e08000ef08008db012739003e0810bbb002b0c8012,
  0x3d09c00ae22b7d80016080033508004bd00ce6502a23f8fd801ba080244d06c17480f0080505300477c80020808f23007bd0800602a764000c27b0b4006c02b12c00040cce1c000c0801003000eac80262eb338003c58487000c433d638004a08002830fb33c803c08581f50001b48042877b2800280828acb0006d880720821f3b0005f4804205e44000729b60dc006c026dcc0398080db1100170c804e08004ff007bc8811e24fc240062120428001e02f0240016080098f001fb08314084959700008881020800dff0012d480540809053000734801ec994c000460800061487cd4806c0800f1702e9d4803c08000df01d27480260497c80034080d8110027f080060841ba500008480540800095080037104ec25001ab186d8005e2c2c8c004e02c1f0004e0800821004a04803c021e7c006002c7b4003064ead400300800c0b00de6c8078,
  0x596b5000300800305035550800c070e4801800854a7f00028881460887fe300001c80300a51fc002e080092b00513080742fbf8802ac24e8f0001e0804193047b3c80460800295069dc8800e082034001c05a564001808004b105385c80863e432801fe69913400ea080009d08001eb01b069010230433c003608017f51d99388004080026b016110801808668cf000060803018fd8000728ab19c00181cd7cc000c0800c6d41cd3c80a2080715100147081200801a231b32d0824e0efd1c0004697e24001a040da8000aa50b0400d40803599005af480c40c4f7400aa0801f4b0dc36080ca2c2af400a40359fc003c0800371db1d5480a0080aef5007f2c81da0800dcd08908880d45a5e100070aca9700032080083343c054802e080b1d30052b08038025ca0002808598ed000030804a080605f002bc4802e08010b1001e6080740617d80012,
  0x8000b325b1c0806c223058004001e79800300814ca7000948801208011d70d73348162080004323b1a080300802d3b0090c0802a08d259f00008483de01c7d0007408007cf001c48802a02b72c003008005ad002e54801e08000a3080033502285900522cc334003203995000780801d39024ce0801c16e7980192080098f064f44809ca92624000c06237c002c080215b14feac803c0800bb90582bc80880e5d94001436b2e40046130920008a181e6c002408001e716dd3c800e06aaf8001808012df2dc358801208001fd00832c809008010f3082cac80540baf4c020a06f6f8010c08011e70e2aa0803c07cdb80056082772100031481622882d800780b3f48003cae9f50007001d1f0019a080698300896c82b008075d900bd3c801808008f500801c801a0804e8b0079d880540801bf7029dd0804844ff00000a0800cf100432c800e080014b71d5f08010,
  0x6b023800320a3264000c0c269b9000004803008008cb008494800c080075703f16c804208002ab817390804864dc00003608065c500058480100800cbb025134808a08000a3080013703e8e10050b29cc000160800065080006d097a7d007a0808015002020801e02986c0058083e69500003c800c02cd9c00301ac21400c00801b9d003f3c8056080430f006710807207c6e40046080cca700042080300805441000b40800e01e84400720801a7b06b140800a50b764020c0800d2d1cf2a4803a080004f080051b04db2101c208001d3023ba48296af5df0003c0845cf100003881502122e8017213224c001402882c000633fac00030080134f0bdf2080422e9ad4000a08017270364f880c20888dff00001c800c0800f290629b48046282060001e01f5b40018080a6cf00069c800e7adc380010103c38001e08005cf021dbc803608e65000b40800071402df88182cf0afc0252,
  0x97425c018c08003730cd29c82ac080dc270028a4802a0b0748000256fb64002402488c002a06add8001e16f42c000a0233e8001408001cf00f140801813339000040803c89008e38801a02c354009008081b300d5f4801e080006d08001371ad479001809e883f00000880420814137000704801607258800a80800d87008c888074080dae70001608024080144500a5c880a801fef8004c0801bd91a931081b201d02c018a05668800f224251c019808004cd1a5fdc8070081f0d500008481ac19da740048080129700112c802e0800133057300806e0800125014d5c801c08006fb0052748032265c8800100800f4d05efc8806020d618009e08004d519c0cc806411b164002a0802cb7007710800c080010f01ee288026080608500049c80641edc8c001409fb05900001480f0b9611c01480802c570019a4814408000e3059f7c842e08008530024c880c008003f50a2bd88010,
  0x8004a3598838805408020e3000830800c08004a9013c18801e0805c1d006f2c800a08006cd0028c88020080a5fb004a78801208014b700a9c4806603ca48001c300de0002a08003ad1d43fc80aa080366d0033e8804808002690c5d888004080025901b5a0807e0800c0b6b9dfc801a08004cf006ef080660dad4400a89ea9bc000c1f6c6400300819585001cac80a21e7fb8003013c56800ee0847ee500009c803204db5800880830e270005e880c20c11cc003c083af1500004c8136083cc250000c080d4080283d001a68815618d99c01480802d8906714c8018048dd400183d6df4000e25ace000820806df70016a4805a01f968015e08042850013e4800a823a88001233c53400783f1b3c02fa0800df31778108044080edfb000488801875a5b8005a080193106265c8054080050902ec4c802a0800047175ef8805a08000653afebc80a808061790019ac801001cc5c0054,
  0x8002d70205708054080116900e728806c04baf0003a08001f3567a4480420801e6d07c0f8814408003d10e0730802a0802359047cac810403ab7400d00699cc02d016d1e4006608000110800329305c29403e220cb4000607018000a0080010d00f9c08018080efe9000150805008018070013708082055f2c00140803f7d0005a48016486a680014080e2bb00353080d8080096b65cfc08048036a90001e080029555dbf48118805e54005c0816889000f7480240a0e4d50000148018082c5310000c4801e0d6e2800240804223000eb08082bfc7b400183b6a0c003008123bf001f5c801a0800c251bffc8808408000c7600a40802214097c000e01b1a0008e08020270125ac81800800c83001e2483420800eef000fc0840801e87000260800f671a104c806a0800049080032b06303100063673ec008a0493500050080040f9662b0800c081682b001ce880280800f5303bcb880023fe69c0066,
  0x141a2000481000017a825b080300950700074080029300597880fa0807bc7001254800c08000c702a0e480080815ad5000404800a04e618000208e5951000064804e0808785001d688010b983380012601a04002a1003e00060080003d0800049d6902100aa14d2b402d4028b9c029a082982d0000f0800e064a6c0006080b80f003bd8804e186d6c002e0cf930002c0a4a50d000008820808003714311788018022b48002a080179b0d11fc800e4a07f800723b83f4003c024c04008e01c050004e080236b00186c801a1028c0009a080f8ff004b54801e080c659000ab08048080014b02664080e6083d69300004484680ad95c01de08005170c68b8800e0800a610086e48018167414002206feb8007e080306701076480480e0844004a08007eb019108805a0802543005984801e03e108009608024790066ec80fa0801d8706e0e881020801f3900f534801a,
  0x100017f0247a880460801a21000da4802a08082bd00ecb88026080896300032c8022026c5801ac8b3d500090080370700da90812068b810002e0866cd70001ec80ea080aa8100978080aa07c33c000a08a2c7f000018803e01aa4c01140a3fac011a080c1150001c0826a022b640058080085308009e3001c2d00060801fe700ad10801a0800137046c6c801c6ced6c00060808e1f009828806008000e3080016f04d509003608016bd0f2004800608000590ed30081440816cc70004f8800e08002cf005d64802e234c000078080046903861080d808037490479a080b61220cc0016417d0800360865aeb000024802060949c001cc3fabc007e0f24a802ae03703c005208005b31f5bb88042877f14001e080009db53608800c08000df0800823017611000e080146b080ac4801808b834001e084af950002188204080064100238083b20982ec006808000b501c5ec80041050b4006808079010086bc800a,
  0x805323000590802808000c51e6f00804a0807e7100f1b4808e0802bbd005eb0801406b0f80154080247901e78081700803cb500f8e081180bf43000c8080132d03e0608016080044501d0c4805a0801c27002d00802008000fb080017f0a18c10042587efc00480a135a70000148048053d44001208005bf002c38801c080038fc552c081bc7d5b48007a13bd5402da5b3320007411d7a8003609a3ec300001c804c16f0bc003e080019900b8a8802a44ab3c00120805c2900034080100802abb000720807802c67000482dfd20011608019fd00b9248310080008302190c807e0801279005d1880020813b29002044801c225a1400380801307000fa4813208001cf080064d00bab900300c59f801720aa64c003e036628003408007790038a0806007836000201135a00028b0f8b0002a0f2bec000808002830800623008535001608007c92a2f40806608001a5167bd4800629b0f80008,
  0x8000d301de2c80080812c770027a4801608040a90027a880360800be936021c802c4a6a4c0042080b4dd0020e0801008087dd0033c08008080302300b33080120823da900024480520801ec100199881402aa8f804260c1776d000004802e0da34000720800ce50019d4822a08004c1a90d98800608005cf3380cc8010080219702196c8044bb1f54007c08093ef00024c80d21f6668000c0620a000081049f00034080048b005148800e08003f5061ba4802e9f35700054c00258004208040310005048038080103d003c8c801e4dd7a800b2080017b029fac806e0800a99005288813208006c5002be480e430c004000a08005db006288804e083243b0007bc803e0814be10004c081667e5f04001e0800773cfa008802001a09800f03d83b8003a2226e4005410fbfc00aa0800dfd02567881a20800d8b198fcc80480815af30003e480960265f801a40319e000a808046cf0036308020,
  0x9cb6401260804ecd001b4880a209f68403c80800599025264806008033d300be6c82be08000df02a0f8816017c86800380819895002318801e053e840036080023b080030501429100168b245c00088ef1cc00120ac49000180800293080033d025421001808009a30043f0808208091db00ee14800c0815db100111c807a080c7d5000620806434b468002401e8d000c008004eb03ac50801401b3c8003a874554000cd6ab14000208232c90002d8809c08001012aa9a08016080481301854c803e08005110813b8816608001c900891c833222628804781c08a8005c080d06f0001a0800a0801b59028fd480260802a1d02fec0801e08025730109e480060804e53000e088096080512500676480186411d4003a08000f10800167136489000c0804289035a3080020819a4001e08018df0143b080780487a0004226f05c001602e2f0000c0dd5080024031470000e037de40028,
  0x103ae4001202fe10004602be840006081136500013880200800d3f001888806c0ec8000034080cf550029b8800c080001f08002e72c6b81001a08005ab00281c800c0800371c32a9480a807a53c009a08003fb0576f0801296c06c0014080024101d45c8016215bc80006081258d00048c80180800f312ae97c803801c1e4005eb90f100020b8c730004e10174400882c43fc007e08670d300004886320806d7f0041b480dc0800fb300111c801208011a100706880540800a3143e300800819fff0004e081511500109c80cc080095f001ec480880a15ec00180867a7d00006c801a07340800040801003087840808486824800120590f40026080005908000650ae4490004050c400042081be99000924804a1147d8001c080002f080017f0abd510002080102100531480120806b57019d0880480a5e2ff000008804e080cd2500020c800c13c0b4004208003e509628080ac08001e7080036d03c1090042,
  0x80085100fb1880160acc5c007408067ab00d8d48024081a5430000d4804e0b710000be084a6cf000084801e7a173800740e7da000b408113cf000148800c17ce6000ea02732c00120825d7b000ea88034b863800030cc64e000240803bc30078a8802008010af005ac8804601edd400960802afb0005a0809008000670800287212941044032d44000580800bcb002df0800c589848003008002e3124b48803021ad58004215927c006c096143b00002480aa7dd3c801d40801da703f16080a2082ba7700038c801c023e74002601a3c800640800d4f00e670807e170d3c003808073c1001e8c803c08043e700cb5c8022026b0800240a5960006274d46c0018031ff4007e080024135db50800a4f54bc00b6080006d0461908028082b8070001e080840a7808013e08006fd008cdc810218bfb802fa08001df01ae8c841c0f6a34000c,
  0x2be7ec0018080012509c6548054081acef0003e4803808002510090dc801225119800708f0238005006f988019004bc480092080020b5c263c80c019368402c845a1f4004e080021d0263288002080009d08001e701e1950042080099b00c80080340688380020089ac1500006880300812f83003898800c0800065858260809a08001f7176b2c80660794a0006e06106c01305a933c043e080549100601880a808015bb000a388024080056501cf50801a0800b290d9bd4800c020e6400060a36180034080061750cdf0800e033a4c001e3cc4d8001c347ac0006e53fb6c001008007d30672cc805001a9a40004020dfc002a080149f0048d88054080044f9e3fa0807e08006df00414c800e0b54680066080010d938dd48018025d9c032a039ad8035808000adbfea288048080160f004608803801ce680034080015d5d89a0801208009fd006bdc8002,
  0x80204701c1b081423d605c00b0188be4002411edd4000a08082df001110803c08000ad018d68805a0800e5739cf84800608006df00430880d427acf0007008016b50056d0801e7af1b4001a5f4560008405948800e84d30880114080002508002090e9ca1013408006b93a8e4880060f7a2c001c080092f0198cc80060804bd9007f98802a085e7ad00003c804e05b1b8001ab65264000a08006cd253cb0806e08000ad080042d02591d014e9f2148016e08719dd000144801a080db43000de8817e080017b03acbc8114038424002c034cf4000608000fb043be0805429f57800240804ed70158f080de084f2230000dc801608000bf08000e504dec900980803d7500b0d8808802aa0802c0c73da8007e4b0e9c00360849ef10000e0804c05b068013402aca0020e088829500005480365b126800020800c2f04b064808e031278003c03a80000082427500046,
  0x80424301c9bc80c6080011b08001f71467f1011408287f50001988030080056500ff18802408011a5087240806e08c5d4f000074809a08839e30000308008081806b0000a0806c60f78800b8028db8003c0802ce900f4e0806289c81c0202d6f3980074151a3000ca0483e4012e0800bb900fbc0800a08274c90002048026080019110b860801620523c000808024a10293a4804c4ebff4007408085cd0014fc80760800f2902da08807408031030013d08168080007f025280800405b84800b00d0588038ad070a4005808267e5000594800c99c984005a1974d8002408000c71b06c0802008001a300dd00805807017000180802f7d058860803c08045f502fa18801a61ff9404060803c0d00aa28800281e2fc005a7c7650001210000470842ec800a060798002002f5e8001008015c103b5088090275ef800b63c5264001c098604001e0e5d880044,
  0x5e0dc00060b8628001e4e686c01020a7515b000008809c08fc13f0000108004080067900b68880540269400014080dc9d0010e881ec08057a1006bc08244c9b3e800c60809a4f008d3c8230080020b014f24804607554000240904c7500001881103361e8003007f1a800780800d69025748804c074c10000e53ca04003608001d3120d2880a608443290000fc80842a3fb40108028f74001a02c0b0000a03a50c0080080021d01196c803c677cfc00720335200222080875b000f4c827a08c1c63000018817a080041b080049d00cbad000e080281b00f3f88024028730005209ab84005c080648d000be48012056ed000480801d5d0007c0803a1647e40078080356500066c8084080079f04c8fc800e062d980016080016f06129c80b415b79c009608007b52136a8812e0800ed5004b5c80a80807a690190dc801214bda8006a0807baf00162c809c,
  0x4b414004408059b1000b6c802a2153200024023bb800124464a4004677f7d8013a08005cf01882c82d0022d8402467875380018080534b035d5880d21bf5ec004611a5b80018080b8bd000858800c080024b02ee60802408007ed08c02880186ac968007408040b1034a80805208001375d083480260800b15001db080660c3315100000480fa08006bb33c99080b6080092f22e2cc80d80800aa900b28480220800359006b7080084811e0002e0808dcb004e54800608019790041b8801a0800f5b00143c800a080061107e810803c08041110016f880120800bc304584c804223fc70018e085324f00010c8420c9c9f4004c0801327000c548042081b3890009d880300830b9f000108804a0802c8100580480d2080032900bc80806a0464f400360b514000485b8630000e037dcc000685b028009a2cf88c0024080244d00141c80260800abd0e32c080600803be30106008006,
  0xba66ec002a0800f4f3fd1808252026be40058021324000c34db44000697f7e8002c0802923000790800608006a100cb8480d20801dc5005f00800a080684501faf4801829295c000e2b25600016080048112519c802a080021d14d1e0807a0f245c001099aa3400320803091010d38809a080017f080029508295d004208001df00fc308348062ca000203e8ae0059808013d50ebad0803808000c134288080b84495b000186b51a0002c080099b0a65f8805802f41800020800eef02d25c803c0aff7c001208211c1001298806c0870c25000020800408012b527ebc8801419c8d000a6080246b01227c8002080074b014aa0801606dbcc001a08009f5b45080802e092f3f700000c801e02d88800562078bc00541fb99400300851d3900023c801008002f920b8b48038c9a21c00820800b510053a0802c081000300036880540221e0000a08007610037bc8048,
  0x80235900c350800a0800043080010d073f8d008408325ab00036c807a08008bf02600082101d3920004e0800e750054ec801c08017d5047c4c852e0590d0007e0800c9154719480120800427433e30800c08013eb0053e880960800d0f00fb04800e08020650a193080460800de7011d248006080007108001b10306d9005a0868dd10000b4800c080454900e61c800204d9f8004055daa800060812fd700015c802c08007f719e0bc802a093cb0005e0b4cb4003c080310302e344801a2e5ce8000c0cc5f000060452d400d60810bbb00385880440801fd30014f0804008033a100f33080242f7ee80122044f84010c02feec009208125e7000218801e40aa34001c080e0e30001d480140801e2f000764801e097dbcf00001080160800d81010ac48006141d380018b731c80072087675900002481080492cc02d808002f9025a6c82380801807002f04814c0800acf006d9c80a008023dd0cceac800e050cc00036,
  0x8070c3006198801808107db003678802011fa68000a08043b5001014805001abcc0054080060d036a64800a0b3c88001408004d502509080c409cbcf5000018804a08018e50010948034c8fab40048080002f08005110503f50002071f18002819ea08001a6525ac002805ca6c001e080edbb005028803608013450fa0a48006080028108008830069f1001e080025f08002ab01809d01580800a7b003e5c801011178c00360801ca50111188038080098550e718805a0800fd30012ac800a08001074592a080a808136bd002b5080200270b00232361f5c03800802eb10015ac80b40800d01007cdc801008006d90312b480ba08000893cf0f0804a08007cd015f348022080229d005388800e0804a4100f574806a0800b2d06dcc8803e08009ad08a494819e12f0d0001008014e31801508078081bb950001e0801e08226c009e080045500443880601647080012087e9bb00002c803408010b101f07481260804fff0380708018b25c600008,
  0x209400078064b9000f0080009503c2d080c2080098910280c8088080033d02b944800c08023c900176481fa1fe89000520802ae30050dc8002b8bbc80052056cc400381a390c0022080510702415081040860f8001008042290093a8803eb192ec0070080035900c00c8212a8a8e80256080009501896c801208a2e2d0000788008153dd8006604edf4001279dff80028031c98000c6a257000c808038c9000fa08030080035f00f800827c08285800cc4552f0008e08012b300468c80020829fa10000b0801608017e9003c54801ecaafe8006008015490028c8c03208577910000dc80f440d13c00088c4bbc001e080246b073b50800a080aca90097bc800c0c447c00742d39bc00720801f670024e8802e0312cc006c06ba84000c65034c005001b4f400844a812c004c08000e516e474822acfc2c804c0,
  0x8013430011e4805404e16c027008005a7003f2c80f608006a3063160806c87ce38000a25aa24007eaae908000c196860003c0f0258002a080152b0047dc80300802fb300d14c8012084c1c30000308020128d10000a03e88c000e08a7117000020806a062124004e0800d2d0015f0c07e021c240014080089f02503c8064080109d00672c81ee196f48001608011c500387c805c085e0ed00002c80581dccac01200b667c002a019c8000140801f0100f2a884780800c5f0018188012069aa4000c080010701e54c801a17f22800a8651548003c021bf0001608049e503d3ec80080800a9903634c800a0800377080051b00bfa1004801a4f000120800e8703321c801a08006410672b88060543ff800400802d61017cb882300800c31039ec882560b6154001a02412800340800da30020d0804808011f501b780808c04eff8007e08235c700079c8016,
  0x81386b0011a0803c08b631b00001880360800a85005acc803808003ad0073c480220784f8005408078770048608002135854004e0d99c0004e080060d01b094805a081fe4f0003708082078564005c15c8e401c008002bd00585c8048080eab3006fb48008774494001c0800eb70dff7480204f586c007208021a1012538802408039bb003f70805a0806697008b4c805a07ef6800360514c4001008004d50161348020158d140058080025903f804807a49107804b634eafc000a08b548000c080064100e1008014080001d095d088036376294001c0942e2f00000c802487fccc001e0803be103e3d0800c080014b0314e8805405a45001a008033c10061d0807008000c502a6f081e6080c94100060c8018052b9c0002080022d0098b0803c08006d900371880a605832c004a080009704c59880d008002b319a7d8803e080303b0060c48006d70d70001608002656fec4c8008,
  0x3dcfbc011c0841ab3000484805a0802e7900065080040800869009c78801e08004a9336ad4803005cae4004a0809247000818801e080028d0849448010024fcc003e080014b25ea00809c0401d8002808004d501f96880900800e7d08c658803808003ad061388808444a8e002b60803aa5003e0483ec0d0a44019608000e3202c5080860b3cec000c0819841001fcc801e5bc9300028081c7e30003c0807a08140770008bc805808052bb010be480b408007db01d394801206e25000140897a4d00009880427f4b3c001806de94000a08001cd0994e080364e0aa4000208005d1004090801e01d20c001c5fd39c003e764a40001cbd190800120807faf003d2c801886c45400b008008cb8a60ec80ac026ab40096080001f35f8b0803e080ffa700435480600e045c002808041bf0007bc837218726001e608002ef06099c802c02267c00480800a6f00e3ec8046,
  0x8002e326406880be032484008a08000970205f8803c0800af180a930800e080040f04d6e4801e0bfac800a831ea280016080a7c900114c805008009232f26cc80761ab89000a20800fe959f2ec8008044a74003459b05c00620808e790050308058ac85a00020197020001008001b1080055700ffc10018025650001208002dd005424803e08095210074b0802e080275f0168e48024761e14001206cfa8002a0813b1f0016a480060801ce1000bb8805c080118d2e8370804603a194000208003a90800709007481013e6a4f5c0102231e00022e0800c310057ac84320813df9000940802e08008bf001e0c803c08db4c000e02c890001c513b280012080006506bfc48018080501d0238148014041cfc00280268140062056978004608c16d500003c804ec3ada00024038628001a042824001c0801a2d019b6c8042c4465800780803581025488801e,
  0x8009fd3c64f080a0080005308000c7038c7100660e9eec00b608026290128d88058021ca800560802da1000ac480d8080e84b00076480101a7ffc001e18ed90006c0841080024c18f30002408002e3047fb8802c074ed000820811737001cbc801808bbba3000024818679df70002a08011f50d668c80200c172c001e0800c5b6dfe80800608004b108005930054bd00820826cef000090808608002770227e48210080008301cbc48300056e2402da355e900018345660000208003054dcf6c804c0390e400320817e45002260803010c100002e1811dc009208077b300208080a008003973d98c08012080074b09c96c806e0800761423f40804807ce7000580800095080010d01ec0100380802b3f02185080429cf0040004080035b00561c802411871c003003fb04000c081fc490012fc8018080006d080008902427d019a080023b47d9a084740820ba500053880ee12c6e4001438a68c001e,
  0x80396b0013cc803c035224001e13d510000c039398018a080416500f7d4806608009a3077088813a082050900009482e20806899001d80819c0842a550002e880060800295017c64808008000fb03284c801e0800167028400800c0801acf001a1880160800059080013d175be5006c249b04001e08032ad000618800c08003e50b4510808003ccd000403040b000620800c83002a648060080289f00255480180831d83000694822c50e38c0098080004f080013d04d1350306080b2690001e8804e080035f01294c802e080071f00c570802a0800ed100a0148072080504500c6a880180800653062ce880540800f5337f740801e01f95c0012080017f765a20806615540c00240fa29c000e2e63d000b208004190cc27c80c801c7b401420805747031e188050080332f003d7880067247a40016c797a000a40811abb00044881aa080a3f100042484060e13480072080003b14a0e480085346c4002408018eb0c2a048066,
  0x80005902a3fc80aa05e4d800165c0cc404a4cf3f9c002001bdb4000c0805c77003374802a82b8780010263bf8000204fd54002a5c66f000180a1da00004080c73900733880aa080582d000b5c8048cf42a4001c642834000c233b8c003208174d30005c0804e0c542fb00000480c00802e5b0025fc80186048f4007201ae1000121f8f4c005208000b321007880b0080002b068ba8818a080015b080020b00bbed01707c6f6400e8100007117925c8012100000726c28080020df24400b408017c900ee54805aa73a20003008016e1002800804008001fd007680814a72d3bc02480818e7d00228480821a8cc8006e259294002403376c002241df90003c0cb4d80032048c440040025bb400322038900058c6a980017404a92800f615bb44003208009c715aaf8800c08005cb0093d08066,
  0x881b890000a0809a08047bf01b114803808002dd1a5874848c0dd1dc007c0817bc001a0a82d80030080538f00588880280800853b7c918805a0800cb301886480020802ee700773080c41244b800e6080b82100330483a27ebd2800dc29b080002a08050b7006c548024080051747d1d48038100002912dccc802227c1b000a20800cf7021bc4802606d160001006dc80009c08030bf0065b880120811f3300027c8006080157f20b218800ec5689400248e250c0018103c24021401af7c00e0103b7c01f008033a3000564800c023694000208022db0ec9e080180800eef019850805208008bf00dd7c800204de88004808015c10b7358802228e9e4001e08008f504fcf8815801d48800460819bb500168c82420951685000028818a08034d301293c816e08017230df548801808005d19e64d880120800a852cdd5c802007e1240064080028d00d884800832a6bc0010,
  0x80064900b9a881f69d911c006c08007270083dc805c080021d01870480720804d8d002bb8800a080095f001c14812009b2a6d00000c8006433458000291f0dc001801f864003c65b18c01b4d7ca6c00980800b5d0045ac810e01f1d8007025441802a24850a4000687266800040803a270094b0801a08001a508002ab040f65007c08014a1000f0c805a0801a050012908032652fdc00600800ce50025ac83ac0800293080061f0096850036257e080002090b6eb00001480360802bcd0a7498801c044a000038819d7000dcc8cb080054080006146a610802a080026b014574804406365c0048023b9c0040083f3a100024c803832e0b4008840fefc00b60805c4700d3a8823203b19c018c0a56cc00626db63800100310f8001a0fa834001e0800d794ba2588022080074506c60c80180f5afc003c01a5d4000e27ba800030,
  0x80a649005de4800e1ae7b001aa084775f00004c807e5104c0012a028f5c01b608074b9001e00844c08020ff002378801c084fe970000308054080061f02239880c037fbd800900803e8100a278805a110b8c0006080007f080016703ba49004a08febb100002c805a0716e0000c0800edb009308801e3fe2c4003c08028c100a12c801897a2c400a061893c00180802507003384801a081ad07000d40806a1263e4005c080277f00847480420988a1100001080ae284b04015a080a5fb0004208266168afc010e080112d029d2882580852e5300015880600f9a58005a0809c2b00090481ba080f4db0014a0803c721668001403f20000780800d2d072fb0805a08020270008fc800a0a3ae800080833f3700005880702d0ca800661c1f64003c080ac570001d4803e0b5a0800220497f4002a1b5d00000c081c19b00049881860250740006080003b053f108104,
  0x19b384000c8008d4006e080e4e9003ab8804208004a918838c80400c690c00ba01ca70010e033fcc00180800dd50034148008025a2c002808020fb000f9c800206a9400088080022d0ee4d08090080095901d4308108196500001e08021dd04b354803e08023f904c47880040822b6d000540801e0800bcf15ac74800e0800abd676138800c1cdf90002297cbcc014a0800c2501351880fe4c39240124080310901edd4801e150e28002c0877441000020804605a00c004408004813ee4d480b4080311901937c81d40803e630010cc815c08022ed0017a4806a039e10004a086b6e7000034800a073b78005c08024b5117830825201972c00240e4ebc003c08063ef000334800a054768000cc97380002417d5e80006080071f05f1fc80140805ea50006dc804e4a38e80076080013d014dfc80123a0a280014027430006a08001f3a3f4c48018,
  0x80020b04aac8829447029000c0086af4b000130802247784c002a155388001e080038b0b4654800e2d46c0004e081d51b0001c4804e51e938009a18623400d207179000243389e8005a96227400120810d350002108006080b32d0028ec800e13b458000a54b88c006608000170d5a98801e08003fb009eac835408089b300548482ba33ed7000220801e01002214800808f0a8d00001c804c5d969c000e08007b5002248800c9b41d00010080064d120930803c08457f30001688156080562f00cffc800808011ab0026fc801e080066500b68080162326440066080029308005f3007f6900504ef5f80078080016f03e9a8803008008ef013be8801c0800233076020800c080bd5f000a688048028458000e0805a17002f5480dc08000710606cc817c09615e700002c809c529ccc012c317f7401aa08003370157488120080990d0009b88298080204d0051d880140800761582dd0800a,
  0x15ee44000c0887e8700003c800c093b7c001e0c3d08002a0357fc00180809e33000714802a08181430022b0803c0802c690007088036080c9af003a14801201f4e8000608038cf0006fc802c374d7c001c0801f0110d75480200800335da5c84802808009eb0e4b94801e08018d11607a0805c0807969002ba8802e0818abb000b7c80020813705000a888066093df4032a0801aff000c3880f6080075753bb8c834c080050315b67c811c08001374b6704817e0942f00008090694b00002080400809bcb0071a0801e0808c5d001b3c800208052db032620800a0801feb0c2c948024104d8400440542e4002208004c73acf98806c080006b1ed3e080200800071024aa0802a080fb2f00352c803a39fe28002a060474001a0ec950000a080201b002094805008002e71f65bc80160847b07000210813e047694009e084728100023881500800b89007e58849010d7a8001a0d43fc000a080044f00b430802c,
  0x800f0d0f8fa08158039d70007e03ef2c009c44ca2c0006080082703a390802a1aaa3c02e025cb0c04100801c3d03ad14801601b21000180803259033a2080740804be3002af8803402f5b00032080263b000e8c8010094320900000c802408024f70468b4803008050ef0356f48032043dc00034af2f48001a100002960c1c4800a0800089811f50802c0802b6f0006e8808808013371e29b881f2096575500000c8018080163301d2bc8026080357b008e58805a1b7b6400180801cf30f4dec80360808fb3002ea880160804ad5014eec807808000a708001af19001500f00802ea30044ac80480801e4f0543fc800808000891b2e0c800c0804717008d5c803a08043f90008708014099458007608007559c8f34803c084c98d0000fc814c5d9d64036005e4b4000a1a458800260800edb26849c803c0801b3b0040b4803a085b0cd0001e080807541e001e00970a0026408081b3002dc8818623f834001c,
  0xaf5ec00a20800815001dd8805208003f58f27048006023f58002a1d45ac000e080f865000608809c02d5f000400800869006c3080360839bd70005f4800208005092a7e208016080080f0c9e04802a0800301a381208068081199b0013f080160828ced000294806804619c006408022b700c87c8018080694900f00c8006080503f0007b0803601f9a4001a081ce5900013081200852cc3000250817e08089db00d5e480e603525800040804b0b0257a080380802849015530803c0804f910004e880769afbcc00481ef9fc00180800b03007a64816e2432d0002408026b3000d9881f408051e3003980801c0801dd70030a8814a65f01c00060804c1b03589880e6244c340054080152b08ae8c8004080049d0e5c74805008003292df9d4804604aa000044080003bb5da38806c081331f0003a080407b0420001a04912c002e08c72cb000090808a0800e8700f3cc80800800fa3003fac804803e0a400a6,
  0x3a9ac40020c335ec004608000610a88a080500830cc500008080e2080002b05d62480fe08015bb067c4080220800c9100165c80725801b80006080783d001d7c801a08008c300a328804008de293000018807806604800200800265010298805a094ee77000014802a022ee0002a0876b3b00007c8012080b54b0004788012083a19900035c8040080018d03da4c80145711fc00060809505002d5080183270a001b41650a8030c08005fb3d6620805003890000220801d6902573480360800455007d70802c080021d00722880100803a790361988002082e28b0003ac805e08001336e6148801a1514a4003c0803e1d020fbc803043e14c00d80822d7700089c807e080118305a460800ccd27b801c808060bb0024588130b0d378000c396cc0001e03a77c000e0801a51007b288042052a24002e8298a8003c08013913257d080725c340c008c0b828c024cbde16403a8,
  0x52590003e0370f40004032acc0066080273705406081520afa6c00ac08005b308d2ac81b20800a7f030b8080d219f19c000a21940801f2023754038a0899c53000030800e2bbd04003c0802c6909f64c80121000035aa3908801808006fd00279880fa080040f00845480388936cc001208bca000280843ed30001508042080280700222c800e01f49000100f03f001020803e2f00077480020800dd50011788006080048b049034803608004a305bed0804208001513b6dac800a83ec0800c0583368006008002e7029868816201a3ac00de0816efd000a08801e0540fc002608006530039108006201bb400780800f430b3fe4803c51f434004808278b9000514803608005f300ce808012059fcc001e08008f904a66080d808101ab000430802a08020fb00fba4804882d4ec000c65ad04001208001af0272b0803c02b47800e808000650290e8840e,
  0x804d4103b9d481a408000f1080010704b35d017409ce24003a082571b000618803c0807bb300294080b608001f701b3c480c0080147502ea74803c0800f5b038bc4802204fc38000c08000719bdc00802c01d788006c9a2f5000940800d1f014a7880d2080007f0daa8481b2c69aa0000601983400720806c77000850810e0800dff0077b480643b454c006208075b900140880a6a9b504002a0802e970017e8803606bc7c00080bff199000004801e9b4a300028690060003c08002a500b088807e4eca2c0128a841ec00c6052450040e080228701bc4c80ca0829bcd000120810e6968f4004808bb2430000248006080042d131d48801e08268d30000b4806e352c3000ea09a3f400d0343d7c00b0030e14003c080ac8b005e94802a0f34300046046cbc0018102744003c15ab240032449338006401ac10001201ca04001e,
  0x8009e3d59a748060080c1370052bc8014080018d11158480c6082757d000ac0803c028c480070080002b1d78888002080ce2f00074c803a098850010e08000950574a48278082126b00009480164fe2e800b0080011b1b61d8806c080368f00080081ba08000c708000d3017dcd00540802bbd009aa481a060bf6c008a0648d0005a28b18400462a02d00096033a8c001a15d3700054022f4800044a9c40007a0802d61015ee4803611b5e0002a0a594c00160800685136ce0804208280990000fc80c0032dfc001425f634000c08000c708000e919fafd003a1d08f8004e0821ed700072c8042075078010808003a117fa188450080024114a2888026080490d013a24803a080002908000b50a1119004208006b905004c8056189638003008010fd014a088010080e4a90070c8800e0a2214006008004e10090d4800607f580001c0800067080006dae8209008408002ef0099c080265d20ec000c,
  0x8008ef0034e8800408003d700e5e0800c08000e51d5d5880440802beb08f240801022f9e0000e1180fc01cc0803d9100aa7c80380646e40058080c4eb006a8c80203489940012abe9f800ba083258d00028480b41ed3e40136080365900e9a0839008000d308000e901fe0101b00c3ba000140aa4bf5000008801c08000b308000fb4806c1000818a610000a083d54300006c80020248d800280800cf117266880a408007e1016b8080120633f400c60804ded027bf0807c10c008001808002ef080039701c669007a14524400160949eff00001880d213c794004e196068005008002590800283042ec90012080075500befc804208005fb02fb008346038a3c02d209be5af00001080420800bb90632a480a80815c13000f44807008019450102fc805008051a7002a44805208339f10003788078ac5f180030080024b0082c8801e080116f0189fc8048055fd4001a4782e8000c0cfdf000300819e770000b0802e,
  0x1802cc009a256a5801e008000fb017bf8802c08003f50800611005a8100b40873b2b000038801e080123100267480640d9254003296731000160800a75107bec80260731d8001e2daea4001e0810da70016408088080c92f0002708060080763f0013b080a40800cc703642881f21a52c400c601c318009a0800119080015b01d76d01260c92b8014c08003b9003f208028080006704cb30802c08001b70299d88024080058102b250801c09801b5000018802a093937f00003c809e080045d0191d8802808005090042d8800208003df02e1bc8046080009703dba8801e0802029000dd4808c080006d02e054801c06ebec05ea2cdae8001603317400440801fa50274e4806a11f220000c08230e9000bb88008078a88003c03cd0000428da01c00f02f6d5c00d80817e970001048022a69b48007e080093507128c807a0800ae500ff688058081855f000528807208171e500053480d8081c8350007bc8086,
  0x80571f029a6c802a0801bd904c7e880480801aab08b8188354080046300c78080262529f4001225ee50001c0809bbd0004988090074c8800bc080044f00e9c08096092da2d0000148228082ad5700046c800c08006f709a9c4803a56d1f8001a0857ac7000304801803c274000a0804f2d00b1c08038534f70002801e300001a14782c014808858bf00002480420800a9900184880200801e0b01e9388102086685d0000bc804634ed0800ce02b84400280800be11ec234801e189540002408000c701588880500886a800c60800e1d0047b480cc0800df3001abc802e119c580048080006d080029310beb9001205b8b4007a086c71500005080b80231c0019a081c5e900064481e43c4464000e29e3d800161ee064000e9b07e00016043fbc006c08062fb01f2cc800257f14800a0712cf80072349fec0054056b8c00140844527000494800c,
  0x80f5510002288140075178015a082cbc0180080046951c7d48008490ccc002808343430001bc8002080036d06cdf0803c0800265080029500f4e9001808007cd002908801008020ef0026b8802c080061708cbf08042082ef87000434804e4dc7b00006024d1c00060198b8004208000b3080011526bfc500040804bbb0007ec804ec41370001e2123040048c1878c010e021558009003a4b802a80801a35002b7881ea0800e2100356481be080178d085bb880cc443690000a0800359006e1c80180356ac0020080322900584c825e5b0810001e080134f00431c80406259ec00080803a4b0040dc805208006a3010980801e4350240012081610b000420806e453cf4001c080211309df44800c0800269033bdc805a080012504d340805a7dcc640056043a60002808007e10a287080ae0736ec003e08266b30000f8804e027644000a080431f002958807408003370d7420800a,
  0x2fefc02940801f49000c2c813e0819f250000e0822808009fd27ad9080060b0504001c08026b3005a84800608004a300ffc0801a024a7c001616fc200006080170f002214801e080143b002b38802c0bdf400030082328d0006e08058080028304053080c01f30b0003607a3ac00ba047c7000202ec990006c02dde8007c080082908c7c08044080025700d528818407521004080800949013fe080b0080013d01fc40801015726002300bd2c000e454dd08002a8fadb4000476c1ac0090032c04005c040f3c0022083898f00018080fc117588000208160c900101c803c01c7840034080266500069c801408153c001808024bb0b4c3480425242880030080091d883d388024080154900d3a080220800fb50018fc804450f08c003001bb740052080da15000ff081b00812d0015c0801c2b0009d8833208001e705066c80a6,
  0x1621a400ea080005908000830b6e21035a0800463054024806e1a7f70000a4355940134052fc400487ee8ac00a208047990068c080168d501c001808007dbc43404802c01f894001208008e102a4b8802a0889b5d00005c801008002f9178c8c8072080245f0243f0800808008599d3a0080580862ef90000308014059d980118080b9150013f8800208f5fc0022080d7bd0007508008080e2570003a0802e02a204002008003fd0157ac80660a2cba7000008801008001370102d8815e47a8e4013603e430003e4cd52403c4a97c0400b0105acc008e1e1470005008079ff002ff08034019d280044080857b0003e0800c6c614800240800a6f891980803a0801b4f008bbc80602d0774006836e414004008047ed00e78480e46bea7c008c03b18c00f418555c00120213f00050090350004c08000ad0246788078081cce50001988272,
  0x80194918b144801e05f2b80028080045d05d70880920801da714120c802a06fd3000840800b03005068804e01ea4c001c0c4cd400b40598bc053a083339b0003d88018939c780014080568d0027a080060800527027154800603bcf80012080006d080024b057005002a3848300046082f4430000fc801e28cfc80024029b80001e080161306b97c80540802527005904804a1270e8003c080ddcb0001d0802e08007b5004a1c80e6080183b008f6882e230cfec017a080072702837080040839421000048802402f760002a08070ed00521480500800ab503421c8016080022d959040813406c21800a8080187117e558801c08016d32be1b0806e88d42c001608009ad002238801808003f5003ee880c81b44d8001808139b50006e8808e0802a1d002ae48048084ec1f00006c8012080955d00c0a8800e5ad54c000608005c90258a080460800c610f1eb480360501a8031a0800e57007d5480a0,
  0x14001800b40813d15002ab083b844fdc00018082fef10003f08020080008b0770b0808e0800d0345e964800633a78800020802c9f0585ac8036696ad8001c0806b7500e400801a054be4004008001df18eb44807a1d2328001203328c008808044d70043ec80360801a3f0062b8800c3c04e00012259adc00140800e2106c4c481ae269088001a08072cd00040c80f014695401f89dc154029e304098018e08010030104b4803c0804db301b4cc80160808249001a888002169fac00240800805017584803454096c00080800293009ca480a009eebc005004b9ec0052066bd00060080015d123690804a0800a1f33f05c802e08005d109d500802a71e1ac004e6e241001bc40d298003808053810028e880d8d699d8000a0235ec00240802e0300b87480860800abd1c7db0808808000a30d200081bc0806e950022f8802c08001c100cd10807e,
  0x80138126064c80e6080e70d000640813622d90401d024342400040819f850005ac80a40bea3bf000004824a27cb100192149de4002c05d1f4000a287ac0000e01fe2c00240811f8d000dc48076081dacb0000908020ba0a10000a444cb400081436140006038080001030f1200006048abc00b60800cf1003698813cc40f5000ec0801e950ffbf88024047f90001c863e98003e080877100a2bc80040801eef00159c801a08000713314e080ae0bc58ab00000481e00829bdb00095c843c080803f000624800c50274c001e08007573c8b38800c080026b0335a0803008002dd297c008026a557a4001e080576d001fd88036049d6c001208000b50fa3e8800408016ed003960807e082c5fd0000b480840809d9f0039248390087e869000024800e08183a100202080603f46a00004077f28001416a330000c0813847000398801e4f5d9400a2,
  0x80011b086ca0802a101e8c0014c9e2ac003c95664400287d2c5c017c08007c3073114806c08003a101eca480b468b4bc001c0802ccf006c8480aa226bb80036080108500113c80780800e9b27c38c80c4080148d0339b480c209c5f000588569800182080094d712a0c81189ca3d4012c1db6d400360802b13002298801a0801c8b00ffec802e08079b7003b58800608586a300012c80140e719400546804ec02800805e570017f4810e083f79900030080f0081b1b70020a08012080051b074334804e080006b08001e7090ba10002111314004e08000b33b704080e408019b103d268801808082f1002e28804c08043e7000510802a080187d002b5c804e0fda4000740800907d35b48804008030b90006d8802c36f2800060cfb3c000d824749000180800293010ca08036080bd6b00115480300f80d400784f92dc0030080c9190079648024a2995c007e08000c7080022d04448100fa,
  0x804eb30014f080b80803dc1001f80809645d44c054e021ec80042080061700f01c807008cf64007a04fbe0003a71406c024e667d30001c15e628004a08005810186f4800a08a633f00003080260a4b3c0036034678004c080010100f1e0801408024cb0a8ae8804e080c42d0001948046080012501bb10802acb370c000c0800971004b5480320801f850010008012080014b02eacc8004b937fc0030030504004e91db38003c080166f002b20803c080184d0044e880ea0800ae51f7064820c0800d010073c481bc080009d080038b0b59e501d208032cb006c6080ec0c09f8006c628010033008009e3017fb08006040ab40004080045d067d64802a08013af03e508805408015370f1140801886a5700050277b1000160448a4002c080242902a944808208005b31f10288024080026503dc2080260802a4f004abc804008000130c395480020800f1701cab0802e090983700003c802a,
  0x1b475c0364a75b2400b00800e5d0e77dc81120802501000a80807a353324003c08afb6500008c80340bca24003239e788001c0199b0002a091383d000024803202be3800b4175e10007e0800241031b1c8022439c50000c01b1c80054082957f0003f0800e08000e315ddec8048082e9c100011c801007ce8400ae095b1ad00001880240bbf8000b60f3c1c001e080224b0083d8803008002cf43de88809408010c15636d08086031b7c00660801319063f2880942514f002be0800649048d2c82e40e965402380f8364001408017f503bb4c801e08009a343f258801008237c50003d8802c0c11c00046028b3c00ec0afcb40010d86dd400361a72d0000208002c504ee6c800a174a08000e08011a1002194800416497c001e080018505dfa8803e09ce59300001480c6080230303c2f0811a088d9c00520802a5f01c6c88044,
  0x8d6b7c0068030454001608002410078f080022e85e4008e01d49000180800301ad9640802c08003474744b880f6092834017402420c00040c12e40042080202d0009d8800e08015171da25c80220800c0b00238880420806d61002004804e0805b670002e880080816165000938800a080007f1e3ad480205da1cc000c8f047400280217d4006008009eb003264808a09e118008403d0e0019e0801499034cd4815235e700035808044a50003f0805a1ee5bc00a208006a35f6658808085d6d8001e0800a2162800c80061631b0001c080e917004488810e0803f910126fc8002080043f00f81880186645e800ae08058c1002f3c80fc08011a7075964800602b1d8002208002e31c5b7c802c48dd1400400800ad9110e448012080085900acf881e808018f5070498801e17405c00041c277400140823a6500007480ac08279cb0002dc825e13567800e6,
  0xc775cc008a080099b00866880240800ddb037e80801e0805c51000fa4805a206510003003245000be080217d000f848014080021d00901c8048080235304a29c80d8311a8c005a1aa2480052080102102f3c480300800b2d0065f48054081076900255c807410000110800059385005415408004cd0516e4853609f9b00082080016105d6cc801837518c0014080cbb9007b9480180801843001774804e08005b300377880b208323f90001bc802a320eb000969e8914008a08032ed07d97080140a23219000008802408020771515e0802808484690000908006086677500003c800208000a308000a7194201004c0804ec1007728800219a30c00de08619a50001d8807008000d30d7a4881e80a0a6800060800239045b5c805e0800b890025b0802a0801837031a7c8038492dac001c08005a7872e4480745162b4009608025cd0f1ee080580828fc1000b10839e95bf0403180804d290003ac804008001b708002dd01d72500060800b930469388036,
  0x34ab8003c086f7001ce08004fd0049bc806208016db002bf080120805a1301471c80120808eab0005088010020b68001e08031090917ac8036080010d05022080026e0564007006fb34002a071b980024320fa0008c01aa6800b80800d210874f880306fd9c8003c080001f080003507f5c105c4039c48000c080017f216060801808560a500003080140801867092648803608000292dfe8c8034080044f022164802a08029d50028e0802008003b30206e0801c08001cf08003370370090026080089b1e14b4803004966c00160804c8d005cd0803209f22c0054371cec001e33ce7800241c0fc0009008946bb000020809a08090310060fc816e080036d012e108134080368b000bf8809438658003ae080020905271c80840c444c000810721c000a01bee8001e08035b707d43c800208019b503f05880240800ed5004ab0802a082f63500004c8012080154900b1f880f004d918001e,
  0x800551033b18804208070330007ac81000800cb901674c81260802a13024618806208aa4d100001c813807b5ec02b09ec9ac00c808005cb01c0b481060809053001b48806c080109101e4e0802607ad64001c08260d5000b4c803808001c103002c804c01b33c001e01bcd8003c7f06200002080013324f32c80a8180754001c129f0c00321b2590001664c38c002c2a89a400422de21800720809cbb000b0c801208003b903fe2080e20802a7305c9c48096094b66f00003081140fd03800e408023e3053a008080080338300050081cc080035504ea9880c0b44ae80044099ca0003012ef00000c26310800fa0800419558354809e08000e301a55880402197c80032080a9a300073c81c812275c0186080dc0d0002188048095fc790000288012391f24005208019fd00aaa080140806e75001478801627644400de080654d000f3080080805e730187c080dc,
  0xe9388006e0805029013874809008018550aaf5c809a0800bcf00814880d40800f5b2f6f90809608000e502159c808a08054c5001b70802e0696e4012608000c10305b8801208000a318d92c80180800e170cfaec804a037a200244080014b022a28802015d1c800340800d79011c7080080800c2f66076080700800167055ec0801401eff8001660a1f400420806ca90009d8801e08011a12b5ffc808c621934025c01d15400f80824c0500119c80a62461e0001e080013d08002bd014875002c08001f30fd604802408004fd080079f00358d00fc25457c00a801d23401ce081c73b000820803408002f501c1b8803203545c0012080fc730048d0800a080060d20934c804408137c500050c816c2afe34001e080010111e7408012a031c4002a082112b0004f8802a0be1c400180288b4001e080201b004758802408012bf013bc0805612b81c005208084f700063080c808001fd00e62080700516000284,
  0x801e1706fc24804ecac2d8003c080425b0018c080b00808819000f2080781cc610000a387b7c0018080480b0078248110080016116ea3c8204570ecc016c274ca4001208dd53d000018802a7fae4400c6080108706cc4882420800e5904f9fc8066080023b080029301e879002a08124450002148010723ef40044080075507a26c802a08038b700057880360a33ac0076080006b080028702a2d1000c080009703a968805005e418008a15e324006a127a10000c08000c10800337016d2900184702080060041898001e0801147001b6c805a52ff08009603744c006e08000fb080021d011d510318b5f4e00132080035b080040f0078ed008e0bf5e000086a6810002236dfa40044080e875002ecc80220345c000740813f87001298800c078c400010132f600098082736d0007d08028080008b0259e0802c08005bf00e788805810b1f800120800191080029501098d00360800c4100481883c0,
  0x68828c002a132898003c08003a924d8e080300fa100005808010a3155a9080960804b250068c481560858be30000d8800c08064f7018c60809e080d94f00087480dc080003508002390e46550056080025700f7408282082c8e700008c81fe1994c000fa0800f59001c5c8054087ef3d00002480800801d410069ec80120801597012200802a08078dd010d44804e080565d0144108112037f5c006208001e708e49880280810ec1000a08800607ad840042a8f3480062082b021000194803ac90db000a808000830429c0802c0811bc30005f8811ad480e400100205bc002a08044450033c0804e0800a39915b0480480805fcf00978c806e0dfb68024003c50803ae095622100001480122896a8016208012531abb4480580807b71005e74800c5ad8b400120802719000708806e2b45e4005a0809bcb002fa880160a5b3b900000c800c08a61f9000024800e0809e5100d8988052119e14003c1b54540054,
  0x7cb9c000c0800d850175bc80260d48d80076080098f0078b4803c08d504003e4afae8001c0809ff5009f6080440589e80022081bec3000a5c802615966800040795000024080032b00bce8801e0801fe7017214802001cd9c030a0acd280198080017b983bf8803c080025f01f08080600b76c000b403bb08000e15655400a003fe6400d8058b8401d408035d5002ab481683ff84c009218c610000a081680d0012b4804a287408002a019c54001e019d080018709bb800243bc800001208001cf08005ab00fe15002a7c50680004080151f30eb80800e09efa40052074c40000e080134500c0ac8078080005908001370cb84d015008018d1000df483b2080463d00bc70805c08051cb000e9880a64eb19c018c080df69000a2c803808005110c01fc801e080076d00e8a88028ad5ae80036042c6c005a0808f3f0010388026,
  0x619cc00280293c400860814bb70028108024098378001603c5c4006219d8b800540811c1d0015d08004025188002c03ea700012080884300706c808e4fb1500056081fccd00007c804608091130002b8805a08056e700a8b485b80800095024fe4810e08012df0020e880ba082aa51000054802c08022850009ac808a08008dd03a4f8803018f928000a7a352c000c080013d00ede4802001cef400b4080210d09820c800c058ea4000a11248800783f7e48003204189c0036080077300d808802a08008f90711c480120800443236ba0800c080132700c7d8804e40b6bc00520eb9380044848380004032a90000480800185080049d01fad104e23733b400120802047068d6880520297e400920312400252080ecbf000e84803c02a6bc003019ab1c002846da24006638bb7800060506f400a2461bc8001e,
  0x802ccb0021e8826a02057c00f60962d8001c01cce000240801fe1000a0880f00231d8005a1decec000c080063d32445c80183b3acc002604f850002808009710056a08002d24b04002e080002b124f8080363bfc340026080154119f9588064080009d062d00804e080112d0b64548030084c0c000c0800125080031303d375002a080014b8d32e880121ff824001e1d2158004e080039700e4b4807405ec3c007208000c756f6f08070475d10000c080d405001128806c080001d1c4d00805a0800c2f01efb4809e08000e90eb7f0808808000c1080013d087c01002608696c000a3d45e0000c042f78001808002952aa03880c233140c058007236c00840cfd2c00320809e9500f548802e2d225c005408009ef00213c804294c260001a085228f00028c8030080040f01f024806408000530361bc80421776000020080503f00a3c080340800ce50a01588116,
  0x253c8000c080f1fd004ad0802a0802f4b02447480aa0801241000ec8806c080026508004eb013751003c28986800584624680050080067f03f7788012d36fac00040801dc506d44c8002541d7800940d3410000818fc40005412f488001e080089f008a2c80585b2fb4015608005a714b800802c0202480054021b00005a1580d40028080375d0009b4808a08013ed370b1880984e9ef8044a433c6c024c080058f01bee4803408125cb00012c807a531590001e08002e3011f8c807e08002a16365388010624b28006c08004a333c900803c1ea878003c0801393004b90806636714c00ea08000bf0345f0803e080121d00224c80ae089e19b000068803008020ff014a58802455d6f0000a080326b024714802a0801a69080958806c08083e9004d10803c08004ff005b38803c096840002a080076d3521f4801e08000e90863d08084080501b012708830808503bf0001d880c0,
  0x2abf0001c08023ef00fac881ee080690b0151dc84420800647009a08811626ba5c00120800c6d187a18800c0800c77003ad0803c0329780028080038f080052f0040f90056080fca700029c80481070fc000a08443e3000348801201ead4000c05d4bc0008080790100229480240800a9f11faa48010080402b001644806608011f501cc6881140d88d00014088b74100006881b0080016f1b6b38830c080008303d4f083d807246000960a8b6c00d008046f9005034800c0ee4c4000e08bed9900002080480801b91001450801c0800655004908801e0800977035d9c8006a7f370000808080ad0014c0800a080753b000d8c801a08047c300096880280800209699a98802a14eac400020800757020830805ace8d0c000a08a7d79000048806e0aff6c002e091866f000030800c08c0605000078801e080020b066594801808b0aa700005480363ccf60016a7f563400169f612004620899a3f000024838a,
  0x241d00078080b9d10024408040085088b0000c0808a0f852c00aa0b4f10900000882460800371080065b009afd00d808000ad01cc3c8046080008b08002bd039211000c02a0d800245a0930000623cf340038080023901e35c8034b84a240026072100002212d4c40036080637d0052b080982d8020002808472a30000f080c6080017f037af4804a08008dd9af610806c31bb68002a0a093c042034b8140336080008b184c28808208006c5002cc4803e081f080046080016f01e81c806c08000c503d4dc80780800185009f24803e0a12d230000088066ac62d4002426be34002208000a708000f1016fb100548ed3b80038080226700155880180800af1002d9880247087a000460803e0500b6c48014910b1c0028110cdc00143c989c001cd7b8cc006608009a9046cb08014048088000415b64000b60800eb91174ac8046027588011a0385740212,
  0x81f7ab000070807c080570b02494880c20598ac04722773b00018080009502b6e0802c080fe2f004ac8801607560c00120802ff90385f8802c08027ef0680e08010047340006008199e50001808024024f180020080e5cf001898800a55e8340042080259d00d320818208017bf0010dc802208164ed000a68800e080a2a90004f4801e080b82d00034080106a85a000205f8a20001608001afa1cff480080800c6100d4448030080ca0900025c80d208002ab517e20815a0f4644013a080015d08f9d8803c080476f025b80803c080079f00272880185e1cc800dc8c81a000243e5c98002a0256d4012c080406d00cf6c802a0805597003a08807e1678a402665754d001ba48caa400a804461c00140801c4b029f0c801e080da9f000e188012080031d0393148030087de4300002c80240dae0c00042b1bd4003601ca2800560800cfb1b4f2480546b58940012,
  0x800d55005eec804e2304a8000208000df02d8fc80123604400064c471780036081a1c500060c800c0836dbb000624803808005cf19b7ac8082080064710b300804e082fc6b00005480140403b4004c09f679300000c801e080098f1a38c88026b23334012a08001df4dc9e880c2029df4001208e569d00002080e2080044907863c82b82d629400e612f620001c0806d31005b0880500809589000808801c0b46900050084a68d000050805a08531b900035c8018080b983000364810c05729403e40ee83c006808009c740a9e48016900a5000320803f370025dc801c08006a1002a3c803808062db001b8c8048080260b016ef4806c1f2e3c00640800a610063e4803607525800120328d4002a0797d0001e080055763561c808c08028bd003394800c0800bf5002f24804c080136902e464804a080046900bfc8802408065ad006d10801c080097100a7b880180bf958006e07951c02be,
  0x80e3c900022880360877323000054803c038b2c00a2080004f34cfb0806260eb3401a80800ffb00c08480a2080004320155883c67d832c004a08004c16c5b7880a0022ba80018081d93f0000d88036126c24003e08000530846e08040709e60006e0803f0b00e174801e080a0b70002d8801e2b079c005408450e30000ac80460f7a88001e08418c0026080002f0800239112ab1007608016db00cd44800c080150b03780c80d46a1c2c0096180748005227774c015e080031d09a658801e0802ba900f0ac80120805d95000d28808444fb30002209b07c001e0d2db0000e331a240426510e08016c080030102295081280f5ba0000a080027700c41480380804393001b9480160800b1b1deef0807408003fb0916d880460800c0b04647c807a054f38007604ad0c00ea20ecf80020080035f01ccb88010080026502b0988030081ba5100028880861f56d4001c,
  0x800bcf07684c80e20a6860000c0800175030b58801e080a349000d74803006ec1c005a03b17802c4039ed0000e080576d00377c828098b11c026a1c0d40002a6c578400440809bc000a08000351844d08014062048007805ae3800040807e470015f0804a0827427000f2c80ba10cb58007e20ea2c001808018d7003de4802408000610cf1848004025e84001a0800f0b0fa118802808000b31378388018080c623000948810a18def4005e080059f00622880420767dc00d403949c008401d144051a080591b01f2c081160c99ec002a0800cfb0206c080ca13008c001a455488008820c3e8006e9cf76c006a164748000e27da7400541ab084014a0816cbb0017e0800402ec08001e08003e5071ea4800c080026901545c80620527c0006607aa5c00f603707800220f51b40096,
  0x18cbdc00c60801a2f01f95080620838b4002808004a3d140e4809808091c90029cc80460800c0b041dc080323cddcc003a01af88001a020824035209d6b0001a03fd54000c08003c700b26c801667ec7800066c242400e40998ac015e01dca8003408000590e2c20804801b75000060817263002a3c800e080328d0005a88010081c7450000d8804a086aebb00002c8148080020996416480e0081864300014c805e0f9078000c0831b890000f0801808027e3006f608024080003b080005319921900201e23d8001e080a5d900dbac80280ab1fc300000c800819ec7c003c0f1d74050a0800175080023b00a1910192082532b000e8c8028081be7b0001bc801a04bb78018a0493d40012080041b0629d0800845c940004c09c0123000018801209ad7c000c0800aa90056ac801408279f500031c802e08037d50009d880500800ffb005528804e0816f1b00232c800c09231910000148018,
  0x2f09400da044b48000608004eb0a7b6480220801cb5059118800c3aabb0000c08020fb0a762880420843aff00018c801405f02c000c080026b08cec4807c0803e630018b480b4036b7c001808007e1102ef480180a4535900000c802a16b9c003500802ddf0009e08118080883d000b1080ba028bfc0074080018508004fd01c12d000a08000c708003a905fd01000e08d849f00001c80720802c0f00940080120800d8b0a00b480300829411000c7c804808000a706c0ac801c03df44006608114c1001ba881ec9908700030342e70013a03fe14000608eb69d00005080f0080152b007030802808000470bc700802608163d90001b48024080033500b5ac8036494000002243e00c01a005e624016808402a300010c80044a30dc001208007b559f8808014080432700179880660801e950029e48142080014b08d22880ec080f0a9002710812a0a15440056080da590020f082d0825c7000100878a1b0000f0802a,
  0xd894d40042080002908000f16a6c3900de084e8ab000354807e0801a891afb5080200800d01032d70801e08007c3019064807208000c7080026504fe110012081fac9001754802e080035b06e01080b6082d1f70003d48130080421901497c80800801ebb0198dc83580837ce100044480140801f750d162c8004035a3c00328a1d60001c080124701f7e8808402a5a000562b46540022084ca41000030802ab17134004e0800dcd056e8080020800a2100b6fc80d2ccbc4800d608015cd002f7c80920dd00800ae04fd3c0426080085d64b5e0800a9ad81400300654540018080090705f28c801413d67400760a9c6800784fa17800321fdb3c00220b235000320801a7b05e8ac802e080280d08c55080b408029d70037c880366ae87c007e04c68000120805e2d000edc800205e80800340808dc5005010805a084aeb7000114809208010690020c8802402b0f00006080056508008dd00303502bc,
  0x8013f91251e08358080001d080092f079d1100a462f6c8021a093f240008cb1934004e42bc18007c080006d091a108038080026b08002f9020921000408103630002888012ad541c00185fc0ac000e2cd5380016049b9c002602f570004202c10400400804c8d00a1c48018080017f86db4c809208027c10026c8806419b870000e138fdc004e125138003008048130003c8800a0865c470000fc806e0806779013138803c87b33000160800115080016101629d00b637a278004217b33c000c080b27b00346c802a0839ba1000238808808043f10150a8801ec1245c01ee3b26a00052039ccc002c06add40016082db53000348806e0e7d2401c07c92e40234080059902bf14801a0813507000e0080706d41600020610ea0003a1d2284006802bec40030080b7d10083bc806c08003d75038cc806608095b90020688186080da5d0009348160,
  0x6575ac0078080041b0e69c480e408de4210000248104450a6c027c08039830004cc806a08455800e695c02c0052080696b014058800c0800f17275580801a239efc00d00844cf90001bc807a08adb4900002880be0800239080023b0084e5001e337200000e08000f1045b24804e207fe800420ed6a40024602fb4003c04fa440088080dd9b0032dc80620801bd9008ab0809a088c5450000548002033a28012a074fdc05240800f43002ee4801608008efc014d08012092886d00000c806008005cf01beac804e05577000ba08014cb00bea481da0802861034ea88032090974002e0332b8009c39ed90001404cf28009c08050b7001a908022080aee90008c4803c27ecac000808041f90273ac80060d7be80040080115f0019088080023ca8005a836bfc007c0b6c04004a08019990031e880241e2a5000d003063000565b21940132,
  0xcea3c0014080468d001094808208078e5005490804208085a90004a4807240a2980024af278000f60800c950d0bb48194081b9170006948034080033d01bc9c807a08004550071b080580801795002760800c2724d80060088ccab0000488018080de7d000eb8802a061d34003624211800782a5388017408001a324414081e00807897000f0081ac080ba0d001898801008000712433d8807808003710140e8806e84d63c004e08000b308000ef6e35a100660881fa7000044801e26f48800401000053154878806e0fec8c0048080625f000c44821c080059f002e7c812c6183ac01ce08032e9008000804c331158000c08000a3018e70800e080240b057f7c801e1c5b480036080bf390023d4800402a2f40020c2bc040064048bc40014080131901b50c80040805b3d000f0c80181f0e0c003c3e80a4015c08004eb095cf48030091434005a0479b800924efac40010,
  0x4aecec002a0cf3a8001a2174ec0004081831f00024c808008009e301fe4480b2080049d17f2c8800225f8ec03400ff93c00120800b3f6021f08020084a60b000070804208024f700715c80043a6464004204998000188e1370001a611c3c001e154be000160829d400620802a6d08a7f08022c97a7c00180b805c005008029f300140c80160802f8300a9b080302e62f0003e080a26b001f7c800a08070c7004ec080a40ae691500000881fc880c80010e0801369001f74801401fbec002e080002b1141e0c00e9067c4001c08d9b4003c08028970241bc808c080092501778c806c050e3c051608001010800191035a9900b408065390090108052080028103dd7c8042080160f0598688066080434f00a71c800e109e80002202058c000e6f8320000c2b95c8004c0f483000c2080ed8b0004dc80d00800167080070900ba850020080aca90080548058,
  0x86cc650000a0804608002330083f480360800a9700280880360802cdb00a98c80062ffb50002608045050025f4801e08032a701f468805208002f508002f9004f1500060809b6f000ac880cc08003ad32c9a0819a081c2790000ac841a149cd80006080236300e614802a3eb838003a755904003e0800125011ab880640800035203e20800808012c100ea10803a022c5c004a03123803308a17d80046080115901e6248024030e04006c0801777061c2c80300800755112d94801208002ab0800599010d590006080f77300033c801a01d308001c7866c00096059a54001e08003b300a2d8800c0819b350012c0802015c08000760802da100c8648032080f653000af0807615359400420801d4b00a44080420aa6f4000c08000b5064a7c80660801d8900ea48802c08005d5004700802808794ad00015080980802ecd008980804008000a33ef10080261dc854008a08001a50901a081d4080399b000b7881ba08005c9088e3c800c,
  0x801c4500abf48076040860000e080007f080051b0387ed010e094465b0000388088cc9b280018080388f02c328802608000a31f09dc800c8c2a54001010dbec003201e2c000040806aa3003d08802649654c003a081d3870001988084081635b002c10802a08005a70d386c801a081e8ff0013488028080023b099858800231c6e400340801b2f00090c805a08260990005b88050082405f0002d8800c06a840008205fd3c00125fdac80066373b0c00620804ded001d9880c00386d801d207a6ac008401acc4008c0800d85061b8c81ce7c6ce802160468f4004c22005c00ce2938a8012008a668004c1386f000240800f59023118801eaeda1c004408028f70105bc800a73f830003cae4338003e2d5dac001808119e700235c801c0800b11001a3480600337ec005601c288025c080244d000f9080780807133000a208020,
  0x68be0000c01d478038c0803509057250800a0800d03041e148026080020b97f4f080180980e0003c08020890048e880541433800034211a88001202787c005c08010a508f62480700803afd0045e48014032d6400660800a670034d8800a7e1d4c00068b3e18002008017950af408800ca9ac500058080187f020c40800c0867a8000e2a98bc003402f1fc00f208385b100004081182e29f000960fcaec03a40801d71025ff480f4219b4c00c8153604001604cc9800fe0c640db00000480ae021920011437cc28006408003fd0c3db0808c0b28c8010087fe8800080801a4d006bd8804636d77c00e63a45f0000a0800a13001aac8018080d5770002ac800608255f500066080060d7004003207bb30000608001f701219c80ac1b6e34017a0800cbb1f28b880200e7d1806420800aa901d7348024,
  0x8001fd038a288066047624001815fc74002e080031d21948081081831b00020081f6070005f08036080059f00455c804204ed40005817db700086768b7400121086a000725b8f1c003c4866a4004e0b94b800c00801b2f0143788010080007138fa18800208090af00d52c8028080036d00d65c800c455c64004208000bf08003730441d9014a0800107080019106a555021e01c7f8003a0804bbb01557c80bc5ea24c03ba08037f700074880c4488a6000a40203a8000a01bffc005a147ed000260801999002a1c803a0809e810027f08024080072730a698803808022870787a880124cc15400060ffa180028cf7b18001e0588e40024080016108001751893cd00ae023fb800680811fc90000e880ac08007452d0ff08026ba802c00780616f4000a029dc000720800e2700582c813e080008308000b5045ba1041cc240c8001008001610188e88054,
  0x448ce000aa5c0a6400d8080480b00b89480a2634f48001808052c70152c88010222d38000c0807e55001bf0800c080040f00391880905c8968001a23582c006a08002ef06aef080f206725c02ec0f2094000802d73c0064140b14003c4c39a4003860a574000608023b1003098803c080277301135080dc080009508001af02b3690200256b6800e40800a630021708046087564006608b61590000a8805a52de5c00b008006bb02e65480060801609001f78800402c49000740806f1100909880040bd180005408026dd00823880321cf9f4004810b58c00760805d6d0094688288080417b000e88819808018b90095e8800608257a7000c9c806e2397100060080022d01531080280800e870021c083c8117eb0007c025458001415a930007009a3b0004208001b7018b648030682794009808000670916cc807822c39c002a,
  0x80010d00d9f480460812b7b00019881740800f43029e5084560807a2700021c80c008005cf002c34805051e2f400600d1e94000a08071ad0066f08024039c7800084da7e8005a07ca6c000a08093f70003f08038080032b00ab80800c080166904af38803a080019908001cf01bded002c294944002826af24002605230000480823c6b00065080100fb970002c4fb0f800a226fbe4000401ad840506082ef430002e080060d39640018c4e9f40030080307d0034c4801608002ab036978801802d2b8003e080085d767ec480365e88c000fa080a0df00293480380801073004a7480de0e19e00006081d06b0002a4828208100c1000230801c080a7ed00af388054080263502bb908014080927d00c4d880783aa7380028035538004e081651f000384803004c1c40032921bf8008208001cd080033d0380ad0006d7ce380012040734005cc4858c02ce,
  0xcb530c000a080023b0753c0801ebc2284003c080e747005934807e080037100fb10806008009a9a40790800c0800ac1306408800c2123a00024080016760e7a8803e030f4c00100800e590650ac803c0ca374002ac9b2b00002083c4df0003dc804e0800971097130813668a984008c083196d000064807209df82d00000881fe08c115f00005c850e08003a10909908018080078b005ca0802a525bdc0060080005353f8a48062080d9eb0003088018206668001c086e83f0001e0807ab1e8fc002a08639550000e88088043f08005408012710011a080069ad97c00020806ebd0098908052080738d018c84800804d61400a80803979013484801e080008904f6f0801c08002ef01072880360fccb4002a0806df7002838803008006b91b64c8806c08001d330a7a0800208043af0309ac80160800eb7000f30810e0800fa7084b4c804212ea3000260998bc0018083059f00007481d808598c30001ec80e0,
  0x8496810002b080360800bdd001e1c80420527800066c0f224002870cefc027e08000c563de8882700806a7b000c988034130fe0006e08312710004fc8060091d3e5000014800a33d0b00014080489b01ec58803019ddf800de08000c508000e91e1325010cae8d84001a05afe000cc0828b530001588016105234004e0801613001c80802408f56830000188134021fb001742194a8001c080014b2201d080063c501c00183ede04000c0855cc001813b66c0024c9f2c40006080061f14e998801801d74800081db8c80052044c7c02664f3d0802be080d42700161c81ec787d9c00ee71653800183f6f7800722db37c00200253dc0004080d7270006b480060802485010b3080120810f07000264801845591c001a02a4a800060831d81000194801008000b3080035f03ee2d000c081c17b0019a4800c0792e4002c,
  0x1f434005014c4640030080864d000d6c80060800b4701cbb8802a0801f390193ac8046080002555b3d8804a0860c9500009480120800b7b0ee720801203631c001e085480002a0b798c0060083d3cd00004c801e078b300016080155f00173480da080783d00cd30800a080ca550003b4815680c7300008d02380001008000b3c924608006080006108001d30b609500262e76180036080010701513c80580800b650197948020080891b000ddc802a4ad398004c14fdc000080461f00018081fca300008081380a4ef0025e081a79700067c8184080024b008e2c80140379cc0016080007f08002830bbe19005009260800b80c7bd801f208000f101d64c809c0800f6b0040a4821608000e5636f60806608003a900a8248024080003547b83c80180567e4002414553c002c124b1400120800de70b22388012080002b080023307e915000a08022bd0f5be080960817dfd00288c8008210c44005a,
  0x8005a72cf6dc800c08002a500f0fc802ab5db980044b44ae0008a846d54001c0800f430012b4807229c3100042142d4c000c10127400b61eebb8007e0800745015b14803c05ee04004c0806b930071648032080064d01a19880b88da9f8011c08062dd000650844a08021c7094174834808009fd01061c8102080201d0d19c8801e0807aa10002fc806092e16c000a080007f88cb7880060800ef900f294803608002b30068a0800653c6f40012ba4c50000c225ee8006808017f31b6008803608009710290d480100c165c000608000bf01e0f08048080010106aaa0801e080624b00d104803e241f4800406f1938002a0a7094002608018070078e880240800a6f0110c080460800de716548c807e0314e8007225f5cc004e2a40f800ec08013d90710e0804608000710a998c80360815bef00085883c00801a8900d06882d00810e2b0023b8806c08002d70ce8b08036,
  0x800e9517c44c80123200d800108bc3f8006e1442fc00120821ae5000148800a2343cc005013ed0c0010b353a4002cc8cd94001c080a691006504802608a4ed3000058801608000d31cabec80121ad3d80138080349d00b478802013d13801a20802e79000f3c83f27b0f700252080038f00a054806cd92314006a3b3a00002c02bbb8001208019db0047cc80460800c11329538806e021fac001602d990002a0802e7f09204c803c41ea34001a08007ed0b7110801c080029508004bd0076c9006e0852d2700007c80044d5af40024080271900582c805408001d300a434802a076290011469b3880066c0738c003201e1a800460812b110014c4808c020ee401060bd5e802e408013bb17f6c080ba08007d300247c82a008011fb001b64806608029f301984080040800871010cc8807e080cb650060b480f004416c00086604c4001c,
  0x93aa07000014801c03588c00ae020b8000d84b63300002080089f001a5480b808009595a1adc807e0802d3b0113a0800c08048a1006b888038038858009a56cf7c00140801159043c7c800a08000b30b482880600805f3300097880240467a0001209bf4c003c082e8cd000054805a259cb0001204bd5c0026080465d007e20800a3aa5ec008c0800fa300210480040822b8900009c803c0845b9f0000cc803e1c47080010080295d01d44880c007e7380012046adc002a223860000204c9cc0022080810500148880de0800bf5001af4801208718ab0000a880c0065b08001e66984c001e0819c0003e080184d08455483340800199151be480020806b890028a88574080082700b6d0808008032b30031708006080017f1492ac804208002bd021ca0801e0800a5717fb24800a08000ef01b7b0801e080e61b001a0480080598dc00a057be8c00e0360634006c,
  0xbe8cd000482b1ec0002801c4d000140837e130000c8801c0eddb00020080082907ba70800a0801b6b007c74808c0800cb500b914809a01a3d000a8080de290008a080380800e590064d0802408015bb00ce488058080c719000198814010a6d800880800f7f00a24880742a9ec0009409e1ca900001880322ce6ac006c080045513b3d480dc08068d1000c6c818e3d7c68047e88986c00560da920003c642c9801663db54c00240a093b300000c804a04c9c0000a2bc4f4002408000e9a33b84800c111bc40026062a800010805c20002608004b12cfb9c80240803991000ea481e608018f500e500801c080005308002331a569900120ae90c0050080018d080041902310500341c5984003008007451181f4800c2780f4000808c1ed7000014803c027d1c004608003471288b080500801c2d028eb082e80800f4d009f2083a20498d4001c080535d000e7c8008,
  0x3ae0000d80802665000c90801208aac930000548060081619b000204801e08000670b2410c01408102290008c881da02ccb4014a38a1400226c3b814001208002cf0de210803037b0f0000608578ab00023480260800dbd7addd88034032250005a0832bb50003e4801e01b0c000240800419004038801e080176326a00c81f402086400ea08001a3014c00807c029e68000c08015f7000a50805c26b9a800acaef12000b40804fb70081a8804e0800e571d010c800808143c90010f4803c822184007839db2c00c6080d1770003b8819c0800d852b1a608062080a7650011cc802a08228290004d880129f2e9401382303d401da0320c000282b6e90004e3f14c4001e081b08b00058880781d13d80044085cda70000a0802808007c9001ef080a850d900001e45d854012808006df139d84801e7b3cf8029424911000f40801e3d00c8b8826c,
  0x800269005cd4809408010b1001a7c80080803bf500c0c4801608001cf0d92d88108086b2670001388266080e90b00144480040800c9116c2848056c132f8001602f97c00500a00640018141064002e414c90002608013bb02014480184e814c006608259df000f08805e0dc524004a07de2802be0800cb900115c803a0800be10d0ab8806e0800ddb3b26f480d0080274d01791c80f00800e21005514804802b2e4000c0978a2f00000c8044080b8bd000854800a08000e5080031305521900020802a4f0d0d8480309a0f94000c08046e500059c804c19d12400500840c0f00035c81ae08008db003c7881ca07216c0286080230300073880264a33240034025d3400503ebb8c000402b524000c08008a500e7cc8096080023303586880440801445003d10821c0802e7f01c4488018080006b1d4f08801608000e303090c80e60a557070000108078080003b08002f9255e8100124bbe1c000614d6500028,
  0x1c1cb00078080a11100b0c0803a1106f400660800e5d00138081a00800a9f00b2c0804803c0b0004c0805beb009048800e08043a5008fe4802408b899f00002c80061bfd18001008003b9004d5880cc05df3000a8d8f2a0007e080673f0029dc8006038d4800aa08098fb00b68c80e208005d13b53808152082b4470002748054081d21900010c82a00802d1f02fffc801c8a912c00060774f0002c1523080064081c49300111081dc020d3800c0080031d02a698805a069ab4025876898c000c080e5930002ec802e1708800038171050000a080036d1f8e7c80300803b8900ddac804ecb34000048080038b0072308042093e64000606e5200054066678004808004a301ab088198025f6800665b15bc00e608049ab007760801875a6100010080006502625080546304f8018e082bf1500010c80463de84001b02cb6200062,
  0xa28e8031207d88c003009a644003e0af21dd0000088010af1dd8002615d91c001064c3440008080a6f700b2e4801201fec80018bd99e8001c0f39c0007a08099ad00073c803608e63f90000208034100004f66c85881b2080ca73007b4480060800313021688809a0800139031044802608257b3000278802a21d48400423c893007de080078d00e28c802408001071c08cc804408c57c002803633c003608001af1b457880204ccc88000a081b551001aac80120800ed5019710801a08001f3007e8c8006,
]

theorem S0 : RSFrame.seg 52065457000000 52065457998136 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510410010104414414500104514104514514515515515554515555554555545555555555555555515555555555155155555555455555545555555555155555555555555555555555515555555555555555555554555155555555555555555555555555555555555555555555555515555545555555555555555555545555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555154555555555555545555155555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065456991808 0x0 D0 7674 = true := by decide +kernel

theorem F : RSFrame.finOK 52065457000000 52065458000000 52065457998136 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510410010104414414500104514104514514515515515554515555554555545555555555555555515555555555155155555555455555545555555555155555555555555555555555515555555555555555555554555155555555555555555555555555555555555555555555555515555545555555555555555555545555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555154555555555555545555155555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065457 * 1000000 ≤ n → n < 52065458 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065457000000 52065456991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065457 <= b) (hhi : b < 52065458) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065457 52065458 RSData.cov b hb hlo hhi
