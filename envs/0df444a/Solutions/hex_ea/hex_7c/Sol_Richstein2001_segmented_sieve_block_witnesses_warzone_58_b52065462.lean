-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065462
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:14.15884+00:00
-- url     : https://prove2.me/submissions/e971941d-8bfc-4ce7-9708-b8c39580b2cb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065462. Every even n in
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
  0x1ab158012211b8bc001c080008928c314800eb2a5d00006081330f0013c48028120354003214fd700034080103f180468806c0a50f0014a1a64cc007a0800bcf070118803c080004f08000fb0ebcf100284ba86001c2cc39e4001e080426100342082a040b4e00008114bf0006c0800b65112b2880340803b110009908098080edd9006aa083700810c000082b1d50001008e2ef7000030804808001cd77268080140800bb7001b088036174644005a0800bb907b8c8800a08009430f40148006069f78002a080028301032c80122b2d2000800830c8300022081140463b800181d28f80064080013d0800161014e81002008100c3002440802808000899303f080680834a6b00026080180806b27001010802a3b15b4008a03bde8005a28a41c00400800dcd00285c803e0800a7f003178800619dbc4003a080458f009f78803608002bd006c6c807e3f711015fc,
  0x8008c359970080448624d800c40663900056080026908002a1052d8d001267e4600018b61410001608016cf003c6c80061bc76800082782b8001652551c0026091790010e1dd4e4004c020fc400120b3ce8003802c248004008159970002b8807e08128d50004d4803208024670007b8801604070400c0080194500ae6c802a1971d8001a08000e30eafc4826a0826e73000100816805a2f000222edd0c003e08007d3002950807602de94001213416000780800035080062b06ff91000c080028700f048800608001c907b29480145e99c40016080052715e208800c5a6660008a022f74020c5f995403009bc084009c080112d38473c800c08042230053fc80160803b21019ff88014954a90003a08013690390e4801804e57c00600802fcf0004ec80121b6cd800542a2b2000480e5590007808008bf002220806c,
  0x20568003646938c009e08003e50c8960807c1fcba8000e0c4084007c0803d9100098480ba080019908004a901d5210038913fd0011e0800709d0848c827e080406d006a48800c5e2c200070551280000c52ed0800540809aff0024c0803c08009430138788278080004904ac6880e808da08015e2011cc000605e7c0000c0800347019e388016067ddc000802f65c00d641db4000062804c40044025bdc005e23835000080800c5f00ad20801c01f09800ce01cf6c001e080010f08001cf02917100100802f45000c30808a080030105285480240800ce3002b2c80ea08058d50009008032080040f004edc8060030074010c08005bf0800679002e4500b602246801c6081122100032480b4080708700168c802a0802ea50109508048085f95f00018083b608223af0000bc801608004fd02ad9881820826af10000648090081c5df0000a4807608028070006d8800c0839400060,
  0x49430000349d6848005a08001751f3b24801a0943bf700001080101b2610000e080084111e604800a1a8c20000e081456300112c80dc06c654018208003f102594885500800511244608803c01ec900024361d5800080a98680012082740d00044c801c0800cb5005b7481141f02e400780610d40182080016f074c20801e0849e370003ac80280800f5300ea9c80180800edb03b79c80120800827180e40801a08085cd00b434801e080152b0012d0800c080003b06bbe8801c0800151014100808603c20c008a144560008e029e2c00601fe33c001e08006d91bc2288164080059f115c008010116160036608330fb00012c800e08002e74d9eb8804e08000e908001cd01dd5d035808055b7034a7c80d8080238f002fac802601edf0001008042d3018ff080200262f0005a19c01c007c07f764002c09c844001e08019930fb510800608007c306fa0c80282294040036,
  0x2b9b8002e0804e8b000fcc80180800c9d26b4dc81b03631a4000849a63c001e080534702d8e08048564ad0007c080018d021978807a080220f000eec81602fe16403c0475a9401b6080016f01a47880501c4fa8002a080473500ee94802e0802f510095b8809608004190c21e480060800871003f9080080eb06000a2080177b0fd5c4802e0801c33000b408068188e3000240802f8308b808802a080183500199c80060848a91000068802e08007d32d76448026089ea8b0000208100080259305aba080560803e1d00da2c83520803daf000810801457506800549ed580000a2c0ab40042081da7d00013880061bb64c00c82b37fc00a21afa2800820800a211ade1c801a18a87002ac080428504ae188160079578005606c14c001e120250000a08002e37cc7ac800c0804115021d1480260800c9d016648806603878c00700800029775aac803c1a35a4001a,
  0x386a00008080b5d500bb90802422b878007008003fd8c9178810808004090188e880e63e107c001e457eb00046080b92f001524809e083ac4f00006881140d7c6003840801393050b2880ca080006d08000a30da6c5006c080062f002f04801e08002ef027f308084381918002a0800d8b0155dc81e609a4880002020b84000aa016d00044081e2a1000248802a7aadb4003609390800e4080097723ed208064080001f400ff8801204ba140012080009d08000b317bef100921864840018082d63d000ac4804895aefc000a785c58001e080d60f0062ac803608238670005d080741782e8032e083deef00017481d008002690f3bcc801808289ff0000c4801c0800599003ffc802c08cb96500004c804e080d2f1004a30809605f50c00b2080d9910032a0801ea77c54002a15c4b00002a5f344007c08007c900c03c800e0422d8002408041f90339108090080a5cb001b50803c,
  0x801aff000c1880542a8f40002408030fb00b02880180800a671a43d8801a08018d70aecd4810c05178c009c1e9354018877c2fc000a08030010720608044025a6800604662b8018403af5001dc08037c9000dd8822c10002391488c0800e0848f910001c48010080312700bb2c8042080010f024180800e0800fe9017cbc806492187c00aa359e2800460802c930149ac8006080b63900177080660802c410068ac805022743400464431d8012208006a102b5dc801c584f1c01a40800b5d13509c81e20800515479e30804e080232f009ca480040800dbd026f64808c08008f90ab9f480540801279002b548046a96ec000560800e950055e480fa3a2de0013408007f700d25880ee0801597017034805431fe2400380800427059e0c81fc5ea514014c08000df05891c800487a7c400e60938c85000020802e76b90c000808a3e7900003480160800c1100f8e8801e080011ba2e07c8036,
  0x80438d00e50880140801c810801a0802a75a2040004080263b01da84804205ea4000140803c2900072880360c2d5f7000004808e08000595127f0810e080276d0ac224823c090ed9100001c82440808ebd0025d480c0020f6400ea08003fd00e0a081820801885004eec8118080107b00243c80ea0870061000108800e080035501432c800c080015105cb3c805847df84000208018df00c190802408006d90021e88012a0d12c003605abc80024080260f016330802e0807663002ba4804408055a9006f8c81480801843000a14801e08003fb01e1e0804e0804ce1012d8c81d00810a4b0001b4821c080b1bf0026b4810209a678020a080037708006fb0081ad00c0136c2400ea080080f02d5808100080062b11a78080426908ac003008045d900072c808408004b100353480aa080015b029cc0802208005f30049ec8092156ff80016042ce400240821535000144803e1ee7b8000a1734b40018242b1400120800bcb008880800c,
  0x3dc3800909cdb18018c08002e70aba5081b008003c700cf30809884bb4000420805aa100681480902dbd44038e080058100df8080665b66bc00420802f4d0004b0800c080110b0680e8800c0801525311400801a06e9ec0012080069d078ae8800c0801613002210804e0210dc0066080264b0d7fc880a89838280222080296f00730480640800c0b1bcbf4801e04e810000618935400200c0f91500000482dc4c0bc40126082ba050001c0808e084ad3b0000b48054080540d0017dc80903c2c6400d20814f4d0002e8805c08082f9004600800a0802d4307ad3c801208013eb0277f8807230342c00601251e401641985540042080004708003d10bdcb900048ffb50003c0800097023808805608004d5d68bd4804e0d4b300004080014b010308802008154d9001688801c76af100026080010d028ec4803c03b18c00220803d850196c880ba09d0440048420b34001e,
  0x4532f8002a0800757028c0c803a2cab10001408023290106e880120a106af00001480522449e0009e0805aa3007094801e1a5bf8003c123310003a08002770d90d48006d6509000140d67980006080049d08004eb005a15000c080b0870001dc801c080183706b274806e08001d37845b0810c08048550126a880d808019332051b8803c08030b90005108008561f40001c083e5bb000168807a08057070317fc80127576f0001808059b101244080a00b250001340801693024988800c0804d81001d808042048a1c0172080436901b82881f8030e28034408001b700afa0800a02565c000208118a9001378801c080004708001c91b8eb1002603a9cc00466fc7980038053378001c080006d080016f023fd10038095c5db00002080ca0800acf021e9480c006a9bc00560802903000620800c080834d000b68800c073cf0000a092799900002480202108bc006c5a68b400300802a8301016c80ee,
  0x8238a9000818805403d7f000300392b0005e4b2d54004208009fd020c10801208018d71dc9048020098189b00001480f4080017f03ae2481be01ff180102080048b39fb4481380803ee101340c83fc086191b0000dc800a08003d712d428801e08051d3000a8c802a395178001a048c14000408003050c078c802608018d90c0a30805834e5a0001e08020fb00aeb48018167b5c001a0802c170021408072080eb09003064811808002cf31971c800868284c003408011450046d4801208003b30b3010806c0f57d80140d77778002209a0a4004e5984b8005008001cd00b248805211ebfc0012085f50d0000f0801e022a4c0008080043f06551c8036080259308853880120804b6d01c0fc807009ecac00620811359001c70805e1729a400bc0801393002914803c72efb4013c06c3840614080063d0ae0f48088080136738b56c800e08002dd2fd4e880281cc7e80008,
  0xf10b4002e429678004e4a457c001e028bc000440800b11b987c8805a080004f08001d316132d00d60222480164a7e45000ee08001c104169484ac0800dc9001ab480f60ba3b000488e036000060f39f40006080465d002848804c0f73500008074aa0001030ee80003608264400541227fc0006080e6e90026a08024023838001a87c2ec009496a98c001a28c2680058047ef8001a080121f00389c8016080032b008ef880de0800ad9002e14801e28ea8000300800d2104812080ae1f96440024080696500c4a4819808000f10800239012fb505f60804db1003e6080fad5642c006e0800bc3003350800403b868000c0802ab903165080680800445020fe08006436f0c001c038a3c0018326d84002a0803ffd0285a88014080ed0700025080100698700008080013701a08080f4080023b1030f88096080da09001cbc801a,
  0x805d6d0040bc821c2d42fc000e04bdf0001e9b19340046080065b0029588002030df4003a5ffd30000207c7a40034080034700e5bc821855d1ac0282080094300221080520af074003c1b879c003e080040f28efc8803acc5d3c007a050290003008002e7180f50813c085a6d30001c880020a0aa390000148046080335f01fd8880800800617003de881920395bc00185348e40036187958002405af800010080004f08000a703d861007208054df001efc80425b88580054080008b03c090807279b47400180800d3f50e9bc804208057770279a880182ab44801f4080010d0195e0816e02ee3404480801349007d1c800608006110318a8827e5361440006b35160001008001f70c6c0080840802e1f021fd8805c0800e1d165040800608088d30022c4801606fa98007e08022ed001ee4801a2babb8006a8304b40002080fc430008008006,
  0x16a05c001c4549440012438450000c0800a75001518800c080009708000c12b4e2100d208967db00009c802608305d1000050806c1b65d8004008785350000d881a60804a81000f0481f83b5a84003c0224a4002e08f37d5000018807408520ed0000a0800a928bb4005c2acdf40006082249b0005688018b770e8006a0822d0900096c802a0812eb3000c30804808008dd001aa0800622d28c00a40325c4010206e75800580801ab9004848c1ee080244301ffc480d206e518005809148800181cf5a800960800bdd078e64802c17999c00e2080430f02013080e43924d800563d4864009a071aa8019207d0ac00ea135b10009c089e0870000a8801208015cd001d9480260803a6d043558803c034b700048080014b0800359026061003c035678004807e5380060080172313bcf88058080024b050838820402bda0006e0807ba10090bc8190,
  0x4cdd8400020801073000f50801234b35c0010363a140014083c49300005c8072080187d0830808072b8afb4008a0827e170001188054083d0370000e080ae080b69f0065fc802ad8fa900016080152b0173c48042080029308003fb0094810306080760f011c7c8138080358f0501e4804e7e5058044c09204cd000010802e080042d18344480020702b000120801a7b00211c8010307524003039c1bc0042080826f000fd8804a08001cf17656c802a6186a0006c08007cd03ecc8807e0866b7b00004c80220c13c80020080037700afe880b8084a9c300004880320800d3f01c52c80fa542dc00068080146f004a50802408001a528b8c8803c1852f001d23a836c00680803e0f000e3c80b80803cdd00042c80aa0810805000ab880340800a3d0026d0807e08005110044348054027dec030662e0e0023c08029ab0245688058080eaf5006ac8801a063f2c0010080051702a42c80200803af3000494803c,
  0x68fde4001408021c70051a4801e0801acf0ee340805208277c30008f4808c080048102147c804c08008f900282c8042080098906dde882360800c5b003df48022080022308005b3014ce9009218fc2c008406e9d40034963a440012296100002ac40614001a1bdc5802440802cdb027330820a1dab4c007408003c70c769480ac081ff990003848206025c90002208005bf01a8bc80145e421c000c0800e7512a6fc801806956c0018080018d0d7c74807608002ab0dfd4081e0080015b00f00080803ce300001015f8a0000808f8700082080312d005b44802408030df0598d4834e080011508001e709859900140c20c0006a080002f57b91c805008001b7022b14801c08618790000fc80200800a4900fdac80521dfe50020a42888c000e08007610560008022080058199d31480060804e85013d10802c080035b0195e880280adcb800b608ef37700004c804e0800c0b028700812c027688006a,
  0x2ba854002a678808000a0801d870a3cbc80b408014b103570c806e082df970008b080882aa1a000860800de700541c803465382c004a080535d02786880060801ead00110c800607f300001e022e5c00480c6d2400120808c27000910804602d30c0026032b28008e0210fc002a08003470243a8800c086216b00003080540803dbb02b7b8801a04949c0012080125f003f10801698eb0c005a080020900f930804e0813561000c0c80740801b55000a7c80ea1d56a807b408029d7001410803c0946f8001a08156f500017c801c0802d1f001434804a0802a9d0088d880603f114800100800f43007e48801806d818001408014e308cce0801013cec0000808006ad13c1f08006080099b00c07c8016080006508ef08806823cf78003006d418001004df88000c08001e7039b708032031d440016024c00000205c1ec01e0080064104c204804c,
  0xa3011000fc080052f011088800c080017500cfc0801e08009fd0025a48008080aa3b001f4c803a180000308000896c4801000202c3cc0046080055100909080a208006a30484ec801e080d0ab008a30802c08000fb01b388809c0801ab90026e0800408006110121f88024081b1000428c706c004e281fd0002a80e13400360d7f10001a080059f0db31c813614edd0020608001eb0813748280080364d06a6ec81b209aab11000020812c0807d7700420880300800053084a58801608005ad01b45c802a0fdf08003603a4f400200801f1b004b1480521185d800561e97b4007802c38c004c02b314001208011390054c0801208005b30701348014096c86d00001480280811f4b000ce4802608007559c4538800c37eec000c60807ea700866c802a1ce62000040891a1b000048805a86985c001228ba80007a08004d5002dac801c06f20407a40e9acc009208001fd0985e88006,
  0x80204700dc5080200c737000a8ca3be000ae0802dc70338fc80400aa652100000c829608148c30003e88082a88784002a08005fb106d408096080023b029b2c805608227dd00015885ce081637500063c800e080015d09b810802a08006bb3b450c8004080029504a2bc8050098657b00001c80300800fd11a2384803408008ad051bac800e08000d3080015b0418d1004206b09c001e08017e1016ff0803c08011e700635880360f19940004219d5c000c0400d4007e0809739001770800c080094d004698802601d2040036082245d000940809003ca60010654306c000e0d16a8001c080486b01a4c0801e0800e7d00654c801e0a7e08000c08870fb000090808008015f7005ef08066080033dcb19c4825208007cd08007e1002541002e0800d8b176e7483da279070020a1b499c000a0803a63000858801a259cf4005e365fb8001e1b857400200800c25026a64807e080599f00776080183b56100010,
  0x19bdb0001408002bd164428801608002b310f494802a08018c12417b880360800cf70024e480680800bb90bc99c801c02376c0066997908001207bf0c000c08006072852f480260aa960002808003a1034ad0804897b480002401a95800180803379000d388038081546f0004a8805227b6f400723569d00060022dd0001808873ad0000608090080042d0054008054033b88003e08023c500688c8006084072f000050803031e3d0006409208e3000018802a92214c04820490f0001008004c7490890801e4656cc00540801369003edc8254080af8b000ba4803a14553000861c9bc40016080074b04d26880540800295967dd08138080001d08005771bcba1008408029f301edf880260800e87005b7c80520550f8003208022250014d48016080962f001128806850de7800600800e0900105880049b6dc0002a08000a30e45ac8002082f9a500005880121a3eac000a,
  0xc8aac001e08003a1ca0060806a0816add0003e4800e0800dcd006370800a3a01dc0060180fe400380802b4f018a4c800c0324d4001c02135400080810e8f0002ec805e080184d21fa5080de0803feb000984800608021dd0a0ed8803c0cdf5000900801b7f04fa70809c08000e302b8188360087869b0000d8824c558ba002ee0c377400080802ea5001acc801e71b80800160702540056080332f00106080600800329636e208076080688700087c804ed204380008186db8000c080024102c150800c0805d5b001768801001b138005601c4cc002805a51c003608002dd008490803808004ebda6260802801c1d000140807115010198801c0ff7500128ada62005e8c78710006c03b8880010319a88004408e3baf000010801e0800161080017500acad02a00801d1b00358c8022035c70002a0800f2500288c802007055c00521b3c780024,
  0xb66a9800180804ea1004fe8805a16ff34001e082aa80012081950700070c8034080078b0027e4804aa4f5b800100800d3f00be0880540547b0005c080c9b5000758800a08003b904511483b602ab9800663efb3c001c080d2f100029480ae080094f0072a880620932b400160803ebf0275b880f8083d7a100018880280aa748023009b648006a0800f0d033f848036080121f032fe8800237b7cc0018080497302ae84809041c2540138232d5400640a89c7500000c8024080064900d1c4801409f394000c8b3d840034080102500516c80140a985c00286bc34c00ba080244d017ca0803c08000fb07ac8884da0c3b4c00980802fb30579ec8010082744900083480180ebf4400063cc558000805f3680018081387f00284880a64bc2dc0060080a98500051c8074082f207000154814a0809e8100a1e08138086019d0001d080c62f383400e4,
  0x8035090180a08022080189b016dc480504654fc001e080431f002b00814ac6978402860bf8e0002a6669e40008849614009602e5700072da824c00b20801241003e588080080092b15f95881ba080009d0945848002c2abb0009407780800540802c870426c080380800ad95699b0801617c70c00800802a4f00afdc801e06cbd80022ad790c000e0803f650004b8804c08000df0800517022531004a08091bb002d44802808705403ba0801f9d023d18821c0800b8d3dd760800c08000c17fc27880142b52e0006408007b51708f8804408f92ad0000108048084a3ff000040804611d084004a0708e0001e3df58c0022080006703c7e080564204040088876864007804f14c011408000670371f4804a08018130037d88046024e040008948fdc003008005950071d4823e08000d30171c080ae19b774000224e1e000a865ef30000c,
  0x8004c70800557003a81003e1c8874019802a2bc01d8d8a4dc00324ebec00070080046305b02080b0035f800046080010702a5ac80061c6ea800328be08c001e081c30d000f888018ba0008005a080309500253480282c187c000c29c46c0012358a28002c050d8002aa285a5c01fe0801273000d50801805bb0000322439dc0018080020b04b634802e085b9d50000308002495c8c00120a0ace9000008839c270a7002e250bd740012082c6810001a8801e149a44002208000fb02fa488012080169f025a1c800c0245dc000808ccc0b00001480120800cb900302880781016f80006aec994001c053cc4001e080019907ced880a808015c519cf0880309ec448027808029d70030e880120beb02b000004804c088c7a90000cc804e08002b3006e10801e08013d900adc480840835759000084803603ec40002a0802e1f00b4b48026,
  0x827afd000080800a0c60b40084081096700099c800c081173100447c8044080068500b8c480582e30d4001a080715d000760805a08015c5000d1c800abc9ec800c804eda8009a254904001e0806ef3000e5880cca90980001408000bf03d6b8804e1d6adc000c1f4e94000c0801a3f004b1c806c03c01c004803289c0064ce06dc001a08007b53685588090080045501f23880d024be38040e0843f3100003c83724ffed80038080ef2f005b88804c0800a49001f20802649f99c006030ff8c00425b697000900a1521b00001080184fbf80000a08008dd162dec8042374f28008c08021c700089080a281787400180802875001334803c0c29cc0006033158000487c15000060800a931e693c8012083d55f0000608024080025108d0d881225f8dec042a0800737601bc0800c0800a7513c0f880260825865001054807603bc700078,
  0x807cf7009ea8804e131dd4002a0801619003878805a1370d4004e089ef0900002880ac08004cfaa14e080380803b390100d0803602468c009407fc74002615d930001008022b70b00d080da1c4974002a080170f0015c88064080015108006a3014d610006084a1c100003c806831de6400405ed87400b0b167ac005a08061570003d0838ed36a04002403da0400181f6e3c0038080010d109744802a045c380012089385300008c80360800b2900473880f60802fe70395e4806c08056830006148046080036d43dfb880fc05dfc0003c08000c524c6d880c00801e95028818800810004c1028c58821c0853171000280804e2b0bac00f00800f67051344800a08040f7006f308066113eec003e0ce9080060080057701e26880160800ec3283944804e082ffc50004208066d5c21c041c02cb5401483b298c00fc08090b900b90480300f2d3c00661800007080006bb3a4090074,
  0x8189c100089c80660410c00012080c04700164c802a239d380028077b6800d80805135002c88802a080387d060c2480060801afb0132a8806e629fcc003c080ca8d001fdc80420800fd30a5ad080060800557002a4480582c960402d011859c02040cefc4010808007d303437481560805eaf002fd082e8080079d008760800e03a24c0018786f5c000c08258a30000c480360806e750006b08004081f97b000978802615d22c007054b5bc001a0804ab100a7d880240872a4f0001608030618440002408081a700329880180801273033aa880120803e330375dc8048085128100002c804c08028bd003dec801a080183b001a4880061aed84003c0842781000064801807f63c005808163f10000e4807a08f650001e080687100640c809c08044a100d82c802a701c4800be08029a703c06c8096080002f08005cf08e98101020804f1900d76482942e728c02a601ec48000608008416a602c8062,
  0xa47c490000088012080035f0052ccc010139ac4001e080042737d26880d826ad08006872668800480806e1500b10880b20801e1309507c803804f2ac00425522b0001c080abc500019880ae0a8a10d00000c80de02886003300800035154500830008003a9207f008056080163900408480421c0070000c080061f003d28801e0ad7d400107902cc0036080dc6f00165080140800e2f13ce98804e080269b00698c81020845101000098804008000b30800371036979006647955c001a06588800a80aaa3f1000008800429f9d00012af3d040014541ec400a20586c0001e01fe1c00d808009a9025acc8106852258038c08000bf7fbad08306080406704ba0c805201ce0000140801433170a08805e707d9c0036051f30003c033dc8002602e504007c030054006e081b30d0004488022099839100000c8036030ee8001e08ec8090000248050,
  0x802f41069d04800a080017530dbc08042080062b00ae6c807402894c0004088c5d500005480fe080392f000c50803422d5f8002c08017f50015708022045ffc0038b5c40c00420c0878007211d584039408095cf008a0c83d82d8e8c0080080c6dd00316480101f7c1c006008022630e733c80b00800e6b00454c80640d2a1400080800935001ad4800a2299b000421bcfe4000e105230003608048cd001fb48024080059f01dbfc801608001cf070710803256ce1c001608101870002a08020080184d06512080f008322070002c08040080008b02afc0801a933844009a08004c1006768803208040b1002f2c8106080055d0119b8801808e3b2b000048802c0803fbf05d920807e08003590b89e480a6080018d178068802008013f3078f0880240802cb70020f0807231609c004805a7cc00a60801d9511049082760801ec700e48481b208013af20c800802462603800782923b80018,
  0x8001c903f63c8050080880300292481983aa96c01724d0aa8007208002a10076ec800e209848008808006830186d88060d9c128013406a490001008007510032108012080050b0e76cc80d80800779d40bec808c03e2b400ae0222e8010c0801df50130b0819a0801181002224802a08059bd0008c88030186de8001608016750aaa6c80c05ad55405a027e5740006087bfbf0000f08020080039701f330802a02099c007c08023290547ec801e080005903b6e880500800eed001498801e2acf2c002e08277b50006f0801a08058150102ac802a0a9928002e06252c002c1063fc02bc14abc40008080187f00aa1480120839b0500005880340bbda000440a3e88000482ca10000c0dfa88000e52eee4000c0803ba70038cc803c057b8400123600b800220800641034254804e08014d50b3808803e081bc9100043c80240802f0500a0f48078,
  0x7c96c00dc8ec584059445c57c00620800833001c008006081a2eb001b2c801891ba24002a0801c1900c850801c0826b37000d38800208013d5000cbc802a1282a000a608001f304d7b48020080060d01c804800a041640003c08000fb01330880080800407d12348803c909940006a0800c5f06c0b4804444020c0012080022308da40801871a8f0007e080df0900053c803009a9e4002e08005270ae4c8808a027bc4013248a32000f00813e8f000180811408000890800653036eb9002c08007ed004900802408009f5022d38802408071ef0005f0808a0808ebd000734801e08cb7ad0000208034080004909eef8800ece2f6400420802923002eb88034333c3000f21de9f403d00808441000ce480e6080064d2879e0808e01b9fc00566aa0a8001808025f70018588016112a7c0018081a4970008c4802a8447e800020dc1e4003408000b54baf748026080040f0353008082,
  0x8004630afe00801808000e3b50110809602db4c00d2080001f0e2b0080f2080335b00694c8684081dcb700038c8006080b7910001e8802a080dd69000ab480520800b23015870805c080c0f10007b88004427b300018048ea0004853fc70004e0260940042424590003c0801fff001398803619076400e60801c45016fc0801617781c001e0804a0f0149e8805406165000329c301c003408001af0725c480660801c4f00a3688020025fb800cc0803167011fc08156083aa400be022f38005c080e4470004a0825601a0f4005095a704021c5f0ec40040350784004ac6c0680072248b94005a0809d2d0002f08006ab583c008e0b3cb8003008d89c100001882520801fd3000c0c800c371bec007408004cd00553c801c0800107080015d01032d000c08007ed01d5ec808a0800709023b2080320800773001db4801638b710003608097a5003fe48080,
  0xe51f000121c97bc003c3e17e40034224034003c086812f0000b48246080264b0273d880ded2d08c04409a64cc002e080098f0019b0800c04030800680807507000788805497a420000c08011830023c88016080bc7700a20c8030080004f08000ad5a31750008086c7130001e4801608000c102e680804a080137b02225c801c08003e5150b4c8062080068501ad108054080be750003588010080045d58e64881260800a97014034813a024ea8002408f2c0300002080720800a7f00febc83a203b3480246080a3c7000dac803a08012730dcf98805408002094c2f30800c3228d800140802fdd0037d080407527f000380a64e000b20bc25c005a337de800421bff9c00ba0b529000080e3c00002a0800779006f1c80120911137000038802a082ba03000bb480042151fc0006608ca000080800a213405b080482651800006080052909e1ec80044ce96c0036,
  0x3e49000320826ebd0000dc801c0804c0f00069c800c32607c008a080621d0160388098080035913b11881ce08009558bc15480480c235f300000480900261ac00ca083ce8005408000a3085bf080f008038710114f0802c083fb0900041880420803b21000b1480e4026e54004807abf400e20800ffd0769088026080da5900423480360803db5053900801c080095f005208801208029230a2e1c8038080010f01351480d0080109107c14c8042077130001408199910001288046714d74000608070f90074108078080092305c2e080323b1ecc00280297540018bda4dc021203ec1801ec080010faf3e8080280f9ab0055a09ebc40048082904d000d648034080018d08c6ac803808002ef6d2d2480040800f5b09eed4801874e40400143f754c00240801ad700127c8010051c840054a2bcf40018083ffdf000264800602ae280060039468006208002b300574c802a,
  0xcc594001e08008c351ec40804e0eb8fc008408194e3000dbc80020eb3b8005a048b3c000608010910675e88048082b04900021880c00800b890033988012087d51f0000a480f691a318008e0802a1308daa480020dade80052080032b01b45c835643dd680034022560000e1667e4001008002f555ff8c80143cc74c00907c1f240154032e14001443ee240012080e2d3005138804c5e9b30002008004c7005ff080d6080087101c80c835a0615f00006100002b50a2c4807808003df00a1c480c8b740fc00960800d3d0bedf88034080ac090002d08054170028005001eec8007671c2d4003e0800c89770da0802408020c3002288800c0800b5d08830080160800869114dd48008518df400304bc7c400a850acec029804be3401fa08013d901f03080280868e97000060803c0800089029b68800208228290006a480040800293a112948006,
  0x8005770e079c800608028bd005928802604dbb400120ab74800a0080031d004d58800e0904e4b00004c80a8988dcc003a080177b001428800c080187107b6f080088c79e0000a276ec40014080e73d0044d4808a0807cdb00a430804c080042700a998807e4507a401c2543738004a0904db500004c8040080434f00ff0c805408327404f2067ab8020408001615a621080ec34c0d8000c08003f111aaa0803408005d1002688801a08053db003d0480280800ddb3aeb348008178e7c0096080043f5324a8804002c2c80014175150002a08038c500c8d48004080016f0392ac801840cb24005c080290503a2ac80585602a40128080025100f2cc80844af45c004608008f9004f3883c8080172304acc8836634681c002e0801ebb039b40809605b1f400a808000f1011fdc8008080bfa100051480fc0805f47003d84801c01b8dc005a07701000020804e2b006cec8028,
  0x144874006a88d7a8000808006fd19cbf8803a07a97c003c08001b70433148012080011b08001e7154f69005008043a90519988088ae4158011408022e1068790869c140b380050082fba50008d8800a03e8a400300803623016fbc801255a760001a08000ad08000e9015b0d0012082cd9d0003f88064080008b2811c0810e12632400480c2244001206da7000385000002b64556c02e08031d501617c80086d60fc00600801f0f00d574802a08016d30dc2808022126da40056137d1000540802113004ce88030031ca801ce3a379c0004395d8400aa08349a300035080480810f7900370083280534900302a655e4006616c2e0001c0800c89272b68800e0800295015fc480420855fd9000068801008031ff0142c8805a101b2c002408051f700f6548068080116301c92480905caed4001087ad1c007228fc38000c080067f0c80a080f808001c101f0708046,
  0x800823002c70803e27941c000429db4c001a0a287800482f8ce800160657e40050aae8d4004c0801951023ba4803c0801db7001644800808001c900c80c80367c55f0004e0800bdd00832c804008383c3000054801808163f90002ac809020dd74001e01ba38024607e33c0042080068500c738802082b808001e080018d080050b00e0e500e879d82c019e023310002a081645d00290480440e17240004080cea7005574804808008db1a38d48032080a80b001348803004db18004e080d549001b94804e0800d8500764080be0c299401a609ad08000cab17e0005802ab700062c6aff4026406f64402e62d4368000c0c9e40003008003e50061e0804e08002e7005334808608058c101cbf8804e080010708001372a238d003c0874d7300002c809c133a3c009608008cb0045408088080041b007fb0801a0800af10076fc8022080146f01dc58800e,
  0x809467003c9080080312e0009448f2280096080052f02cc64800c0801163146ff480fe0e5b98006c081187f00022080280472b0002a330f0c001808036bb006a74800603828000620b6144004e0800e1d03eda0800a089e2c004e086ba97000090804810000290a64a0822413d10800280800f2912ca9885369e5f9c0034411ad4005a0264c00054155b98002c08001070b774080160e58b4005408000c50cd19480060647a0004a1144f4001608011e7047220802c08010fd002b58805a37c9ac00222d0b100006080f04700018c80ba2453100026048dc4004c0a28df900000c804a122f680052073d34005c080023b080030101984501d43c8b4c01240800a310015e4824e080d82f0002b0802808004a900bee0800c081fa8003808004ff0b0d8880040baab000380253a000180802cb30021b0801c0800bf50096488114,
  0x6a0e000260b608c00360801795008338801c08008cb0110d0803c16f0080168080028d074928803e4f3cfc035408ccf1d00002c8018080038f08004e100e1d504f80802f270273bc80120904400052081a8ff0005dc808c15a874001e04a4e800360d50640072025a3800220815bb1000b4c802008009ad048ee4802227ee50000c080038f0179588012975eac001a08ee6a90000408058080fd85003e7080060a2dd4000e0f17f8002e080050350e80cc03608002810cc9608020080a58b00b56080460800337a79ab480360809113000c48801a9f3d0c00066148d8000a02bdf4003c297444000c1b507c002408017e100546c80240b9e2c00b008078ad0078dc81362479f80152423ea405d69cb99800420805c4d00c6ec802208018eb03da10801208807d90000b480085acd9400282ae1840002080e9690042b8805e08004e1417bc4804e,
  0x8003c702546c802e08158c3002fb880240800029160380801a0800e3512cf14805aa297e800d634329c001448feec002408ba9c016608006494b3a50828e428a8400060800fd9012348801a0805f350267ac808a5f914000ee080a5e300918c8044449d74010008000d30bbb5480960800bcb5542508026162784010004ac34005008005cf005b24802404870c00100818569001cd480080800df30dfec4805a086b4470000e880340be410000208b0a110000c4815408000470800053c53d6d03da0802209004570804c918258019e085b8050001ec805c080050b27761c816608000a30ebae880902df678004408235f9000230801e0801e070057bc80a8b25224001008116b900435c80420802e6f08aa20801808150610001b08012080092301bbf4800221be8800e208366430007448018402c3c002608481bd0000f880300815d1b0000c8800c080061100491080341041d800080d72b8001c,
  0x800373004a2480d004755c00020df480001c0801139003b288018aeb56800480800fb35c85d883f00805ba301da48806008009ef06be988002080004308000713f58cd007008024dd000fcc800c0a064400121e50880080334f7800300800419015f28805a48ca04000608007ed0080a880580801c2d06c2888002086311500009480040dfdac003608013d539f7808008a7aa3001125fb0740014818c3c005a080040f409af081e40801e01001128816e080009502447481260806731000a808050080065309382080485a7c10001e0800b23b5b6d48034080058108006cd002875000265004800101dac1800a401d440001808178d50000d0815a46efb4044c081a1650007cc80041ea5cc00060801813051cf08008080024b3ae1a0800a0826ca100006c8050129f2c000a25f4e8002002a298011e08ada402940800119080014b08d66d013e8b68a800180815ad90006d88032,
  0x800c7700868c8012180000d2381808084170938003008008530169a880520a908c0008080c51b00065c801c0808ed300128480080802d8900fecc805a1c014800784491f8019008086c5003d98802a087879100012c804e14e3c8001808001fd063af880aabca224006a08012790167d0818249b49c003a5392f8006e080062f1acddc800c181bd400a82973c4001e0820c2f000508805802d6180084051a2001a0080ac570008e080ea08016d900c1dc81cc3fff9c00500800971685d3c801601d1d800f608182c50012fc801e08000c76606c0806208001e70bb06480100800b1520fc6480320a231450000088058952698005608026cb086e1c83b8080e915000474803c14463c000e080cd0900030880060800b2d003d7c8016082308f000ea080321d5444000a066978007a6609ac004c292aac00d20802b4b041208804e08000c501251c813808003050f4b3c8104,
  0x800f43002884802a0617a8005a080b38100331c80220800167a87f80801e48998400480832e390001a4802002027c0084086bc9b0001c4801208010e70194788042047b64003c0eb84c004210aed8009a08005e70144e485460800283080035f008389008c08041ab004ed08066371af4005a04ebb0002a08002ab3e7f8c803008d0f73000014810601a01001be09586400100800eb9028f44802601bd5800120800551018c7c8004080228702499c805a0d1598004e0802ae30011dc8008dad5a4019008007570116ac8078039ef40020080042500c67480f008bdbe30000ac801203ba880012c0fd04002e0801fbb023e98808c0fadf000c40803fcd003318821203f30402ce35461800d8c2a9d8002408001c90591f08044055ec800be08051f50005ac800625e000001805175000d2b47c4400f00b217c023008031db03ee6c8024,
  0x9bfa700012872f3c000a0835bf7000048802406afb00038080353b0039e080f60800347006d24802a15556000b4593d0800160800595002f7c80140223c4001c1e719400662c6e20015c0b45e8021808229510003688016080059951fe6480bc1785ac000c080194900094c818495505c00d20805aa100f7b0807a9ce6a40016379cb0002608034af089b84800a080207d003570804a087ae4012a08001d30ca938800204fb5c0012086fd3f000040805a0800d790017e4802808014b70c6414808c034a9c011a08001eb0a2e5081120812deb001764811001c00c00820802fe70039a8805c0802a010063708526080f0e3002724806e061828000a0805e13003354804e324af8008c0806d0d000380802e2d73ec000e0c888800282347980032020cbc004608008bd3a177880320c219e100000480400a1fc400620800061080015129cb61002a,
  0x803c1f00b4ec800a08080f5002610801406dfe8006a0800241019f14802c0800071080010f02732d006aa6cf98001802a5b8001a11560c00400800239011f348006052c38006e1749f4000a01d8f8005c08001af296230806a46ee1c001a02a6f801fe0804c0f01bfec819e3b6ed001c80818c2b0013a082f408018fd00467880306d9c5800a008001c90e80c880f6076cec004e0801b9d0029108012796c7400120f04f8000e09007e100001c801c0837cab0001a480c00861f9f000024803e0807d9f005318801008003050061f8806c08003fd05358080060800841023cac800e0833521000068800a17eaf4001808009ad10d094806208014d50082f0800408008530a5b58802408001af2a030080e692539c00dc080089f80c49c840e08000ad08000b51df8e1003c08003130dbd9880320800f0d000f4480540f19cc008a0801ce10fc3c8800a0800209080041901a16d005a08003fb003c0082f66401140042,
  0x2ea100006089e8c003e100dd8004808003f5031318800c08053ff014f8080602a1340007c0896379000108826c5d2390056a42f004019e0800a9f341da08088080254b0269d0802008db5000100800f950e6850801e080032b01bb4c800243da50009608c22bb000064807208014bd0e5160801c4996f8000c080166d013ad0800e01d6bc0028035544002a080018d08004eb009ab10048080e767000480801408124b5000338806a08002ab8d6984802a09d3500012398cac0018449d24000c0800e590cbed48042080161517dcc080361aa03c00240800e71029f7c800e080025f00e050810e04327c001c08296ed0000e48230080f1af00090483520bfa48026c0a534000d20ad75c00460800b7b7b1f5080601df250000608018d700569480080800a3101cde480280808e91008f04800c080394d00162c8014080586f004bc48036890ae8000a08050b700042c80b0,
  0x801273000ddc800a0de58801ce07ddb4001a02b04800160802351003a8c803e02b8500094267fd807a008016c3029678803a0800c412535248012091230002a7a933400141e56bc000601b688000402e3e00008b0df10001e0801b3b0058348004081316f00018c80ae08030fd0613b080540f6b880006411c9c00321813d8002205048400980674a4006008033a100071c800408001a3089c7c80f0080c92f0022a4803232b238018605e41400727accc8004c440a900042082216300111c802a080085f0898f8800c5fa8a000540849a8f0001f8802c028e20036c088cbb70000e8828e2666a400e40800e8f19c3b48004087e72b000054808a08074dd0004c8801e3f7e540020080032b157dfc800a021978001808b4b800483ae918000cbbda600026080035f0d226c800a08001d35399408048,
  0x834b130000788066080038b02e80c807e08010510bd5a08020107a20004e2a7f6c00040802807008d24800601e39000480212a000e407dc2800b6080007105c7c4828044891400de08000bf5e9f5080c602547c002c08020ff01555c805a019f88007e08018df19e95c80120809bc5003508800401f41000020716bc00120800b6f001e98802408001190151c0801008000a308cb20804e0daa3c003e0800841003e18804e080086973b12483dc0740f4002c0202ac01900805c29000e1c8074092aa8d0000148028080032900bd9c8008080098900d99c80540803001014cb4804e8e7dd0000c78bc180100080112d1090388066180000b5e05248048876354007e08005ad0f6fc080b008000610800449058421006008003a1043ee080360803ad500041c806a080017508002e300ee2100e408006b90097988036080016f080042d009da500920800a7b019a68809c27d55000182127a0000c0800ad90456288066,
  0x80cbff0006c48006255f68001e1028ec007e080214f01c670810e5ed26400ba25a8a000168add64002a080152b0046e08012958fd400260aa7d000281b79200012080161b079bfc8096cc56100006080028d0178bc80bc0800b03003a048084080452b0065b4849808003a90243ec810608009f77b9b8881b823d248001c08136270001e08002042eec001608000ad080020b0e325100ba026124004e9c56a0000658ec3c0096030af8001a59bce4003001e8ec0064048dec00ba2e624800300800b8d0b55a8807808009351137488038080aa47000788801e0805ed90068fc80f008006ad0089ec802a1a8da8057c90a610003a19fe54000c07c9ec0014024f8c004c042144000208160f100076080060800b5104118c8072081101d0027708246082c41d000b2480280ac134f00000c8072080e5a30015f0805a040464002a,
  0x15a500000e08040450139b4800608055c9000478801608470150002948030080d2a3007ca4800c0271140066348af8006008008e9017ad880aa0804e1d000d1c80460813d93003468801a0ca73c006a0803f37045240845608000ef080015d05c635022e08005e7023cb8800c08006a33abba0802c08001bb009008802401ae000022080281b000d4480e00888c790000ac811e0800397080043f007d41000808183430000d0802a1d53c4003603fdf00010080da59000ed0802408278e10008e8809eb481a400640800c7711ae34803e033ab8001801d6f80006080008b08000ad18a09d009608962000360802f4500182c801c08028df00a11c830c080118300f05485240be00c007008006f154ae8480084ba7840010080a46900a28480060802bfd001680805c08001d30179988088080251906f4f88020022df800040820cd100081080080699e000a808004250cc0b0804e08002f926396c80ae086b8bb000088801602db3400bc,
  0xa4ff8006c080016f01b5e080e20800e4b0197dc803c080bd1d006ec480240ddb2c039e080551b000460803a70f4340132080004308004550edc4900145250e00012080ad810006bc804c3515ac000c08596110001a4808a08002410308888098088c4cb0000c88022080014b050304804aae7c30001601af7c00c208344a100008080120804ac300e29c800c0800d1f002c8480ae078d2800700800065080023907cb79009689f4540032050ed800b201cd1c005480616c001a08000d302aef8832a08012b5008a048540080493700173c800c080010d35704c8004b90b8c00240800c9500129c80560803217000f508048072440006605e4cc002e080240503de78804e095d84002c08001fd0090ac80760800167058db8800209627c100001c807008000c7073854801408003f10063bc8022080095f651258803e08001a300f974800a0800905004b7880120800eb100183c801e0812bd10005588006080c9530056dc8036,
  0x806fd30046fc805e0800097056880806c8b2c48004408307ed000220801006f6000030083712f000060800c080840500ad588008080007f080016702e709005a046bac0102080092b005b40807208001c100bec48028080a0f300e10c804a0803ae100125880406cb98800de0810c1f00068480e608356d70000d0800a080124110e45c802679ba10004281317c03ca0876a69000108804808075eb00598881b2d3de6c026208004b10090c0802433d218003c08024f7008700802c3efba8001c084637b000090801408005f30ff178805804e7c800620800dd5001eac800a0804bbf020c40800208007db42610c802a08002f50080d8802ad0669c0022080031347d210803208001992f447c8060080043f0071bc80222be528005002ebe8002a080024b08c08c802808004eb00666c8044180b0c026208003a101db68820408017ff150c30804a026f74001804a464001e08000a708000c5047f51000a0802b4b070d048002,
  0x80949f006a088024080006d35e3508054d8ff48001202f1b401b04e16ec00080800a49004624807815ddb400060ced58002404f0d0008a0800e35002a7c80c69da53000b80807dbd000240804208143fb00030c8242080015d2f3068807e0ed68c00640801a0501a274804e247d58001e2dd374010e0800623b57b8082000803dab008d8080a8080159b006e30822642a95c0026077ee80030032368001605409c0014080397900058c800a07b750005002a2b0012a1164fc00a408009f7292484806a080001d940a40806e0881fd70000ec822c318b940024080007f098ea48044080a0f100218c809c0c400050000048024080006d28210c801802350c000608000594c310080be08008c3281e8c8018081756d0001ec805a0802f4d0287a080060801b251e756c801e083972d00007883360800305289fa4812230a0b801ce0801e2f00142480c45356740224,
  0xc1ae40001e08015b5004cdc80d21038a0033c05787800181b61b80028036438005008014d501f718801c7f7730005a61a94c00c00ba9fc002c080c71900013483e819b42c000c04194c002a91ba0801740800f4d184da0801e08003970800407006d450018045864003e080030570c2b8800407ba50001a080026b88a1bc800c0801b730b4f9480161e5c880030080021d01ff08806225743400520801807002370805a0800133264264801a421438001e28dcd4011e07089000440804a0f00063880ee0e67e4006205042800c0080fb2d0005c881e008001af01d218805a08001190604dc8690080aba70054ec80120b6ff0000c477188001c23a8a0000651b82c0018ccddf4002a1e6810000c6110b800240801307001cb0803206229c005e49ca70007e212d9c00380801181003d9c8046,
  0x998cd4000a08015f700b298803c080193101cb6080d404c28803000801d4b0418e882500800a6f19c8d8804e0806647001fa480080adbdc00280800abd00372c805c080335b0364ac81c293c6a001720800527022164801265b578001417c21000420833b400a01e4374001e06b6d00024054b280054080c71b00540080268cfffc003a0812e390003c08012080438d000684801a08005bf00bb7880468f1d740006080021d080035b007ad100680805a01002980803606a46c01c63682f8000808011ab01466880b80800175114588855a0800a7b15b4d48072080069d00e63080100801a2f0163b080360810549000624801ea203a800380256b800361ca11400460800f670057c08032026974002808006a396dd1c80180e9eec0044b6f9a400046e1f6c003608007eb00516080720edf5400782d8e14006658a7c0006c0801c2b0191588014,
  0x29a6c0003c22f0f8000c08000ad08ccd0803c0800101010608802601b0ec00640800d13043554800c0800185080022d05df0d006e08002ef4817f0803a3ad55c00b408004ff0282cc809208017e90197f080d6024ad4003c156d4400380843b730000c4808808699350000b480625bc768003c08000a703dd308588080279d020fc08018080089b00f8b0804c0800d03001e18801e080058104b5c4801204cff8003008003010145c88012b41d04002a080058f00474080080465b00028080004f0d8d2081880f27b001260bc27c01500808c3b011404803a0809043008c70802a0800053210ffc8014c3eefc01e40802beb00c5348030019f5c00440802eeb0010cc800a08032e90006908066080b309000cfc80020803e090003a0804c08062d70018d88030080024b00b898801e6731f400200805b0100076c80220804d0500dff88042080048b00cabc802c080c66500016c80d0080009d059ff480200801d4110a7a48060,
  0x800f5b3b9b98802408002f9693ba0800c03bda80014080c7d50042e08004080836900058880060805179002d3c806608052a503588080800800049080036d0e678100280464100018cffc0000308578e001881ed5b0005ebe356c0092080089f637b1080580801b2300420081e2080040700dc24800a02dc18003c02d1500012590ab4003e08334330000d0847e080014b02a2f481620800a610019b08014372c58002e08002abd07004804208001670349688018080652f0004c8801801f81800020800fb30f3ebc801e0811bfd002eb880784637c800469bee0c00800235840004c7956c001407ecdc003002542c00a294f82800120800ae7133bd48064080043f18962480181ecd2c02d8098dbc00601c1dec005a01f498002a080b999003f5c8216080296f04e7b8810e397f1c0268a6b1d400d4080ac1b00073c80a2080164f00c0408040,
  0x807685000ef480f8d6705401c0081b35300041483ae510f18002a08a325300009c8050090103b00002c802a08ae3b5000020802e080c9890007bc801208000c507f320802c0805e69000c88802a09d5c4000443e204001a0800107080015d0164c900640802c930314108054080017b08004b1020e9901260800a9305ef2c81ce0220e000723905dc00020804109000b68801604074c008c080bf6b00269c802a0800bcb2a4520809a020cac0074284cbc0018080008909688c800a08173750017408002080166d0020bc803c08004bd06f8ec804601b9180002037d2c00460a92480008150a18004e065c54003608499bd0000d080ee080035900c1d481ac2cbea4013802793400f029884405be4e3e50000a2126f4001e080064900a8c0800e0dbd24009008002b3009ea4804609c10ff0000188018377d18008c080007115d390803c0670d8001c080700000c,
  0x18e40800160802947019e3c801e04d1600012023154005c4b0c0400480800bdd167bf4803a08017cb0063c0803008573ef0001e080ae34f97400600689ac008c0808f6500035c803c0364fc04f608054130136c880da1638c4005e08021e900f768804408098c9000b908004102dc8001808013431595888014080029508002bd006af100240d4df8005804e258005c132ac0000408000b30e38388038088bb800187385c80016080b65f0008ac800c37914c000208108cd0001f080fa03165c004a08018d700a53880d6080384b0057b4819ac8ab08009c0805077000b50803c026968002808098a7000a088024080247908c3a0805433c9d80066080017f156d8c80902ebce4000e081b00b000890800acdf734002c02124400285bee34001a0805b0f010a00807c0800161022ff8802003aca800ba080015d30b63c803401a0ac003c,
  0x4df808002408002390542a0801a070484007208000c101b778807e08069bb017824800435d20400ae073458001208091db000834807a0220f000b208006fbab16d4814008b9119000014804009306ab00000c803819fc9400be081459d00294080180cccf00012080160f0f32048042083ddef000468802a080184d02a15c81da067da000740801613144308801c080061101ecc0805408046d301f27880087b4418001c08003a10051f0802c08025d9025e2880a008015d7001f38811660002c0022184848005008033730168e88004900c6000aa08010850173ec801e0815335000310865a40519c001c2fc964002608000c1080010108b9e9003a0fa614000c03a0d400660806f5300be808008080044900dd90803408003a90368b8800607f59c0020bd680c020a02a74800609815780150080059501ed88800a030954001e0800283011fe8802401a4f00014,
  0x86b54f000058800406e1c0001a4d414c00760800fd103d3e0832609b9b4000a0803e810390c08002b32ff4000408184fd001e9c805474a6cc000c714c9c0036d3c60800c808004272fe118802e080024126918480e4080c8e30058a481140405b40030080358d00608481b00807d3900071481580800e7d003dc4806a08002810084d88014b276c0005e0908d69000054808c074f84002a08000430800049777ab9002a086253300016c804c7df1fc000e08e905300001080300800a13001bd0804e044e5400243e4e44002e08000d302ad50815c08008ad03e118805c0807e91008480814405f498029a0801c9905d4e480520806403003360801eb2e8f400422ea3a0001a080011900dd0c813208090230127788028080006d055a2880540abd50006208074ab00bf6c82e20800c6d012278800a13ceb4000c823bcc001a080127307d58880167dde94001808002e301956c8012,
  0x80085f001f3880060806c6500051c800e08000ad04eef0802a1423dc001e0899e0003008009f520a880804c2aec28004208018a7003c3c812e361cd800a6b54b8c0236731ab000d80800a7bab1c608034080a2a9001cf88024080109303f2d0803210b04c0010374d3c004255efd800aa080062f91524483060384e800d0188c2800d2089842500002480260803bb9000f288058080628d001008801e28641c000608000e92a27008056080e8510069148004d8fc24000e163570007023b77000f84ea1e000720802c93003074808204552802d80804705012b3880400301f80062080a28b00089c80242e645c002a01af1800160802ccf008d6c800c080070900f20480d20808d23000600800e60f164005a088f6210000b0819e52cd3c027408008713a4b5c8018080074b060624804a080003508003591fb71900660f49fc00480809f61009ff48192,
  0x201d403241738cc004c080019164a6f4800e080076d0105508210080025917b6308078bdadc0013e080031d02407c800a0676b0000c095197b000018806608000c70531e48006166d400018593d900018098ca000380808bd50004308010080f4030013b0803e08f4bfd000044800a09fe400020044e00000408000a308000df4803a94002036f4c001c4f77e400560800b1500379080b810000d3014ee0819e09b0b2700000c80f20801c8b064d808292080049322e7d480de088f6ad000120802c87ee180034080014b0866a080020210bc002e0804aef00318080b4b40288001a277a9c0012080118d009a408064080004f97a898804808030a905d01881e808025f900194880c60358040018036e3c0060080004708001610ecd4d00c0080040f01a0bc82e0080e98f00299480028df15801260c3064b000004802e35697001b608052b100357c802a3286b0004408052ab003f288028,
  0x4c342800e482e1b000240af3f8001a01db340042080033d5d45d0801208001cf08007450083d5002a095a88000ca465c0000a388ee4002a08010fd00f1f880080e8138000c08028c1001af08018342b8000ba08003d102c08c80180225bc004808039bf02a01c800a08000e51959d88032080205101a644c05a081a8a50000a0814808003b90215d08018035d6000200928a00060080003b04e7a08072a41fbc0036033b5000d80800f290747a0808a02d83c00969937a000701000007a25c40817c12e5b800a821cc28008808001b102617882d00800805002f8880181193e800200830cfb0004e8801e55e43c00040807721004044802a0821c950003c0802c7b0158003003b1080042080c18b000674807049f32c003c08000c52acf24805008004453761bc802808012b3005b2c8012080004703cc788066080707500092480d208003df6bb368806e,
  0x800067105ae08062080279d072ba48096080006502743080040800233834f18806e084a2a500004c801608005cb24bbe080362cb3a4007e8079180030054318002008032770224d8803c0dfb2000300800de704d48080ac08000490800355184759002c03fa3000cc1e8b58001691836c004e08003c700579080087e63a0000c1f9388001c080003d1ab530805408014e7018b8880380802ccf000fc884c808fe507000058843202b93400180876beb00004c802a080022d0800683008a81006a0800a13249bf4804a21d4180018080ed59003088805e0800e4b007164800c7a1234001808000b302451c80200800f431264fc802a080556700cbf0800c0801777001c28804671094c009602e08000060800347044f34800c038ba4006208128e10002f8804608043570068c48012082027b000ee8800c0811d670000f081160802c7700301480280800167080065b00e6ad03b00f976401900801ec101df648300835cd4019e,
  0x65be780054080009d0c61e0804203a1f400480813c97001b6c80020197d8000610f3f4009a3b77c8003e06607c000a01b31800ae0804e170074c481880a3174020a46c86800ca574cbc0024050eec004a080028d170e8880180a5eaed000008801e080328d000f5c802408000d3080012521c5cd03c0081d5670007fc81c608016ed0022f8800e080741b001ec4802e080b66300027080180811881000120801287dd7c001e080015b0800251018d810002081943b00124480a06613d401105150ec00be6de36000ae08002a5118b248032080de410006a0802a6c0c8c000a082ee7100007880180803d43001908802c8b02b000181bdc40004803ded0002208002f5080074f005acd00147ed4440018080c8950016b4800a099780006e099bd4300001c802e047e3800b408003e50901e08050154840001e0a124c003402e20c06fc080332b0524dc80a2,
  0x190c1000420800e950a940c800408025b1005f4c801e7feac8000e29f1ec0036325e80013c081636d0014e880b608036e300710c80360543b0003a082774b00008480080802c87004a24802a04da88002808086210028f881104b60c8013c08015650028508020274d30009603a22c030a0801ce10c003080480801c1300102080140dbec8020a08b862100005c808208001cf10a8e0801a080108701d09c80285d48b40062114548000a62a9fc000cd660140062080067f008948805a08002696764bc800a0802605013fe0803809a40c1000010801249c55c00ee466590002a0266f40024187944003e0815c8b0011f8801e2e30c4007608007f7009690801832c640002a0830295000084837e19a85001221ec1cc0048d2d55c001e08008f50073a080400801bbf0344a0801408003470abed880280d8588001e03510c0072,
  0x80103d0a486c805808003d10d3d0480021fe14000340800f7f00e11880260eceb400300a045c00100806da5000c3c8056080161b007c60801808002e3006a708046081b803000a4480120801fa50aef0084220801a51001e148028082a64004a2e031800107375f8006c847da0001408017630077088022050bec008c08000df01e2a4801e0800c31019de080522c1504001a599ae80070048c48016e081f2d70002ac8284cfc53c0060076bac000a0801e950b05b0806008007bb0319b080a8080bdeb000de0801a08005db05645c800a0800161021918803601b444001408011a10b1794801c171ccc0002080050902df68802a13c42c00240802a1d002ddc803008026650ad0b48096c73ca00010212c40004a08019490038b4803408034f10010a4808a08000a308000b50e51d1072201bf2c004c13761c003608003f5082d88800803e578001e5fdac40066,
  0x80051108007b50035d5001c0800a610b7edc8018022c5c0008086475700008c80702acb1c003e2f20d001140821d15001108808a05638c00de01da380028080015b0711d880f2080004708000e50697fd004c0829b5b0004d480660801ecb00d3e0803008005950c1c8080181371f000061e14f400d20802fb3042120802a0800259007b84801449422400540852739000094801ed62ec00046080058102666480920809acf00037081cc08000c7104e38817c08001b1080049d00aa01001608007cf0040d480980e82ac016608a99fd000018807808333fd00028880080309f8003c0805227000320802201adcc000e0805e31000800800c08c578000c08120df003b9080e202427c0218a4ca9400ae08001c9b5a980802e080181308e23c804204056000324ab424004e080402103e92080ac080075700c55880620800bc30a39b48318028d5c005e046e78002408139970006908030180000b58bff0c03e,
  0x800eb72160c4810eb03a1000f0080c7e1008ed0802a081ef83000734804208012af07c828805408344830000708058080000d1b6c00805a08031610007bc80720800b89003f78803201d48c004c1524e40002082bef100026880a80801a8900192880d20801367001acc807008008832ac68480ba09b52000180843ef5000150802a0804bf1000a2c8042080021d08002690126d9001e08000f103e45480aea57380016e123aa4025208008a50c960081e0163d4000ccb8c848012218dd6c007e0807af9010f48801c080a64900027080080501e00012080042d1ab7d4805a080c4b7003238800608005cf008bfc80360800b659d1cb08036ac0d0c003a0800de77b39f08050084c7d100005080e823a18000d85c1c90002c0801c190f4a488016083d6c000e104950004258cd2400241ecbfc001608053470010c8803e080441700039482d01d13dc022c08109c00ae088c9f30001088092,
  0x1ebdc000e0803e290520f0800c08038ff0124a8801c0800af1197fa0802c20c07804c661247400260865fc5000070800c08005a71afaf88040086748018c08162d9000480817cc4392800a8080130d0079488012080143b00b414801e08001a518e36880a2080562f0003c48028b8062c00121000025739ce080a8080021d01cf50800c080438d00e628802a0800f4f027c8480060800d3f0762d8807a081f213001324809a08002570124b080fe0825def000184801e081045300054880220800e9b184bb48024080a00100018c80181d7894007401b34402f4598ec400220804787007f38800ed40b54001c0806449000d5c800e0814bff002bb8802e0291e4008a08017f300ff1880aa4a9eac002e08006f10dfb7881bc0809e3b00516080480a14f000780807f610001e08068080006d1ab6308028080018d4a1d808080082c19500008080880802719023d3080cc4fe648016408005110b5f7081620801ef7000f4c8210,
  0x5b39c800140800b3f0100a0806001dba0007808004ff180fb08054080011508001fd074db902fe0800d2b00263481ca0802f8101638881da039e84001c0800557063f9c80200bf6b3b000004804e0806a6700163080ac2a3108004408006174b11308012080111500faac804853422400045c48f4002c3cbfe400060800fd90056f080640830f9500004880300801e25012528801408016f901aba080460802273005d9c802a080bfad00798080d20800ad909f21c800e085394700004080340800067080014b05b429007208003350e69f48152080cf0700017081909722d0001208088030054248018720c6c009211f008010c0800185011a6081f8042e70035c0a9c780082ac02e400200483ec00060802a4f00417880404b3ac80006257754002c080298701a09c807e087134d000118802253aaa4000e080722f0019b8805e080021d0ee38c80500adf5400942d1cd4009e0818c8002e,
  0x2578c000608007e1613e08801e080078b0337b4806608001b708001cd0d3d61001808013ed00d970800407810800862664f40012080457d0034588058087acb10000d88020094dd970000288090081f6ab00042880ee08000a701d19c8026080065b03688080186c73d0006c3f288800486d2508000638e15400b2152fb8000e080b3c50002ec801c0e121c00d20800101295680804e080229f02b20c86a408058f900064480a208215f3000c0880040c14700006080013307236c8020aa4d34004608520450000a8801230c8ac003e0779f8006c080ecf500050080520812a510002dc800608000a708001cd0157b100543023580006080ebab00366c801a08013f9000d58802e08002870281f4805c080017f00980c8030047144003a236280003c128e6801680800107321408801a4012240036b650e8002a07b994000c39563c001030f51c002c0801999017f448016,
  0x8001cd08002f9011c410038515770000a08001af1c875c830201b3c800340804819000450800208019db002bdc80040806791000d14800e1399b8002a0801fe1002ce48006783e0800120824197000134800ab177700048190c80003208003df285dfc807cd5941400c6296c28011408036230015f0805644a1fc001e08017e1002f98802208001157895f480560b1b180072080139301fdfc80dc080017b01aa0c805a080033b0490f8837a35e7fc028c09d404000c3e412c003008007d30021848032080018567d360801e08001250a1374803c1f5d4c001c02391c004a08033d30009a0805a0805c0f006584800c0618d4002408bebfb000014801e03aed000460800dc900468c801e0800059080013d459d69006213e364007e0809395009d7880821bf114018c080224f004d9480fc0813aed00020480e408000c701818c83a2080b21300016880ea08003b34db97480ea0c1a400086,
  0x25a960013e0817daf00092c80de084a26100045880a008304c70001388008347c780058044b3800ae08002510367ec8042834d980032080154900599c82021387e0015c0801c8d011718829408b1f590000c0802608008dd003afc800a080089b03462080481e97b000140800f2502ffc8800c080413b00a0d0806c06c0c8002e0801d71002a848078080cec9000264809273b90801ea30d4f400e60803bff0021288042090735f000014805218450000060caa7c007a17b600006c0810631002ae8800408354af0004e08024060ac8003c2abee0002415f9d800560807957011cec800c024f7405ce080051100b32880200801da7002738800a6a49c400140812b2300062c801c08003970185ac80180786e4005c16c4a4003c080035502c62c801c37fa34003809959c00061b2e3000040800ceb019a58803e68a8bc007803e15c005e,
  0x80335f0006e8801619a0dc003e0803bf50003e0801698fff4006e75bf38001c080c461000420827e0804a230024f480340246fc00a830bb8c006e080007f076cf08336450b6c010208003372388e0809a3faeb4004a0800199738e4880600800d8b00159880e22716a4001208000470800445119af1001404bbf8004008004b10e57e8803008000fb08002830255a9003c082171f0000f0800c08004e1020658806e8b17a4000a02653800b00800c91002bb8805a623d34016c08002cf0a520481e2440d58000a082387b0000fc8006027c180020834dd8000a0809a61002f7c8024057f54003c02aa7400fc08013370038f480c001e5f401ca026cc801b61a689402d00805d65002b6480161640400014080a4e100903880040800d2b08bd108012810e94001e081e5bd0002708044080032b258f288046080035f0ca83c8026047cf000ac09e1d8002c,
  0x2eec0005604c34c010e166d6800040812707000570802408021130057a880485d5a780008080006d051478801808066f50139b8801e0ec5ac003c0807655019ed4803608003590053c880040821fc1000390807a08000357f1cec8046034bf0017008015d700101081f60802fed0120cc8018023c7c000c080ba0700704480660a3530008a3a1c040606080006d0be8f0803e3f268c004c0800f4307f044802008071210013f4802a0800083070d0880180829f2f00009880160804645000654801408005650800607006b6d00541d251c00120802719000928803408004a9060cf08014080087124e12880640275a0001a08014e7061e0480540800cb51c6214803a0800c8957c690800c08056f3004bd88086080136d000c64800608006c584e5a0809a0866ac001e042990009805384000166b235c01400805e45001654804608109db000d6880020802b6d08e6b4807208001f30188e080340800f6733286880f8,
  0x2ef7e80012049014003808047050005ec81fc0800685002c3484bc0801b3703513c80141b0a4c000a0244080024080000b6c903080260801b910020cc8034084a6d100003c8026082983f0007f08034080016f009b28833e08016930060f4800c085a9bb00028480123ac730000aa4496c0002080cde7000518801601d514001e08d4b0006808002dd08dee080cc1ff618002eba6cfc002408013270017dc80262b1c4800a217d50c0036196948006608008bf33c3f4805408019a90061f4817a085fff30002008034550128001e0800a7f012114800e7595c00138081a3d1000eb080fa0804fb700218480e40809a7f004a3480240ee71c016216321803ce0800a130106c480e24eacf80042964aac0030080061700b934801a0806c31018f7080280896ae70000c0801406bcf8002a76ca3c001e0800c25014bb8812c0800e2100109080a220d1c40016,
  0x2146000b2036e3402480ea4b4008801c85402a88febd4004e0282b00052030444000e1ae0d0004c08085fd000ac8802a0a73ac004808008ad00315c80a80822c37000b3480240801915075c6c80e00eaf8c00b4c747a401245eeeac006808002334964e48010080aa6b0001bc802c05afc40016080008942bd78808c0812973000460804809b621b000010810608012bf0054b48080a386f4001c080059f0614f4800c080017b0136ec81e808009f502914483e20800f170049e08012080008b080011501992d007e210f00004a0822b110006d480240cf0ac005a08016f7094330801049b570006c06ba4800de0801f91084804807e0802ff5025bc0808a080035900c32480320d832800160800ae5194ed4801e03e3a0000808059e900ddf080640800089032c88801a250dd4001e7b3f88001c087db97000060804843e570008008000c106f2b0801c,
  0x80591700e9c8810601b3b4010401dc5400540807a230134548006080065500479080160802fb302ef14806c0ce25c000e10c2d003deab14bc01f202377001d4080020b0548088040080011b0305b880aa08060f5000e44803ac4cc80000609372c1000024802a0800049031ce0801e6e86740012080007106abc0803608000250741848014080ef2f00356c8024080332f0074b4802808010790fe82c803608001f301cb788014cfeb0000460804679024e94801e080647500b208807ea24b3c00ae0801b31093ea08092092b6e700002c80c0c1bcf400360798d0001008075a1005eb0803008054d101eb1080320807489005d9481320818271000328805a08004257260f480a804588c00460821b810003a8800c082be430002a080720800047080065b04494d002a180c18000c08011a7095df0805008044a500cd9080a00802bf3000ed0804e023514001e08045e3000d98805a49c5b4005c746ca40186,
  0x2f5f0002408000471bfe0880bad31534017a01e7a000602f58e0001808011c300b7b080ee846b4c004808001a516d784801e2a56580062019fb4004e085d053000098800408007cd013da0807e164db401da10017000ec6ca26800ae08791fb0000a4839a080035f004788800608182c900102c8012c5b968007e08099bf0017c480325c96680018080b141007f8880343391e0005a2d9e34009809332c00a8080958f00724c80341706ac001e510c78000c261ed0004a510a24002e0800463006840802406e6b800f008007eb1c91e881160804561003344805478ab9400841bbc2401da6577d803d608057d1000fb4802c0803d0305c0ec813005f07c0018bd411c0006360a08000c6c1830004808001851d30408002227944009a0812cdf000108805c304df0005e0800191080032902afcd000e,
  0x8b9855000044802808007ed03e664804208005b30c3e40809c353ce800120804d0f0002dc80900803805000aa48038180001754a294804c08000490368048038080ace70006a480400d0524004a0800bc30230a884a808003d70128b88026b02ccc000c080cd970002448004a8cb1c005a07e0d800240801b7301d8808090081bc13000120804408005d10096e880c00806ffd018c38829a41431c01020800935001e2080220a4a3c006c0846caf0001a4806c0825183000114803c080154907b99c800692986800080804c8d009fe8806008128d7001058804c0818eab00204080568a8fa4001c080159b026b5c803c0571740020080b0050003d480280f9bdc000c0802f510a7acc8030080051500dd04803c2fa8640026040a9800421d122400100807c67003cb4854e98ead8019c0805d950169e080a2080021d1bfaa4804408025ab001f7c802a08003552297808016080014b18f7d480060804b49001c98805c,
  0x91a0500078080f01d00028080fc0801433001808803a0800e090042cc802a08914ed0000c0802a08106bd00027c8014080061182c8bc8010d48974007a032ed000100802b2700b79080603110d000124b05c4005c0800373c39d0480d0019c8c00bc1820cc000a0808fc900034880a8059208001a02a52c0180078e0c011e0800b47001938805a1f3404005017cee4036401e3e4003010cd7c000e08000890eb4908088269b200020254920000a080c2cf000444802002890c00180801c2704a1bc805e08003b3072360802a080107300222c8006080061108250080620aeb6c0010082a4cf00009c80a406b5f400f41dc19c0332042bf8019e2c915c004c0801297147594805a080004906ae0080080837b55000290801e082605d000214804c052e24004208000171354988194080033d015f508058080011501f74080080800bb7023b90804e,
  0x764738001e026c3c001c01ed8c003808060230002fc80121719e0002a59af2c00c40800f290dc62c8048086e44900006c802a080067f0077a08096080017531326c80442009740060577b74011a0800c831ffb5881983469e800100869f2b0000488096080549101263c80240d032c003608044290004688036078144002077cfcc002860066c005c08011f5278f848058080a4b90006cc81760b7388039c790300000416bbb80020088e6800120cd9c5f000004801c08008593813b48084b2cb6c0048033264006c16881c003c079d04001a0685400034080007f078528800c080005906a140809e080042714ccec801203ea20000a080020909e4cc802a080983b00106880aa08001af00e8e4807c16ad84001209b6779000018806c0800ddb002df080186c3a8000120800db7101994803c9ccdec017a080142f2307308140,
  0x859e63000150803647c58c0024316074000608058d5001ad080360a112400240804fa90005f4801a0ca55800180eeca800121f693c001c0800e3b2ed7cc808a08025310233b880060833c3d00018c8068080153d3054048154126654007a463930012c0801421011a5881ec082473d000d408288080ab0d000190801c0800551005808803e50ae740052045078005a066354003c3b06c4002a08032f90021a8803c08086a50007e0803c0367f8002c0f3cb000060801df9000bbc802408185f500088480760800d01001350803c661d58019208029bf00a08c80080800aa92bf2048016dbd4b800800cd498001e08033f108cd1c80700800ffb30224483360800829909330803808000ef071180809c0800d8d00602880d61921ec01627dd978005c10aba000a008007ed0f2ca08014080025908005c90082e9000a08029a700b1b4804a51c1f001060fd764006e,
  0x804e0b007b2c81ce08000f102537880123b2b04003408000ad0221dc807208003e50e89c880300a975800304f19880032080b3e1003214800a080098f00a410800e450f7c00a0812a8400123ef370001408014990999b88016080315d00087c804e080cfb50001208042080108528cc8c801e08004817b1320803c08004ff020dd8802a080033d01af04806608002cf0a4238801e0801e4d001a3481ac0804627000334812c0b04640156081ccdb0013308300080086900ac308034074c280002dbe3b4000a061c50000808000df08000f1015a6103a21914ec006a0803d19053208801408017e101942080220350f4000260fed80010034a58002a08067850003e4801222074000120800871009b34802a08001190151f880120806ee901146c80362503f80042082181700009c80540803dc90029c48078439aac00200dc024002e080005308000bf43ad01001808030cb000b10805a0800e8f00132c8036,
  0x800d1f01828881e61998e40026034a60003c0a24a80018080291100230880a20807303016b7480760199f8005a09da04000208001df0e0930802e0804bbb001644803e070808001c08007e109fd80800e69a04c0226160b1803a808031030007f88032080032b0093bc80281814c400141cc154002a0816d7b000ae88006080079f005e1c800c4964fc0004080023308005c9008cf5000828b37c00a67b8850012e08012b900328c8370083e7170003fc80180802a01011d0c80380803a27019c1c804e1a1fb80028302868000e01f6dc00062a9f2000220372cc009c029c940018080032900584480ec72434c03420800f670f60f8803c080510b0036e0801008001bb024780801a082a83f000164804c1dec8c00a20c6870006208005cf03640c805e080503f000db0800e02e8dc00881ec63c006264a600009402d8e80062,
  0xdfab0008864f3e00314082204b0004b88066304f2400100800347579b94801e081e4f9000a50801408003df13805880340800f0b094680801208007bb0129e4801e0800a85af06e080e40800313042a3880b008e77800060800af10295cc801e08003710081b08094080006105d498803811e328004c08003e5032280823c28ec58021435676000540528d80018080075100aa58800805c3c8003c111e80005a2acb14008a11ca9802040800e2700b39081a20806fd300060c80560800199080055d01ce41001608382330000b4805a0a2c6000322a9644001608039b30003f081140fa45800021468c400664638e8001c080014b0a1220801e0c402c0014086599500006480be0800a7504434080c60807741002a0c8290080085302e5dc80060806f79000898800a4e896400783f0ad40014d93f3c006608005c9056cb08006080524b0044a4801008002393640448096,
  0x1ef98004204b854000401c20c0050080545f0002cc80ca08002e71f7e98801e7993a4007e08000b3030cf080d46e25b8003c04037000be0ab81c0026086cd670000288066021b8c011a0801b25008ff880b831f93801fa6c57f401020800a6300790080c6080007108000830706ad005803f9540002080064d6af7c080042c7d08004e0800335005a2480080801583342a4c820816b174003608005570094b080600816d8d0011d080ea43a3ac0132019de80030080cc8900019880380820a19000f988090080c51b0002d88004081e39b000660800808003d16300b080300605300010216db0008c2ef5e8006c07c5e0000c08000e9321758804673b0e4003608006798d33f0803e08007370071d480d00518dc00960474d8028a08001a301e6948042070310009c08160a90011a88012d076e400ae5b2898015417c31000b0,
  0x800185080094d00a855002608134bf003bf8801218b26c0004080132d000bc48042080008308001670344b90102196b5400de0800529009fd88084080007f06fc30820a080093500246c801a0804f7b003bd880ca01b93c00080854a57000104800c10487c008e08e412b000030803208048c004208018b3000b18805e08014e70071f48014080166d182fbc806a416a9000b6080142100bbdc815c04612c02262a80a00080080321d03b260801808002ef0352308016080005331416c806ed39fe8001c12e8b00024c9c1f800920802803000c7c802405a9ec00a0c2e58400480801093078fcc812e022a50000a0803c7102553c80800823df5000b74801e0831e59000380800a23c34c02b40d6d24001008012af0983dc8036080017500c2b8801a08002ab0148ac820808001910ef8bc80ea080024b0279608092080cae5001fcc8208080a55b00297c804401d05c009a0806f8f006b10800c083f48b0000d88008,
  0x8016190abea0805c080c83f008b78801008009a902548880420803aa900048c8206080f1ed0000f88076080008908004a9036b65003c080e933001c5c809838b8940028080043f05d5948008080d12f0003ac80940801319035f7c8006080033500a4d0803815cca0003a080045505861486240813951002b5c8008080184d003b44801008003f1c263648038d246b4003c0800fef02d71c80282912c4003033486c00320800d55470b188006081399f002e84800608368090000a0800cd843d8001e07d86c002a04211803dc084f5bb0000c08026080585b01aa2c80366dc8c800300972f800520821c0100009c801408e0f7700005c803c08091bb000b44801c081f8ad00116480060ccae0009008001a300a2008026070a4400401b611400920801f4b001bd080aeb58f9403be18502800620c13f4004ec97e880010080100f32f8388018cdf8d8006608001fd223a94802c03803c0028,
  0x802f7d006c78847a05391c001208008c30058b0801e0810d530014f48066080006577bde880ea080586d001a6482d6231e28000e08002ef080049d00c495001e01f39000060fb054004e01e7b8000c080511100113080280803d1f000b4080027aa71c008a08008150131c8802a05056c000c0608b4003a100001d080003525a47900080805a130040d88012bf515c003408014a1012a5c8066080123100b520806226bc7c0058d2be4400420800329004cc88038282a58000c717160001e0806ca10005cc800c1604e4009c08048b9000604801207267000ca0955ec00e008003730a858c803c4fd81c00422f2ba000342caaf8006202cd1c00cc08006f700254c849c082d94100011480068299980008066dd80036033d3c001e0621a0000c07a2a8004e0802987009b5480240800eb70adfa48006080e621000958810c8305800030,
  0x80963b0009ac80166f612000302ae4c000560806f9b00055c80dc0809da900dd4c800601a8b00018534d20000807dbd00006035f8c00608245b40042039bc000040be3c800084a23e8002a8d1964004c0ba7d400c8591f14009a0800f07012d3880360805eaf00fa2c800c0801b6b0008ac80123483f0000608025d9000fe480380805f3b002abc8016080156b2e507881e2128954056e03a12801c81580880014121330000a23184c00184a9784004208007cd2d868880da08319f100037c807c0802513000a5c8024080295d0092948020080003d03a5ac801e081b67d001a1880300805a67004978803c2b43c0007008001af064e608012116ba4005606dcd00040023d90001e0806521000414803201a4b00004055068000201a6b4010008010b1001644800e13bcc800420801093116624823e,
  0x80038fbfda808006080047f02592c804e7c2648001808005cf003348800c08038d500bcd0800808009770041808048050e90001c181ea8005029267800482238880030082c3db000328801c0810079000e1080481a4f6000380812ae70003b080a604afdc015e3a0d4804a408002c513daa08210081762700028080f00800e570222e08004080276b0017b880321b76ac001208035d50006b0802808001fd11dcc08012080f2bd000b04801e08046d302a12080540809397002cb8800608046b1025b84800c0800c9d001f5c80060d7568004808030e5004998803e0816987000194801c02180400d29b0fa0003088e9c0001a12e164001e677c9000462b644c00ba076a700014080887b00048881b60816a5f000ff4809c08001250a111480640800b9b04aa3c803c40faac002408006fb6bff94802c0800095022dfc80041601f4043a0801c4f097478819c0800f172d5d308092,
  0x2b0f980008091ca7f00003880d82a18380006080329901499c802891bc8400ae0cddd0002c08052b1006f08801e655d140028482ae401f8278394000808018eb036d94800c05cfec000620cba8002e04ca6402ac08017e1098214855a0801d1b003f808024497a98005403a49000062174bc0004080035f0263c480240802e370a03a4801e0ed7f80080c87bd80048080123104dc1880041d44e000023f06c4001e0800d13010220808e08008e9035c7c801208003d10578a08084080079f03592880480800233024a08804a94e244006001b6a40088080552b00c60c803208003fb0a7f80807c0a1e08006208028130086bc8042080021d08003370127c106a014700000440800b990147e880484f961800043375600018080606b00039080022e349c00100375b40026215ec001068b4b74015e0d3748007c,
  0x1997f400fc0801f97006474800c034d4c00bc080b747000ac48006396ef0000c08001150800151021b39001817cb28014456d8200016080fbf30038f480da0d3c0000040511c8001408005d1011dd080105a3c9000200802867000b90806408006a16367f882069ca4d403a669945000440804fbb00f2f88016a1bf5c00120829e75000d9880180842101000588804e44c97c003e689e90005a71117c002e080179b01572082c6484f540090a2440c0010222414003221ff7000360197fc000a0801e8f0c9cf0800ea31fcc002e0800821019ae8806c0802807001e60803801eb300066080012509c6bc800a08151004f40801139001f488106036bdc007208a0de7000018807401c75000120812a7300025480166390c0002c051bc800120801e2f02ede48052cb5c20002608243130000c480467066980030,
  0x83d7f40070080be1500014480240bbac40068080016f02b34c864c080254f0018cc806003528c00088509dc001001f50c00300ad00400140800ce30f71448082db61f800120802f29067ee4805c08035330006ac802e0801f0d10440080c008003732adc80802a06978c000c0ccd14003808001cd0bbd3c80049771cc000e10528000b4080260f0da84881a429f510000408118cf0012d880020805f1100098c800a57b370000e0990dc0024081276300110c802e08135230013b0802a082ff95000054803e080a26b0002e08076032814009c080c347002a54803e080078d02288080300800eef013b2081807d17a0033c197b4800e4070de0000a057c5400840801d5d0015cc8072273de0007e448734003009837c002408083ed00771c804a08008f5001da880222dfbdc003060381c00b4395364001808001a560f81c8114,
  0x80035f013da880487d93d8001205882c00820b6fd0006e802604005e0800c7342dba8810207ae4401340814dcb0001cc802208002e3007638804e2183640006080102b0011a0819e082221900090c81a4083e7e50000848474080f5b7003b7c802008284890002248054080201d00244c800c1c9274000a08000593d626080080801ec7009f708006080052f005e0c806c0800c250031e4807608000ef244140800209bbaef00001c802a080cbff001a788010cf7f38002cd3a990000629368c0066062f180058080568901a83880440850a0002e080477d01c34480860800e2141f82880040802e07027630808408006470269e882a2083acab00004480840894c8d000104808408001b100cc14807e0800167080037301590900d88d86f8002e0801aab00fce4804e080030103cc90800c080a35100025880480a81f800a8082306b0009d8800e093284009a0800239106218805a081012f0001ec801a08001cd37f7c0807e,
  0x957cc400880c2dcc00080804dc9002f24803a080565d012c78808c080254300f550803c080072700ad98800a08007f701fcd48012195720000c080006d045df88032035c8c00160811bdf0013f8806002a0d8008c56b7200054555a8800300804945010478802a08000ad06496c804e080062f41ba6880ea096349500001c800a036e4000780800047091a10c042080037700b61c805a081069f0025f880a20800e4b091a0482220803577000930801e080b76d003b348032082c4710000d0800408008e1049f38802019fa980028019ff80062091d6c019808031390630c480be655e7803ce045e5402100830b170001b480100801e13001d1c802c1f7b7c000631f048000c08001c10fdd90800a6bc1b4000e08006f1054160800a250164008a0238f8003c08028df0027c0802408018d7006918801e0801a2f0c62ac802c0800d030158848028080116f10574480126c9b700014,
  0x800f25002ffc80dc080010fa352c4839e080429d000bc880b80257b800183899b8001a08000350800139a5ff95001e0542a8001608054d1000f3c805008005930213f48076030bd00036082d2510000e4809c0c9864025a083e5e10005c880ca080a83b00132c800808014bd1b7aec80481542d4001c0818e290001a480200801169443404808e665a90000815c6a00058093b70005c1b4ee80006033fc4005408006a101ca14802a13967000640801f990044288230082156f000448823801f7580012080074b00ca44805c08005a7077d64807609c9f0006e078cbc0070082261f0002348104080844f0089cc806469888c000644fe9800063d785c001e06963000080bc360006003c76000f60801e950016c4806a08010911a09a0809e6d4b94002201bd200044080010708005cb00e6c9405e16f164004e082df590006c0837a0808d79001ea483a8,
  0x8f8c8005c08005fb024680800c0801d35104908801c08030b9028b908036afe0fc00068b990800200bac68001608001a30328bc806c080015b016554801a0c76c00100080075503ccc0808c0803119001168817808004070165a880c60800c9100240c8024080f9a900171c809e080047f0116788030081d5210002088016080199302c5bc8014080169f02f5f4802e0824b800b011f84800d0045348032603ff7c0006088726500004080fa080120d0ff234808a1cfc9800146bd490006c081f85f00129880dc637e00002608070790116bc83d003d704002c080151133c9dc80226e074800060819fc1001104806008006df005ae48060080491900657c801408002a109257c805e14a22800560800133a17afc80180800d55004774800434020c000208008db02c560803a1c26fc004a041408006a0b9d9c0002136dc0001208253d30001ac80960800f7f01415080d2,
  0x31c9dc000403efac001e08169570000d880260800bb70039ec80125abd88001e080dc9f0001f4800a312108007a080094d60f40c801c7ac9ac004808ef74000239503800040661800018101010009606c15c001208054f7006900802a08533a10000fc807e080827b00a17080020800925046c6c82700957a0b0000348528080321d00119c8126080038b1d8f7080460808ddf0069fc800c085782f0000b4800c08272b900015c802a080316d02f9a0804a080174100c17c800405f6ac00620800b8d00c1c0802208077e1001c14800608002e700a5f080540803af305de88805408064f101afa0801e031bcc007e3555d800680808ce300080880100801e89006168800e84f0740006261b90000a0802173003eac806c52ce54025416677400460808e5100033080360803173001c2c804474417c017a0803fad0018b880969b5e2c0246080357101207082440441d800a8,
  0x8024af04503080140800557005d28803cd66f300088080843b00024080260899c3b000074803008098bf003afc80304dcc5c0046230aa8009207733c06e4080207d02fd5c81240800139080021d0e80bd005005a424000a08000951ffa40801808e11000a808995810000c0803207d48c00160a75b0004208000a311bee4800c16f8e4009c40fb9c002a080078d6531788068080032b0188988018080d6610020188034080356500186080024ac794003a0800c9d0047b880800805189009fb88046094b83b00002480020800aa9018808800c0800223021d008016080116900737480362083080018080955f00f6788044086ab77000050801e1c645c04800815daf000664834e08002f9008f18803408230cf0004b0800c30cf480012080010f0742d4803001ab5c000698ab280036080113902c5d480180800fd3037a7c8060b4a5cc00240d404c001e0803c29003a68806e080029300e7148060,
  0x802753009b3480120815bab0000f080026968fc000a08019a3011a188008080031d0a6e2880cc080082300ac90801c0dea68005a0fabb4001208000d30682e0802a0800bcb4b6f24806c0800a611740e480f065b404003c35811c00181d6d3c002c080dbf7002a8c80341ec51c00480800665006c248002080024100d4d8803cb43e20006c0800eef000f88802e080021d02012480060822625000ae0804a0801709000e8c802e08004a3da42d0802c0800a6300aa988034080003d26e8f080540a13e8007209912bd00000c801e01f7b800b45c7cc0002a0ddd9c000c08072e3001fec801a080124700356080c001b3a003a60801d0900450c805a082db39000120841a08010910abc6c8092c38db8003a7e803400320814ced0004d0802885c0e000fc029748003c08005e79f28b080120804d5901fca4801ad7bbe8002401b2b000160b2b3c00420801dd70016208078,
  0x3d6ec0001e044e14007e08000b308004cd0453d9007208000a302dcb4801401a24c009a08006b90be248804e04f77c005008006df00328c80122261d8001e7afc2c009c0802eb704046c801e08038570100888030081624f0009588016112f44004e08c070001e0802bcd0756b4806e19a94800340800d690010b080900826b3f000150806e08003cb006fec803c18e5c401c8081cf010002cc8406080002b098a0080140629c8000608055070093bc803a09219d3000018805408032d10047708096148104015201e3200048210d30002a0803607000554802808414590000e4807208003d702fc288006080062f1cdbd4802c01c85c002208038dd00e160801e08657370000e48042171ea000240802ec1042378802c080009d3ba7c08082080337901beac80860801aff003b9080dc0808eff004758805a092d8bb00000c801e095bf8007e05e11c017ccf9f1401f80208c40028,
  0x8021fb04bfc48036080558500067080343e97a800121e1a1c00140ed7fc00060761300016080a83700369c802682a738000683abfc002431027c000c5006bc004202af8800c410000130800065a2006100d80816df30000f0832c08556150002c880280827101000138800c084ca89000030803c0800089051618801808022db0092888038d6ba8802ce054ffc0122080016702ed98803c080024b0cdb80802e0801807265dac8024d892ac0014080570b002444801e0209380022b76e1c00a4080017509d03c80120e2478006c0b5430002807d3a0003e09cb44002a0800b15012550800603c754009c746f140040080035b080041b0080c5000603a500010808000ad04de50805408169cf0009488012043fbc003607ae380602099a9401e068c074002e089ad8005c092c20002204395c001411546c009a,
  0x80e629000f288028080188f0016f8800208018eb1b584c804802d224002808011a11950fc801e09b52bb000018801a080045505b3c480a2080253d003c808066080170f007754805e23929801a0083bf530003f8865808009ad0266b8805a0802209001d04813a080017f08002f904d42100460800617654cfc801a3bc420006047b820002e08007bb01e03c80140803eb901d254802a08036e30085d880304029c80028081040b00034880120803d1f03b37c80144a212c00222b45c800380800a8500224880282e8798005003912800ac0805f990006908048080008902f700805008196990012e0801c173fb801440eb1a0045c01aec803b408008db5b218080241adb8800060826017000474800c4fae4400560801d530009e88006080c0ef002d7c803c080041b10199c804e068f0800240800c91029f008010080071f9022e0809e75cf1c001e0804ded03fba88094080235100ce408050080a5290069a08012,
  0x80006b08002c5118e61004808001610800251084271000603f51c000c3990cc004408f134000409022d5000024800c02cc1c0014082f6c000491a724001a081289b000f2080f6a403e403a608392d10000488012080fd97000c3c8006080207700fa388002725f24003a0390000090080004f080022d10b5a1003018948000d4053d98001208007db0047cc803a08014b7085ec0800e19e02c00ee0800a5701a38880e608017e9008f0c810e066ee0001c0960e7f00001880a27d07e4004e08017230e6ec8806008005153707e8802c06875000180df90000660f36ac000a0800a75002ca08026080da1d001b14801c5f0064009e080098f035c20800a08010af02795484ac4175840130080062b00c99c804a1f8400003a08002090e883c8048080025905a18c80202050ac011e0800047080016709858100200822421000a40804e86b67c000408001c998e6d48008159ebc0012,
  0x5544340048080062301c2f4801c3577bc01620800abd0107b8851c2d003001b60800493998bbc80984605040006080014b01b4a88036058e4c00a808258c000a080155f11afa8808c435260000c0819f270001e8801e0c3e6c0066db278000183e0b3000220800a9301a6ac80ec301abc000403ec1c00080800371004f4c803a0801aff0909a880020300d40054057494000608009e30023f080782b2500003605165c001e199ac8001e181a440024787b3400520800115080014b1414b100bc08017cb012958801c08002830433808024080b659001878802c08003dfa893e080968126d40046a9f66800060800ec33567b480b003a2dc023e0800ce300234082d804a5f0014a07b07403a8444934000a08007cf18613880661b0f6c00023c6988001c083de1d0000f0800808537c7000080802208075a1001ac4804e,
  0x175474001c085161900003c800c9ff4bc0062080002916a12080220809fa3000234809208097370003e8803a893754001e08012fd004c088024081ad19000540801e097a8ad00002480c63d3428003808012370010e88048085ed9300002881742637d000a00801f75001890803c080189b0022088074080561702b2d0800408c1e1d000018801e0e1e94000c0800bcb00177c803280ba900046920d6c004e2767980026040b14059e080074f037f8080388d85300100a62cf0017a08039a706297c802c0800e7d36a294806c1fab6c00180801999050bdc805e132300002a07a9f400ae125910001ebde94c003c080174102bdc4801a09111800540801d6300554080420800c73146d4c801e949d0000361d9fcc0012070cd00034322608000818a8c8004c0454e00014c368980046085f3d50001bc800c081ba13000d5c8050,
  0x80959b001d34800e0800137080015b038ea90034b9c850000273bd84001208000bf08006cd01fa19005208001b1d6e1d4805017cd7c002a0801319016310805a7f8fbc002ea31e20005a0800acf14193c80f2080040901311883b81b9fd8000e080800b000d6c8612081ba3d000238806008004250326f8802a08004d513c324809a08001d308001eb012f3100420809f73001c5c801e080259305d390801e0800089103efc8026092a5800240850215000080801c080118102e9f880420807dbf00ec94801808006a1018d2c802a74334000180bda500038201a600028ba64b000500813b2f001f10800609cf0db0000148070081244b0039548020080403100b00c804e0a3ad80136080d427000b1c811001add401c6a826d001280808c1700c6808024101eb8000a08006fb04c0a48020080c27d002cbc801071ddbc001e025938000e528bb40010080074baa1bac8074606794030caad43c024c,
  0x839ce30001f8800c65eaa000140800551a1dad8805208000b3023b7480aa08003f50800593004b8100be08003d100fe3480620800035087dc0802808006110716108050082cad700041080400801279037dd08114080bc3b00250884580b3f143000008819008034ff00dc08825a080ce2f00124c804e080d01f00068880100acfc8003208001cf0481cc80064cf6780036080303709af7c803408003470184d480b62870c80012080042d03f2b48030037264002408dc94002808007e100eeec8036080006b080033d031f5100540800665006ee8803808023bf00168880109b155800120a5144002a08128cf000480804a0800bcb2ecfcc8004080043f11c61c8002080813b000760801008002cf066e40800c081e6a10003188042080080500a05c802c0800f7f48c8cc8082080501b000df8857608003e50c015c82168687d003420801247005bd4800221f1d8000c08008dd006a3080104fe9f0003e08014b114102c80120b111000060615f40028,
  0x9275ad00000c8032b2b838000a168c8400a8081553f001254805c033a3400240924561000014801202c110007c0800329008148846201a67c00187a9f940032088d457000020802a08034190029cc80120802ba90173d88018a0469800b2070c740080624a240048080026504f7a4803c08149e10003ac8048086a8d7000074800c8820dc0004080024103990c8018080642b00315c8024089fbe300002480961354c8000e547ad4003a0807fb50019c880b608055e700fdc4813e0806673000c80822e043ccc001008011ab01779c83d4388fe4008a5563b8001ea8c82c002ad304480010080007f08000c10d0909003c08004ff0398a080d2080286700891c803e08534c700010080100801021046fe0806001a76000b0022c400048085419f0002508082931cbc005c0f72f400220935563000030800e36ea1c000a08011832e9e0080080800a7ba7d050801c,
  0x809575000dc880060800cfb00348c802a1b721800a2092a6c00200410cc001e0779a80058080003d08000670944e900307387c80062080019104dcbc806a0804c9900051080500801f970007108054aec8c800ae0800577019dec801c0800e7d00182480661087f801be08004195c3dbc811a0802acd0231b88082080189d02cfc4805a08033a3003a20802a080b8750001448030cc1e9c000208002c500ce9880a00834b5b0004f8811a08c7e2300005483984eb5fc000a08001c90161d080241aa5b80050054088001208007b58d42c48006047dc8004e08d11a700001c80a6080100f1c18508078080a24d00ab00806808086c3013090803a0802c69038e8c804402179400225d9150000805096000760800cb3001f7480422e13700080083f46f000110802a321224001801eea40028097c8c00a21826580158a5894802bc080580d00207080f6047f040054,
  0x2b110004863090000f80803e090005f0800409053c500004880381b22b8001210c0e400823a2030001e08005d5024264803850f954002e02677800860800b470a0c0c808208001f70092588042080263f05616c802c01f4a4007c0db48c009014af9c026a084d5000180800067080013d0424e1002c08007130217b8812450d840004808024170065108204080229f00da588294080003b08001070a5601001e2920ec005c08000470800059c4994d0066044cc000460800373895f74803804a6fc000c08007610074548048080c9530089ec805205fa18000801de180012080043f050e9c808401ac44000c0802485015de4801208004a320578080640828de1000b588006084863b00006c803e176510001608052ff004b54801408004c75608948042080079f3e70b8802a08001cd485d64802a0800443038cb080b408027d10005d8803c0812fcd0004f081680810f61000100804608160730028d4801e,
  0x6d623000200296f00046080015108a024803e08008c3019178819e0808c27006f4c8070080017f0558fc80aa080010d012f98800a08004fd0bd9fc800208e9c0000a0d518c004408004493761e48054043c5400224e505807c20802a4f00588c801a08003fd00460080341e3d98003c2920e0000c08105430057d8804a231dac000c176eac0028085f4d700029480540801b5504e98480061f6008000228123c006611846800120800827057af480068bb86800540807a4b0025108052080214f001074801e0800527030870801a941fec00180802fed00889c802208017f500cf78804a0806caf0162948042080a37b003650804208005110045f4801008003fb035f348036080121f004e0080120800dd542c894802a08003df0043c88182080169704004c80ac0805bd50002ac807e0800b1b080c7081fa088df9100002c82d6050ff0024c081b8cb001958800a0f612c00140800e876caf6c8016,
  0x8016550328e08078083486500027080ae08520ed0000cc804808187ed0010d480a4156254001e0800c9d001d00806a09813c001e06fe1000860801b3101298c81fe47ab6802d608000830800445027d650004081f55f000ccc806608017f309ab78800e0800377080078b006eed001006f2ac00840800db700422480a808000a3076b24804817913c00660800dfd0f7ae880da08008ef001eec80de070318002e0d1484003c03bb8c005a055c80001206b3c4001a7309e8005a2f2dfc002213eff0005408006a300592880260a1f1a90000148084056bf4003c07e8bc00161c6410006c1a79d8000c08000e308001070680a100360801b59001134800c080fbc50001a4807a131ee8015a080018d0156cc81e628456802a20870aa70000f480462c5518001e4da11400a40839bad0000bc802e09c9a801220800f0d05ceac80340803701041b2c8002080040f00aa68801c,
  0x81219f0000cc8032080431f0301a8815c084fe2300010081d802bef0001a0807c1900076c800408002cf0062c4806008002bd035fac8054934f74044c0421840006080539f000938805288263c001eda0b68001408031c701520080100c9060005434063800207f553801ae0809f5300051c809208010c1018bc88058123618001e080031d0800869005905003603636000020806c1900110c80ae3070c0005e15a7dc006009ec9400140321c4004c0edb04004a0795d0004c0801a2f0012d8808c067f4000ba0800d0100eb64806c08001eb0800257029c750016080446f018a38800c08024df002010803e080013d015b5c8058080021d400d64801a088098d00011080280802285012900803204037c00520806409000528807802f058004e15d3d40032c18b480004082eccd000600802a0240e4004a0a5f38000a0801b9d001c7480980390bc003a,
  0x905a4011a080013d046480801c5ac3180008080003514fd98805808023630016388024099240005a56aa8c01160279a0000c08056d50068c8801ebe825c001e080078d0039108096062e5400220800d81007920806672e0ac000e8c235800640800517002bb080ae080319900df1480068c7a3800180801345008358801408021e9012490801e08009a922eca4802a080015104d62080220886d6d0000248030081c41500009c803e08005090cc7c08088027c90003e36cfac00460803b5306c3a8814c0791500004080388f036f1881c826c478033e080145900452c82440e16fc0126080020b144138805c068a1000180800a21001dc0803008002814c41208012080e98300026c803a040fc8002013a3a800160800871013c448038081710d00019c80fc8b3ea4000a080028d03426080a21e045c001e172da000240805ca7000d68804a08165650013948034,
  0x51cd802d21349bc018a03acb000621ca36c000c17c4dc00465e0d2800a8080002b08000617835890048314268001e01a4cc0008080259f0071448066080017f011bd0802877e0e0001e0b030400421573e0006e0537640064082cf870000b4809002fbbc003208008330961e88030082465f000068812a1094c4003ca76cdc0008080115f00955c80ae0800493004b20813c080009503b1d8812209bf08b00001c81fe086f14f0001e8841a083127100031c802e080357b003d38801408015d7008150803a0800581027dd4802a08005d5011118807208197b10000cc801808020c50007a480020803df3000890804c08022ed1324c8801808055ed000858801a59833c00360803bb903dee8804608023270031d4802c0c172400164ab848000c05da800030080d36900096080c80800305080390815651c9a400163e5ed800a808029ab021fd8816808035dd000b5883f2,
  0x820af10011bc8058080038f3fd1f4800602e5c0002408227c900007880444c0a5000360238b400160960a7d00001880e4080015d08001df04c89101ce080080f0a488c802c48c7fc00421337c800360802c9f002804809c028e4400220803455004e90800e029bcc002ad5fa40005408000f1016c5880d202519c00240856cdd00005c804c0643d4006e080091d005398813608145c70022ec80e6080cf55000a008298173eb0002608451250001fc80063c8f68002a08d2e7b00001480188ce6ac004c3b40fc00189c9f84008a08025190c07c88026081abe500105480120800329052b38800408009f7d9b4e08002577f6c00280801e0702fe8c80680bcc5930000048042066658000a0800e570086048056080074b003548801620e9d400840800445124644800e02783800060816f370001b48120080d415000814815a087dabb0000a882ae080ae13000214800a08000f1069f488018,
  0x8000490a78b0803808000677c34e0805812f51000360e22e4006208003c74cf90080c01ad2800046189fb40012134070005a18d044000e0803dc105b600804e0800a57002b6c80ac4c914c03661cf44000260818c5b00070c84de0802f0500b23880200b3b28009a080c8dd0002ac80120800fd300e220803827bbf000660586c400120808ed30007c08034080f7e7000348800c08529d50000c08048080403f015930804208006539b823c805a080017f08001a301042900200800853010c1880308decf800481a6e280066082aeed00014c80600802a9703f8cc80c0080089f012b2c812c067fc40198100000d6e0e9c80520b4cf0002a104364000e20b3a0005202d474000e082355b0001a0801c08013eb0151c8800208000ad177a4c80be270d38005a08077ef00d6a4800e036b6800f4bd7fb005d0034170008aa75914000e0800eed105da08012,
  0x802fc3003ec480b008000e305396c804e551e8800644c9e00002a080dd53004d1c806e08023530014f0805817da20011c080062f52907882100802af1001c48800a080328d05e7f4802a0801f1b0077a0808a08a90d900003c803e08005f30056b0822e08000b308001f704f9ad000ab7eb20004896507000300801475007350800e1f7b0c01482dbe44007e3d0cc800381309a80196024c0c0026080862f0003a080283a5b7000860800ad900307c80100801afb067fec80360197e8001a0807b5f00191c80040359640038a64e1c005e085f93f0000308002080077304406c804073e33c001a2888a806640800277db2c7080c003dd7000380800f29001f608010b424000026081f5dd00019c802e080010f080017b020089000e0805437029fe4804c5cb77c003c073f44002aa0390800140d7ff000280801d9900f960800e0b0d3400a008001f72b6f44805a,
  0x80028700d2b88046059f04001408009770116a480100c6144003204b08000280800097080021d0431d10036084b9400060800e7500259880a4817a300024030dd8004e49ee2401b6080dae70008208054035c6802d0299f680154080045508dd5080620800f1700a6248028080134f0022d48060080160f018dec801e28242000146672f8008808007bbbd50b880300800eb9006048800c08274d500021080860223ac006a0807ba90006f0800808001c90305808046080009707f6a48012080131908ab10800e0801ec5022a5c80640256bc002461f1ac0018037c5c01f2080064d16893080020fec44005e1fdd9000486b1fc001f822db50006c080422f0014588080065518000c080021d0df820800c09f8ee900000880d67f30740128082551300074c81f8d12f1c000a9e6a48000e080348b03e794800c08002ab02341c8004050e5c0024,
  0x20ba4011c080016f080024b01fe2d00160800e710d66e0803647094c008657fed8003c9b25b001500821da500011081e60f893c00ae18e6f800fa08021dd000b4c80540801459002a9c8048bafe4c007805b9d4008a087a8390001388002062cbc00ba0800125080035b017c0102b22f17dc0046080002508000351012b1003c085f6d500007880020533d400160800f29009e2880c608007370186e480980800f6b002f5c801c08006532d132c80de0346f80030d67fe80002d6e8b4004008000bf0c1a7c807a082dc9b0000a080184202900006080023900fadc8072c6d9c0007e0845a610003d4804823ce6c00169cfa9800320fe9bc02c208022b700c8a080300500400414083e0330000488074080747b00031081361fe114004a0800a3d003590802e036234003826a83c005e08006d3029d48801a080a65d0002fc802808002f500c57c8012080006d0838808164,
  0x29678004208046d500e9cc802408004eb00b0a480d0228b94005a0802d430010c8800c04ae20007a1ed39c004608859c70000608066080181d00405c8008080148d000c7c80060809929002618800404c11000502be23000a808000892030008120193540016e080149f03f974816e0801d7d0121d8806609dd7401ce0806cfd01b920829a0803f3d0027c48022080ed79000558801802b06800548d6570000605b74c009215e8a0001c4979b8000c0800dd50290d08090148b30001e2ba6dc004a10b220001cca195800360479f40042080445900034880200807c730070e88052080074f029ab4806c1fcca40246080011b00ff9080c8080018d05ff60805803a7d0003008002cf05a870801246f9bc00500814fe700016481f008008210089648038080005302f6fc801208004cd674998802a08019b1055424817e0800577005298803c1da8100006,
  0x8021af00411480460805f7b0009d8800e0800b6f02347c80b209a69800666b3de4000e08001cf008420800c525f58001c08020c50138f08014869b2800ae04681c003c2afa240276080da150008f8878c044b7000040800a9301483880560802b99003dfc80360627d0001e049ce4001810c16c001655dad8004a06a4740006d4fb5800280aa9e8000601a96400120d8ee8000c0858d390001e0807804da30004e0800259038d3c8048080760f00c60c80120800095022260800c0800a99068178805a05ff6400543e0934005a08006cd01a7d880b0080a81d007d788016080020b218484804808008f9007014802609265000160802fdd0006b48122080018500e360821a2c1cfc03ea0198a800cc0800da310728080d203ae0c007e08003a1121e60801808a9093000030800ea3237c006a08009f5054cc0800203019c0012,
  0x80013701f36080c001c5e0007e36d48c001865af8c000c17aac400760e0c10001e0800a3d00480c802a080008305e6e0805a080069d018dd4819a194278005404e6500108d3f88002ce02d0b401da0bf0d0009608007557f3d0480720800455008a6080020828f6300008c802a081eeff0002d8800a7f2774003e083295f0000f8801208001330385e480122e8830001e26e4cc000c5a99440042a60348004215ca54002420e25c001c08bdf4000e043628000a0802afb00060c803e080d3870014f8801e0817f5100112c803a0800ab500ae4880c62d920400842b56b4006c080782500b52c80e002f96c06527958e800de0802363009b0480d20800a31007c98801204227c0012080040f080079d0038410014080374900188880720800f670121f4804c085bde300003c803c080006102565c805c3a74bc005a0824db10001d88012,
  0x660c002d6516a440014080040f0348dc801c0355a40002080015b01b490800a0805e8502754c804e08011454e2e80800208020e31538e4805812cd8c000e080013902c050800c04538800c6080ca2500584c801001b6cc0002732c88000c1307f0005a31d344001e080e6d500106080a204ebbc001c161fdc0060080cb3b00014480d82640fc000808028db000ebc80960803d9d0080d8806c0803c11005960801208000bf2554dc80dc19488c000231510000480802c410005b08100080177701bb10812c081b4970000d883de08018d717a9fc801a09c79ff00000880421800017104d3480b4080b76d00107c804608000110e9f708048080002b080052f065e210062333de400480fe684001208022db001e28803408001af13cbc080380800a99002a5080362e2694000c01e02c004e08086a500f6b0800a416a0c002608053b900163080405344b000140801537000ad88024,
  0x92e04100001080720804b85000364842407e4bc000208057a9005aa0801ca37538002403ea6000300800095052a4080307da1e000020805a7f00034c800a0800abd004b18803c042f300062024c5c00660830ed7000440803a0800a631cb81c80680800d0103944c80f6080043f01a3b080fa03780c025a08119890007e8801e0df61c000c0803ee1004a2c80ba080006b0d8d60800a0f7b0c00f01114bc001e0800943296670804a08069a300c78481905af4d4004a2ef3e800cc080033b0921b08120215c500040058e900144080003d08000b30cf169000215589c00160315a800300804a6b0007088020080265903a948801c08002811613408020100007f13c100800a080aca9005a5480c0080011b080041b02dedd0018076be4006e815620004c08f8f800560800b570d8ff480180806a75000284800a01a68800869f152c00f42d975c0078084d1370000e484da,
  0x80232f0082a0802803a2f0000c0800bcf85b5588080080024b00c418807c1ec840000e0800e4b0089ec8214098e2c052a082e2f10004b88070135cd8006008007cf19e678803e080565f02eb7c80100832ca5000234801e08021c702f010801808072f5010b0080020839840004038ab40060080092385cd4c801a08001996e0000805a123874001ec2d8500012354dc4007e081b5690000b08040080240b0086d080065dd134003c08005b33f4884804208008270036d880180f0fd800a8287bf800624f903402f808000ef032424800e080b213003b08812cb1884002380349b0001e09508230000248030080042509af74800c08027d10005f480080807c0700e614807208006a1027d188012085efe100014c803a080013d080028d0771f100a8081b9370000c080d40800ed1002698816808004454452c8800408270bb0009c0810e08002390215c480300802975085e3c8038080aa35001d5480182d4594002a,
  0x23d34800480402d8004e08000c7016a7c803c080d51f001f8c800c08023bf03021c801208259f10003d88030080478900043880126c801c005a090120003c218f28003c1adc30002c0b18a80034080e81b00129080540a5c1800020b782c000c01ccf4004c0809a1b0003b4800214da70001201c88c001630000038a0fc080020804e3d038e9480460834f730000908050050dd00048080055701448080762abf9403da0802419000c20842608041ef000c9480840800aab043a748046080682d00510080500b6aa000a20800d3d01231480881de6ec0018084efd100023480542ec89c000eb188a800708d37980050080065b0029a880581493e8001a080d7570037e48034081bbb700012c80180807a1b017ab4804208000250f34088048b1508800420800fb5005304803c0800fa31fb9fc80860800ec30011008016080062b00336c80184be8ec0002,
  0x808d01005504803c08070a500155c803c08002f50090bc802e0800577019440800609e9dc002612cb78002801cc0800480800713003c188054bfca6000fe08061cd005efc8006080281f00fc28801e083d4400640801c09063b0480c20805ca70006d0804c0800eb700736880de08000350b546480780803b5304707c811a0800b5d0278e881ec084900036605628c004409981cd00001c80a818680c001c038604001a080010f00e03080240800c3100cff8800a08006f1007fbc8026086c0800f6080395b00169c80360810b5f000350801808000bf023540805208011150118bc809c180000730537c806c04041c004a08020c5121cd8811a08ab7e70000bc80e408003134314d4800a08648590000d880240451e0000208023f9003494804834a62c001008027a70859ec801e095d55f00003080020ac544001606e400006617934c014008000c5090d6480f00830ea500049481aa0803f5f00208084e4,
  0xd8d6c0010020a84008a080092b0036008042080193100f72c802c08089b90008a48052212580008a04485c01380800d035717c482e419e92c001cabbeec001ed50e40001a8767dc004608005811c1a00802006f7c002e808017230012b081320a19e9b000014806622d840000a08071f5000a74801a0802275000ff8800408016252e4df0800294d8cc000408061e1001494809008001070e2e0c806c042c8400020808a41002cf880a008016b5004c9880561771dc0046019890002a22dc4c008601ae10000637d67400e408217210010248004080118306beec801e0801feb00094880120800a7f001a04805a0803c71005460814a081bb1d00128481f808010e707101c8180543e9401c4092fc17000014815c12660401a4082162f0000c480107eb5a4007201f47000500800a8b047d5080420ebd74000a0800fa7003618800605067c0020,
  0x81ad5f0000e0803a0804285006774810a066388000c08025e100c94081c008004a93243c080ec0aaab800d091eb8800e40801c2d0c82808122081ee93001004804003c48c001e0f1c800038089cb0008407b6b80012037b04003a01d0d00320080775d00167080ac085d1690000788020080084100d388800608030c700199c800401b1ec00420801e13005d00800606185400620806ff70002508084057f68005e0800713159e7c8036080033b03b400801208051e300ec7c803208001c900c5088154094110007a0487ac04f61f4670002418070800069d9344000e080108701868080040d5e880080080278003637108401c80e275c013e080002f2d8e0080460803b810016a4806603e9b8003008025970077e8802c68d9b0007008002d7106b90801a27a5c400480802fdd00052c8012080033b080033d008ea900b20818d690000e480c8,
  0x801b5902e15880c8081544f0003988028080ba61001d8880900f7d580116a751cc00460801ad50bf70080620800ffb0026fc800408038e107340480140da9a4009c08019fd0e5844800a08002330d2b408048080100305dff0800c77b4280030168d68008c08000df0a4ae080c00805a11011e60819808003130daab0812c0800eb110611880a037a778025e04683c02ae0802abb05bb408018080189d025ff0800408001392cc9e880480819cff0001388030226338006c3d82400008a1e85000100810e89004350808a080517900c92480604c2954009803c7940012135fb8000c02e450005408032a70008c880100804c55000348816808002d7137fb881220800287080048b00fdad0124080047f0acf2c80320800e27003aa8801e08013673ff0bc812c08a74f100004c80e40858cd300017c80dc7a090400443677cc00220802c0903bd48802a0ff2ac009e0804b6d0092c880c404dd900038,
  0x290f28005a0801ca307a514804e1119d80042086776f0000248006080874700385880120d13640012154b900066041c4c008008002f501903c80be243858009608007b50b195480bc7fde6c0004080d4c5001e0c80660800641c28f50818c08005ad0057a883fe0804bdd00520480ac08b453f00005480a40606740066080958900023080280824c050003c0801208007db19980c807e08da97700006080181fddf0001a08394fd000344806c080141b0047fc802a0801091028c9081bc610868001608002590069b48018b6fff40006080033d1b7bf0800208031190156ac801e322330006408010b1002358806c080019100cb70802c080c3e900021880240803e1d005ff082700802d610872508178081420024808f4d8d0000108030084a4190000d0806418388800260800eef00dd2c8040080041900c93c801e1bcea0004a0862e4021412195c000c02df54006e047c30001c,
  0x8000c708005c902b96900620aa71c0028080227300963c805a080cf070003c0801208016bd14e554803c14b674000608ad8cf000048801e0801c7300183c80440801087003ff48094080043f00774c809e08002f997d69080f0098c94300001082c81cb60002340cf2e802ac080046941844080021520fc00ee12ae60001e09bd9c004a08002510de5f0800a2145fc000c5b27bc004e4794a800240800fbb017880800e17284c0042165fe0000c0803ec5000c0880180814bb70005388054125e1000420801cf900164c8006080074b00802080522d339c010208014b707249882f603a1fc037c2733b4008c92cb9c0036080a673004550800609b9e33000014800a081a0290020d080500800ce313f15080540802a9d02de7880f630fc8c0054084974500022c8102049d50003460f3a80024080014b0234608026c27584001e1ecb68000c08000c10fe6008004,
  0x17308c000608008230572d8803c082a34d00050080300201e0003408a8d0700007880aa08021730a2ddc801c08020e300140487c80676ec00440826ca1000fc4800c0801e2f084724801c0dd034004806c9e4000e03aac8000a4f4ab40008080134f002ce4806a059160001e080159712bacc800e080083f00431880665c0f1400229f010800601110d800380df04800480803b810005d880d00801279075558802002dc28009c3055a0001603555c002068c384008e080355104da18803c04f020001870e3900048080002924fae08194325198000a03e604004408e714004c1c5edc003203b6e004480800e95023d90814606ed3400de06fb18001e082d8e90001c480a8096cb17000014801c32f46c001e080092b00748880ec82df3000180800049428000806408032170005888002d18abc0016,
  0x2c7594003c1c0b0c000609e8d1f000018803808d868001cc43d70009805c36001f80800d8105ec10801076239000120800b476a6efc821008001e701449c80500f63c400280e7d740072d21c6800121b765c0060962d9c003601c24800f20c0dd97000004810208000711717c0815c08857b30000c88154329a6000a8080006d080010f110191003c2a661800840197d000263eacdc000686cc18000608304af00006480489f8614000a0814d71001f98829008001191adbf880a62fcba400ae08001fd01d7c081e60809469000f6c8180080191502fd6c80b4108c9c0032c95488002e0800f6700348c801e083b075000510800e0800251006ca480060c00b8003c0dd750001208633eb0000f4804e0912e41000050801e0cbad4002808002870d3e3c803201c84000b41e6a18007608687a300006c80061ce360006e,
  0x78e2c8008aa1106c000208012df1ef010802e0806fd3015654807a162ec000ee482724044408002930cfa44801208664b1000048831208017e1009504800e02b73800420e4c5c002e3d9ed8003208008bf00ba7c802a0801741008960801e01c5bc001284d78000220820fcf000174800e05a3e000660800a93006fa480460803ba5000e88801203c9b4016a087adf7000050802202202c004a08039010008f880541050d0006008024df0025f0808410014cb000c5881ae1483a40036080050b5f4840803c08082c70002b88080a2cb38001c1385d0008003dff0005a080109100448c80fcd2ff8c0156171b68021c802d80003008208250000a08034080003d05a9a8c07e2c504400061d3f7000d80800fa70db600800c1eb50800781780980030081c87100016880e6080023900c544806c03f164001e3906b8005e,
  0x3ca7880084080006b036c90803e5bb89c001c08006ad04e354802a0800455095b98801a098204001008002f9006bdc8006169338001407756000cc0800b7b001c188040080aac90012188072b77824006c1071240014557ef4000a9495300066922404003880121400c0080384706e3d4805a0818bdd002120800a08028bd08f73c80e00552ec00d2080e84b00416880e409471c300002080a6080727f000aec801e0800d216783a8802c06a3c00006d4aa4c00ca08001851447e080c008519fb0002a082600802f4b0006e0820a08005510e629c82da3d7d4800120c123c001e087e880086b680ac005a080d12f0009b8800a080033b007fa48006100000d329358802a035e5c0012081f2770001e0800e08022310588ac804e01fef8009c08000430537d0800408068bd00bf5880126a188c017c0801c8d007864801e08006652403b080180e2760001c,
  0xb617c8008014a088010808024cb0078088094176c4000500804d2f01eaa0805438451800ee192d2c007a0800af16e15a8814a0803401001cb480040800ce50de144801a1b408800820800c7311f48480444b1424000a08011d10247c8800612342c007a08007cf157868807c081e7b50000c0807808022670019b080601000053080006d080bb10096080393d005ab480121176c0000c56c2c80002b51d1c002e0c4cc800a20894cc009802aacc00be08013af0030d8841008028130212388034080025902aed080c291bdf400f608003010282208028080092b183a50802408020c5008c2880782a8d480002080052f01e274805808009f5cba44480cc10e6840038019d8400f008520bb00008c80e40806c590073f480a608000f12ca648803c0800b8d1e039080540800c0b22dce8807802ecc8004a0803a2700e0a480487181840094080003d08000b5092db501dc0819d8f000c5c838e,
  0x8005990b9cd080301a7030008612207402580b7e521000004803c0823a0d0001e48010119604002a08018b9000ca8806807c8c800b8bcb608002a049e6c00c649a568000c112bf0000c08e209900001880260800c110019dc80160b1ae0003e0860cfd000074807c0801cf30bc244800c174f6c006608001012bd9e8807a0800335023534802824e3c4002c81a6c4000a08008ad092bc8803674f094002601e6e00028081ef670002d0834a080913d00e10481f6080017f22a6d080720800b9946c7ac805a01bca8003808002cf00a9a880cc0806785000470800c08012bf05dcc880287f4bf80062386204003c05045c001608003550283208036082b31900036c801a0800779007d008072080191500417480606c61dc002208001255b65d8803c08005fb003ea0808a09012c000601b180000680a90c0036080002b11ed2880180804e050006488030,
  0x8008ad018400803a052d34030c0278dc008a080078b140be0800c080021d00727880081bc0380054102230003c080179b01068880100864c2d0000788104080011b0da6b0804e08716db00013480280806ffd00188480d4080043f017354801208006c5133d1880160814a1700012c8066080032b0327c0802a08015f70024e480620d2328019807cda804ce0808cf30004c4812608012b50d07b0801837426000d60a3af4006008682c0018d3701c0024048384009c41c004000e080448f00bde8802e080064164af4c80060800833010a408054037908004e08001cf07d634801408013872e8ea4801606a7580012080d387000a2c80500800c4143e7cc8016098dcf700001880960800d4f0083948042081885f000ac88008080038b3053388024080121f0ca870812602e28c004008179ed0000e4805a0285900060080003b08000b3204e71002a0e50ec00620ae4a803d8051b78001c,
  0x800101016a40809808000a301fc9080060698fc0144080a42100a9e4804e45caa00058080045d00e97080083b426000481623d00012081362500133c8046077d60002a0802fed0008ac805a062fe800f208001b7032714800a17bb6000301fb300011a080008303789c809208003a901a76880a228e39401ce081d7710000b880c008000c5022a1880ba02293404b008003e5013b8c803a0800443043e00800e155bac004e08008056624e8803a0801d71001df480900800b032ef164801e0800119349ff8801a6c5594000a08147070005d0803c08212d50000d88024074af0004208019b1000c6c803e0902bad000010801c08005b30046c88078080003b08000e52d5a7900540800bf5004b60806c08274f1000558805c0804c7f005f3080d694563c002a0206700002080215b030d84802403c25c006608012cd0012988142080020908004cf01731d003e37fb98005e0801f8507ac0483440800ce50019f4805a,
  0x80203303dec0803c0800dd300184880300803c17017d78801408008a5005bc0801055626000f00803eef000cc08002100003511d42480462c8e900050080017500b59080280b3c40002032c500001e4a6e0c00e80c8de4000e06086800a60522e403da08000e5016aa8832a082c6ab00008c80280800dfd009dbc800e08002bd094738803aaa582400020371600010a3f980000e09130f900004c805a080085d01601080940812b3500013880c008007c3006af881bc0800139080015111a8d100560802e1f07b1dc8024d78afc0012080f7810000f88004a428f000300800d872728b0805031aab0003c08e1595000028804608001c9ac740c81d408004c100a2cc8038080098f00954482ce0fc528029a08012370c4434802450be6c0024091794000e0801fb5015e48801e5909a400061d3f3000460800f950c0b34805a0800059c01e30800208071c3000d3c8010080341905d3e48036,
  0x8022bd016f68804808000bf080085d0137b9003604164c00380552bc0070080082707950c803e054d60004008030b902f2e080240800ab502e7588006080071300909c80840834e2900009c800c083b60300051c803c037aac00060800b8d0336a880080801c5501802880ba08041e700228481b4041154004e1a95e000b6080045d013d448030081418300014c85e808001e706f4dc80122fd2e000540809ba10012c880489bbf28001e97e9d400286e1e7c001e08002d70719a080247657c8000c0800d4f0435c0806025b7800014080396b0035a88064080d981001050805a086ef6500014480240800089080013902b9a500080800805006634804889d9140004084c29500009c801a093bf8006a080166d0427d480ae026da80018091039500004880540687f0002008050710018d0803a03272401fe0c570000ce08554bd00004480bac8a35000e4089ff070000388028081078000c,
  0x4b852002c00801391005420803a050394000c080042d0f8754805608061ff01aab88094080016f2ab280804a76867400f008011c50ade0c80160817299002220800624d4340026082a2ad0001e8803c498a70027008048130027d08208080828501506081ca496754001e574db00018318e2000041abea80036080211300f774800c08001f3023544804e01a1d8008a080184900998480180802d07004f8c800e0b25e6b000008803c5cbea00052081e7690001a4804a0a5068002209de240032065e4000b8218550002a025374008c080275f01330c81d40801a210014cc814a835948027c088daf7000110818609514402520f218000340818af70001088054083329b000270802c088abe1000038802e0cc4a4003e080e8690001408034659cb80042085324f0001ec80020419b0003a08029d500591c801808ad7290000248012080007f281dd88030,
  0x8321a700010480829176e8000208017270043ac8034080119b001c44807808032b3002d0c818c08037a30010a480180a95b4028e0be33803180802e6f01e9d881801ada6800380800d7908a778803c9469c0007c1d9c880056080076173459c80900c14f07000004801208000950afc78809c084b0490001a080480800a6108cb908034080006508000f1039df9005a16d13c002a08005030043e08050080010d080020b02e1010036083978500016c802a08146650008c0801208012b918180480220b422800f693861c00140400dc0018081580500016480a2031690001e080345700649485440800f5b0038ac806e1e1910000a07e63c0006096b70005a5037e4005a08000c1080043f03bc89000c08007cf3b10f08044080340f002e28800a6bdc24003e080016f2bc70880480652b8001c080001f080023b0f537100080850f1d0002e08070080835700c6c0801408005d1002dc880700802f4b044da8805c08002870f18808010,
  0x815bed0001a480680912b53000044802e08000b3027a38805402577000420a6cd40050082154019808003e504924c80cc08122b30005a4824c0802f27004c7c810284b3d800b8071b68021c0801867003f00801a0804c67012f1c819601b7e00086155f6c0082080b31100207080200800115046690800a081208b0023dc801805cdcc001208006494f2258803204b674004c080079d555b64808c0853c150001c4808810e15c01041000095159044800408006f7003324807a052940007608005f35e196481ee0809c49001d7881380800b2d01b548844a083501d00046480e4030c8c0040080163901311c8006080010d010860802c0805d1300ac88803a08227cf00039c80264d3668000408000b3080013d0b718100180b03700014082cf5d00017880480800dab09bc08801c1ac2200054021018003e277ec4001802035400a0386214004a0800d21268d08800a0806f61007e6c8044,
  0x3209007ea08002f968fa9c80da08038330021c8806611849c001c0801fe7006cb480020800d6908c3c0803a080093507b114804a0aa188004e0800d870046dc80840800cf151b7a4804e0804061025f5880040816e73000db080366dacac0018100001f4a384480060800bb705ce98802a08015c5000f3c80120800b9b00231080540805639000378806008001b704186880063bf9040032080fd19000bf8801c081cbcd000840806ec5fdc4000a09ab90000c08173d5000108800802ddd8007e08020ed15c2848046080b2b7000360800e495cd4009c02333c050e081bdf1000d5080da499e7c013e0800be9023d8080d608003a90682d480e4081c5a3000c6c802a0800e5d3240a88032036314004c066e4c00420801517000be8810e0b0b5c001804bc0c00860800ed101eca080128ac8fc00280800623028c4480023f01a80024080baaf003e60806408005cb2c47688002080170f1de78c8028,
  0x8001af2cd61480a00803ae50043a480fe08003a1743738804c02cac0006803a670006608001910800199081ee5015c08256670002a480f608a3f91000080801813c15000600530b00064052638000281ce3c00b20800371025e6080060802ac5000d448012080052f00d710800608001c1032ff48002248920000a0800d8b04eda480182b18d40012080035b02047886d8080111537b8288150080103d447ca88002023774008e080079d0658088068080259300380880060802cad0039d4804c0804d1b00d944806c080085f00b274801a926e580054030760000a1122b400180807973001974804259cd78000c08024fb01644080260804a4500277c80480801f7505e024800a080046300cd50802008000470709708034080032908003df0180a90008080ee490002c8802e098f640074080011953ac1c803608123e9000158804801f1a8001c08033b906e6a0800e01ab5400600a1044002e0805f99018d38808c,
  0x801d2104e2b880380650f800360883840028643e2400b0080f293000c8c80460803c4304c140801a037a3c002a04bbd800a269b71c00121da850002808051e30295808044181d980052192f24005a0800a13016320824e08089db00081480d008052c901656c80e4082c3cf0001ec800e08000b303388080460800419080051700423d0006078678009015a638007a08fd00300002c80cc080e071006404802a0801ad701c4a88012080020903416c801e084e74f0000b881c60808d4003e4b3b800004080148d007ab88002080122b00b284802a08008cb0106a081a26d56b401f80fee4400561f84c00012ab1f3c00180814c650009ac80522cb6f8000e08000bf080010104043d0090086f32f00004c8010755ed400fc08002ef00fbf481587f4bf402a40608c4005a085b543000168802c0229f000280c85e00038191db00034021b58001a,
  0x80827b00070484a8080014b0103748012,
]

theorem S0 : RSFrame.seg 52065462000000 52065462998186 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100045051445015050451410455510554555455555455555550514511555511545515550414555545515455555511554155515515555555514515555555551554555514555555555555555455554555555554515555515554515555515515555544555555555455555555555555555555515555555555555555555555555555555555555555555555555555554555555555555555555555455555555515555554555555555555555555555555555555555555555555554555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065461991808 0x0 D0 7598 = true := by decide +kernel

theorem F : RSFrame.finOK 52065462000000 52065463000000 52065462998186 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100045051445015050451410455510554555455555455555550514511555511545515550414555545515455555511554155515515555555514515555555551554555514555555555555555455554555555554515555515554515555515515555544555555555455555555555555555555515555555555555555555555555555555555555555555555555555554555555555555555555555455555555515555554555555555555555555555555555555555555555555554555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065462 * 1000000 ≤ n → n < 52065463 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065462000000 52065461991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065462 <= b) (hhi : b < 52065463) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065462 52065463 RSData.cov b hb hlo hhi
