-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065474
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:29.078477+00:00
-- url     : https://prove2.me/submissions/82cfe4c2-d55b-40e2-be22-6018c7ab78e9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065474. Every even n in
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
  0x800061080042505bdd1408a080091d0092048014080d92500105480120800a6301249081000804819002370801e100002f1fe624805618297800180d0208008202ef5c002603d208000a05db94001e08001192619a8806608001911b234c806e09b11000b2080012502472c802608007f719c8a0807c08054c500112880e608000c108000c51a99e5057c080698900691c807208003b9008b0081fc080277f00061880200800c6d2cb0a88016081ed1300027c803808001cdbcd91480160800053080006d0f6001003008007c900b220800c041c2800440800db701c700801c028278001e1f03d400200800c3100c3dc805e1025d000f8090169b000020802e08016930011f4802a08010c1283a708002020f74001005a714000e111ad00046080025103146480200804261006bfc8012becfc0001008039dd0355e0809c100007f024138800e0801835018ebc808e08544690000f0801208007cd001e6c80500803dab0025b4807e08001c903a850963c,
  0x8004090081a881323cde84000e073148002a899edc00826989d000360513540078a69464001a0806b39000a00800a08001154b003c802a9f24a8006e3adc6c001c7b2d0c025a024370004e01b134004e3e45d80006080ab8900b80c80061af68000587e8bb00018080a11b000ea08098080374f0643f081f80800b65026a8080ba058dfc00540407bc00d8080a46300065c8036086648004c080009d01b4b0813a049bf4003604f0d0001c0b5e78003007add8002a080003b13680c801209bc400002080521b0011bc80400a280dd00000c806c693e4c004e08017c9041e3883140801b2506a0a080720c2f4430000048106235170008008115cf0004d081720230f40168080149901c10480f808005fb00cddc803c01fe14003608000e508fd08800408002dd0a1760808c089db8002a5339140052,
  0x728c4001e08009ef0129f080603d2150003c080e4e900058880120812ff5002a84803e1343c8013c100002f0cf300813408332d70000b8800c827a8000843eb3280078974018002a0800ae5001fb480220809e5f0010b080181bf240007e081ea1f00081c800e0c91b80012080535d02f2c4801603b50802ae0800bdd07e1cc8222034cb8009443cc5001aa48fb0400e008065a5014a94800a26d048001e0802bfd0015e4800c03bd2400060801229365cb8801208d18c000202eae00118080384701ac70800e080b8a50065448090080035503daec80401676f40066040ae80036081c7d10008648056080f551001030800608034e1002f448078596a8c02ca0851e71000380803c1f109800184d7578000c0800ae70bd4c0802804cef000e40800083107328812808001613686f8807e0808d0b000d3480e866423c007408004fd0425b4829e,
  0xaf8e40036080834d000d508032a9fcac000c0d4a2c009a11b50000023dcdcc00762aea3000381ac860009698e2dc021a08004090f354080143aa158006a47f8bc0032086fcd70000e083542e6aa8019808006fb2d230880460805d4700b4248018082b7090005ac801e0800805b77170800c0800943016818805a08347450008c480ea13d9700048b7e7600018080051100f15080080807a4b001f60801c0800af3002b98800e080366b05975c800aaa4b5800140801567001c10804e65d6bc00300801a6b0015f4800a080033702a30080500808fad001d60805808060230003308074080074f0dbb68809a0801b2f12696c805a060ba000021ccd84001c09fc6c000e0800161192c28823205aad4016e08000610e66b8823c0801df907b73080f01cb7d000a2084becb00012480a60803fdd004ce081ca0801115034eec80781662ec00049879b40024,
  0x85f55700008480140801eef0023e480f02f8c3c001e08151750002608024035548002a0276d4000a02577000200822bef0006b0801208029a10007fc800c0800779038cb4800608006df0347388028165be800980801b9d08bb68808e08011c50028a4802c0c36b07000004806408281f500018c800e05e03000600428f000a005f2b000020aefc40012282ab800420801b05004c0c80a044595c002c081152d00029c800c080015d01bc4c8016080267b0e8398806617ecd401c2080163300667882a208024fb0063ac824665d9e801cc08001a30f3cf080c279ac2c001c14052c00800800517117ac4801608041ef000b58802408000430421e0800208002e3756854802a81cf38000a0801c33000d8c8006080398b002cb8805a0800e591043c4806632971800020804c93001ae48066083248500027880ae0802a5f03ac9480fc0805441000ab480280801835000ce4800209b4999000010806a,
  0x61eac00600805a5b0006c4802a08005e754367080760c1eb40038080110b003c3480127fd110001c0800355080052700bb09004803c228001202d7bc0030800394002001fd74007808011d70143d4808e080006508000c5035fb900027b11240010080007f15d0ec8062311ef0001608005fb0918fc800e0803d79002d68801208145430000c48076ccc4c8000c08017d50c1e00802a0816811001dac805608004eb0163008028080011502de108336084000700039c80600275dc03560810d27004738815608749b70000f4804e0800eb9002b3080160800f0700e6c4800e0800a3d6b77a880040800bb74046408026080047f02a18480821556d0005a09162c002a080d3a500064880740800af305d800807e080b50d0015bc804e1000053080007f0b244901960800bfb001e84804205fc28002c03eae000169d51d4009e080927100966880640808df7001bf0812603047406360802c810015d88014080275f0015508016,
  0x800b3f0a8e0480020800b650306e880a808008f91115d880302ef4c8006408005d50a0c80800206c20c0064080050b1000d4805a080013308006f1019e01004808152ff000510801a1171dc000a08000650a1fb8807a0595f400160801feb0167b88008080090500cf38808e03fc9c0012080a49b002a4881a0316018033a4449e403d4080063d0bd5fc807c03a344005c3ec09c0048747a9400064dfe70007ec552a4007c080356f024e7c807e080017b0800191082fe1002624de4c0028080d5350008c4801a0d75300024ce3228002808001070800269042a39001e083be2b000084800e1113a000180800167031bd0803a06de84001e08015cd0aed80807810db5000140800a930016a8800c080139d001a308060080160f00ff1080dc08003710c4c6880f0079cc801b257e2e4057a070b6000600802beb0abae0803608050ef02af248096080010d02d4f88050080014b31b2d88012,
  0x8068e1000290801008005150138308018080375d00126080268ba48c006405ef2c0066080343705db40800e10f2a400de080008b080024b03b8a9001c080f67f0001508018080015d034680803c25bca8000ca46f1000380803c35011080807608031ed001fbc800e17fe18010c08000e9020b20815c01dfe806300800cfb01d2f8806008001b700a308806803dd080012080015b00ce2c80180447ec000a0807fc90007b08018080843b000ae0802a080179b001a04800c0810e8f00231c8056081bc3700185880244aa94000309dd7200052081f10f000444805605131000340857b800620e34a4003c457e8c009608000b308001152b2141003a082419300078c80b602c920008208108b30003848008946e4400ba0801fd3004e58850408010f306b770825208004c70060c4800a27a398003c08004a3007860802408003c70800517008479006008005a7008448800608d651300003c802067d12c0028,
  0x80103f32e434802a08000d3023d90801ec8e4f400741c75ac002ac3525800222a4aac0092083949d000730819219078404da4bcf680076080170f000abc800c080bb5b0019448012bf90d000fc63d518001a027de4001e329a88004e5966fc00280266ac00669510f000300808821002730807e0255540006080006708000710c4e79001e08059d10025bc803647eec00030080016704e1e0808c0361a8000a08000f102784c80660805789001758804e0800a7f058e9c8030080034704b30c800273ad5800667c6d2400c408002dd27711c802a080029302dfc08020080c6a1002d808022080e189001134800c0800c61003174804401ab840042113be800640800ad925bd5081b8152ba005ee242b54001203bce0004008000ad08000c722f02100380803e81046c3080cc08008bf4bf8c8801c0832d01000060802a080160f00e244803809941c0036,
  0x824ea1000060804e080b5690009e480da2504900016080006d08004eb02b7f50080088bf3f000064807c04f8cc0012080285b000c188024080004908000670345010024080771b001908800e0dd41c015055a89c00d0080074f01aebc821e08066cd0079a0807c038a78001e0971f400840499bc00120814ed5000240803c080240501b1c8801a1ab6f40024080201101a20c80a865cd4c017e1d3580003c080006b1c84c8814008003350a51b8802a0bb011f000004801e0802c5700050880b2086343100003c8008080073700397c804001e684006e0b48f8015a080ced7003024827608003590f8b9881e609c064f00000c800e4ab660009a063f0c000864210c001e08162b30000a0803005a4c0001026a960004408049ab0017a8808808161450005e8800eaa9f3c011e0831ec1000570807a080023301f4148064080006b0862a480aa0805bc9003f20805a05756c0048aa1614001c,
  0x12062003900d180002e20804111001084801c092f04000c17b7dc002405100c000c0827adf000d5c8002080c1330014f88042297af4002e080016f013ed8801208029e901b81c80263b5678004608071f500c06c802a094b6310000188062100001739423480124fecb00046023a8400660800823032a7880665ffcc400500818e290009f4800602c4a00040080092f118620803e083da2100014c839661adf800ca54ad64000e0801a4d00af888024080076115ff80800408005090041b8800c080013d080015d150721007247d7440024081bc73000564814a8f6e2000a208009051bd29c80c002ed9401221dfc08001c08009a3074160823607b4dc00224e58b0006e0a6c3c00120800137041410805e0806c65013134804a4970200138175250011a0800db70043fc813208018d10154a8800604828400dc05fe8c004a0800175cdb8008010,
  0x303a800200800515010a18804608011ab0017ac80bc0475e4000a1d7c00006001ca40002c08016e50042e880704eb808000208036e3021064802e0800b2359e78880321993fc02520801ac9008d2080480801979003d30802408001e751eed8803a0804f190043a480204bdf3400dc080006d040d1c82120800989005ac884f8d99d780024080061173c70080240804d2f009aa8801008273a90001688090100001f755ec88012071cac001e031788007e121e9c00022f3fc800040801f1b00879080180803fad0070e0800c08002830d987880306dfb48001a0801cb7003bcc805809543c002008066890120f480460801525012a08802466b43000020800e71003394804c0835b9f00006c805a08002410bbaa08018092970005a09797400bc03109c00a028008c0062100940000a08009c7002124804803d2fc006c0803bff000b34804a6c0f100348,
  0x8038ff00462080b008001eb00dc0080540803ca7000b78808202a8c40018409a940024019b8400080801aff00219480d8059c14003411ff1c00a407ef44037e08033c1008ad0835204a3f4002a08fe08003c08000474290008032080161900175c800a082520d000348806e0825417000064801208006d99540088064757140000c20b0980020080474d0083f8804255e554004008002a14961f4802608002ab03423880584e5838006808070ab007988802e1835ac00320800373021c88815a2611ec00f60800359252c18801408082250063b080960c68a400400802ab909fe6482cc0853ef7000154800a1e1428003c43134003144ea02800240964f0002e0800bcf037974806e04580800283520c800de080226700093c80300800209469d1c80b608006b9039140804e104f3c007016a42400b004bea400420801b6b0169a08004,
  0x802cdb036288803e0802287017b4c8058080068502a5c480060480f0001e081963700024c801e0801a8901c5188018039bb8023c0808d29000190830c1774d8012c0f69a0008aa257f4007008011150419c4804a03a25800100655680054059490004408043370031a8800a089f4db0000248030084c5b500003c80360690a8003c08011a51701f0802c08002950a349880600c503800880801d7b0602e8803022de9800380803e57012568813299a69c0070103dc4005a080010f14ebc080c624741c010208007091d4c3080fc564f78062c0820f050000a080a208016cf08cbc4800a080184301e13880120cca74000e081b005000d78809071ded8003c01be3000286dbae00042080dc8500026480440bc7a4002e164e080056027be4007208047bf0073e8802211b4ac0002509de0006075e4a0002a08094a500e6248016,
  0x68991400584e9da400420848bb70003f080140805413008ee88004080607901da008012080166f1c7604800e080003b08000832f02c1023e03108c023c08059990038cc801608002830316e0803e46e694004c08802ab00003c800c08bc7400020db2b000c4084c97f000258807a19330c00c6affe3800de08003051a176c812a0803cf1021a98800208003e5003b5c805207b0f00042082c8c70001a480de13953001b8085f0000340800b6f035c5880720800b2d00867c81464ef7d8014a092ba4900001c81c00800c5f9613d4800c08abb630000848062b80fa8000681d91c0016080015b018600803208000fb080026b06f3c5004061a39400ce08001cf031880803c0802ba502c5d88004080049d02af00808008021b500160080ca0da85c0146080451101bee0802a08a3af900005c80de080030106127080040801a03052ab880180801675128028800c0808800014080a9930084288030028d380268,
  0x74cd98009a080230b00e55c805a585ea000e016262000a208000b50242ec838e080091d005e80825e08006790029f4802608005b3025e9880220800e090082748006080433901ce18807e08014cb01ddfc8092080551b00368880220550d40038082a65b0001cc803c02e1bc005e04626000504d5480000a45281400440dcdcc01320801d5d003280801e1d2114002a074590000c02f7e8001c08000ad2db5e0803008001f7b33f4080320cb11c0060b09e04036a03280802a008003d7262b18800e0da9cc003c0805ebb000bd480a803739c004cb184cc0060080bb09001044805608297a10003208094c9c5b8000c2765a000020820d010000948012425338002a08081590034dc801c080010f452c348032086218001e1555cc00be080005906b0d0800e080b0fb005ca4805e080f2410067c880b052a10800f0051c38014a,
  0x8217d9000b7c82b201e708005a8d8de40048231abc00a808006491f0194802a19f80000380e1bf000780513e0003c089175f0000b880408ce2a8005c030490003c1044e8000a08004a319c0ec800e083c371000068805a122a04000c0802b4f01192c80408ef85400bc119f5c03ca08013eb16749080080804133000460807633155400200804de1039d3c803408003b3021ef4802008000490529fc8030081cfe50002fc833c04ca2c0040080478300c1a48032080058190c790800a080044902679c80120468d8005a08010f3004a048024075b0400140801f9d009fdc8066080751f00a6b8809a080086906861c8018080044307e69c80de0800d2b001338802c08001f70692b08024087b5bf000028802a08032350173ec802a02714000ee080082743b7748006080015d07d748806608000890a134c80360800751501d20802caa13e8004612b9c4001808000b308001cf0d08850002,
  0x9872a0000601bd8c002c551d5c009c0805047013204808208000470800511042cc100840c8e980066080006125581c801e3d1d90001805e800003e6b8ba4005e080008b03b74880780800c73002358803c0801795014d6080380806305003f70802208010a320ba7c808610dfe000ea0800fe900338c80e8300504000e08d869b0000208046d11a5c000608003c72bada8801208003a92a23c4808a080338302ed108098028b200210177dc0004013a04000184909b0003c0aa568000c0c288000fc0805afd005448806008043cf00b59880060801c3300327c8128c4e44c00b20800ae501b85880200801b47002d2880521000065772c8c802a080191b012510800e0800d2b024cdc80460803c3504c3088038046af800780cc968007608010f10022bc84b808048010194ec800a256ea80090082038001449b590005408005f30800779002609002a01facc0064,
  0x91ae11000024805008022e50041a4809a368b800032082951b00055c801e0800a490132a080c476beb80042080e3770009b480720a8690005404ca88002602f60c003c18000111d0e0c805208287b9000a20803009df80002a28d484015e3153b0011a08014330160cc80061f9c30001c93fee8000608186a30011c48006080008b08001fd1a05e1005008005b33da2c08078080cee7000230810e01ee9c00be08001f716dc5881e82793e8000a29a6540386080df13005848803a080262909cbdc80021f5c7000400802afb08559080540800a7b730f6880069cd0a4004408004ff04e784801096fb94002008017b90009ec805a025a80003c081f1270017488046066e7c0008022264000a08297d1000138801a078df4001c02b02c02544656d40070084bd1f00021c822a08036ad00ecf080a8122240002e080116900351c801e0800e1d00d2d88024,
  0xc46dc000a0802b6f0a4fa08002080941300026c807208310bb0001a8813c08046c70120c0802a67cb3c0002080018d066808800a1c57ec003c0801f0d0013448056081d7cb000410806c9df9d8004c08de4000303cc2a003a27c4cac03f01d92140008470ecc0006b6e1e0000ab9cab40014db32cc00405bbf84002c0801d23009d24803457d4dc003202dac0001204117400760800443008430809005f85000060800c9100e7cc81800800347c967d4802c9b829400243acd9c009a11edd0000601fd340026045478000c1cc940002e08000c708004bd03125500680800f4701b7f4800610b5f8001e186bcc004e03da30004c420ca8001e08020fb000cfc807408198e50000dc8180060f14010803883400e228dbe0026c080896300185881a42bdf0000b42c48f80022,
  0x811c3b0001388038084cff1000338819e08028f7011e4c817208021f10023b8808c084d7005dc0800ed1003f38800a0804eb3005d6c8012080009d08000e3044161000c0850f8001a0802479000f7480040800e210147cc80021991f800646b8e00007808000a70800185026971001eaa745c00900806fd700192c801a06ae8000a8428030003a02e4640026080023b3c1990802e1d5b9c002608062ff022af88132026d4400de078398003008003cb08003f1008c99011a08015c501a324802808b4f6d00003c801808057ef027c0c800e513bf8004c08005a7195a20807252eccc00500827ccb00007482640803e770003ac836a0800e75547ec08030080215b008a6080800cca6000160a0c51b00000c8024ad4984000608019310119a08018080009d0800119021db100720812b230000cc801e080013925ee7080080800c772b6880801802813000221b2eec00205c0a940118080018d08002ab01ea15012e08032ad0028408006,
  0xd1277000e408026650099d8810a08102370000ec83f62b67f80022266fac00960fa0f800bc0dd8600064020b98003005c4d80002bd9e440030080136d0088b480060800ddb0015e88010b8396800de20ab7c00302039c4007a0813ba3001bc880e2080065b0056dc801a080010d064ca0810c48da58010a0800b51001544802e0d41d8007408023dd01eeb0804608008ef5ca59481ca30db7004840f10c800301915980008080290507dd9880760991d7100000c80a2080006168a76880143f45800058cdd2b0001408000590808d88034080085d3b9ac08098261a700088221700003208014e301df2c80480806e3b00193c80180a07fc001e08117d1001420802e07c524009866777400a604eb580036402b3400085249b4004006c6cc001a08024050610a8801e080395b00cae4803c082e7a10000648016,
  0x9a994014208000e906dd58800c0801d9f013170804e03195c003c21456c00a20ac54800b08aa918000c0809725003700800a08026ad01e384801208046c900058880540209a0008c06518800460a73f400482b94c40006023fa00014100003d040e98801e20bbec00480800eb92271f4807608000655ad2008014124148005e19ebac010239d18800080800d7900bd3880660806ef3004a6c800640d2f0006a153bf400cc08024df0134f48506080b0b10004b881120800607014fc4815e0815aed0001e880a03b050800545d105000020255a4002e08001bb021b10803608000e90b30348044080214f0a5134802408055fd002524801878ddb400fc02c49400120802185027cf8800628720c009abd75a8001e195414000c019a04006e080085348c3b8800a080576d002064800808014450359d4822e08005270c5af88064,
  0x42d620009626be54000e08000d308003d7064389002ec4c314003e01e64000780801f9d0037f0802803de0000540b4a3800060adfac009008009f700381c80060709e0000801ff7000346a18c800200803517059278802e0c52a401226e8e88001092ff880090061ed8006608000e300fbf4805c0803f8b0061fc816608037c9018c1880c80809953006b08827a050f4c0204a18efc01566df200008008000e539a300800c2f1b180058080014ba5f2588068155648000a08228e3000d8c8032080fc590024d080ba0800f310010f48004025e8400180800bcf47b254800e0809c2b000428800609d63c00040800da346d154803ea92bd80024082303b001310803a01e4d400c201b368006620567c000647e780007c0a5888001e0802485006474803808001331240e4815c0801073002e9c8324309c4402b8,
  0x8001d311e708809a08005ab004a7c803e040ee8001208021c100e0e4800a080143b003d20801801b7500050080a4ef00067080de06f95c005a0800b8d002c20802e080206301a07c80a408030df00868c802e0800685439c2080140bc638003a081aa5500039c800e0881cf500003880100802ddf000d38806e02f92400343c1a7c04da08000830404d083c01bd590000c08007c3012798804a039bbc003c0814a1d0012dc80364444c0002a6716740088080d56700120c80a808062d5000c24800c088a02900003c80140800e8f006694804811eb34000608004d560181080540ce638001e2e567c00300b606c0016080007f0207c080305a1fe0003c16e3d8001808002ab024cd880440579b000065b5584002a1182d0003c08000b508007510174f9003608415310003dc820408031c7017f84838208053ab001020833e475f640036203248003c0f78800010,
  0x999ed8005a08003fb0044bc802e0dda180030032ec80006080439300054c8050086baf7000134801c9bbd7c009e0d89c8000c0805d79009d70808a0801e4d00fc1c802253fda8000608006f700eb14805c08310b10009a48028116de4004208077ad0002a0801e0f24840024037c7400060366f000320274ac00780800053045fec84b059e73c015c020a8c00221207e00048080059f03609080180801bd7015420800e08013370058dc80420802cff0b44c08066bc73d4003a0807967000600800e8157ec00700802d1f011a0c8042265980008a080010d043a6480720e9178001e0800119059b5c80120862b2b00016880320800ac100b84c800a0269d0017002ebb0005408115550013e880340b28c0004e31f4f4001a0812ac10008f0805410752801c00800fa3000e88820008002e7227c6882e06251e8019e080033b17694c8002,
  0x80128f002fb8814c292340002a0808a850004ac803c080acf1006a6480280808e150002f480140800df3006eec801608020ab000930800e080086900293c802a08029e3004a608028080353b015db0800e080013d23a6c4802208547c3000270801a080aae9002324800a080027708002ef00aa5900361a99f4004803528c005c0803ec5002e6c8238080006d080007f0a49350482116e4000040821e80078100002944bcf88036021cfc0312a0ff9800060801c2b0ba12c8038278d140022941b0800260840ae30002ec80520802b8d0121088006080644f00d0d480080624ac0054021f14003a0802e3f000ff0800871d14000240f2638003002c738008821934800381ef6280064080032b0f999080500804a3900d970801c082e1c50000a88026dae36400122bd228010e080b3770003f4808808059f3002ba480620800115ba386881fe080486b040544834003872401b801b424005a,
  0xa87920003237d02400be13b84000b008318b30001a0801c080387101a7a8801a080af99000ae4802208004ff012870806235a41c0064080243d001b6c804822305c009823a02c00be080002f174a3880c232c8240306158228025808006411d9578827c08390c50001d0800c080236b0115a8801808024d9038f98802212578400480800acf09ca2c80180821cfd000504804208057c50036608078080021d017bb08066080855101128c8014080b609002144802808000533d49f480a808435110001a4801203dd5800243906300012159324004408000bf08001e7185e350046407bf8002a0805e39013d4c807a0a44cc70000108010081e9230002d080360800f25007a7c80e402c514015e0820c8f0000e082ec0800c2f001e7880080872685000038802a2735e40018080025158600c822c0800ceb008e4482a8080028708007b500698d0012081a3cb000c38800a08008830047dc800c05a99c000c080074f4128fc8006,
  0x2370c0018092e91700000c800e6257180060080229d0042c88004a329000006095063d00000c802a0aa0a0005c0801c8d01152880d2088bc2100001c803a08004b1800f70800217af44005a0804705011848806c08000ef15be4083d8080c953000a7081aa08007eb0040c48016469c500030080022d0bcf708008080125f001be080040800097080044501bd99006c0801ac9006cc0808408001390269e8806c499620001e15cf0c00022ce9a00070225b40000808001b1012a30801c0811c9b00016880308efcc8000c08000171cb6008002c8b19c00100800b11001e2480b40fe604007a08117ef00028080528aeb8c00020250480082089deb500002480ba080810d01446080a2080007f113c4c8014338e6c00d21087d003400804fa9003ff08060080037342351080800f01300006081b5400fa04fe9000da0800a8b911bb480b208017330047b8805c08000a708000c502c8410010,
  0xdbfc3c00564c9da8007c8b3b300012080cac90032dc803c080058f4afc04802a423b40006c03adb800140800d2d03584081540803841004f3880e40800dc9065a30813808019150a28a0837837a5b00188036560001602d09c001a0811cb30005808052081afa7001554806214544800a6080e66300132c8030080059f069eac803008001b100e6dc800e0bcb900006081b92b0000dc8028080982f000ec4804a0803ba7000d00801808033cb0574f080420801fe70fc7b480b208003d1005148808a39402c000e795ef80018080329f001e6880360800779a56c2c800608121af00089082b85949a003ca05b83c00080810aa5004d5c8024760c94009005d34c0048a2f95c009c080030101999c806408011051577dc801e1c7b68000e085c3e3000034807c021c0c00600800e87052df48062033fb000100878fe500003080242a3c78001208018770da6348048,
  0x814ce70009c080ce08429ef00053c81086c752c054c17b754003a06487801be641a1c003a080f3c10040f8801a0c7923100000480640802c690c2994802a020328003e0801b55018cc48006032840008e080050900dd7c80720805efd0090c0801e0fe5440030c2967c00083a55fc000a13470000b4029fb8002a08060d900057c80120800bfb001c20800e6a5fd40010d3eb7c000e066608000a08057a900246c800608059e300061880cc080004f080010f1523710038080009508000c7051c2100480805a2f01e0b0801e9cb8e4001c0588cc00c6080063d02451080e0080005308001fd06821100523ebd3403fc43008c012808062fb0035d481ec082c6cf000694813e08000bf01a81080280a5b400026080d2a30021048048080169f00382c804808041ef0017bc804c7bc9e400200fc3dc00e8080c1810001ec805c080293f000e3c809403ecdc001a08009a309d1788022,
  0x831a0f00012c802008001cf6a0a4480100c8e140038083e3cf00018480420800acf026d4080660803a67011644803010034c0018080bb4f000fbc802e080248500223880660800edb041a5480261c6f10001c01c4b8002408019fd0019b080380802afb000c808094080022d0068e88002023b7c002a0800f9500a100804c08f9c4100001880ea04ba2c004208001cd3171908084028488005c2c7a3002fa083b34023a027ef80004080044315b6a084380800dd549e330804246d4fc0012080058f00c6a8805a61f4340062034df0000c02ed980006313564000a081b4d50010c8801e0348fc0060080568901569c8008080071f2853c48034080d04b0013d48032080042d00ea408006082f92f000064801208004ff003050809a0800eb126355c8012080044f005d4880180801a7b0232c8802608005ad005c2c802817db64001e080004f2d80d08038251ec0009a080bf5f0047c48066,
  0x81f4bd0006c481bc055fac00a208090c500444880640800e57006db08014080128f031588801e0804f6d00c4cc800a043d28002c1297a00150080aa5700050080a808000df161c9080160860a1b0000b48084080033d0339fc804802f6dc00122b4da8002a0dfc5c00420744f0000e1f53dc00780800b5d1c40a4804c4ecd5c00120800679003a38800608003970090e48036080013d08001df0b4391016e06590401860bffe800e408001af03d500839eccb15c009a080077900bd908014080f4c300027880120811cf90013c48036073448009008008f91e6fc8804603a74c00026f641800a224793c001e06d8c8006a08004072bdeec80a208004250db510802c080170f0025b8802e01ebf4005a08012af0027d8800e081c14007c080a421000e1c811a080010d2cd8a080629ff46c068a0800f0b1733a88012127c1c000a0819cc300087080120802ba300303c800c,
  0x2db0e800780805437000588805c0803383002540800408495970000d880320721f400425eb790004c2e6008000c08a30850000608032082a7e100007c80b4a3b9bc008808005270e4324802a080003b1edc50803008018c10a53908014ccf23800060a0d9c000408008dd00338480740800a6f005324839408008bd01f4dc811a01b450001a0800125080044f00fc15001e0802d490005208006022684004608058a300bc888018080033d004cc884200802fdd051d98804e04242c00de1ed14000360d3344002c2400c4004eaab360000c0838d2f0001e880960eae74000c16e614002469e204000a0800cf709d1e880082ba6180034080007f03f5708008080026b3b24208018081988300035080242bd2780048080060708de7880040805e0702ae10807402ab98001e13e8a40016080346d0045c080e408000a7080024b0fe80900440800949cd9d50814a08b2ae900007482f4,
  0x809301000af88024080d979003de0802c2faa1800300598e801d40803d79000c80807608024af004c8c8024597204003c1315bc001808000ad01545c8072080baa10005408006032fc40038afa0bc002e32eb78001208033fd0816cc800e03db38001c06135000123b74d40006080004906084080ba080275501953c809e0a65a8f000010857008006a304939080160809e0b00192c80a85ed3dc002608003b3130058802202640c00240d7f7c005008007b51e3cec801008001b126c124803c080030100ae84801a08014e70cfad08082080319102f724800e080090700a6d0800a10f224004a08006b90a9d488088c2df7800bc04d6e00028026850005a56aeac007a0824b1d000068800a0800f1700186c804201cc5000b4085dcc1000078804a0803b530024dc8012d7a4f0000c08c8b7b00008880d216432c007ca50ef4002c055ed4047e,
  0x9c0b40042080526d02b6b080620802fe7000fac80460804c1b01152080d401ae78001209bfe4003602ac08002806b9e800da11ff44010608153e5000318801a606824006601f108015c0804a23004d2080664c133c000a08001b1067980806c096317d00001880de0538a400da0570b801ec0e5060015c0828f43000808812c081564f00047080240744580040080044f0d1058806609386cd00003c80a2080157f165a68804814e81800e402d2a000122a35dc009608001a308004070249f100360801cf30250ec801a1a7c50001227f1c4000a0a0d88003e4f1974037e080007f08000c705a08100a804e190000a0800a85014cac800208016d3000ab88064087df0300003080080de340008208006a300246c800c080035500b364803c0800133080017f01de8d00900802897000b1c80060800b03003780803c6e32f8001e0f41f400a808038d5016524802a,
  0x2c3c44004e73a338008a0800dcd07abac805808529ed00008480cec005c8009a6314940002080055d0e452080122a624400ca0804ffd0152e8802008b23801cc08533b7000030808a0806bbd001194806608011e701029081b808a344b000040800c043568004c0800049080008b13dfd1000804a2000034080058f024b5881b208018b300112c81b60806ffd017ca8826a1eaab400160669480014c10ba0003403cf48000806e5e8001207ced400649c85ec0078067c14001e029e5000660a2d79b00000c803c0801421002ebc8020081adc006408085ff00072c80feb7aeb800de822bfc007604716000360800481004674801208049d30121b08018077fa0002607bbfc013c080092b0397d48204080e00300221480863398080052081792d0016bc812e08024cb00a71881b408005cf003f60807808004c1008c70804808076630009608036,
  0x8000c521ed24803c08019b5004adc808408002594b35348014080094300242c81da080a0790024f8804c080074b007da085ac20a048001e080020b06e04c805008cad4007e08002e7009530800a01ac4c002c04051400060ae1b80010080091d0a1a78804a080aa4d00043c800a0a1550001826f940001e521724002418c024000c0802ec10294b480080d1dc4000c083487900035c804009132c0086080050b0590908070080019100e97080961effb40030bf4774000c0801a4d0c266481920802573005c88815e0b3edc00881a9c4c000e08c4c1900002080480779f0006008999000400dd550008c080775d000608818a365e7403920433c000be2aecf40078080b2b7000d44801a0807a9b0003e0803c02e9b80042081538b001d5c80460800fd900ea18804220565c0018080163911fcdc804a08008690021d080044000c8007a,
  0x209798021c080007f08000fb034d0100e404f378007e6d5d64009693be70006a080a1ad0036248014059d440046a9c9c80026089b25b00005c802e0802a2f02ffa0803608014b1004b9c800c08006bb003da4800c1b9ad40038392264002e0803aeb003b28802408001bb0eae708102081a5010005c480a408000d31ee1f480884fb57c001e5407c800a208004d500dd0480ae0801db70b3d7885540800e2f682a30802a01d7a400a208002f908003fb0080390010080001f080045d0bd5e9006e0e37340022086ce8002a10461c006208016690225e0800a113274005007e154005808003d7008b748018082cea50003cc8074080032b06002c80463a969800020800ed102ad4c802e093408004a08028d500164c80660904af100003880f031be08006c323ea0007008003b905e500800e9b4c9401080849297000344806aa28400002467078800120ab1d3100000c8060,
  0x81e040051208000a3048d3c801802986c000417b17c00060800935015258801a0808153003dcc801c0804f67029e5c8096080008308001394eec41003e081fa03000c1c800c08019a90235cc8060c1e3bc000c08012af00341c80043fda34009008069c500879c80aa08004c1018f0881aa0bc26c001e0801dc50152688030523268003c03cb30007e6efbb4002208d4ed5000030808a080009704536c804a0234f8004c49d8b0012c0800f7f049638804e01aa9c02a008038c9052b0c81b61f15b0008c08005fb0beb5880043138900002080245f091acc80a00800bfb0ac5cc80620800419080064d004f29000c08022b7000d3080120ee6ac00a039b0dc00241738a4020c2f7f44000c05f4bc00060948861000028804808009ef02cd3880060801c4b00a964804802446400be74e50000721272fc003c144cfc0006080b99900421881165f561c011a,
  0x800a8b001c90801e0231ac007e35588800180800b9b013ac88006a90d8400160802fd1000690800e1d9aec001c0801d6900c72c803c080a6d50013d48014036784001003e8d40150083bc0b00009c8030080580301afc48084199974007408008bd06c8548046071340002c05bd48000a048f0c0032093bf000880804a0f00366081d6080b069006e3c82da080125f05e380834a18767c00100808c89003b04802c01d1a40042080061100f1f0804c029a480024080064d00fff080e6080004704aca4c0040c6ec40054826df4001e79ac58003e080bc6f008e94800c0e1c7c001c08229630000b48032086991d00002880180a9f13700000880280819cb5000378800e080010f00d48c805a087236500014880340800dc7003570800c08041f9009468800206380c006045f52400540aed9c00461091a0007e0801a11063aec807203be800120,
  0x800c5f008a5c8030bb18e40004080264b00105c801e1e9c00000c4a5b48003c0be650006e6b148400d06e8e0c0006037b7800240449a000e6081027900421c8004179994001a080045500e3c8803603adec00340800593022a4c80360625380024100001f3afe3080ae080003d080004718123d015801b25c00f4091301500002483c6081a3f50006f0801e0676a4015e08009710255b880b44c7f5000240802e7f000748803008098a7010468800a123594004e08004930f71e880840800cb3003030802a04211400da0217b800e4057d0000180800329c810d0800408057ef017088805a3aa5a4008408013f300c06c80080b230c003408b591f0000b480140b4e2400e8080011906a3bc803e089a4b900002080600800bcb0722e08238080285d0008d08506cd8cc40010533b44005a080247901bd5080720800d7900edcc808a08056170060488014,
  0x8009ef029274805a0893a8b00003080de0800dff32375482ee08000a31a0aa880686b4e1800420812eef0002ec80180803dbb000b74804011ca84005c08065a1012d6c804209fe480144ac8970000409e64b7000018800c942870000c080010d0265f8806e0802c350ba88480300807c07000884802a212d2801e605ce6c03220e8b4800c8341548002208003290087e4803c5d003c005a0800b1524ae18803805a988027a0807669000cfc8024080009701827c800e0806b2d0181108006080098581cd4c8004d34c040012080092500361880260822ccf00026c80540220fc0040081a22d0000fc80480800abd037c4480203ffe74004c16e36c014a890e0800860800d8d392ce4811a080a29b0095c883120800bdd4c2a84828201e100003a0805707004704805408006bb53fea4801e437778001a12c3ac00641df1b400a80824b0f0001148014086f5ab00004c8048,
  0x230c40050123254002e058050000e08001cd1d5d7480f00815ee90002fc805202a3f0000c940e1800980800eb726dd58802e080215b03b5ec804a3ebb980064019d1000180802c0f002e20807807557000c01ad8d0000e0800295018c1c802e0808dcb000258805408021c10017d08050104d10002271291400360240c0003c4138f80050080085d0d5238804e08070a5010cac84320805ba300375881a4d055e00004080204d001128806002e21800440990b000103171f0001a08018e500127c809c0625340004080082700753c8008532b44010208006fb010a6880d608ccbd500002480300804e850013bc808a080b22d001068808a02add40006098d79f000018802401ad6000660aad54007402c684001630cf0000665bdafc00320d1b90006446d4d800500800617004a08801c08002a108005e7007ad10336,
  0x782298000c708e4000180afa1000148937e80066b2771c0016080116f283b90803008113270000f0800e0800a57093614801802672c0004080038bb22894800298216800640f87900108082959d000360803615f21c00127f46d000de0801763004ddc802a081c7cf0000c080ba08000e3080069d023d0d029c02a15400ba080bd19000920822208004a97ba714805e080008908003c702c3a103d4037df8001c08006fb02154080301bde60000823323000160800b11012a5c80200a519c002a0318b0004226eabc0016080033d049fe0803c0801af301cb7880081803080040052b18005aa6761c00c622def8004408c226700005082207d0f100018080010d0eefe08060080035f0129608060095a6000440808351002098834808000357d8c48827a02ecec001408220a50006bc800a0803ab700592880200844880024082d2a500005080b2,
  0x6b5f8001465fd10008a080616f000814803c08071590005a4802208001b701ff20800807c97001ba08006d9004a7c822408002330089e48018819b84007208000a70770008006b65a2400401a0fc4001a03dac0002231515c001420b94c000a0d4dc00032828a1c0022080012500fa9880080800eed006e78805408000b508000e50b82210006533af4005808003a952aed4800608aa35d000018801a080002f08004cd084725000403ee140026909950000c01f5e80064080047f03fe70821208009ad006a0c86840392b40034b04f54001208001670290e880120800ab5002ea480080800821005174801608070270014288018055278002c0800fd1006cb08010032a90007808000c1067080806010000b50b07c08008080041905a2b08022479f7c0006080038f012d20801808002930452708048080003b080006b1335610018c8acf00038080004308000950625010058040530003c,
  0x71781c001a079d080088055ed80138557c58025a01c4cc001801d1d4000c08005f300c3dc802a080076d13f8b881360805273016d3482040802635011cdc801408039b3000df480488971dc004008003ad011934801e0800af10020a080360800d5500c3e4802c0802d7100064c80520805053000dc880120264240056045cf8013c053970011608000d301f3e4804808007bb0a7d7c800a080293f002a60802c110de8002a0683e4021a08000430800047109801014008008db96808081960901a4002c0809e2300cdfc805208021d703c528824e080251308463480160962059000030805a08000bf08005b3015805005aa2ebc8001208006fb010194803c080009502e4dc801408005d501156c803a08000294a2d70c01a0802185033b848012028748000653ee1400420804f670021c88072026d1c00c4bf108400c6080041b00bd30807a087873900010c8238080155f05253c825e0800f4d0d7010800c,
  0x1dfd40001e0842389000094810e080314301b7a880d058edc8002c08fab0000a2311a40072080472302905880380809e470012c8802408000d339b0c080042caaf8001a5233340070082e50100063c8030889f8c01940800e570224a480300801813016eac80dc8cd1bc01040c08fc004c08000ad02163c809808054c501c26480521010700212080850900028483842d9c3400c6212168001601efcc006c080052f00c4a4804a0801ef700d040800408007f700cd08801e08008830454748018080236b0456cc80384e4f4c006a05c718003808034570025a8801602db340006034c200020019fa0007208016af01765c805e080001d1e7b0080200802fe700ba40805e08db06d0000248008080552b00536c82380803835000ec4832a08001df2cb9b0801208005d502ec4480740800f4d00382480a00800ad903d1048072031e00000e19d24c003008b3f57000014801c,
  0x8008bd00df64808e0800b2303d560801a0807a5f0013c4801608115ff0018c0801e0564e4000c0811b2100324c805408bd34003802297c001e0808951014608802e08001a30597cc800e080156500566080104cfe00002609077c100001c801805c9840082047880008c080413b02e1d881fc2a07b001d008010510022f083161aa264006e0800c8300bde8806c85699000120892e570000dc8046080a5c10003c08086813dcc00180805539000674800c97cf0c00520801693194388804e0939bfd00003c800e0805fcf0036d0804c080115f01e61880180800be9002688819e0ce49c00d2089077b0000a8800c080096ba9cef080080818101000340816c08000c71bf3488120080082901e258802a30c18c00260800dab09f718804e0803b1104de24800c080018d05521c8036a13fa800c674b24402e04b76440002080448f00467881c0080341300d398800c456f0000141d2388000c,
  0x80044f003e44800a081be1b0016f8802a08002a117f79c808c080008308000970edb15003a08000612334a8803615c68400060800d4f1772d0804e100002f1a88848018086b50700018c80244481c40078080022d018d74800c03d2fc001e08000b3080011b4a80f900840800565002f70801a08597b900012482040801349063ddc800a08002410bb98080060800469233d54806608001b701ae08803208001a500ca3c80a60801a35006fa883207850380322080284902cde481200b7e04004a08002a5005720801c0219a80048080065302da088002080c9790009d4800408001070f84cc80020801b050443688012085fc8d00003480460802683030eb8804808009493fec88800c08017e9000b70801e080268f015d8c80c60800c0b1eceb8800ea1aadc002e0801105056130802008001df38c63080de0dc484003621fd48001e0800b47016fdc807208001d332e2c8826e8efe6c05060ccc4001cc159168002c0808c0b0002508040021210004a,
  0x800dd506505880380274780010080c3470008b88012080085f03d68c800839fbd4001c08013190b7e4c80060804b49014f108032091383700001c80a608011c52e0fe0800c08008a50897a8802009890800c417e44000d4080597b018fc8842a19c16400381ff1fc0222080009d118c308070086cdf100003080380287c000340800b0300c828800e08044590011d4809a0741d80036080017f00ffe4805608005e70090d080700803821000690802a99cffc00e408001150800191076675005408098c30006b4803208083b10005a8804608002dd0a5bc4801a0801b650010b8801204ab9400280a002c00f6103fc8007808000e56998e8801e0802e97002964803608005d1003870804a0800577003434804e080083f028a0084e636fd040162180e90001e0611b40048035b240018028274011808085e1000fe4801818c9e4000c4ed734008c56a11c00d24a3e4000d2,
  0x11a3fc01c404651400280800ffb001734805006b8b400be08004932a51c0801408008e11d4d18803a17f8440006178218003008015c10015788002080080f13e9dc806c082daf7000074806402e85400380821d910003ec80360837cbb0000b8800a0803a310083ac816a64e89000b42fe3b80060084db810001188400091ab8001808006adc35ce880540800971001a70801a01cc84025008009a908cc9481f80e0b4400ba139bd800140808a410065908022080098901104c800837c894000a880c38001a7ec16c001e080085d01d698800608077a70061c4807811ccb400784859e40006c80e60000408003a928f278809658b3cc01140808e8d0069b48098080275f005bc481980800c2f032834833401c1c4004837cb54005a0801ec700196880140235d0004834900001800800071c61900816e080247f02f11c81501691e40016,
  0x800871002fb8804ab8292c01780f9d7400320800cbb33c31084ea0800095018e1c8006080354101107080240800c11082c9880180804efb01f6c880ce100002b395aa480180b960e5000004801e4a78f00048080003b262be080121c02040070081a957000b048086752e100042080472f0049ac8066cc5fc00012080352d001964806408015f7004e84803003720c008c0de28c00520800445063858803208091670081c4802a89758000e2080652f011f7c82ea10aa28001008003730048a881b61d313c002a0b5608015c0800257b4a890807a080175d002f44803408094e7003684803e08043930003f88108038048005ebfdf6c0060080018500d4c4819e5c43f000aa081b2a70004b4802a123a28000a03aefc00140536140018080169701d5e48016080d90004a0800c773fed94805a3ac73800ba084f2670001cc800a080134f00db6081e80801945000cb0838e,
  0x2331000440b8ad8000c080085f07b1f0803a08000950fadac80fe08006a106962080a64e8874032a0800bcf065400801208007ed27a1f4800208033cb076688801608052b1000b34802a0800b99010908804208002ef598a1c801408012cd063c7c80040c3a44004e16a7a80008080009508000a3057c39051451045000720800e272465f4805010b58c003008f0b40006081ebf5000560802a0583cc00a2080550d007f288016080ab0b00a464804a3db66800100800047222fa880a40224e00036133d4400d208018fd005630800c215578000408000b5080049d02ca91002014609000360800b5105a9a480423c53c000ae080ef6300014c8030133754007608014d50074b8802c08158ad0003408018047c3000182f3ce0001c06b32800b408000c10198c081b808c33fd00005080360801505008ddc807c054c9c000605df60004e70b72c00200555940046,
  0x7fbac00227be6a0004a04223c004608339e90000c0800e8d329c00b208000836cf0c08086b6f20c007608d3277000048843e04190400600800463009e94800e08b450003c0c086800900863845000058804208038dd00055481080a7c2c004c0aead4005c20fb34004802372c001204ccc00030080836900052080100803871016a4080120800f670181bc801e0290a0000c082d7330002b8805444f6a0024608023510024cc811a080062fab5fa08020080009d0194208030080038b00f040804e08003a900b98c8018089b65300001c807c0808f7100096c801e03774000c8069a70000c08024df01196880120802089004eec80c4080098f8594648014192d7c0036089f7800f019e4a802ee59e5bc00a6083849700021080603804f00002081fc33000094806c6af00400482d5c5400a2110560002e1b09cc002a,
  0x801ac90ca03480b8a20c6c0012080199902670080660803bb90014ac8026080156b0048f88016169d0400060800a21002190805a3f5f1c0060897a5c01320803d6f047a188068051e08001c3875d0001408092ab0099688012146b94003c080906d00463c800c080177b0d4a5c8028096f54001e08008db194e388042080033708009ad00498d003e0807993001a68803023e14800a2083353900006481d808002cf05199c80bc048e54014830174c0024066e4c00080e5c6c007605a1680014080491f0006e08084878b280094080dc990004b081b8062c000124080013d08001e709caf9008a0800115028e9c802a08018351a36d0810230e1fc00081040bc004208157800f40880b37000030805007d57000a0080151104a0d08050229e7000600805dd700d810804e0499c40322080d343000f9080120800883004f14802670a4400082445c8c008c,
  0x1697e8004e080002b24fe04800c2fb49400440800257075464816e09fa70031e039eec0006a12ee8003408000670fe4c08012872844003e081a80d0000a0801275befc00040f36fc006c082fa790001a48098984ac4000694dd2000100800761070140803c2fc8c8000655fdac003208073c1002008803a080bc77000ffc801e080044573000880d408000e308002dd0c5a810130080025f0499e081f20800d2b046c8c80240862ac700024c819a08aec0007208000f108003f100eda5442c455d1c000425b324001208019ed04db38800602c24400503f526c000608000a7020ba08100080002b19bea0802a08010f3048b1c804208002cf01180880240800985346c808006046884000e49ceb800100803a1f008688802c0800f7f22d1e08060080946d00046080b4081576700089882160f20a4010c08004a3009144800c4689b4005608002511e127080540821f190000f883ba,
  0x803c89002ecc83645e908c01fe080008b080024b034fb1000205fb540126080206300fe20801cd673280038080467f006c88801602fb5c000801cb440066519370004e0279ec00360801b4f0c6d5880120800185080062f00cf45006c082ae8d0005548004030c9c00380804a5d003c7c800c42dd6c011808003f101f1948030080197900e8748024149514009e07ca180094287ee0002c063958020e080045d02001c81220800b2d7203f88016086e26d0000248092985078003608019310009f48052080878500091880440819bad0020c08276080001f080051b084e850006080d6550001288088080a4ff000768801405d190001c080058f0c2b68813208008cb00273c80fe0801b7300c8a88024270550002e082773700009c802627fa4800280471180024080083335c0708024081307f001bd8824e0802c2f00b264812608106af000c4080461f18a4004808014e3000a8c80ea080857b000ab08024,
  0xd4b39800800800971cea958800a080681100126c80120c9cc0000e0802d4d000f34802e08d469f000078801e0800fb500a53c8020080125f0019fc8030080260f050c6c8034020ebc00c808a2a070000348064111114034a01daf800060661ac0004080cfa9001794801a037eb000ac13b85801162ca074001e148f700276114284000a0800d014436d08014049318009a080051704a52c8006080b269000168807208005956d41b480180861fe50001748032080a18d006bf0805a074ca400043072cc002a080017506ace0805408000b51be358802a08003ad04ac04806e0804e9500e218804e08006fd08af74800608000d308000e3018b210046a0cb240080080007f04d674802e3ffe28006e081596700121480780e41fc00100800f5902c2ec801a08463d50002a88090657fc801a80800515300fd880180801c4f0008888014080015b08002090e32d10042080276b0023ec802807f7f401c4,
  0x272b3800320805a0100cfa4812a08016d3001a40803008151db00072080320dc0ac012408002595f7b34800e08075d100029880362e0fc4002e08003a93ea2d08056080044f7d7314801c080008b0800137035f05003c08026cb0017048032080096b03cad0804c099d19b00001880ae0802cef053e8c80060800649a2c4b08272080089f005fb4801e08001c145f010803a0642fc0036085680d0000908218080017f325ae0c26208001851529ac802a06e20800120894ff100006c805008097d900274480d628e1f8009c0800d810130e0800c0807d9f000e888014080024101b3a080963e71dc0036042818000a080005908003f50424d5002618c4d8005a080752501349c809443b8f40018d86a5c0008080063d09d49c8048080170f0cbe848012c08f3807360802e3f000a7480aa080115f001168805e0800dc900192c803c080055d01e75c806e08132f70000b88024667480000c0810873000cf8801e08015670258648052c17da80048,
  0x1a8d50027c2b964800900c0f2800a62ff27400442aefe400468f02f800200812f17000f2880460801b6500111c807a08019330698c880ac0800ce50e4e408026080587b000344801c5d177c0012080cf65005a188090080127d008cb880080800301013718801c08001250531f080c2080147101d53c806a08059ed00c2588086080f4750002ec80940801a93001af4804e471d9803b608218690000ec805e08007d3003720807408df753000058811e0824daf000084803046d1cc004e08010731c0d40804a0801fb505d1cc8006080107b07742080ee01aebc002a08024c507d730804e1c78a4007a1d632000820ecf7c00bc0fd54c004ca326fc00560800655c6b42080540802c1703e70880b820ef0800183f880801b008f60bf000018818e087680700002c814a0800977104cc8800610000c5020b4c803c08003df9712cc80408b2b7c00428af9c001a00403000184,
  0x825e4100009080a808009fd269e2081f20801e070168b482160802e1f041430801a0846ac003608008215ab110803617110c005e08037f1000b5880200805cbd004c58800410a4c00006080d23b00150c80302ba424003c0800b99002f3480b018cfbc02ca08005f3206d588208141bb8000c0800cf103abc0801a171484001ea8b8300028080010d2ab70080080f0f1000360c6d4c003a4022700030020550000c3b08f8011008610801fc080097700258080140b5bf8004e0804c010017a48262030ee80020080040f005ed88052080020b080037301f67500480807a9300311480180800dd301b75c800c0800b65006324800e0619a0010008038d703a020803606144c017a08008ef008dc0823008089270105a0802e03b18400322d75200078080207d01d9308018080014b08006c500aa81001008001f3243660805c08003770058e8808e0803f3b00059480f2320e78012c,
  0x8155570025a0802e0802dc5001adc8026080969d005c18800c080610f00052080280800125017970800e0c04340006069328004239fe2c001c019b6c0002080006d08004d50676d9002808008593966d8804808002517d2ab880a80802063021d6880680802b55024418801c03ae9000600cbb50000e080029503c82c80169ef208008c0800593024070818c730c5801fc1760400140080258d04f3c0812c03def803121ef7cc004c0800ec300729c80363216c0001e080030103189c800e0d161800340800f0b003480803c081dd050002588078091ed8000808070c70058d88022080094300681c803c081091b001f14807ed00fb0001a31e16c0010080862f008afc802c033e74004008024fb00561c80980805a77002c24804e080189b089bb880be0800623117684805408107ef0012e480320807f430080b080700801229002f10803008238c10000908048080001d080002b381c0100ce06bcec009a,
  0x80159b000ec480845e986c014c2a6b8c00600853ef900008c810866500c0012a38b600010080016f009e408140b2844000420aa0a4001e3dc88000100801997002ee08032108de400642c7b1c004425087c001e060530001008355000c208018f50023e48022109ba8000606a614020c081a1c0120d8d84402645cf62c01ae1de50000a87e6d50004e0811c03001c44802a01a7c0024c51afc8001809b0dbd000018801248042c002c03b494001c0ca89c0024080a24700b79c801a08126ef000a88801e0ae38c0046080103d003000800e1d3e94002a07bd90000c025f18004e080670300959c80161db4d0001a0801b3700121c800610e530005e7d496c013a0589c002ce085cbff0000b4858a08007d3002ff0803404e13800320801145011fe48012,
  0x5441b80062080775d0008448030368c9c003a0809bbd001500800e0819dab0000c4810c0801b7f102084800c080052902340c80140800a9f09d7d4801c08003d70723e48030100c8c00560802ed30030c88486080045500356c8288aef7cc000402520c0042080006108001b71b04e1002a082d4f9000054806cc20a24002c7050ec00060800b57015e508046080095500279c803230b420004608002931b303c808c0800139027ac481260800f4d001af080220820b5b00006c808623dbe00058080fe8f0004b0801202a72c007808004cf006b4c80c80daa1c001e0806b11000530802a18275c00580801843001fec804a4acd98012a0801bd1141234802a08098410001b0806e07573c0118d3955403aa080059f19e3d0808e04830c0006080049d32bea8803e08006230038a48036080070908007db002061000a080eccf0009fc8006080c9eb00528080321cd48c000408010f30036cc813a08109630003e08016,
  0x6583140050027a0c00060d21a8000408000a708000ad066c3100240504780014080493d02c2c0806608019990334dc80040800755002034801e8b569000124c6a4c0012080014b13d418811c0812a010015b0801e08043e10134e480220801723119370800212712c000c1b7094003acbcbe000203d1fe0002408006b900333880526037a4007202955000080802653001f008024080006d0913588052080071f0497dc802c1860d4001e0800059080011904bf8100ba081f11100076c80a80801777000b5c8028080020901b05480f00836bef00006c802430606c013a081e973000130800402170805de08eaa5d00001c804621588000540801b9d02ecc880b449d3d00006bc59ec0018080020b0800301025eb5002a08000a708005030596a10048920f70000208000a305440480540462ec0064080013300ff848186ae6450003e026df400340830c850001448026080017f0891208004,
  0x800829027f60807808581750000f0800e080a9a300d75480300fe33c038e0fbe3800600800049080083f040849001859b45800240804783001560801a4e1c640012c8aab8004e0800dc7073154802206427800183da14800480becf800260802159001cc4800a0822e17000d0880024d34ec00120e7ca0004207a354003c11544400780800337080049d005e3d000a05e6e000741a4668052c029fa0001e080176300168c818e491278014a2c84bc0030081bd790000dc802a08047510451c08030ada520005217cbd4000808247f300017c800408002f50c11f4803c0802e5b00113480ec12f5d4000a080567500a8c080a22307cc00121313e800120261540050080f079002114804608ac1f90000188024080047f00b340800608058d301802480320253f000344e19f800ec09b972700001088380806155000420800808046e50005508016,
  0x8042cb000854803c0804fff01fb2c804c30fbc4000c1b470400420816235002028804808018ad008c2880a40249b0003c2c8b28001233c58c06160800293080051500e7190020080f04f004be8802a401b64008a0805c290012a080100fbac00006071de40086080598900153880e208084e300fb64806c10001b10172ec80660802c81000840801a043ea4003a0a0db8005608017ff000fc48046080363505e7a080560807ef10018748022083db5f000270803808325ab000280819c08000ad08d258801e081259f0004a480140803707049b7c806a08001011c401080e00276b000dcaf47a8006c4b21c000120801b2f00e0f480ea0801b65001788801a4ba45401680803cf10238c4835e0800761006c48800e0807dbf004a0c8046080574d0031e08050080115f01c9408042080a55b007e04800c0815ba1000c8c807e080566b0009288034a07940000e9932ec00100800f95036e34801208003d1099c6080c0,
  0x830f8300025880300801e6d08d858801e0837a210000e4801e0833c1d000150803808018eb00fce0808802cd3000300800301080041b00513100c24494c400468983e00056036cbc00040829b9300027c8006080555b0006608048080105100cb708066080021d00f1ec804ec76758002003e33800a60209640002a467080492976ef401e0080873500060482dc04ebbc000a080017b0c74b880140792400034082cc6500010880240b22f00086022cc40022081d3f5000240802c0800923496238802a24a8bc003a0e1ea0003e080281b008a148030081f675000bd480160811f89004668803204fa8c001008891350000b4800c0802a2f00063c8012080003d1d9958805a0847e4f00003c804e08010730014888078cdccf80060bb1f5800aa080028d487f7c803c080518f0004e481000357b400b63f626000283bffd000060800d2d3a4b14800208057d10006408036,
  0x355fd4004e579f48000c08000f1064b90803e16488400640ae864003c080041b0078fc80960737b801040db68004fe0800be90d94cc803603ef98000a1186bc004aa4657000340821b7b00115880203af0a8000a080481d01a88c803206af300034080acbd0007c8801e0836f8900054c82ca08000ef81f4c8800e445d8c00281bfdd400240804c7900a92c803c080ea6d00039c8002080c02f002be880180562b80036080cc590006d480420800f433137a8801804a2d8003c083b8b1000560800a6cff54002a10b738003608001a508001cd09f29500260800061080038f03650100fc080065504af788262083bf1100006c839e5d4828000a09d74c005c03c32c0076082035d0000f080540804fa50004088008162a780042c1967c001619fb18004a0800abd0021748108080c0310011cc8004a61c1c00320806fbb0006c8804608012790034d48012,
  0x80664d0180dc8046080180701353081520803aeb000bbc81f60800f0d09c0c08024031c68006c2306a0008432ef38000c60b100006c08071510006188062080425b0045bc81c8080a1b700763c805808a2fb900006c803208003b9006d4080e245014401940800ad900a784802e52bc480002080069d0b40dc8046084289b000078803285348c0040c04d7c008608d148006608020b1000e9c80160800e212f2e008006077d0c00840804f91007cec80121eaea800060808a8500234c80081d8ffc00c6080015d4bd520805e1409f4009c07fddc011004e07c012a0800035454ea8833e08008150aa3fc8258326e64001208079910008a880240800107067ee080582f07900006041cac00ae08dd98005c6dbc1000040859f93000108801e08029e9094d94800608008e1006600800608248110000b480c808004cf04a1148036081c46f000f58803c995a80002e,
  0x818c2b000a70805808000a3021240800609f1bc000608009ad0139f8804a08011f52239ac80180261d4003058206400367ebb880010106ff8005408009fd0093f0801408100e1000e48802e1d2734001808005950afca4802c05795c002408007730184f483e240dbf800061fdea4002412393c00867f82180010080c133001e7880c008a7b630000d880660801bd70037a4807203ece800b60804bd901e604804608f9d002700aa6d00030080052937b030801e08081bb000e34807a08008c301f0a080900800e8701480080062d6484006a0803c6b02a8a0806e080013329cf84801808001fd00dbbc8028080001f080022d131a6d004433193c006c0803a63000d8480de04ede80034080032b64a1c0812c06d1e80006080028d0085d4801e2de2e0001e0800011c72144809808a43ff00001c807e08008f5007268809c0807685005c00801e08024d9004c6c801c080010d04af948098,
  0x8006f700f70c82740802ab9000774808a1e46c8000208001a513bdf4800618be7800040800f67005940803c06040800080b3218008445ffd0004c080052f72064880780e3d1800420800ac10143dc833808174190013f4803c0235f4000c41e8bc00520800a7b009f00802407d65800321b75dc00340803419001464804a08000894fd7c880a60801633003174808622f7000042ad24ec006408001fd02a3b480860d7e5800b80800bcb8ba3e88042082c8b5000b4c8126080e3770002b880ce049d1400ee4f4df000440801cb700e128803614900c003a0800125017118805a0828ae30008f4802006ab74007608002cf027c488006080011502886c8020080ab730005b4808a6de848002e10437c015208156bf0008a883a0d10bc800c62310b4000246bf68003408006c5054630833e9fddd40136080274d0ed3d880487d56380014,
  0x1020a0002a0802a0100fd0c8076080065b1eebe080205a29e000ee3505a4010a02f510019eb59de4005408746c0042080ca73000cb880040808077000fc0803c0808e7500e298814c08000ef02b030832e0808923006abc80020800313032e1080f4db1158016208015f731fc8c800c01c41c00020807861000ea880520ed6540006080107b013c688018b2777800120846a8f00036c801a033170006a7ff01400060dfc5000b60df27400b2a541a0023003fac000300806e290007a080109537c00014088a2930000b8801e080283f01f03c805408483df00047c8072080006d0dc45080dc0800a9965faa880a21ee3f401a008031910600f48012080146b000dd0800408000491c93988038553df800fc0800ad90208008208080040701923081020bae04000e6ab4f0002a0815869003164800a08001eb2822e8800eb0f38400a6bb500001d6,
  0x63c02c00460d6470003e4122bc004811dca40012080021d2b256080340800bb90598988038080064d0453f8801e080090700fcbc8108033f94002e0472200008532ed000100812ff50018f0807e027e34002a0814e1b0007e0801a5b6cfc004608011ef0011a08006021a14001a08000491dede08070298a40004801a250001e0800ffb32d114800e08008270133e8800a0801cb7002f4c801e08033350024d8802c08023290a6eb080169a4b5c000629155800dab36d0400d8080cb87000d7c81ae0807a59001878801202438400fc08002c510b48c836c4e555c01921ff3e0005677930c000c02cc2c000440ea8c00124085100026081ee5700143c80120804db1002ec080480d7050005808001cd00b700807208003ad46128c80a808012b30013ec804a08001910e91b8803c08002b308004a9015ac1005a0bbc1c002801c80c000e,
  0x80100000e089a67f00005c80240d4464000423864400808c9e84001c0802f7d009b04802c86150c001208000bf021f2080ca080384b008b14803802bfb4004cc8324400180819e4004a08000a325c780808a0811baf000c94805485373c007e19665801300806d39002dd8833e01b98c0042434e7800580800c6134fc0880140274300112080164f11a54c80e6080770500d720825e02dacc00e2080028d08002ef00b2e1403c0800de50d474880180e2578002a080227f00297c801e24772800201407c8002a080082305e61c80100802fcf0008ac80083921f4008201bae000d2080078d0044c4807a04ca1800a80815a4b002e2880b408026cb001550804026685000621bc86c000a080015b163a288050251458001e02141c0076080136d001c508162080052701133483f8cbed9c03700800fa109b7b4800e0800eb901a5008012,
  0x3349fc005a082968700038880281bf1c8002a082a6830001a4801e08025bd001608800808670fd0001488016080003b08002e70dd43d001801ff8c000e0801a7b02b1f0802e080098f00c3fc801e0800dd5019f0880420801a0503bb8c804a9620e0004008002775e04a0807e054054004257c420005c080013d080020b0124890118b5f9f8006c08000e504272087c80878a430000308030080115900fe10804e0ab084002c094fe4000c08015bb00e8f480d8134174002a0801597012e608024080100f00e108800c0800a67163f00801808043070039708028495d8000087e125000340800577188118807e023c94007a08000e9a426e8800a083861100006c80080803f0b0505b48018080124700167c803c08117670021948004080067f003bf4811a08102df001950878c08c8ad3000018818c08008230034208006081aed30008c4800e039ad80052080007f055d34805a0b50e0000e82b184000608002bd190348801c,
  0x661c80060353dd8004e080016108004a900e185002c08f98c009c080166d05206480fa08efac1000018805c080326b00b950802884abc0003608019450020c4806c0800e7569d26c803c121764001a08000bf08004cf022a51000c08016d3016198804629eadc004408a51b7000034801e08270c100012880fa080017f00b40c807804319400c0080082301674c85cc035dc400640807fcd008c7c8044023524002a0801d3500d468815a08043c7004e84803e08089b90015f880120809bbd00ee0c8012082ee610000d0800a0388d4002a0800049037398803ea1b39400060f4be0000a080cbd5000ccc802a0800fb50c1638803e0faffc00460802e5b0299d08066080254b005d9c804e0803b5f0063a881400803f910069e880de0fd0f4003a080069d00514881045dbef001d4080164f26dce88342db4bdc01aa0801ead19b310809608f9395000014805408080a501334c8046d61010009c0800e9512f4f88026,
  0x807e7300291c806804b43c01e406ac74000c0800db70017dc803004fcd4005c0800a210025c480d2080cbe9005900812c08eb9e100005880101372980008c1a43800220350f40024027e04005408024f505331c806c1cc5b401040a07e4034c1775ac009008042cb0151148072cc8f28006e082f4170002a48030080503500292c80cc1c31d40022080030503b9108048094f20003208f674005e0804973017d00808605e804008808016d9001f7480a82269a4003203b9500048084c2000c602e67c000a080c029003f00800c0803df3000a9880441416200042343ae4003408030a300a53c8086080acaf000b4880240344e0046208169330009ac80600800aa9007cfc8010b0045400cc08ccaf7000054801a0803ec900bdd0802208000f1034f74800c080048b004fec804a080015d260b40816c08036ad03187880200800e870c80c88040,
  0x3529d4045eb2cbe8020822d1a8013208000bf36096c803c0802e01007dc4801e048e10004a03a8dc003008014590097048012080019105817880040ff7b000064d80d4000c458094001e01e4b000e0043790005808001a5010620803e080ae050001e4805419cb94001e02974000906bf360004603311400b0024844028208037df002d508318cc398003820373d400180802e0d001b5480960f3720004e0801bf703fa448032080052909f32080521b42540056192e90002808000c5035e80800e080093500b7c480400804879001134801851e484002a088f951000060801a8c17840066080f2bf000da08064564c7800060a764c00f603dce0004acb234c012c0800c5b007174802808018df06f8ac806e2f0ac8016c080047f043a10803e080a2130004cc80300ccd5400300672dc0004,
  0x823cc004808056ff0002bc803408004e108004ff00687d006c080332f021cb4800e15ef60006a08183410001a4801208017f50757f8804808c6dcf000078800c080d495000180800c04426800440801f991008a080d0081af690003c084b808011a7002770809a080028d01871483f8080033d008a04818004192c000c140dbc000408006530046d4801808006f1406f2c80120614b80008194a68003c16ecd000108383b000064c6f44000e2fc0f8003a37dc4c000608000c5012258800612432c005008073f30050848012080086900563880640800557354f90803c08005fb01db0880480800e8f1c31b880064a3094002c0802ccb002e1c8004027624000c080559700120c803e080549d00afe8800a0804ab100aefc80082200c400220800e870b06a080500203c0003008012310111a0801c039828008626349400e408009a903f2e4803a334e600018b94db0001e,
  0x8022870056b880020824a43000f44801602c2c8005403c750001806a3e000260864f250001cc80160800d7907e0a88050019d180030080bbb10002a8800a08001cf17756480841043f40164b10e0c00be0802a6d00c798813224987c008019de4c007006d9740018080008b08006cd03aeb500061088e8000608401b70000b480320272180078080022d855b38800c03b3f00048080ed41003800801c077ce8001a080017b080047f0287fd004c081c66900167480bc0802b97002e6c803a08000670d6a1080140801a7d009a88800a080010125757480aa0801fbb01b0808018080cde70001f08216475754007c080089f00c23482900801c13001534829a0a2ccd500000880540800061080023907b3110028091fe00150080003508000590f48c1001a12fe44003c08002a10209a48070080715900423c80300b4ce4003c080001308001c15d4405017a08021f5087798800e08026d50009f48012080788b00714880340800119027b40801a,
  0x805cd1000818804c803d0000cc080da710005e8808453832003de302d6c00260857b4b0000f880106460c800180800ae72260388008080a8c100372880ae03e95c001008000c1150dec800c20f6dc00200245fc00180495bc000604e2f8002408002ef005e60801e0819a9300080c80d20803bd7060f4080c602084c0336080010d080023b010c49003c0800469148cf0804806cbc000b40586a800280800757002388801408006bb0c3b6080d20804eb30028fc802845876c000c08004a30b4b1c802c14f9e4000401e09c00300d7dfc012e0801ce1001088819208067450066d480283b6e2c0072b5dbe0002a080016705f58c803c021ffc005467cc74005408050ef00096c807e080004f04c188809608078350014c48012080010d08001a303ad89001a08021f101cd44800603afd801c0080033b00496883da080759d0150ac805e08003fb00a63880060537e4002a,
  0x800e27034f20800808b898100005080340801433008568803c080363b0128d080980800d3d00f5c080062716f400044295c4009e0c3530004ca6525800560803023001f3480780b6fb4002204b5b8002c0800815002ae080300804c1b000dc08054080179b006c88801c08008277918e08024d41eb80056097834001c08007db04755c800c08009fd1c91948042b72b68002a6cdb240012080089f0547e0803c066a080008260b58001608000b308001150152ad0036668e80001a0ca634003c053ad400ca4c32c001c40802ccf007d08809408013f300813082000267700040080153730ddd080380823f3f0012a08030080ec6f0002c080880804c570003f0814ca49db801ba080703300077481d6c8e558005810000178dbd78804e080db25005bec801e08098090001b08002080018501ad4c800c19f9f40010080050b005304800208045ad00451080043b5de80008,
  0x37c90030408005930127f8805a080059501752c826608a98800160819f6d001734800811023c02a0080123100f6f48018094fc5100002c804221cde8001c35a540003608149270002c48014249c7c000a6b218800f0080001709ac08800609461f500000c80de080006108001a51e6bd1002c08006490d9228805808011810436f88048927168004e0800bcf00cf9c81ca08016af245798818a2c04b400ec08ae68900006480b808001eb00a374802c080049d1f7e7c805e042d98006e080210d035d1c8240024a34002415887c005415d96c0004080327701cbb480486b985c002c08011ab00209c802a15fdd8012622ad740088080007f047784801e080004f0a3c508012082a45d0000848014030a04004c494c34003602fdc0002a7627bc0050315c7c001c4832340194085392f00002c80ac4e0204008c080c0ef00a234867808392db0001548016,
  0x8003a10acde4800c5375440078a5f4f40226080c0b50039d8841a35853c00180eae1c00365daf6800240805c0b006c3080140800971008258801808000ad0b70c8802a080016f3d38ec805a6e64d0002408009235ace18807609370d700000c807408277f700097c805e085302700022880ba117fcc000e0847b310003c8802a0a00d2b00001480187d546c008a082869d0000d080120801bef048a1c80580802db3001e9c80e019133c004c02d5040072082996f0009c0802a32e74c007208004c7005dd882760807bc7007284826c0808b0d001b6480880800b9b0197dc80ae08007131bb8c8807e377eec00680f88240022b8b4f8001a08071cb00c004806a080c2930033c0804e080069d0027fc8102215ca000a408ae6800061d266c001e08013c323ee70800414cf28003208016e100145480362a3ab80024adc0b0005e080015b03f2f480740808c17000584804e,
  0x80017fbf8614820608000c7162ad0805e470a3c010e08004ff0236588084260490000808000e31c9f408010253c20002003a16000120802d49000964801e04df00005208009552009f48002080637f00b9a880240810d3f0017b080400cab300080029d100012080402501f0248124082aa510000b4802a08004e181c570805c8dbf1800400836e8016882051803120800283005a5481ac95bc4c00fa09f5b800062c526c005619e460009c0232a80034080060d01d4008026080394d035714801e26e468000c08008ad22d320800608045d900073c800c0272cc013e09e3c000a008034f102ef80817408022e10008e881940800de51839d0801821c44000ca080642101ae8c806608002771df5e08044080276b0167d8806455893000500801f490009108040b03f70022a05773c0072080e717000b788010029f2800d8080285b0334988026,
  0x46e58000a79e69c00420822e830001b080245993b80008080413f009fe8807e0910cc300001c8042d930780130c678180134080241700da90801622aebc00260801d95000b0883cc836d200108080164f01bb3080040802011000fd8801a0315f400341d7b1c0030080024b0f02f4806e260bd0001008011690020708024124788004808028d900145880ba10c02c00ec083059f0004cc80c408000fb02358c82ba084b04d000070800a08001f7007fd480148f7e3c000408005fb02bdc48008575c74001e08074b7003160805e080010711f1b4800e0880455000128806408008a5002f4080d271870400a408003970442ac8016080030108004d5005269002633d1fc00520802a13015a98802c3696a00010084c98d000240802408049630182b8800e277814019008002bd0321248198080204700ec3480440801c4f006cac80d00805683004af4818271146000c6032284010c,
  0x17f864005a4d15c80010047b3800c20804f49036a5480e40800119082ce48052037f38001e08008e1001ddc806239cf880028080035b0d6a88801e0800167dc1e8c8102222f7800ae08002cf0b3214801a0b1e7800180804423003a18804c116dc0000e084908b00012480242f9abc002a080685d007cd880ee1d8fec028208059e900043880d2082072f00111c802c0802c0f008dc4800a08018eb0024788032051b3c003c080030104885c8006080395b0023f080822b81bc018e118d3002f836246000c00811c170001e0805008011ab08b8808004100002554385880da0a967c001208001f30173e0801c081735f00073880480802a83009858800861656800180800503030058800608004cd0fcaac802808003a15a7fd4804a376a98000c080ff49003ad080e402c78802740800f25005be080206e86a0004e256f8400220800ed11b2040801a026d040012,
  0x800d3f006e2c802e14e0b0000803280000168b2b9400c208103e10054d0801214e87c02940cfe0c055208006f10216e0806a08002f900f474801821399c00301e4c44002a0800061044c588036279eac007208002ab005bf8803808009e3001648809018c238001608025cf0a88dc8014a878440018081d3e700009480640803afd01d55c803e13600000640b58d800540800611097e908008043d80000a1dc9ac000808277d9000154805808045f501038c804a080004305096882ec080062f16b840808c064f28003403cfc0016808007ed05bd70806608069c50203948042037e60004e25707c01280804d9500398c82f2080004906c6908042420bdc003c080120d005184805009fb5c002408006cd10a914801c3386f4002c08040a9035324800c03289c009c0807f6300033480180ae08c0036096c78900001081000801d69000bd08242,
  0x80296f005848805222d0f4001249719000201953b0004e789fc4008a080175d03542082020d27a4018e080059f00ba4083d808005cb35ab90811878b3a000087631900012080217d008084801c0ff0e4001a08057af005fc0806408002c5006af8800e08024670032a481060829db90002d0803c080953901033880489b9118000208000e501847c80600806c7d000dfc80822b5480000e080cbdd007ff480124c01c0008808003ad080062b006b1100662a4464000246dd200058081178b002a3081f28850b404380800a6701959c8002080063d08007db002f09000a0804d2f0083f4810e0800e1705e8a8802608008ef0065b4800608009352b95b080a6080071315525c8044080305b00095c80663958f0004024cc30000e0b920c0034052a1c001802f5d4001802241c000e0682d0001220768c00369cf6a0002208e67cd00006c80140804e1900064c8024,
  0x15acbc00126872e8002a080013d0fad4c801208002ef09ab00802a08071c300d464807e0800dc703cbd0800273616c0310080b0b10003cc819e10c7d0004896b04000480802ff500acb0817a08246a1000d5c80cc080d2350028d480140802821009a3c80400801655007a348006087529300003080ae080028d12e31c80020428b000120800e3b001d44800403837c007e10000ef6ed2b88050030c680016027dbc0008051c7c00360324a0000c0801ead01fbb8802e389d0c006e1cec10001c0800fe910eb58809808006ad0500c8803008037ab003148800a39e72403e045581c0018080156b19654480060b1968000c080020b0183a0807608000610958bc800e6e49b8008a6d6cc4001c08a8f4003e16b0d000460b9ed400ba02fa9000420805a67020c34804232d9a8013408016d90058a080460803f3b0027cc800c0801cc90094d48032,
  0x65d18400220800bcf0014b88048cbf0e800b408001af042360805c02a1d800dc08000e916905085424e086c001e080681700197080160258b4000e08009892025688024080099b027ce080360801d390022b4801e188d98005a08000490375ec80105fa654001408ccf05000014804608002a10856b0805a0805cf90068c4803008005510155c4802a1262b8004e02bfa4002c082702f000214806c37a80c001208093b50003b88082ca0074000e08a7875000058810605de7c001e9ce0d000125d0f24005009e24c0732080108558578880220800377017c04801a080490d0044b0800a0805bf1002064800608009a3008430804a081bb9f0003ec804e080a3310001c0805a24ebb40120080061f00966480281bd1040014074d7400761e4368003c091c5000060802c2f019f44801208019c70609c0803e080cbd70001ac807e08002d70800337012fe9000a08129e3000924800c,
  0x802b2700aa58801e026de40012c08a1800120827dbb000834802a0b3910007e08eb39900005480200808c7b000c1c8046082820b000618815604aeec01100811593002ad4800a279378001a46dc14001e080144d002e188064080003d15a950c018080469d018660803808000f181af10808203a58400500800455080055d0075bd003403e75402300fc23c00700800de72744dc80b46fd44c002408007450030848086022f28014808016a9028818801a081bf1300025c80160561a80008087cf43000088801e0481940064319adc0096080002b08d9a8816e08036f70005948272067408014a080092507ca248142022020011408145210001f8806814b23800420ff8bc004208000ad24fda0c0460518dc000e0804453017cf8801e02d34c007217a1e8001cbf4d20003c03d60800120200ac014618428800f408c6d9d000030801a,
  0x5f204000a28c7a0009008005a700eac08038081779d0001d0803408000a302c808802c0801b59005ab080180f2e60011e08009d93bb0bc807208010af0a56c0835c13566801a89b7078000891fa7800040dda600014071de8001c064d4000840800f670b57b8801a0817aeb0002e4801ecdb838005a08003cb17c03c8046080356f024e28804408001bb00a700803608003a15d872c80640806b3900b5ec8198100002f70c254823a02bae8002c69443000180800d035b92e0800c0801a2f002468806418a740002c080035f02a42881e6083036700058c806c0430ac0192c91c60007c08001c906c3d8803c08066eb01c170801e080606b000bdc800e1b651800220436a401be0801a23008eb880340800989105bd080900806aa301f89080320334fc01da146308016268371c00f60922a800dc198db000060e77a4001848309c0006,
  0x82483b0000ec811a0801327001198804023cb38002c0801fff0009e0800a0b3e8c0030080094f0314ac807808109e70015cc8002a5df88001c080005908001c1116e81000c080051b00f408802008002f5026af88004084eca70000608036080f40900171c800cb54d6c007e0497a0007812c2d00014052238008208004a3009b6480260803d800160d0fd400264030c000900706a0001608011d7006a4480420220b000362f8a9400780809ce3000f5480240adcdc000c0b4324008008000c504d47c812a0815a1f0011a0802a08001d308004d5013ac50036080686b0049e080320806c6500025c86040802d6100177c8042082997b000c3080260804f8700fff48034080c5fb001374801e0805539001a408050028fa0000405c298005a2943e400422ae22001583ad2d0003c08000f108004d50394590058080296500ad88803e088bf5d00004c80120c7058008a080136d001aa48030,
  0x8004cd2500c881040809c2b000490803a01d3f400740acda40040080076100534c803e7ca72800ba081b811000dac849c08000b3043b8480020844a41000088802ed18d1c01224a25c80004080004f268c808026459c8c0004083c1bb0000e4801809bcedb00000c802a04a9e8006e0800101025d3c800c080044900cb9c80700800347031d7c80620801391021830803a080204d0030fc80da08005b300752883061b561401ea080021d069df8801208021fb073e24806c118a0400320821019000448805e080150503b28c80240676bc0144080541100393c80560dec70004808008db00da2080d208001af08003b9010b95000408096a9004fd480e08ae7f40016080e755003a9880320922ac00280806cf50012848012080035901bf908006051c9c000e06bf68005408001fd009be080840e64f800060fcb5c0016080095f3e6820809c08003c72dd12881fa11e1b403120354d00372,
  0x659a400060e89000040080004910b18080f0081a479000120802637922c000c08011271a8dec80100234cc00480800a970a9b3c800e088c33500007080047ac778002c0eb2b0001c080024b2e6b48804e0800cb36247a4802c087a49b00004480d057d80c007a99d7f000a274bd5400b40bb1683000004837608002570082c8818622322400500802a89002a1c828e027190000408005a71e5fe8808466fc600090080010d00f9c080320c3bd4005a0318c800302e3af8002e0820cd7000264803232240800c4057f0000120800bcb090594804409974e3000014808e081500b0003d8803207a45c008a51fa4000e802901003e408001910800493028cc9012e0800b2d00238c803a23fce800f00860e802040800d2b00201080a40800b7b036fe88028021948000e080040f20270c80460f41700050080a0d90006b0806008002b3049270804c,
  0x80018500a20880360802dc50340c4801c08043f900036c812c0821a0f00008480020801565040438804608032e9006ce48024025404001e080010d08001f302ce9900200b99c80030603da8000a080004f08000bf04dbd50008068104006008108eb00050c809008007e12806c48024080715900020c801208085a5002798801e0800943615cbc801e34ece0007808f4c5700001082320804735001c8c80f8080062b164bfc83d00800139020d848122080307109eb5880600800175120e688018c22718002208004b13195e4801e5ba1d8005a08017f3001bcc80080c998c006c86444c00060834ff9000260807608018b3047304800208001df23bbb080120c6e221000004801e083acbd0004908052082e01b00018c8032471338002808008dd018a988024081ed7300087081a60542ec00d00a088400cc0c3bc400e4040df40042082b1a7000420805c0b8fd801a2082170d0002ac81da08005db0b7e1082009f46f00012,
  0x1e00c000208091c900019080280800025080085d07d821001409382930000288004080298f002f70803c5171b80036099069300000c803e08001b702a53083dc080006b080013d148969001a0803ba7003c1c80240801ca30256348016027ff0000c08002ab0314b88008442288004208002bd71368480ca0800443080059f009151003207efa400220800a1f0fd4b8801a07c024000c0811b0d00016480480800b7b002ccc8046080156b05e3e08030080227f006300808006fe00001602a144000c0801d410009fc8042084441300034881522ebbcc0136212c28001e03b214005408000a3074e2c803211aca000340801fe1005d78809c083d9090003c08068664b100060041050000408518750001088068083bb510000b88082080aeb9003a8c83a885c2cc01e674506800780bcc28005c2bc0900012041a64001e21d6d0005a1e10f4003a08085b70014e880140228e00174,
  0x3baa0009c037798001808058d5004dd88012084f7fb00015480e80e6ebc00381ce15400ba08209cf0000e080e20803c5b0058d48044080039700556c8070080041b0160bc809010f5fc003204859000407abb9000060dade4009214aa0000340800cc700574881aa080021d11febc85361375e8003c7e4360000a2bc374001eb7d4d000060803e330319448014dbd3fc001e3e9ba0001603645c003c0816d3f0023648014081041b0001cc82c40625dc00e26a0938004a5dbb24000c080005902c434802a08006170093388064080047f59cc40801e074c1c0024065c1c00243fc8c400260800e6b005c788016080016f00dd3480f60801f0d004fb080187ab560009009a440000c08bcbd900007880020804393000cdc80c4bce89c032608000df08000e5016e71027646fcf400100800aa910872c80900802aeb0046d48018,
  0x8022db0083ec80100800a1f0027b480180800139081f6c800204e268001c08001b70864f080560800287080038b00644d00dc0802029016df48066080074524a860802608062d50041fc807008031ed03f35480180645cc00ba083407f0000f080783a12e00032080241900968c811a080042501e33880e20805ea500041481dc0835da30000a482e27544f8018c080d21f000c708040b3ab100008080151101586081f2082247700037c80160800b2d04eb10800801b7400028038010004a1636b4001e11f72000d00800239276780800c08014e30011b88030080051100b6588054080025f091f208012086234d000084801207b4080066249b1c0042077508000c080cd09000a50802c080037145c59880540800fa3070bd0800408003d1290958804218b00400ce0835d8044a0804e8b001574803a0802b3f001680801808000a36846f080a808009a3002a0080c0092e8000e4080015d016068807e0a5edc000e,
  0x724a3c000c080180700411480182d1eec000a08003a91e16988044080009d396ee080101281c00020418480002a023374002e080118d15873081b208028310066ec8010080467b00036c80ea1312680002080035502daf480c601a54800dc1ad570042e080333501cfe48006a097980066306344000a1ce558001263501c003808002b3007054801008018df000b0480aa080249b0523a0809a08b0a401640801dc5000794801c2a49bc000e080c86b0029508034081726700076880441f0be000949647b80012080c6cd00129c801a05f1a000a808059ff00157081d407e068001623001c003c080089b426b64800c080194902115c80c83f218c02525d233801f808079cd0076b8802e0808015000714800c08000430df05c802a6faf8000484f30b000740800fb50e9e58803c0800377055870801c08003131e0d68808408004cf0d5930807a,
  0x1a93f8000c08002831669d08102081afed00137c8006080385f006140805a080136d00110c8036c1a920000408064ab000678801a024f34003408000ef144204817c08003df005b0480cc0804d83008c7480043052a400a40813dc9000acc802a04304803a20800989461ecc827003218c002a080b951004ab0809671087c000c084fd57000074800a07b55800120801ab10bad7480480800df3760e0c801a0932181000010805210e6cc00720801475006bb880140801b25066160803a08025bd000624801404ad2c003aad9a3000660800869128424802a0800239136350803001acd000560800cf1003bfc800a5252d0001e08005f3002c1c824637fc0803960806a2b00249c837a042128010008001af145308806e03dd84002802bfbc0014080b93b00049480304de51c003c0c9df4001c0bc5d40018080a6c10015e480062cf628000e080c3010005548054,
  0x8001011c4db48050061d8c002803887400d40c9729d00000480fabd07c80140042c5804ea0800017168d5c80a8bdaf8c004805b554004410c4a4003c0800c732196c480281bb36400501f8ebc005a08002ef0081a080060d4f140024278ecc00160808461004aa08080bc7be0000a052cec001e067e3000440820bf10000e88034049f2000a80800bb7001710803e0801e3d002b8480580800709086cac80200800da3004984803602765801845b75b001aa082fa5b0006fc86ec14f8ac0018094eec0004019dc4002c0800c830016c4801008002a11b270c801a097d79f000020801861c270002a0a1cbb1000014800c080def50028f480b21c4ee0004a15146c001c0829011000b1c802408005a711cf3480a2289f3800a80829c9f0007c8802a083cbfb00003c800e081ad05000568802e0800517807b7c801808001a31bbd0c804a,
  0x800ceb12d08c801808031210056ac8020080da23000284808808000ef09798c846e068ef80248bf5208000c080047f00a780801e08096cb00431c80160326880020019a080010080035f0f72d88036080346300741c800e679690000608000890800119047c9d0042080aef5000320811802ed10000eb0833c00f40800a3d3050f480b6045b00001e080023978fc4480128b642000ca080042706c804800e0800a67003b30813c1ccb18000c0805e9f028fe0804214b41c003e08029a7003f20804010dbe00014027068016c080023919e1208018080100302b3b080d80246000566080093504b49c802a0800515817fa0804808081c70002b0803004a230008208003fb22b894809262918800040800517008c40805a0802ac500c6cc803c0802bf902af3c80060805f09000588800c04d2b001220800a1f005a64802a6c9778004e0303a40082048288004408001f7080022d049d510016,
  0x8191ff000f548096080014b00ed7882d608002b30c5ea483fe4daa60000c08067850009e8802408006ad00cf80803c7d624800960803d79003e6c803c08000a3078d3480640801583140dfc803608008530235b0804220970c00c80aaa8c0034080877f00186c80140800b1b00275c801e0a394df00001080160288cc002c080258d05dd64812c14293c00042ec374002a080549d00055880180801efd002d188018b43798003c0aecc0007ec909cc007e08005e74e96188032252ecc009c02eb44060c0888f401727501b0000e02e5c400a808b388d000064805498dfbc00100808fc9011364800e080236308f4e080100834ad70003c080300c28e000740800af10420f880247b7cd000180801ca308e48080400801b41009300806010adc00012080027708117480242181cc0104080065b01a83481d8241cec013e080827b00036080865d1b4c0088,
  0xa981800380800acf16965880300803191052838804208215990003ec80360800925002308800a14e22400020801a03000eb0803a0ac5e9b00000c8056030410007e08036ad00260c803608012d1047f98803a0204fc00f608005570377e880ec080346900053080300800ed5002dd081ae03354c00562e251800340b90a0004401a3f8004c08002b3080033b0051c100080566b0003a0802911000654804e080cbd70069608060399a2004c49cbc7800b2615a2c00081eb1bc0022080a59700dc20801a0802ddf08b36c8034ce262c00b602844800b8069678007208002955917a48060080b17f000144803e5caff8006408003770065408008080093521f130804208000e309dc3c800608009f70021208018080438b002ef08030080486d030cd0800a080006508000892d5ea500560812c25001970808e080033d0285b48084080305500737480300eda4400021f28a8007e1fc484004c,
  0x209eec000805226400064a16d0001e02dd6c00a604e438004a080057702f4c4839008037f30125fc80280a599c001809ea50d00000c841605cbe8001c082d725000450802008015650142d08048af5fe000523130a4000808005d50262ac801008010691c5f2480320800d8d0010d8802e08062dd02796c809c593ea4003c0fb2d400141fefdc00be080036d558b8880120a0a340054080786d010434805a01f308005c08004c105f440803a140afc002a1165c8037a0bee5c00ae2f65a8010687297c0044080a0f10016b482e608025e103ed78802a04a64c003c080f5db0033848002036d18003c019b800028027870001e0825cfd00057c8036326268014c09f010003a01e8c4000e08018430435a0809631d90c0030500dd4000a08000a708003c70189c100b6282a3c02b0244f8c0216,
  0x80020906a51880121643dc00540831e4700005482ba08006b91446c88090c14e8800cc8607b0009608d6c4011208001b70779a080260800305005bcc8226080015d017958806e08004ff019334807c097e8400269b177800160800377013a04803005e134000c080055129c8748036080051b08506880c208012af00254c801e08b6a8000a33c48c00142de1ec005a0b37d830000088070080008b044a18803c0802e850052b080300802051002bb0801a18c3f4004ca41c840032080042d10a8008094251928017427bbb0006208031450014a480ba08042610013b880640803d850005d081a401db38028208000dfd2bc348144081c8610000cc804e08068990046808042081d5390001bc806e1eb26000220800f6b0a590c8008083cc1300008c8030607d14002408068b1000c5c80120b510000300800a3100c3a0801811fc90003607fafc001e080157f009e78802e,
  0x8006830106a48048082096900056480a409b9b4d00001c83240226ac01cc06941400d8380814001e08f8980044604e4000421454a40016080f8c90013b08012670fa400360801d95028800800c08003734d551880141238c0035a2a82cc0012081db25000118800a08000713793bc804e080299b0024a8803e022a2400760652b0003601e4a4003e16dc18005a080112d0024bc80460bbde800565cf0e404c2135458009c080026b0f7fc0801c072ca8002a08098f90014c4801208009f7017a30800c09a1e8005008003471221388004080040f0215d080480802b55003840802608000a7047894802e080017f013938801407fa5000d80805e4900ab4080ca080ac5b0014f480140312ac009c38d34c01b40800841423f3c803c0800c2f08883c80f822bddc006a05d2580018082e8eb000408803ebc333c000a09eaa80060,
  0x2969540070098c04005c0800fa30010fc8328080013d080015d06e1b5002008d22c01305a366c003808000ef30c1fc8042161a98001208001d301dda480040c35f4004e07ac100098086d1bf000040801010b2a0001e022adc002a09f8d0001e871eb400980802c4104afbc801206608000de38d70c00ee080991700025881b008611810000a88488b565880058050e380008080f0170006e8800a059fac005c1000011080006ba537dd00280257c401980e223c0020080353300634c801c08000d302024480aa7b5aa000661dcdc4008408001010383a4800c0808023011384801e0c4138002e0800047032fdc80320800dd50eaad880820800251007a94803208b3d5f00005080120802a8303a9fc807c04feb400020a627b1000010807e04bb2c003608271801500800a8114e588810c080254f000c90806e080073700b53c803408038cf0035348030,
  0x6ab90005a38718c001402b29400d8080685d0008548018861dcc004208049ab0265908066080e58b0055dc802808000d306dc2c80ccd6de5c010a08015f700575880be0802e330004ec835c0802a1d00670c801c05103c00240805e0d00c53480500800133a4677c803a01c9e00020080060d015f20803a0809ef900ce4c8024080642b002a0c801a080076d003b5080184c8f40000407d358005c08035bd022a80805a35d124004208000c70a5b18801c08001d30def9080a208012cd001f2c811a1e442800a201fe0c002c0445e4007808ee65700004c8018022bc4005808498b500003c804a0959f8009603a364005e08003730077d080720805689021234802a34ff98001e089889700009c8026080024b00b7d0803a12159c000208002a108006070075990030022f8800c6081819d0001dc8036041260010c080004708001af038659038442810000da3db41c000c,
  0x5fe44005c0800209008fd4801e3e8ff0003a080084190b16c80500643c4002a080036d20109880de27279400163262e00024080f7a5005f28803026164800240806fcd0105308140d2e3500004047ef8002c1a56f0009616735401600724ec02180c7de4006603bca8005a0804b1f003334806a03a260002c01f7a8001008000492ece78804208005c92f43cc81040803121062af481660802c77002e508128080013300bb40807e080052f0063a480ee878358003c08008bf13b5708006080b983001bcc802448a49400a80dc55400080801ee30029cc8052080028725f60880060800c9d03c81c800e3885d000580800593007bc080260805e2d0002d4820208035d5000b1080c608000e512d914823c08008590231d4801e0800d2b001ab0801208011a1012f34802808027b9049e6c805c0860c55000074801608005a701936880722351c402d6020a18006c,
  0x805855000b3480740d0b8c02fa0800c0b001310812a0806f8f00c1a4818c17ce440486117e8800380800ed500171880724962740006066c08000a08013af044064802c08006b9037c548010081f8cd00069c800c0db4d40012080c893000450800c024018000208278db00011c803c2e95c4001009d984300000c8032057958000c08005810046a0804608018f5003d2c80260806983000ea88034080003d08003d7041be1001e0800283005c948062080413501a120802802ebf00048080002b080006ba20e41003e07555c00a20805ced024b0081781675b00032080044503b7a4803008677cf0000d48366283b8004564154b40004080b8c1001884800c080246b02bf44802609313bd0000388030438898000a05d3cc001e08005ad0ea9488014080015b0cd2d08046080016f01a3c48012414ea0003c01bd680002080002f080007183da4d00220812ed700066080600800d8b00186080a230df5c009c,
  0x80cb03000248800608083e90001f4800c02b39c0012080048101acc0801e7c31fc003608002333d80f880120801ce105b514809c1e5bc4000a51400800a41c56e00276080c89500129481563dfc78001e1632ac002e080f28100249080ae080022322863c83500a921c0046080025f0240788006068994006008018a700bd54800e080058f017140803c080022300f518813008190a30000a8807408004b1015e808060080af7f005840802409ac180082180000744febc8036071118037e08004fd0cc75c8054081304b000e6480140884fcd00011c802808012df002664801273b108002c08072cb013f70802208037c9001314802c70c2940048040eec00b2080059f0eb860803e0a89a40054080e4010010ac80ae0806b5f0030e0804c080ed950014e880740805a2f0018e08018080417b00e7d0802a0806ffd0169f4800cc7a93c0028081e07f000084801a080106902d1c080540266480046,
  0x814d370002f48056080ba5f00029880ea4a320c02040d06b4059a0807f6d000838801eca512400341d60f40012100001d3b1c00804e039b34004a0812b810010f080883db6c0001e0809a9d000834802c7bcd6c0042152638004008077ef00028880140e30000024085b33f000028800a59f31c002008019310045d4802e903d9800483a5228001e051edc006608009eb00d5908024024bb8000c0801039012cf0805409086c700001880c6081c93d000e0480020802f7d058c58809a0eb68c0014034414003449f76401683a3194033c036fb404b6142e60002408000fb03e058802074b4380042460804001608088850004388050080032b0235788036cb2ed4002297c878008c0b4f4000066544b40004081982b0017f4800608086870003608012080058f02d5c48026056db00012080214f0020148042,
  0x339f001e208000b508000d318843500f00820fa50001fc802e026730008602cedc000a08017d5004d70803e080040f00916c8030b66a64001603aff8004e08002ab500bbc800cb4b094001e080121d004a28806e2284fc00120806b75001cd880461e47c40056080001f0756808054274d38002a0d1f54001885da34007208f05000be08055a9004104801231b4b006da110a2c001c738a44004e080326b085908803c0d91700002080033502257c804207e7a80010080e2ab0005b880440563e000280806ae1000330803e0802da90174d480280843aab0000cc80381a67c40072082b693000bb080060821e0b000a3c80640752c4001e0800017080032915ca2100440807c8b00569880102b65a8003001c668000c081e4d900030080060800977008dcc8002688e500016089a6b5000024806e0800ceb002908803a0806a07000aec806e052e58000a,
  0x8001eb06d6dc8028080496d000834801409d2c4001c0800d3f13f6448068081541f00025c824c01b10c000403e8d400560447a000dc0e6b68001e7a108400120916c09000018805c080064105cd508046080011902504480623f71c0002a2ef70c00e407c39c00482eccdc0130025dac0012081b00b0001b0805a7a07b40030080195b07e75c815806fe6c00b808021dd046efc805008092d70075648016080b573000a50806808003f1013e4082c237b48c0302033c98010808069df0038388012063b0c00600d02c4000a0800617004d10801e0800bb708d084802a080005904272080360801ab9002fac801a635600003c08039fb000e38803010521800789d27d800820805e210004d481ce19c4b8002c0800ae5001940802e080017b0a47cc80202ec7cc002e01ec480002082b40f00006480701b45fc01e20223600268,
  0xd05c4003008029bf00cac480887a0bbc0068080230300117480b208008a50ccd80804a0800aab00787480121495280066080079d0a9e4c804608001b10091b0802c31d3d8001e29272c004c080061701e414804a0a06d0004622431c001401db24008208366e90003788074084f363000070802238b91400660800d01012c0080020823da1000184807e080017505210080e20849715000054803c1000025c56bbc82ca028a70000c0807925006f18803c08003e530d0e0803e08272fb00007c801608013af2cec98813408005d10031f08024088956900003880060ad12c001c080001716ee1c80080801fa500ae74804823ef7c007e08007cf5d15c8838eb95f74000208000d3080043f011649004608002930800557012ad5002608018550058d0802a0815d6900143c801e8a886001a423ad480004080130d01a97080189019e0007e08021e5009414817008122ab000254800c5b68f4005408045ef010ebc800c,
  0x8009fd018054801a0256d8000c0c58f00018083e600004081d3890000a8801a03d49c000408024af0009cc809801fd2400120815ec50008a88024080933d00020080d808009c7002e90804003d29000e0080538f031c1080d60362c401461398c8012408000df08001370a9a11031a08046d50396dc80d804cf7c02ce08054c50027f0800e0233e400660831b6b0001888022080132d00f15c800c0802f7d00e04c8018080a3b700078c800e0f5a80001808000b5080011563f91100300804d2f00113080288525a000842925d8001a10ce34003408002cf547fa4802608046a90131b080100818eab0001b0801e08000615adc7480a808007db025f5c806c0d938c010e08000170aff508122081ae3100017c821c08beb6b00001480480e7d94041808463c900030c803e0816145002ae8803c09b7a0003a08054eb000744801e3b01f000300406b0000e02a76c0010d8ef1c0038,
  0x8131b300028080041ab1280008af6b280006080045560d39c805a02b3280016087cbbb00003c804a0800679007e38800408014d5001620803e08031a900afb4803a08783cb00003082e4022658006a1f7f64052e4f2c48004434f6f0001608018b300b34c80320ef4200028d7a0f000080800761b606808052d682c4006808003a9018f7c80180801b91001f6c802a0a24180018080260f0ac5b8807c08001bb024960802a053fac00e608693ad00014080040801297004578806c08002232b94a0800c0802f57010758802c0805e1b0003d0802409402d9000038801c08008cb457470803003c0f0007a08019cf06d3ac8052080164506823881e00800dfd6c67f886a80800293006858805408055b70231c080840604f80044033e900010053f1000740286280022080028108004eb01029d006008001379556d480140809a1300205c80240802ecd0010f4805a0801aff0073008034080653f012078801e,
  0x80003d080024104ba010028080092f7c7130802c08004550800823004f4902b603204c002a0f4a88000e0800c2505956c800403aa94001a1c2940003c0851967000058806a0801e2f05c97c840e19f45802342b599000081f64e0001e95f984000a03ac50002c08006cd19bf28800608008bd0055b480dc2c89a400020802c17001870804208111df00171480820962d090000188014080008902a74080181228d00012080349d00c2ec8012080065301bfc8801008000430c4b78801a0800a57d21acc80224f5ff000420815ef900021c80260801093005ae080c42640d800da083405700009482140806ebf003fcc809e08387c7000040803a0805f3b003f0c809e783bf0006a54c6fc00a4080e9b9005e6c83e87acbbc010a08001bb080030504c75100224bcdbc0002537398000c0806d7f01b4f0806c080103d008228802855435800080349d80052080163d20af6c808408039eb001bfc8026,
  0x8003353bd774800828aa1c0046088308001a60136c007208007130658a08060083a523000220801e0fa2d4005e026748000ca6e870003008001cf0108f0801815684000500800ffd00d1e0805a3f64b4002810d1cc00029d2ba8002402fad00046081a7d300038480a2080293f003180833208028130008d480ae5854400042082027b0003d4810201a368001602259c0018080570700a0448222255918024208002dd0311a48018d4cf3c001208023f3003d40803c0817e370000c8801c08087cb0019b0802a056d24005404cfec008003a6fc00065f2e28000628f0c4004605c7f000180803fdd014040802007d5000094080060d1030f8832008003770ba0f88178080658d005718804a65e70c00a2381fd0001c0800199034ab8803c080010d00d9e0802008047dd00d160800c11a54800dc081e3350014108008,
  0x802327005148801408004c7004720800a08007d3002cf48062080055d146248801c6ef670004a029df40064081003300054c802a080a18700cae080080800de7001f1080520805c770058a4801e08012b50011108026080142f09df24807008001b70efbbc803057c0540038bd2efc005e170dd8007e032a9c035c080ef4007c0808a1900216c84c2080159104cba88020157be80078080022d0bea08804cda9f400014cf05c8004844fa98007c080041907a5508024b3ab28000e10bc5c0024141874002a08213af000770803a080235901020c803c0804577005154805a0800f4306ad10800c2fbd28003209fe240178917064016a0401f000b808001e70caa40805608c44cb000014800a08000c1080013308d181008008013f900ae80803cb67c980028088fad7000048804808015292cc658807808104a1000348828202e05c01dc080174100276481ce08001852238a08046,
  0x800481602fd080560826f870002a4801008051b9019a4c80780870a9b000024804a021fe0001008041bf020c408060080059f01c980800c08022910240d8806e0e39e4004c4e3ffc00fe0802069009f58830c5e4f6002740800455b5330882120801979002f6c8160151fd4002a080009d016a40802c0258b8003417700000080801fff000bb0802a3991e4001c080862f000e9480180811365001854804237d4f0002a080096b01269c80540800a9901d9dc80320800c77079870804001b5100038081a1cd000b608058100007103c5d0805a0800c9d2c6214800805d94400360802b4b001280806a0802947002a6c803e0809f230048b0809608082f100073c801609048c30000188030080605f0014888098080094f0b6548801c0612300030736770037408008150021c880cc0d8a10036671faf4000607c1a800048ce1d0002a0800407036f2480c008007cd005484804e0800ae5488be0800c,
  0x22c3ec000c1d84c4008a08f3b80002080109d00191c803402172c00260801b55008ad0800a08c5d4005a08003fd02ce38801a08378e900005c802a59a4c0004608005bf1b54cc84bc0669e403d2080469d026d18810e0800cb52b5ffc8020080501b000f44801e260800002e0805c09027cfc804803fcb400022fd850002e0801645000a74803c080044337c8fc800e55d260000a084303900053480380802a97002b64804011a054006e084ca7d000040802408007e11a4608803c01a78000341bcfd8000e0818c9d000344807807b86c0186169100016e0ca6ac013e0802a7304ed888072143d4401ec876d34029a0800209023ac8800c0809ce90003e08034080093561f0c8801809013590000188066086e81500003c8078080002908003a90cfa45006608001b701f0808030080016f07a760800808162d90012b080163f555c006e2d8f98005e08001150b2194804e,
  0x8001250ce0e8803208002a500f0bc808208005fb1defe0800204ad440022b3d5b8006e28e10c02d40800f4300da6481eeb36018008408009a9007c30803a08126ad00258c806c0b97e4002c08035a10317b480c60800529d7d40082aa0805683015ec4815003986400480ba954002a0800f5b008328801a08005fb0c6584800a08000d3013ce080020d56ac00280308340020080977f0022048006386bc000168d46ec0012080510d0002d0803008002ef050bb0805c1425580022c1506c00e0023c0c02a00806a8d0015f482c403d7bc00180800d3f0f8c448012080013717d74880343620100042024e04001e080a1c5003e1080b4080b45b0002288086080308507805c83120803ca70033088006080012508002d7030f950010080341b08c604802a0bb6680012188634001e0224e800120800f25002a3c804a080017f00b6e08046aecb6400060beb48002a,
  0xae7ec002c08135cd0007f4853208001011251c0802a0801d9900c15c80144bdffc0034080b795009264802408011d71d53d4808429b56c0032080006b037d988030080085f02f3f880420490cc00406694bc002c08022b7035a4c801e0cc110014202ed1c005a4068d800080f8c98001ccd90b000260c67a13000004800608004a9087c28808208029e300912c80bcad320400ee12c7800030be8420003e14cef4005a08003550228d0803408df847000018800c0838b6f0001b0809c033a68000208013bb07897c803a08023630021c080c86b1070022808000e30800359029e61025e699dac0124080ebed0001a4811608059d10063d0802a080119b00b5cc8012023e5800824d11a4000e08003b300609880dc0c64200032083935b0000948034075e1c00060232f8001e1314240096080035b00636080188858d00032080006b08001bb02f2cd0022,
  0x6e7b800180807c0700038880580807dcb000348803c024bd00008080028317f000807c08003a1005bc880420802abb0306fc810e08001fd201af88024081124f00012080800804b0b009fe0802a080052700af4c80067c63c0001c4352e8000c080187102d2d08002045d24005a0925d80048114e080006082d6fb0002448040117774000e0800a8b00cb80811e06ed3c00683a8a9400e8285b7c027e1f938803c697102c00220804603004758804a080e65700146c8052080033d0807608018080df4b001a10801ec8ca840014abf45400060804be5009d0080400801ac90c4080800e08814e500002c80760802a1d00ebc8800e08001c108002a5014df5003a0802d89002e38807408003a14afe0080600262c00046b7c24c003c79824c00ae0f7020002c7b3188002e0804a8702cb5c80323e538800e8049cc8007851ec58012c08090c100573081da,
  0x43ee8003c083eeb5000070804602895c007ea882980002086c98300010c80780801d630067648064756c0c001a051598007e086a44002e08001b108001f302f94100120800d2b7a5524805008017d51b7994807c080125f11d4d48012080017f0a37a0801e08aa28100003c80620801d531146208010081101500024080ba080092b002e2c8162080343700199885dc11e71000e07ef7f0000a0800db7003e7c8032050128002408002d715f8f0800608003fd04108c80e408005fb07954480100802f05090bac8024414e340012080045d7079d08032080994700dfdc801608030cb0005a08020231fa0008208085b700c30c803207ef8800480801e07018248806008002f9054f8880180800b2900b9a8802e8e7c04002005281c001012101400680819e7700031480a80fdbc40052c5980800200800119079d48804c08004810e0e20803205bd74048a08000df035da882e4082a6830003a0809c,
  0xab69c01c20800335009d38812208050b7007024816e096ea8d0000288034039ea0010a08030c70118fc80fc0d67a400820801ce100da70804e057bf40002bc0c50008208032cf00102c804e080227f000db080360a2504005c08017771b139480b80804b0701d01c80b0684ba40012084ae8b000058800604e9340016080e83d004380800c083958004e075a440080080051b0165f4804c0204e401da2f268001ee0800b150105d481ba278610006cbf3d480048080017f024d9880f00805cdd005c88826a270dec005c0800209062bac8010080489b03fe94803ea5614000487bec900006080156b00c97c80280345e4002a308280003e01bb6c00360801bef1205a8803c08033250012e0804c080d60f0052388038080122b001838800a08001b7152fac803e082202100032880461b1b0c003ebcca8003e4080085103c668832a08dfaad00001480ae,
  0x8016331bb39083002be91000220800aab0073ec800c080005303ef048012128f7000060820665001134800608000f10139f8800808005cf028ad8806c0801391002030819e477d9c0036080137b000e08801602448c006c22103400ea444db0033e02b454000c092ce2100001c800408018e5008b2c800c9247bc0036b7f870015e0801f990035ec81d408080e1002084804604992000120800fb50062ac800222c498002a0336ac002e2f68680080d21da80016080024105a12c801e080003d08000950a82a100d2080cb530004ec801208001370268c8807a0bb79c00220800d1f037da080240800cb90110588206022aa402da63f22800322f1224005e0801849008a18802a4bdc44000e0800a6103eca8802a081f1bf0003ac805405a394008a08035650277a8807004d8080026102874005a0801813006de8801c022920000c11b87801ce,
  0x801bd9002f1080a22cb524000e02cd70003c0801a4d0099c88028041ad8001a060b2c00400830f1300015c80684492dc00a808002dd2b375c82fa199a20004e0a1468500001480d6168138003c08025cf03f720801a8ed7bc00580b811c005a0802e01001128800e082a10900023c802a08002c52063788046497a24001208159cb0003a880740800515003880802a218e3c014e0805b670003908036b15bec0312077d00000608038ff02b0d480088c09b4001e03de38005208004b1040d1c8102080065b004e0080fc4ecd98002608013072b9a848042080037102f31881b40800dc9039b7081861fd484000e08008db002c48807208384d300022c8024081c7450000ac80060f073000a21a6a5c0016081f5dd000600803c0802077000828804e08000b50976ec801a06bf48004277b46c00123f74f0006c0801acf000ed88012080b27b0003948192,
  0x800137014db88070080c3d30025988014083020005a08017f500266c803a772398002401b2d0000646667400a4080221b0f4804801808029e3021f6484a230bdd800cc1a805002781571e0003c06360801080826b3700009881741431b00028080cec90010e0801e080385f03c1a4801e084a02f000348801208bb9c00060879ceb00013880080a8f5e5000008804e083c73900006480360701600042058dcc0058080010101b57c80840800d215c5a1c8072080023939f18080080807f330010f0803c0ebe68006a03dc440018081b7c10000848030301d9400300804c6100180c8264049854019a086a6c90000288034080587300d5f08012b5a5a400081a4824007c312aec003c084000900005481b0024dd4013a3ac28802b605facc002a08033eb0015788008167ff8008408120df001a80802445c15800160801795020574801e,
  0x80013301c880800a1416b4001a0a6e4dd000008801c08000df080018d016201000208369df000134801e080184900c14080b20806367004ecc813819d43c0072080023300ed188038025bc8006a0816d7100021c811a12375000201b9df0004c4fa448000868c378001e08019a9002be4811e080511100f1b0801a41443400e422fdec008208011a700dbf0813a08016eb001f3c804c080051505997c8194032c54001208108af0001b880b40800977112e7081300801bef010a10821608014e30019ec8072045c00001e080393d00ac7480384c387c007e08014a100117880100800e75013b7880200846919000338801e080006b0233448070483d14009c1148c400440800dfd00109c804808001b15777cc805e08005f3026b5080d80800617143ca081a40803a79000d9881da08086d700044480380801f9d0079f4802a169a60000608090250002a4801608000c509fc18800e02f80c00100302dc0002,
  0x1a9614006c080083f00431c8064862d4c005c74a6f4000a0800b1b00bc10813472594800280805b4b00034880800ffc3800180809539000a58804c08016131267b0800c36fdf8006c4570200218c1de30028e05269c033055e55c0090c32a7c0004069ffc00081f6c9c003a1146d80066081d5e5000a8c8018047a0c0006080021d01428080fc019a8800562a3ee4002a0802aeb004da8800401b4800008051970001e0801c2d00311c8046080065540e258805a06321c00240809631005b8c802a082cf75000348807a05735c006a08003773b87d087dc0800f7f0c87f8803408001fd187cb0802a08a700500006c806c080399106c72c804208157d3001140802486b8a800142650f00012076274000608447b30001a0802291302c018861035400be0803307001890802426b998000802db48003c,
  0xd8a10c002e0803a4b0379b080180800b03004e60800e7fa944004808040b1056cfc80a004527c009002b35c018008007bb0027fc83de080153d0163f8802408014cb0041108086080594d00029c826e5051b8002c0477d0004c0b6418005a087144d00003c800207858000242e52780006051e5c010c052374001e080f4db0003d880560802a5500092c802a08021f10010188072028cac00040dce5400060a1fa0003208f25c300002c80100df32c004e05d9c00050080183b25a720800a078e34004866c024003e080037704d60080603d1a4002fe080112d31eec483b60802ba50099f8800408002e7033b1081b0080098f002df0801e2046e4002c071204001e7bad20001856e45000040ddfe80050080728f0002188012087ab4001c287214005a0829d07000c18800611427c008c0828b170000a4806c,
  0x8009a900d43c8240080fd97003a84808a08001bb5ac128801608006f1003a5c8026080422302f8408010080007f080008b1f812100a408013ed38df58807e0808eff00086c80180856c330000748034080373f047f7c800c08192b500239480240a3dac001a8b4db0003a0806c2b0002dc802409d3ce100000c8050080654b00adbc800c128b6c00640800397009aec8054080150b049fa4807e0800c31068f10801809cd2001e80809cf1001e1082aa080451102265c83600ab1bab00000c801a039d8800180c4678002e11124c0054030bf4001a08021410066e0802e89a8dc00660481f80098080564d0037888054080321d05daa0800602eb7c002e080010f6edb888014080030103b1508040080241900093081140803d8500eda880140802077038cc0803a11ba0400502470b4002208018c1005aa88044080006104eb608078118190003a080134f062754806eadcba0002e0801c13003114803608013eb00bef88056,
  0x80299b000fb480122baee000ae1c358400aa08003d1026db0806605da9c00224e47a0039e05f43400040c3d2c0074084401500029c80180800cbb08315c80400447e400a2d4c40000720dd46c01803ddf1c002408001bb0800371025495003208001250a85b0802208001d300e544801a78720800cad27bfc0012080001f08000250f90c1003c06403800d2080098f5533ec80024c6b200034080062b48c40880480800c0b06e6888026082cf7d000364819806bbac000408b9e5500006c8024bc208c003cb7ddc4000808630af0001c480460808b0d00a158801e1db3a400ba027bb8000601d4fc00ae0aaf1000180802afb00a20080b63d6cc400040800779018d1480540410c4000c0802c35000b7c80020805d3101dfc8804e08027c1013de4800a0804bad0261d880440800e8700179080160b7ad4003032676c029408756bf0000248308,
  0x8986c0016080003b04db20806c0884ae7000048800e08036e30195d480461c1760001208004551336d4800e08002a1032c2080400800089021420805c080125f003728803608017b9001c6480e4080010d185bcc802e0300d8002cc90080006c08095e9007328801e08006d330181c806402754c00680801d4b002164814e91f8a800b0a24228001c49a2e000d802b05000e008020fb001af080340800f2900109882482dae08002e080016f88e42c84346e0974004854fa3c0016048b88003008058ff006fd8806c08006d908778080080801b6509be90802e11add400547f3374003872c2e400100800529004c2c8008088dd1900005c8010080541300adc4801a5de00800940bf730014c4944b800fa08000d301c5fc802002eda400281a85e4000202c0f0007e0dcb7c0066057068005208074b100077480060800db7049818805a,
  0xa029c0072574f08000c0804553001ef0802619a804000c0810b950002448022080804b0001c8805602e34c0034028fec001a0801fd300c6e0801608709570000b480500800f07005794800c080069d0bf3fc8076080006743fcb080a8080c3bf00024080540802b1300064880d801eaf800140805a0d0115c080de03730c002ab827f0026224f54c01100804d330252bc8096080010f08002390fed21009c08004fd0a62e8800a0801b23051f548084041364001e080062f027690804e196be400ccd0227c00900f53c401c40801a21007364806474151c00200ee234000608017b301c720805408005c90e0e18808e080230900303c801a0255f80102a261940052080006d080025f0bd601004889e230009c08013d9000d3880860a3f94041a4260b80070179e08001a10bb0c0012086d40004001bfc00066021b1c034e080058f0807788026,
  0x516528004e5f219402c626e55000120804193005a148076314580001a080ba530003ec8010d2c5940084139044002a080b5ff000750800608004c700bf7c80cc0805ffb00050480300349740030083e5eb0000b4804e045d50001808088eb00312080060871d4000208004d518c5908054080a105000428804608036cd0015fc80c859cec4001e0808551001070809a08001b1065304803e554560000408004090518e8802428b81000f2048584005808003e505579480c008039af000a2c801e0750c0006c08016452bdec880482efc680012097f2c005a081e751000f00803c08000ef01e8e8801402d320008408056ff000458801c080001f080006b4b546100020e76740046080035f006cf0800208065210003dc805808000610a470c80240800293022104800e086ad95000038802807a7a800068ce1ac0060080055d05778c80900812f8f00011482ae15e4e0000a,
  0x8012cd00f03080e6090e24038a0800737068c908144084039f0000588024032d200036085b9f1000044805808026dd015b7c8030080007f080014b058675016a080189b013690804e14c044002808150fd00201c80262417780034081d9e90000f0802a22fc14001e08001af080052f009961002a027a8c0042253c08011008005810347a881c8100010f00d858805e3e2aac000808001074bcfbc8022081165100013880304569a8001a1a3104009a08002bd0ee380801e08003cb1b2cac80420800359012540806008000e9013500806c080024b080050300b41900f80801a2300a3e8808a080188f01fbd4822208001c9080038f031ee101e60501f400162083c80026bdfe84000408019ab0070ec801a080095f06ad6080366a6e1400220800b2305e590803e080002b0e1dac80524c90b0005c08001cf00b288806a080010101926c802a08092b90007b080060809e950018e4805ac24d50003c1bb028000608001670d635c805a,
  0x815b570000cc800c49d7cc004e08d8b9b00001880a2aeb4fc0060080010d269f1c801808003550d6fd4803208b0f00028080935500024080780823f59000270809e169c9c01680424f4002408193ff001e94804c087ca690000e480f008001e742e7248014080626500092c802854e7e400540806ef30043a4800c08006b9ba7a348072086ceed000048808a09b664f00000c809c37b864001e08002e302f5208038090b86f000010803c0800ac10305a880060802795006284821c031d6c03a607b82800247661a0001e080735700387c80020803fd302bee0800a07163400200804b43001024803a08955ff00004880d2081a6b90004d4806e08023350010588166062dcc009e82b89000420800ab5020144808a3a63b8004e0800871008bc480160800fb5008fd0802408569800b6026c3c005402596c00280bceec004233ae00019208001eb00827480420800b6f0cd8a88024,
  0x8001e75c370080567f8dcc0012042a1000280809c2b005b20800cab23e801e0080274d000858827205440c037002f97c00fe08009e300176880044d64c000142ec028005e08051e30006b4801208591a1000078800e01b22c0054080092f022d548042080b76d0087b0803c080103f003b78803050019800880801b6b0495d88074273220007e0805b0100035c80280803001002c4c80c0080064d003f9c801e080094901f1e8802a08524e10001ec80b402dc9c001208007ed05083880144b0b5000880d8f000050080ab070002e0823e080085d01a7548044170624035e0801ba70091e0805008001671e920080c608005c011208000e52f85308092080374f072c7c82882f6a44006008005150206b480220802dc7002928802406add0001808000b30cee208006054474002408000e3080016f0e97b50026172600002408059ff002068804208300e500071c803408018e5177dec8078,
  0x9b52c001a9d9e08020a080007f14bd9c831e080009d02396880340800fb30087008018080ba5f002e50803601ddcc00180801f7b07ae74801a0bc800005404d51800480800ffd35dd58802e5c1354000c06990c000c1392cc00600800dbd0512ac800e0806bbd009b208270080a22300098081bc08003050974d8820a694f0c002807b4ec00a404624c00365ae530003a4a5f7400660424b0000c0800e3b0f50e88024080010f7b8a90804812024000301000025080004341dde101340209c800f408035ef000450800808002a100a000803a08082f100069c8024036d1400060816c9900061880123f3f84004208006df1503308006084690700003c80140807ea70071fc808e358ec0004208022750ed39c80b6080cfb3000370801203655c009a08003fd0754988140080107b00dad8803405a27000bc080010108001250223e900160802f0b026d24800e0b6bd00028,
  0x800a9f00e38080f008000c7080016704f6a1001208329c500022c80163e6bb0003c080048b00610880a40803be1000d90804231888c02d0045074000a0802c9f05bc988036080055104196480240380f400180ac1f4007e0803c9702dbb880180804f7b000a6880420804df90021fc800e152768001c08003d70039f0805008008270055708096080349d000ca481b60859dd900020884264c2dac003aa417f8003c080061f2f6700802a08048130043a48006049ce000321fa8b4002208003a1648b2880060801c19036b048048020e2c000e08023f904f6c0806a080002f08001f309dced023c01d8dc00de0804b130133e880cc059aa00028083f5db0002708060080013d080014b133dd1009602ad5c006c08002d71dd0cc80263927400064ac9158001805bff8004a02e6f400b4121cfc001008001a50114fc8072084d1d10001c8805a080c575003c24802a546b4000080805c33025bb08022,
  0x80015d02e9908022059a8400ce08085cd00121081d20c98c4006c08e50c006008068090003e48158125e9c000608063e9001c28800a09d8b3700000c803c122c4c005003952c0088242304009e9f6080034208018c1054364807608000e54170308044080834d009c0880780802a6d0091a880b80800043201e28806208001d3325c948022108c6000140800bb9002038800626bb8c00161e264000060641ac00b009fd6400720801f85003410800a1db5cc002c1cfd8400ee0b173802000802e0d0045f8809408007571be400803608ef7401be744a28003008005cb025cb8806a0217a4001808068e10007148042080aac5000f30803c0801349005ef88404924c70001c0807b3500421880985bdba8000a0800c31036da4800808b824100008c803c042e8c0028080058f04dbd48026074110000603a60c002208005db007d408020,
  0x80f7e7001f38806808074b100405880340a51e0004e080003b05088c804804bb7c001e82e49800a24e0e040002d8de50003c39cfb8002203dac4000e0cda0800463ec8140020080361100235480100802033001a7c800e8ad030002808002a108006fb0078c1000e09e3b4006008f54c002e0800f6b54bb688248070d380058080efc5000228816e084fd4700027c80428bbcd800c61000bb90023348170080283f000d8480760807a2300039080b602caec00be080bf7b000168806c1fedb0002008002874864d0803c05250801de0801b3705324480ae080010d0127808002080032901f594801208092cb000d18803022eae80016365fdc00260801f97052580801c08030a900b8c8807408182e10017e0804001ede000d808228b90000908030859b900026080051b26ef94802a080351703887080c6085885500008c802a0648b0008409a418003c,
  0x22808003008b2553000068802404327000240803f0b02b86880400fb0e80068070d08002405327000281bcae0001e08003cb003f5480120817c570009c0802608004eb3ccb84800a06f72000540802aeb012fa880e073a4b8002208000f1011f0480440807271000a64800408042e300776482fc080775f00f30481ba080040900a1b881020a5888100000c802c0806b95006794803a080180710eca880a406386000fa1b65f4000e1a26d000165c727c00020811d77001be0810008000b5026ee08006080122b1d3394800e01e30800f607e29c003016fc3c0010585aec00c0080025f08002c5009205001e083ed3b0002d080c80805efd00050084e687688c000601b1e80058080034700ba7880060d6bfc004a1a42c800040801e250019b0806c025698000c080204d040f2080440800241b2a9f882ee07045400fc08042550019cc8006080213504ae588010,
  0xcc22c0112082ad670000a88056083c8400160801069095af0800208000bf08000e91d0d05415c081568300014c820a08006b901cee0806c2c83e8016e052c1c03a808009071d4eec80100800067080033702970d001205d018004a041a7400340800f4700a41c8024080023927c324801208004a3025a70800c080279d00c288805c418ee0000a0803067001c148078088bd7700002480240802d4300d6bc802a08003d70f74408080080711500f440810e0d5f04000a08008c301d9108074083d47b0000e88006a6160c004624e55000660804451000eac816a0ba070004223d28c003a080c98f000a0880ba8400fc00184f4454000c4f554c001209d057f000018800208009fd04a09c807c08004437e1ac480ae08000ef01d7c0c36023d18001409959000016024e040008394e04008801b054004a1d1d60017e2f0b74001ec15918001e080059508005ad0045e5001a,
  0x8019930159fc802c14c70400705ae1b4006e4b4970003a08001cd0ce1fc806e02dda0005a5a2354014e080ecc300063082ea2a160c000c08013d5020ef4807c080296900825c82a26bf8d80034355200002a08002390182348050080490300a714802e080c4cf000150806e02270c00360800a610cb668803a08003a90b2d04808a2cda20002a134e44003e080009d017f90801e080157d0d53c480a80800c77002ef4800a1800007d32b10801408011f50bf4c8804e0803143017974802a08050ef0021e880360800aed07a504804008075a100162c8078080015b06d14c803c080020b29390482360800f5b0048e880540801bd9000a30814a080026991d8dc80720802b7b002708804c0801bf7008be08318d2d2f0000e115c8400040466ec0018080146b000fcc802a02671800928050ac00480800fa700962c8028080715d00093c80128b9020004a080c7a500221c804001bbf40110,
  0x2eea34007c080153d00264c806c0800ddb0f1a0480780806a2b001f2c80261779580034080292100267080960802ff9085944806c0802b3100630c802a01f8d8000e04957400100800083021bc480200801c271d7c7480b20801127001068800c0804601015ba0800c0ec6b800380d725800c629aea400545e1bfc00120a4240002897d5b0000c6a1e980002080018d116dbc8010857ab400126ec970002a080067900812480080b4304002a021908002827c798002a08009770028a48014080059f01a084824408001fd3c5b8c82426923000520080006b080040f0566410056051b74004808c549100008c800408006bb6bb17c8008080230900077c802e08004b100baf0800c023118001e0916a8f00003c809e081430b0005808004666648003c736b00003e0310ac00040806df700036c80542b2c9c002036b86c000608013f90210e88022,
  0xca53e70000048474,
]

theorem S0 : RSFrame.seg 52065474000000 52065474997226 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400414404004110504114404114110000455454114511554115414015510445051445115451515514411414511145441415451550555514415455551545555455555551550514415555551455554451515550515555415555551551555451455551555555511555555455555555555554555555415555555554555515555451455555455555554555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065473991808 0x0 D0 7548 = true := by decide +kernel

theorem F : RSFrame.finOK 52065474000000 52065475000000 52065474997226 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400414404004110504114404114110000455454114511554115414015510445051445115451515514411414511145441415451550555514415455551545555455555551550514415555551455554451515550515555415555551551555451455551555555511555555455555555555554555555415555555554555515555451455555455555554555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065474 * 1000000 ≤ n → n < 52065475 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065474000000 52065473991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065474 <= b) (hhi : b < 52065475) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065474 52065475 RSData.cov b hb hlo hhi
