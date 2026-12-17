-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065411
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:31.176053+00:00
-- url     : https://prove2.me/submissions/0e3c58ee-bfc3-4841-a9d3-468ee4318815

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065411. Every even n in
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
  0x802a5f03522080020803cf7005294800c0d9a240012080c0d30017208034d31fb800080824d7b0001b8801608ecbc00420800449061c68801e0800989004adc8020d79e340096027970006401a748001408027d1013e20802a080048b021a7c80060838d6100004080401104c0000c482c2800560826b3f00006480280801345032d848068080038b0a0cfc81800801b7300187c84f810f8ec02920390d80002368abc000a68ee300048080026502ad20802a1165a4001e08031a9007c50801a080007f69d5d48048a5d3dc000c0331240058080e357002154807a05485000b2080045d0a5fcc800808023030924dc805e10fda0000e28ff84000a08000430801f080180822e170009008026087c487000064801c04d25c00542b8c3c0056080c98f0006e8800c591b900046091a22100003c800e085feaf000058802408aaab30000a08096c7872415be,
  0x4551000300806f8300fc90804a0800233010cc4802e080011b160140801463c8a8000408007cd02211080020722fc00e208005cf393ac8802a2c13e40038339b1400180b53cc004e100026b01236880d20800d5500d534800a080006b08000b30ceb81404408206d1000128800c05b36000460801ee301e56482d80bc9b4045a08010f11b9d5080060802047004d34807a080049d06a09080180892c7100004080600801ad514c800810e080066500d304800c01f814006008001df008f9c800c1ad2cc0118080a1530058d4802a7c8c3000060805261012f3c801a080a3a50006d08004080018522af58805003fba800040803c0100cd80801408017630050388010424f38002a080064102538c805a4a9610000c080151f0057d8804e06c534000208003f500ad0881c211d2740436080038b0047b882a2a6a45c00060800359026ae88046089904003008002ef03cf0c80420801ab1001bd88054,
  0x80a493005064803c156a44000e100d78014e1e450c007e0800ce53975c0800e080016108004a303284d00040800eb1002f7c80385bd23c00360800e4b00124080240800bf57ee24882be2281ac01d836cd8c00240f180c00060aeac8000e0b6164000a0391f8011c080103f01e470802e080006d583bcc801e8bd178006608aa3270000b4827e03cad0000409787800080249c8003a0365dc005605c4f8002e080028109dbfc804a048718000a01f614005a08232bd0000c08080080016700b440803c08002a100fad880a8036308004e080032900ea5c80161b8cd00018080004f2f68808032080096b00325c80f6080037703ba10802808001cf2be8a08098083eeff000070812418e7d802520a97a2100000c818008030950466bc80200807ef700847480ee08a71170000a88096080468b00c9848150061194002c080080f006a0c801c042b94001e,
  0x80130d014b308046038bec000cc2ae340036080011b0f40e080c6082715700045c803e701d28005408028f7000d30807803d1c000d20800d1f00110c807c080a12f000954801e080064d002dd8800c0800b230027308096080285b003b3481a0d341f401b6080cb870038d881125de0dc00bc08076f100026c828814ffa4001603a7a0005408ec2e500004880184870f8001a0373c400944c8a8c001aa2a6b8002402dc50004c0800c5b0084a8802a70884c006c0800035068e5c8066083575300006080c00800139089fa0802c080ff8f000c3880480804a6b00561880180756680004080d5770050408096080f2ef00044480ec7ebd7c01861d95100460176af000a88caea00006083bbbd000084804a080008bbe6300802e4597a4003e0800d037cd6988028088c9800260801ab100676c807008053230028148126080cf19007320803804ec500082,
  0xb368580064082bd29000c008036085597b0000cc815e080332f001e8880840800d7918e11080123728a400d608010250396008098768bf0005e0800bdd01b7d4805c0a8df400940280d400060802173000be8803206725c000a8e7c100056088bae9000064804602c26800620803ec005208066c500c030801809a3e000300800f4d00e28080840801c2d114ac8802609e1f4042c0a2b91d000014846808f097f00002c80280800b890274bc805408082fd000324801e08498bb00021080120800d8d00803480080800c4107198c809a465be800060f0234004209ad2e300001880560f727400121f7b48000a08022db001164805408005ad0800623002d9d00067c044000060813dbf0004a480720833dc30001508006081d13b00035480144368d400400802659001a1c80380be874008802dec4002a09dc605000018801e080e6b700060c802a0863b8d0001c8802c13cca00078,
  0x800b15ae87b480a80803f8b01d85c800c080083300993c80c2080333503168880523d25ac0050095457f000014801608080ad0094f88030098b9800b60311e401fe08524650000408058023cd0004808000d33d5780802a080595d00261c806e080011b159ef080360c61cc04202c7e0c000a080077900d7d0801808091bb003ea0809c08485ab0000a8805008000bf02ac6880589db678004408000d33e66b08058389ee0002a085c52500029480080912fa900003483520807aed0055988020080098501eb688066080194505e03c80063e948000161ee22c001249af10002468e9980074081b00003c16c71800e808000a708003f108d22900c80804021009458819208065710002848274080015d38fd0c801e08000139cfa208080781360005e08020c512cf8480060bdd08003008008ef002898802408017630140d0802c0b6cb11000008802e080017f03c9b48182db0f38000c0801db300176081ec,
  0x82cf09000068835804f3f8000208004692bd12c8012246c10005208000fb0800377012bf5004408033c102c77c809a1027b0000e2865140108081a8cf000274804e08026dd0013d880ac0800f0700a77080120800b6500b2d4803cc5ccf4005a08001bb02d5a0805c080b573008c48802a0badac000a0800bfb2f2080801a0e5eac002826f3f4004801f92c0074729d3c004017211c02fa0f2f70006c187848036214671c002408d65c003672e9c0001601a78401680adbec01f27792200048a2b7f0000e04e8ec0046080090700c6a880260806727005434800c38150c002408091610004c480280f3ffc001808001c9024a4480802ebc34015c058624017a039a10017456ad88000c0b0410000a0d39ec001e080048109a680810a080fe9f0006448088080931100027c802c080005306fadc8010,
  0x2870a0007e848cdc004a0806c2b0025f08064100008b092058814a081165900027c81dc04dd5c000408009ad3737c480b608005c90e7bf8808a10c93c00fc0a2a94000c080116f489cc4816608059e90008e8803240103c0066b2d9d800c602ce84000a0412f80026080e36300065c8040a9abd4000c044f4c01aa0801bd7000c308314033db80034080052f03de00802a351cb4001442ce240012c5f8a000fa0800e270a57bc808402fba400062617c80132063da40018080058f015f9c8002081ac5d00014080a20873dc001608000a708001cf037b31002c080091d0019d8809c05a44001ae080789500660c808c0800be9008bac800643bac0001602d57c001a08f62001189ce8b00038080491902ad40801208340e1000314806401b03c00b0080010101dcec80040490ec003221ad38003a080001f143c648266,
  0x9b24c000a0800b230029588048bce3080042080307d02574c814a08004a3038c70805a0800089028a6480541d8e24005a02646000c60823da90002c48138346fa40026064738000c0801e71019d80801801dd50001e28ac5400160800ab5cf4068800e08026ef001b8c839c145f94017415142c000c025d0c005808007c30210fc80ae4a1c4800301c9a8800c008020fb046d5880124aa3540038080185500ef3c809a0800b1571dba08024080008303277880320714dc0024080220300297481d401a1ac00d208001b102aaa0800a080142f1758fc802a0800a57009348804408089d10054708066081125d004e64801c080021d08002f50220d500500801c1308a84480b20801e2f003b88805a33ec1c009e08035ef017a5880a008006110051a8818c080046337eae0801e080033d0057548030084e4c01ecc3711c005a35f9880062080283f00caf480061913480064,
  0xabe88001a0566d4001e01bc080004080128f0013e0804e0404ac00020854649000200802a1e91fc000a08421f9000048801408000e5080026b046a31001e08025d9033e84800445168c0086078920008a080015d17df2c800c46d98c001c3d1b5c001408332ef0000dc80180800c0b2b4c5480a80e89640168080033b0078ec80c608028ed040bc8804608001df090e348026095720001e033d84004008034010032ac80420809221001320806e0808119000e54801e0833a806c608066cd006f74801e0800685007b40c00a0819e8b000a7480020802c35006e08807c0ea7b000144273e800220a58c7700000c80306c771c000c0802b33001fd4802a080010d0140e880120421ec0042080009508000e5063ff1004802724000020800b4700237480640806f6501e2648074080074590a32480100800905149dfc8014024aac00460800be1002ce8803808f54c1000028814e35001c0080,
  0x818dc900214c81840800827002ea480080800f17008bfc802208002c50a4a7880480801c4f044c8882de0800a2100244c824a6cf918002c0801b9117cc5080060804c1b00769c80ee0b35f8001a08002230cda2c8016080094f0034088032080235104847c8004080b68700153c801a0854a1900011880343f15c000120308040054080812f005f7c800608008bd720768807a0803cdf012f1c80420802fcf011cf0817208dd2c005c09acf4015626244801022c88640034083058f00009c801466f8840064200394001e0806dcf000ab0800c08005111158d8802c08007ed17b5a080524d1a5c025a08da3b9000038804c0801433000c90802a942294000c12fc9c007816ba14009e3ea968007c08000c1080071f01386100060802ea300146480320806697023f5080a0089df0002001dc30000604a69c00540800ae500263c803a08000b30a8f4881984dbe7802a0080013703b9e880c0,
  0x8003cb148c80801401cb6800a001f4e800320b947c90000048046190c9800386e2658003c08136bd001640800a080173300132c80081a2dbc000602e0f0004008006a30a425080561bfdc4002a080283d0005f080400c1290000608004cd00443480c0082f5bb00020480606c3a5c00a4080f67f0009ac803c04b184001e08054f7008c9880940801bf700b220812008009fd006120837e080303b0009b481c80336fc027608007272afee8800c0812f5b00357080da052e94009c04322c000602a7d8005411851000308f4b90009408000590800851038ec900260ecd34001808427d500004c802aa6976800060802d4300a21c802222fc080014080028d0e05a080180a535000360800b1b3ced5c8010339c240038080a0210006ec8010080067909c93c800eda304800060300ac002a080aa390001a8802808033c1002c588030081b2801e2,
  0x804fff0003488014080031d00b4a0803608029ab0054f480181c93c4000409de0b500000c801418c764000a080614b001b00803c0afa5800bc08000616cc190804841fa80016008003d112c9c0806217137c00300ce48c0066186250005208009ad00449480ec0d67cc0022043a10007e0800c83001c5c80840838fc900018c809e0803d030032508072083354700043c800a08001f7075a98803201aa5c00f6080049d04053881cc0834b2b0000f0803c08000957b4b4880a20813e310005c4807a0802c870007c0819008014990fe760813e0800c9d00635480060800989001ea8804816c7b8000202cb0c0012080c45700032080300800089080026b03bf8100a20800a811ad04c8138080094978db0480d008042e3003f0c8152080090708ded880420aac54001c0805c870017dc801e31e450006024b070000e11dcc4001e53f648004c0801ec10016e0807e0804c8d0143c481760805fe701b62882bc,
  0x8026530bdd908042081012d002efc8004080b98d0027b4807e08436db0000a8802c08003d1024bf0800a63042c00e66f59b0005208004d57f4a54804a0837ca50001a880a8034cb800d00801d9f003f48808043d338064608000fb03c9848204080002b1383b4802a08008c331f7a0803c01ab68000211aa0c00242def74000408056f300126c8078da72f4004408016190aa45c8010084fa0300015c800208002812ce1d880040fd530002c06c2a80042131524000403f38400420802b690029288024080142f0029408086080478700386c800601f2e80054ce2100004ecbe58c002a02191001301034d001ec08720cb000168826402edd00386080f8ab0015148006549548008408059f501a3f08070080064d12a2908056d7170c001c2090c400320802485003158800c17d5900040056f7000e06095b0000c083db910000c88028,
  0x805e1b02971880608e1d480024080625f0181b0805008053db000a10800a06adac004e080567100dda080065bc7f4003847d0dc010c030bac00660800373005580803c08002f50051788054193620002a17cab4002a080ad4500691880380800c6d017df8800c1a9230017a71754405dc2e742c00a008002dd00b88c800e081619b0024c880ac237cf0003801b260003445d7580024d4cd90001808005c9002b8080260616340072080300d079b50800a08001eb009a14c00e0800e8701f96080540855e13000248805808006230ac78880120801bd7007ee4802a2e0b3000f808000173618a080900800b89002a40828c080640300d3388240080002f05a7088048080207d004578818c5f6a00003e05021c001c5b2ccc000208028bd0274e8800c08026cb01565080304314d0015608042c5000454803a080022d59df3080482516a000120536c40026,
  0x18bd6c005a0f68a00038083a08b000050803c08012bf0142a88102069e5c003c02ab2c00160802f4b047e50801e2ef2fc000c0801c0900144c803053541c002608239000ac08001a3037ed8808c1055e0018a1a4c9c00ba0887649000078805c080035f0247608016082729900045c800608002e30091c880200804c9302ee88822c082d33d000090839217ecac00c4080035f080039700786d000c09df44005a076278000e08001f308002cf0144050022121cf8004808009a336f58881080803db50103c8802c054140005a03673c0018098f9ad00001c803c53e57c0034100006d588204800e08030ef000b6080720805cd10106cc809695659000120198d40052080892d00088880c0022a28004e08006a10022448002083008300014883247650e003421b30d4009405d35400144a7e3c006608ef000016087e1550000248036108f480018,
  0x8002090380dc8012188ce8001a080c88f0002b480640800eb10017f4800c080119b005604800e74e978003a12885c007e0802441000f188072080a37b00035480c008008e16d469480620800a8b058100847a07a9b4001e080e6ad0053b080040197e80062171754000a4472d0001208038c9044d24802a08147a10007f88008080204d170108801608025f90cbfac80544b37a4003034b27c000601e1c8003c080017b023130801406951800520de24c001802889c00060800a310051188012080357b00375c804a031eb0004608003350ac764806e0816057000a5880a20806cb300618482c433f7c4001c08000a701f20c8030c5558400240f6444000e0202c0002e0812b110023f48024080467f000c6c80300961440122c29c48005e4ede6c03aac635680108080184923b32880120808233000f7c8034080684b001d34801e0817b85002130801e,
  0x875ac003e032bc0001c04159800c649fe6c00080810d81004324802408021730009bc80e40803c170023a480c6080026502ec708028080002507a58080f80805345002c3084e462329801628d566400248ac3fc002a080260f010c38805c080b7470006d08030080e58500025080781a8d20001c09b02800300801ef70055388036080571f000b648002832348004021ba7800cc080014b069e408032352c0c01021648d8001203649c002201e21000260800de5028a8c808e080001f0e0ce88062080fc790003d48018691d4400420800f6b0f901080b408092ad007eb88118340f080248033d48041a08028210005cc802e080a529000258804408029bf03e4d08040b9b230000808009590134c0804808046b1000ef0812a0b0f040012660618008c082494d0000e08070080560f001a40800208011c503b6748048033fd4006417d2f4003c,
  0x8020a106b0ac800c80487c0026092ff3b000038801208001a30174bc803a080401b003e7080840805beb01f15884aa0803b9b00054c804e15214800d4a3a05000640247680092080e20300508c804e6e09f8003408001190169e0821c0800e4b080868808a0802e190294fc8038080240504961c803608010215b40f8802e0800f43002b2c80aa0882d87000058802433a540001c08005f3021588802c081c5df000130800c08009f7003d78805e0747e4000e0801541005740804e0803fad00814c80ccc74c2c01500874a9700010480667d94a0009401a298028a080155f000d0c8126080669b002ea881540c01b0004e18000117005ccc092cb0b9000340d6038003608010510c6a8c806c08005935a849c805c0800ed100187c817a067e9800dc4a5f20002608019a9131b7c81ba0807705001320800c1a91480012d69f140030ba0234003e6d17680016080c10900663c8030,
  0x189eac002a080003b0eb140800c0804b6d01c1288102beeeac00c80729ac009a08f3a0000e08044590012ec804209bd40004606bff4002c4a05dc0006080538f0012b08078081ed8500076080283046b000fe080144501f60c8154140094013808001d31b321c81f208000ef057bb882ac080023b0089408008080310300e510802a087b0790000d4804e030ac00018029ed000460802f4d013eb48014082cb4f00056c801e0800f3137e62080600800b032b58e0803429c08800300800049080031304dc8901c22525c40098038b54007008001a508001f705d925005010339c00b40804b6501f15c820409b03c003a080000d318000802008444001cc74c0e800f80e4c0800061094d4003c080b3f9000854800a0991e0002c08115190000e8808408007cd07abc08094080092544389880180800c2502e398806e080065b009a94811825a1b4006e080184d03b500800a,
  0x411e000580807c670003908048157f2000625e327c002a084b641000208804617e9a4006e08003ad5cdfa0801243a3bc036a01c878000c8206b000780ce76000322fa1940006072f1000280801ea1001860807808744170000f08012081409300357c80b608333ad00046081c20800e2f001d2482ac94dfd4000604724800180341d8003c17cbf0003c01a168004608018b300458480140207140168032dec002e080612d003228801e0800b890014648048080337900a194800c09fd02700000c8030080382100e34c801e549b5800560802b3d005fec8034080059900c24c8062080008b3b822080825f1d2c01ce47fb80005abefbcc004a08122d1002f988012096cec00b2020df000f21e5fcc03a2080187f240ea8817416eca000a0083673d00006080060802e930031ec8044080a51100a754809a080214f0007c88042,
  0x80963100228880165e7cf400d20804799021b28819808000498cb6f8824608003052f7b3480ce080004f09823080a64e4d7c001a0809bb1002b70801208ab39d000034807ec62170003a01b7d4016a08004eb003d58828e15793c01a823bb0c00080800a6f0028dc8016080099b0084c0800c1889e8000808031ff0027088094080179b052e90802a11e53c002411d3cc001e086a9f90000a88038a18a78003c1b09d000420800cc70226b48048140d2c002e0803d3703f6c080ea08099cb00219c8044bbfea401ce1963b8008e93183c030630c120008c05b8c8000a08029750005f4802a8251e0000e176534006002f8b400827fc7400030080366b010f208056290cbc008208001a50800295008e51015e0801279049f9480c658c0a801ae0806bbf0029ac8030080592100210c804e080041b585270800c177bb800200805563001328806c,
  0x2d3c3c00084900dc001008073e70140ac8074080206900484480aeb34058018c116570009a080060d27189c80e6080fd670001f080c408005bf0352c880800800b7b012248804c080276b030bd08018be2060000e080a795002024811a0809d270007f0821a08074dd000a448066020e50002608001fd08026c80881338fc00a208000839f105080300803a2700a830813a0d4edc001008045ad001d348002080360700ce18801634749c00300bfacc007a0d0798000c08003fd040720805e08005b33e69ac833ea6793800900232d80010080019908007b500bcb9002a08016f7004efc8080084f49b00007c814e0cdae8000208008db26671480c408000df2909648098080091d05501c82aa08021b3014bc88044080013d09872080300bc5c00018814190002208412c002408002f91e501c80320800d8d2059608024cc28d800040801393002910802c02b0b800ae080326f00122c8012,
  0x79151c000a080002b080013751e28100440801b3b001618800a080033700b63480061bdba800740826a01000190802a080041904f79c802e08006fb00eac0805039ce60000c08020e704ecc880541851e00118b007f000b0a1c1b0007209e06c00120844d4700021880fa081f7ab0013bc80980820753000754802208c6a0001830add0008a08009f705184c83321ad18801f008017cb007158805648d03c00a808013f9003b2c80220800bfb71ef988012080032900f564803c080026b03017480f203197800960943240154080047f70e7148038c525d4001008000431d9d3c80300812f4f00036c80066370380060dacec800380991d8004e080560f01487c80f608010a50013d08088100000708000293138010012081b3fb00072c80500806e3b004a4480c408579ad00024c808002e0b4000a084bdc7000120803e01c67c000a2a96f00012a3937401be902ff001ba,
  0x8008ef0064f4801e35465800162e113c00260802795000950803408025f90013f880448d0ca0004c0800f0d028728806632e1dc00fe08003fb4c240080c6080005308000f103274d01921e5930001e0c5a055000004801c384c540012083fb8002a019ca4006008027b9008cc4806e08004190400b8843c7286d000a21498140194027c1c003408005a7007fbc803c08000c122502480080820239000e8480100808ecf00068480121f449000140826fb90000f880120e261c009a080019913e8d080060801c3d000ce48044322ebc0034040344004a0808ce30003e081c0074820002608002a5019d848030137d1c005402abcc00e208006f1080d488074326aa0008a0c3d9c5000004803a0ba79800782800003550208c35c080da0b000d7083b80802b8d00858081e61c7a9c00660800517008778801808003cb005dd880502b37f8003008000ad080021d0158690012,
  0x1406c400bc0801d690093ac8096044ba800c408114a700015080481000047080008b0e71810054083df49000108803604686c002a062a48008a022224003208078770005608036087080d00010c8016080b8070005888056080321701ba6c8292080108702ecc883a8080e9510060a8801e222ec400804aa7e4003c1f26f4000c05d8bc001c1a84640056085ca31000068809a0800133015924803c99f33c00c6393000009e26ac9400181aee34003a08004a948c06080200801a6b0c64608024d49be800820800599009f54805608022a302a128801e0800b7b0164bc80300766f4002a324e38007cb95e00000e69857c00420cabe000060800a13053ef48072080095990703080b4080033502c278806680c5dc0472085d1a30001c880ce0805f570002ec8036111f50002206927c00b00881fb30001348034080006702a1d48002080cd51005bc0801e,
  0x140eb00068019900005802c43000665c45dc0036098808001a10cbbc0012080006108000a7587241001608004270095f4839c0805e9f027d8c82cc098944001c080e3c5001a4c80260800dcd001f4080220384240008603dfc000c06c7f400180b7fa4003608015f70025b880b40801ead11dc108150836bf000ba080074b23485480460805fe701113080060d131c000c08151c00120e64d800b4080022302238080660736440116080006508000f14997d9003c3842300070080025701785080da08549170001048048081960f00047c80a602cd60000c0807be9000f7883200912f80234084f9af000160801008008bf3ca8c0800c0800ad9030e8880605bde08001a0800313079a9c804c3e4aa4000e551000001e50302c001209990c3000020801c08000831042f8804e0803b030573e480ae080043f01c47080120800821014d0c80e04a870c0028,
  0x8129d30024a880e605dd1c009c089594700007483600dc454003408001010800449026a6d00060716100062080136d0cd264800a080526d00da88803808002f99781e8810008001611a1af8806e080b2150030348004080314b006f6c804e08032b7000dc8800606a3a4002002402c002201fc3800600523c800660819097002034801a08001fd009c2880640801a4d0405f080780c63c0005c0802e03000b68804e57cc74019c16092c003007956c008c08001df0172548066080028d011ad082081663e0035630826c006c0804333000674800c080299b0049b480220800503011280803208003b959ec6c8016080003b2006708030080010d080012500f631006e08083d7005fe480820806d25000bd08060080090700e13080c2080443b00b4f4800a923388006e0802a550332cc80105bc5b400260818b1d000e30802e127cd400540f73ec00eccbd7c401784fd21400a40841eb10002d48016,
  0x73f4a00018080001708000e90c98d1003808d34004a201a13c01c808000c70318e4811003cfa400a00f60fc000208018b923dc08806c04ceb000280804739004f208060080529d0068a080680800125026b708048408f40006c0ea9f8000c0809efb0004f0803c144d18001c08012311702e080020877d6b000074804e08000ad08870080125d028c008a0801dd7084a88804c0808e2500d290801808009a3dc0b00801e36db54002408afba3000084816e08000ef4c71608264404208000602d5f4001e08001910236708024218c8802d0bb2738002608b360900001c801008004b101afdc802006c19c00360a0bf990000108148080010d08001b7145b010074080004f1b5c98801808002bd080069d00800900a2080220903110c812c088b7cb0000f481c8080fd6d0006a4800a080035b02c808801e611124000808010a300f8b48016048d50002a0655d40026040f1000b8082cd91000420806c,
  0x8000a7074ca080200802c35003b60801c0802221008b08803c048ed0004a44ae54003a01d178000c4e6630002a8c0f4c001a08016bd00c418802a0800b8d4c248480104bd47c001a080139f0157a0804008005d5013aa0801408004cd12c3688070080025900a48880480800059340728800c08009552e38f0806e0955840172976c50006e1416c4013256441000c0338e3002581900c0012c53541800c00804f91002498802408016e1001d6080541d1638001c082decb0002408006072c0c000608005f3015b8881080f13f80036080018508002bd00cc6d001208000df06fa6880780803c01059bc8802a0800c891a220c800c0821b4b000b1c809e090bb001aa81e18c00162bcf500002081ba07000184802acd5bd8001e08021af06eaa480a0075edc00060fc9900066084c90d0003b4807e031908007803bd78001e0804ad500b19c801e,
  0x800305009ac881a6082cf870001548004080368b03846c8026b45e28001c61b2a0004e0811a2300018c8024080f0e90002f4802c0801fa5000bfc806601c22800121416340016688878006c21e4f0006008008710d2db080680800151368060807008008ad08008bd001e01000c0801c2d16cd28801a08005c956b5c480ae0803df300155883be0c68f40134c4ceac01320804d6503dab083100cd9500014875278003402d960003c1000059511d28805cd6c370001c0a19280048053bf800200802b3d00f968806c088e6df0000b0801e3ccc2c001c08000b305b914801837761c004ac3a7d8002a07c72c00580354540036739cc8003205983400c608026c900746880b808006d97f7fe885ba080059304e0d4804008028c1002b74813407ab7c006424d58400b0066734004808005d10237bc808a08166370000e080729273c4002e,
  0x22d9f000480800d1300dde0803467918800aa1e106401380b89dc004201c070010c080046903f16880c22695540006c4fac800546996200060080d3150003a080160b528400c6040c38008c080035b00b210800a01de74005439ac44001404067c00660827be30001a0808804119002e8080014b4c3800c08a08023ad0046d482ee0808281001fb0810e4c503c00300800a1f050064808c031aec0012212fd8001808001253d6388800612394c0006085b1c300017080540805873002048808802c2c800620808df50013cc800c019c840006080187f011b708034080247d002028800607536c00200823e990005b4801c080ae9b00080480cc080029527f6cc8458a12ccc0004080006b048d2c80382458dc00180c8da4002a73e4c0016608350db00033c802a0800a3d422ca0806e080013d03e594809687264800d0,
  0x2ea19400400ea774001433409c000605a2f80004080a459000450800e0c7767100000480181028840058080952100b70c806e0801d75000c08804608000c508001a30dc26d0090446454000e0801b73006650801e0800c41703b9480220800d85017f10805601ee4400460800581013278800c08a480004a243a94004e2a20f0038a1ca24c011e0800a57012900801a0d7d3400660800a133c440081fe080092b6e9a2c80160800f67008928801e2e60a4007e0800025080076d0866a1001eb58eac0030080015d16bb94807a080006b0541f0801c02e1b8000c175d40006e3b2dec008e0800d0f0bbc68801418e1e0003a1653b400545a6e7c00d808002d7486a5c807a626f2000300801625003e8080522dee8c0008096b77900001480160803d2d0004e0804e0a14b4008a08005f31bf690812e097694018408001cd080022301268500180800a3901419c8056,
  0x809e6f005cd4802208018fd00b538800e0806b75009f14806408043690008648080083a2530003ac80040992317000024800808038c90003f480de382f60003cafe478004e0801b3102dbd4800a0c106800329b43c40394080303b05ba3481a608001b17301e0817214562c022401b68c006605b798004009ec27700001880420802f0b0004ec8080140734000a08caab3000030802408000b306e1a881042ec3c0001e10171c004e0b97b8001c40b4b0003e202c9c000a0802a4f00576080200718a0004e1069fc004e6dfda800a002ed88003e0cc2d40016065940004a3618140052080353b03847881561b0d7400963b4db006aa0f572c01a82299d400800800da30349f48018051c74000a080201b0a37e880260fe494000c90ff34000a7d349000445891d8004c0a2f900002,
  0x8005fb3845a4802808038b7031a64806c0800edb0b9cf4809e08018a703322080a0059e200134081061f0021c88126080c37f000ca483c093667c003008064f900b98c806c41ddfc0016080058f00a398801e04b30c00020f8fa8003437236000ae080020b01be1c802a4d76f0008c7143c8006c08008f981b540802e080122902da2c802405ee84000808017b90297c48016080435701d2e0801208184c90001d4802008d9541000014801208085eb00d088801e08400bb00056c802208024df00103880f80800f0d0188a8821a0ca23c05a608082f900b3e8806208003d10beabc803a0804445000870801208030ef048f0c805c080085304699c80ae0be918001c1b87c000240bb63800500800e352a21f8800a080061f0b5d34801880f754001a0800bb7163c60802a080037100a0b480a8c6a25c001006f90c001e080004f166260809e0f87ec0006080013708001eb06fcf90022036f6c005c,
  0x73559802620803d6f000da4837a08000f11f9c0081720802aeb06ba8481800801d210010d4804e08000a302c880801837a0d0001a049ffc003c08b2fc700001480300805f1100e79480660e2568000408e692d000030805601db64000408018eb004e248042a3bc18000e0800ae72613dc805e0250e0002a0812c2500047480f2059d2800160802d1d01c3d48038080032b00c8b480642ebf6c0018080393d0058bc80624533d0007e0f334c001e0f2a980018229b58006c12a57006c609503c00100810d210005dc80260788380060299818000a0801a3f02be3c8018116ba4001a0800fb30102e0806408014bd003768804227abb4000c0904cef0000548030083a2e90000b4816804d09400084351940024c5660c00ee08075fb0066788032221b0c003085f35400161df7d8000c081889f0001b08096080220302a8ac8050,
  0x80a4800080800b230027c880042255700044080010f04d9688028081f98b000078800c08012230034e08026080033b00eb64805808001b708001f3018f3d0020d2f35c0030a1b5d4000c080065300e02480520811135000c4880aa07a3a401026941f00034080055d0943988026154a3c001807cdb4004608011ef004500803c05569800741283600322040f5c01a60a5503b000010825294ecdc000c0818bdd0009ec80540801835002b1c82200828cf70008dc800201c77800285359f8001425eb30004e161c4401260804327001d188042080040900ca84800a08029d5006e70803c08013270090a88002080035904b8848028035bec00080edf4c0016089aa8001e086933b0001a48068038174002e73140000540818f6b0018a880127e2cf4007a080037308003a9004ac10058080004f080017f4bff31003c01ed680062059e0c003a2674e00014,
  0x224a80024080fe41000110805e08038c504190480020800be9001450800a093085900003c804808c0d7b000054802a0800a8b0026b8802c08004eb3665608070ab39c000a422638800780802f4d0009e88060091c6350000288216080025701aee483fcaa53b4003a019e9000e408003598fcd48801ea38d7400320818f3b0001b8801608003f105d2ac8048034cd4001a04a2b8001c318960007a0800551078ba4801608031ed000600804210589400c8d693dc003453d84c007208000fb01056080447f5a48008e080183b2520fc80f6080167502c010803c081a9510009d8801e0800313c2b5b4801809eeec001208005ad00766880200806719005098803c08307d5000110800a080dbaf006a8c80601d496c004e0800e2703de60803e0811ea30013c48052080003d03e7c080a8080037371f4308338080298f0b05008424080149f0011888050080811d0005f88022080038f04a094803209055210000108124,
  0x46d384000a7bba78002a08034190767dc8032080115f4c2ac081380801d531077b080480802dd3035140802e080158f1f037480362b2d38012603acbc008408002f95daaac826008000b508000df0177bd006a0801b830b99d0811c080ec5d00537880d6c283ec002a2cadc800c20809e8100324481c601f488010a0861c4900004c802a0a96a000ca1b7e240012025878004401dde00028075bd0004a04cc64003008863e7000104806608203db0001d0801c0f35e80014054010001e07759c0048080163900cd54811808016f9007adc808a08082450010e080d2084289900003c84e008043070009b480ba0bd22801a0080413504d0f8801208016d9017fa4801e050308006a08004490992ac80e601adb8003603f29c00165ec770002c080144d001c18800608017e1000d0c8012080c39d000998801008001d30479b880240800397009600802c0800c2f00cf988018,
  0x12b728003c02e3d0002a08cb47f00001c805a0549c800428376ec00901077ec001801fe44001e08232c700087880220800f434d4d2c8014080238f0c94f4800c08852f100001c80100807edf00650480aa0807883000500800c5e6f48000a023a24005a08001eb36cd20801a0801ab900541480540804423006a64801c095b8c025a6ef038020a080188f16a4dc820408014d50019dc80480800095080019901fb1500ca080007f0f5088803c08004431417e0801a0588f401ce0a9030002808007db14b080803c0809e5f000198801e08034e10359f4805004a8f4003408002cf03ab0c80240800b930078b48008156124001ed03eb0005e0801f750008f48014089191b0000ec803a3d8a3801340805a17004f708034080064d031d58801e0800469a318bc809602166002000800b5d00b620817408002b32b6a7881bc203fc0000a3f4fec003608004490186c0800602250c0014,
  0x22008004401c7f0002a14fe34004c892374000e080be0700077880780854c19000098801e047da4003a08011a500304880369aec2400184a19fc003e080663b0005f0807c024ca801080268f80006080e01d007b54800e08001cf055ca083a618daac0044792a84008e0801b05036390803e8fb50400300801693002a148070080060700789c805a40e9c00068743c5000480893a510000a0805409798800ae0811ecd001d2c800a0801e070190f88006059a54005a0819a9300118880b008000e5053408802a08041f90088dc800608014b700135880100801db706c6788036147ce400b608002e390547082382fb9e0007e086b2c0078084d2e5000054801208000fb1bcff08030080006d7aa3f080e408002a1080059300a609013808011d1024a688216686c34018c080cbd5001af48014080160700265c803a080058f005fe8802a08051cb01278c8014082d8d500026c802a,
  0x1ec600014853f58007e0800b5d38a484814220aeb8008c080132d038ae0803c2240980082080010710f19480500800b7b00ae74839c22db94010e92e210001e10e70c00428f7b90003a0c80f4004208287ff0001f880180805047002088810e080bf89001164803c0801aab0012cc809208016e509e410802e0803605009bdc8002080ffd9000530804e0807af90011e4804008321290000cc803808004271b754c802208010391c97a08018999450002a08c67c0036080016708001c10bfa31006808ad90500002080a00825eeb00006080c008010af007260801e32ee0c00c8080166f003c648304080042500ca14824204c2e8004e3ba74c002a0803f5f002378800c01aec0002e08535c70001448084080011b06d7f4810e2d7440019409ebe8003a06e22c00120800233119400800808000c5080021d01b891002a080ab730013248022c830580038085a97d00002880160800067080006b05d15d00d2,
  0x76350003008000c51b855081200800679460770810802dae00020080df4b001160803c09e9d8000a0800c2f003c2480264beab8001e0800dd364deac80840825165000a24823801b9fc001e08010c900736882ea8871140018024a3c004208088eb008a50805295d1d4005a08003050a9d588054236010005008223bd0003b0801e071be40022080035b080079f006b11001401e748007209061c000c22639c002e3e69d001049cdfd8005a0802f09034cc4809408133c70000cc82400800d2114c16c802c1deba400887f5eac01c8080c5d700783c83c0080051702f634805c01cc4c002408000ad08001af06ebc5002a19ab40002a0314ec001c08015490807b480980a72ac003a08001cd01aa90801209129c00180800251356b448002080051115a508801203a40c004e08018ad002878802a62675c004c13a81400202067dc0016,
  0x297e9400080800e1d007754801806873400762acba0007216c98c005468a564001a080026b0800293016d2100604c68a000d008004e1d28400818c07f36801f277df24007a080432501909080183ae2e0000c337a9800220a4da5d00000c801a080a5970005f08028b64900001e02dc6c002c0800cbb0259c480ea10bb6801d8080d50d000bb8806226a464000c08029e902326c80040801607006e94801a029bd0002a0d78e400e2b7550801fa080f07700043481a208002c5026b80824008085a50006008048084f30002a0804b43008dfc80241012bc00140586840042080062f3be4688028746568002c045580002802bf5000b00800959025db0805e080028d08002d702b92d003c08001c900d2e482e4022a0c000c0803afd004394800a0800419005028808c08007790055f0803c0800377679648803464a8b0007e92e65c0072,
  0x80546b0149688040c00a98014c080047f6e497081a8080136907fc808032136bdc00e2a5ac08004e6defb4006608000a30800607018331006e100024104aefc8040093a53700000c805aad496000720800281276444800c0247d40020089945500004480604ee62c0060080a9bb001304808a097b0e5000010802e0800e5d748194810a98836002ce08002ab08002f9022b6d01820800d0184d7008108591290030a0231cc001425a77400300800a1f016b1c802e01edf8001a091e7400288374440036080ca37008fb880740aa6e0000c3551a8009427b820002a0632c4001208009fd01fc98800208a8d610000d480b408004a3018bd4804608009a907a2508038038000000c0800b291f9ac880123544340052364b600012087b96500006c8078080002f0682bc8048081da190001a481520800a8104d3d8837c08003ad00ae6080a2255504008c080455300280c801c,
  0x4812000a8079dd0001a08001d30251248018295d8c002208002dd3ecbf88074080052903efc0805a0800d7974d634804608023bf0027008024083f4330001c8801a2b5764005e0800097094c38801201dc94006c0800869003624808acf667800ba0802fe700bdb480181ecb1c005408008e10bc454803201b028003015d94800ac08019990255f08044080729b00543880469c88440068080c401005b4c823a01abd8042a0829dcd0003fc809811814400280801ebb000ad4801202a300006208061b50006c48034031bb40012669f30003608022f70a76f48042080501b005340801a080080509e5dc81300801ee300789c8086553be00010080d12f000300808c6b2048013803423802820831ec70002248016080492b0231788140080316d0005d8801c01e9f000140801459004d6880240ee2e0002e20c91c0036065fe80006080013908002ef035c7d0032,
  0x32660000c01f7a8006c0b67700034c5f0880014080263f0168208096084904f00005c802e08003470abd38804a48d55c014801f224058409151c01260800095bd83e0808808009ad00a8f0804e08003ad0045e4800c3579e4004e216a800030080028112c1e0803c08005db002b98804e09a1d5700000c803e0805b49003bb0800c9835480010bd57d8002c0805261000b0080960801f010ea544801c080317f00af8c80140800e4b0b7bec801c0812acd0000cc804a192028003c08051cb001730801c08001a300c828800e0b9eac00460800883315390804a01c294001602ba70008605757400060827c9d000de880040b49300024081651f00052880680800be1005cd8800a08069e30037bc822401bb14027604003001d46116d8003408299c9000900822408002ab016fa88046633ef4003608016af009e408012081259f0006fc806608018350a3b9080d8,
  0x85c123000090800808000a7035b60801c080013d080026b0bf5f9003c0521d000540801675115b7880380ccc38016c081dd5b00054081d411d1680018080075700ad5880aa08010390011b4812608314a50000988006089421100004480240502e400c607b6b8008206dc4400560801ee3006328807208000ef0107ec80520800c6d036c908002080029500c0d480a607c620024ea272ac01d20809deb00066080500801f9700380080460537cc0168080fa97004554802c2236c4000c080348b002ef4801208000a7080010f436311000a633264005403dd1c00083483ac0036083bbdf0001d8801008004630986e8808a0806f17000714802008008dba6d68c80ca0812907004110831277acb4003e1645900310080008b11289080740801093003458803c97de700004080005302bc988014499780005e068154000c14553c001408191ff000104804608006fb048dc88068080017500b58880e4,
  0x48b00000a08009ad30f4a4802002e3640010c3972c00a808001011914848056080f8b30053308012080116f000e0c802e08008f9005010800c185f88000cb99be000300800bc306a68080721b4c8c006c08008f5002d9c8056080c857000308806a0840e770000848042080247d0740408096081b2c50005dc800c08007550dc314802608005c924eb90803a08010510053c4800e08000b32bf0608010050b8000540800fa7374028817c0805d470030e085800802f750010e08012338f7c003c02ee54005608000c7012f2880540804eb30012b080b40804417009548809c21bff000220fb31c003609b6a00038062650001022fd70003c42730800900c93a80104042e9000040801bd10188b880240860101000060802a08006476149dc80125d08580002d27db40018025eec00180733dc001e08005bf0ebce881540aaa60013808004259c351080c0,
  0xa6c879000008801e082d6b5000134822608006410b62508062a7c9d4002a0836b710002188034080fbc500015080722127fc00320801a3f0037b8809a0817fb3001efc803007803c004802bd4c00381c4a64000a08000c76ee800801a072e14004e08004a300a010801c1bb688014a08005cf03cce4833c0801e8f000cb481e6089e155000060801e08007372668ec800e08170e90002d8800c080010f00e2908012081a8f90005d480040801e7109201c80c8b07d4c003c083f989000364804808007ed0c2da4805e026a90008408a7c802de1714b400307811d400160b5ce0002c9a370800360803fe9021d248078080290502c8f4804608005f300c66080084cb850001e02a01c00340802b6d002de4812215cfc800fc05ee1000600800a8147c570808a0800355013d2c8390080103d41594c804808007cf00f22c801608003df01ce00803c082afd1000228800608007e138967c803e,
  0x8020ef00ab948052080008903b2f880140802acd0007f08054080976f0018c8801826708800520803ee101b564804232bd10004807dd00008a08ae94005a08002f58ca70880120955a4000c08019970e982c80de105b4000800800c7700154080220800251080055d007eb500cc21c3b400ec02a2fc01ea047778000e087e1450000f4802a251818019008009e3393618823408000e50492c0800e07c6840022081e20f000c6080087d5cd000521c13c4000608073e701b7208098080402b0237d0800a090536d00003c802a080013d02f5c880440834d1b000280804e16e0940070030624006808046c7000f74809076304c00d81856bc003602d3c800400800833002ec8805a08009c701a1fc80421ef24000e025958003ca08008a5006ec48198080017f0201fc806e01a0e0008409fd77d000008801c080092f003de0800e0800dbd020efc802e080006b0351d88098,
  0x45ac000360800d5500250c805808019cf0418d4802608084f70026d88070080006b5f9bc8800c08019ab0411608062060e3c00340800233007d94804e0800b1b8a07c8815e080014b00e1dc800c065614001201dba000163bd0b4001208003710096f0800e08010a30035b480420800883001e5080b88e1dc001b60800dab00bd3c81ce08742e5000108803c08089d100b340800e0b18fc0054c9ced4000c047224024412e87402b2cde7f8001208000ad0c945c804410598c0036080032b25a0e0801c080024127f64880020834d350000f4805808016af017e7480320fb5f000420812f830001ac8064080002b107844801a08364550000d080060800923005f8c801208003df0202a0803c0f554800fc08002090c3cd080cc93e218013c080191b00b5e0804a23a254004e08282e50000b08172080020901e33c804e1990b0004ebedd8402720802b31014510824c0431d8001e,
  0x7d20d8007c080085d117660803c0962895000018802c05a8b000120803c0101223c80040800281034af4804a080050b007c7081180827ebd00012080e008572000300814da300014080040824f550000a8800e080008b34bcec810609e250008003f9b00028101340004a0801327001b0480341accf4007e08022e1005e3880a4057e0000ee0845787000324836c0800029122544823c0801d1b132874801602239800260803901053df4801e08002390a3520802808003df27d8f0802608016a900385c81da0fcb50004c08040b1008b98803c0800241126e408036080039704227c8038082242100052c80d80801e25001754803a0820bbd0000c0800c6bb5780014081d61d0000808046af0bfc0116080289f050218801033319800180804c1b001e48803802de1800240803d85000ec0812a08093f7000864808008001f700dbc4810c080015111573485d808a36d9000094806408005110043ec80063f84f00008,
  0x2c424003008bfd9100006c815645ad2800422175b4002609baf430000088232ca72a4035acb18a0026c08011a7003e4880348ac1e00012080009508000a32c2ca5003806b8c400120811e6f002ae880100802dc50016c8800c4fcef0001e0621240014080020906688c80162996a001100801b47005fc08022070b9c001801c53c001415ec1400122a6980000c943588000c020f90001e148fe4005408002bdd7e3f4801e6bad70006408033b9037ea88084080a3e50001e083f608000a3080022303755500184ce5f4057808009890460048022091a7cd0000308014348a88002a023dbc001e08536ef0001288022bab0c400140809f89000c2c801e126e3000043c5268001e051dbc002408008bf080c7c800605b278001416e250000408001bb2822e8803637c5cc00b0926d7c002a08006d305d7788018,
  0x1da5a00038080109300155080040646c800b4c20b80005a366714001408083a7014144804c0800bcf7b95c48062d27e88001609bfac00bc02952400282cc58c00200800287022c94807e0907ccb0000288016080013d275c648056053240000a079164007e08004936dee70817c080ed1100050880d2045bbc027c020684013e080079f0a2aa083305f11c000241f2ae8002208001bb08c3f4806c08000df017b448038080095f05acac804608006fd008820803608023bf0006e4803006c174003c07263c003296c05800460805675000f3c800c0800277080044901194d002408001393c4824804208000b5080010f05f5390036080189b0e2dac800c6e5884002c0c915400c6080a4ff009b60801208003fb08005cf0089bd00160807907014bb0805abbba14001e0800ab54430a080b050fcc0006606eb0400b8039d44003c15ceac00183c01140024,
  0x8024c502b9208084049cc8000208012790270f48034027bf4001a02fa58000c06cb2000100801a03001500801e090e94000c08007610666fc801e080474d000c30804407f298003c0b4f10007e7d1034003a08000a70750008038044d70015a080068500282c800e5025400072080b04700b04482823345f8003a08034af009954866608008ef08a22880140833e5d000050801c081cd9b000558802a089559100003c809008006119e0f648012080032b043f20800c08005a700622880080800e3b024fc8803c08006dfbcb300802a1851bc000429bbe40038080085f1c5154807e0808867001dd88016080076d08007d30020dd002a08209750000d880240429f00032246634003009ca240052080017f029ec880a20801acf1ad48c80620800e6b001900808e080001712269480148f701c008a08009f501a1f88610080179b2955d88044080021d0302008004080445300a9c8809c080092300bf408030,
  0x8023ad00a74080480800f95006090802c9132380076080673f001f8c800808002d70082b480340800e17007a34805c2282d4010205a47800e81891f80006080020902c93480862c845003245bb9f80414080009d0274a0804e08b7175000014803a08000490e44b080024a5b8c0034954a8c001e0801af30283c8800208007bb00655c80100d86e40048080288100795c80bc0805c89019ec4805208019311477f8802a08005170800883003a8d00cc1737b400061bfae0002c5364f8001603339c0012080020b05b2188014080baaf003fd080520818e1d0001a480501a68dc000408000a3a38684801408000e3080011b1a48cd005e037b60000c081f8490009d8800c08002c50303f08006d3a5d400720800185076ec0804e35dd7401a662ed3800dc0807807003d208318080089b1b1fb083bc080152b008138804808017c9002398803a080040f05814c802008014b10205cc8046083c280024,
  0x15f36c00207086d4000a08003df05d888803008007db04ad7880d254075c032c08002dd08278482ec0800869002ed4803808eacc001634e108000c08023330245a080de786084002c080064d0025cc80040806ae7002c948008083bc4d0003d4801c050c7c001a0894eef00006880820804a41005724804408007270077fc816e03db20003408001a5082fc880325bb4540012029e700004b99e680044080040f008b60801e049cb4001c08043f9001b3c804804bd5c00182f4bac003c081ca5300042c80180808eab0002dc816a1d0a1000dc0800191030c788036080010d03bab4829a0800a81092b088348043b4800f2080042701dbfc8096075578000c19a86000460d428c005a0c7e6000240801087006108802a08000d33a08248002b44e80005a0800dfd0104bc80365f2a20005401cee8006608ab6f700007c809408000bf01f7048042,
  0x1c3330000607c8dc006a08002415e3d10806ea60bf400ba03c500000a94dcac00a20801343326f58806c0800ffd16edb0806635397c0014080cd97001cf4800c0800a8b05612c803a080006108000650342f10006059d5400020841c0000408017e1002ad8807e2a16ec006c84a0d4019a08042d300805085d6da0d4c01382c7d9400040810dff00039c802a0812e270009d88044080044f006bf0800408a36cf00004880960a4634009c080161901578c803e29303800161b8bbc000ca76454001e0811083000dc880061c571400080821e5900016c807c08031db001b84800c0923ac001207f458009e0846a7500010480161bac50004e08c583f00003c804e080476f009f78800e4d8394002a01cf880004080080f541c208036080d25900020480800802c41005f3c80fabb260000f80f40d0002408002693ca628801c292590005a,
  0x8003f508008db003d2500100800acf002a9c803608000710c51f080c208003050ee724801c0800b7b0085d4800e0890b2900005880304716580096751a44016062e19400120804ce10236e8803e0803e0900baac803a11a4f805340801d39005790803209ce2400120f3a580028090899100001880de0801147004d4c80420812dd3000d9880fc0801c190023408026026f0c0052080972b009990801e0800dc700312c802608002c5099c28801e0808e7900204480540800aed00ac0c802e145b1800080800f4f5d0de88072080c1e1009f5c801208092cb000190819808004c100764082b28f2b340252029c78001008006bb002fb880240e0eb000300800a2100cf90800603102c0038080038b00895c80300800bb7002a5c80520801bef00ce1080921df4ac02e203255800a65a852c00060377d0003c782e680002080438d00416c804c08013272cbe0c804826af84008a02710800a4,
  0x800125012d7c801c617f1c000e08dcd81000020806c0804c2d031e988118398f280002080332b001f64801e0804f81019c1880480800fbb06fae880180e9b1800820800d21451af48056080089f0089d880280805b490086e8804405f3f000461d153401be16b388026801f368008c0800067a2236080fa0ea9b40006081dc510001e080840670080390080cb1700013880b003e0f8001608028bb00135c80421a16d80014080017b558b0080720813ae3000194800c01f5bc004ed25558001008013ff179688803634f20c00c608005db006630800e0349940046080ec5100220880b0080e3d10068d8807008002ab01810880f808043b50003e8801e080031d08005a7005ce501480800133080051b01cb5501e008005ab0073d480380801a890492a480100805aa901e834800e0800d2b007dc080180801a350ad83080540803a510063c882c403836000ac47365800202ecf58000408010a502f6408122,
  0x81a55b000dc880aa74f41c0040081034f00033c80205b094c000608002bd01c9a881081d87f8001c08030d700fcf0802608002874f59ac80a8080a59d000f348018255c1c016ebd449803c01e89d8022656edf400aa0815f29002e88800c8f2550004073617000240800c5b8590f8803208006650022c48036044ee80010d9ae6800980801c45000da880160800eb9002c648038080015b53fdf4803a03b1a8002a08032d100189c80180807e0100d80c801208022db04677080c60801139488dfc800208021f1004340804e080c385001ff48004080118d04215c801e08000253ffc6080060800283010be4807839c45c006c082f9a10000548002812248004e08045ef0017a480048d6324006008002f90066fc80320fbbc0005208000d3080025701da9d00d20c2bc8023a08005097d5c4483ba04e990001a82d67400fa5c5f08017a080351d01aa248014046e2c000c,
  0x4b403001860db70c009a08001d349797080e008001cf2dc8308058080a6df00078086267342b400544c3d14001008019ed0f08f48006080033700c120800e08047c30014fc806426994c001208000e5038e68800608052ab02aedc802c3a700c003a0801b550043808018080f23b000450801208016450109d4806608002cf006d2080540258a80020084ba5d000118805a0295f4000c2dd5140030041b0400460803c850099c0804e0803bff04f9ec8060080226700432c806c01c74c0174080011b0503c4801a0806f8f004ab08016080632f001c1480e4105edc00d204882805ac08000e308000ef0118810008084de5d0000508012114a2400245a6f5c007c0800e350011dc80b60801b2f0321e0801e0808065000b54804e08002b33a9c18801008157190005e88108063138003e17aa84000c8df584001008090230017048050059534000c0804e8500e4ac8016493b000024,
  0x26e85c003c9715c402b80bb0f4007608001333cdec081c808002331007d081ce0800c410070bc804e064038000608016e10064d480061c1e200072080047f01158c80060800161a74f90806e08001390807dc80220800151080017b072db1024e4173740030080083f0022348048080180711a86c8046080349d007728802c4e21a0002a080249b0a3e44800a022c68005c08013ff014cc0806c08001751f0c4880540803fd3000c408072bc358400360801d9500c010800c01dc9800fa080503f03140480d2cb67c003c8080b567000a30808258bb4c00020802d4d0018f88006081a75b000eec801c082296f0002648020080147100a154803a20c130006e081ba510005cc8046080f79d0001f8800e0262340010235284003601f560003c080009506130880fca1c3d00038100003d48db40803003fe600018080075501bfb0801603075c0006080136d089238804a08037f70008b4805a,
  0x801475135c54802a08df480006080bf0b0008648098024cd400b8080268f001d94800636d3500012080c473003b948050080157d000ea4800603e32000942d2ec8001208005a7008f34800808041b70075ac801e0805297002ba88004080374501320080420227c4000208000ef028ac880d680dc240030572f34001201d538003603db840036080f377000db080180803e23000840805003de20001011628000420e6bbc035c08004d5423dcc8046d57098003034c0c800741f95d0004608034e1004f44823408111df00011480d201c4e803aa08018a7040eac801808004e103ba2c80183e2474002809b03c500000c800e081320b0001e88016c83a5400060800257038b80804a0eab9c00541cebb4000c0801273005b04803a0822f03000b2880200b1d2800460800025080021d1300ed002c764d94005e0801c4f00b2c88096157f14008c,
  0x1cf040009c06dcd800f40e21a00062254af400c0077f2c030c19ce640120031c7c000a1e0ff00068084e200010086880000c08007e1116fb88084055c20005403d4b8003e080085d1523a480180807861000394802808014e32888dc801e08024cb00378080e0080378d0187c082020801241043584825408000ef08001b10130dd001057f2ac00060800c3102500880360804cfd0027848036080027767edb080ba0800d2b0032f4806e0279400010167e200018046cb00036080276d009c24800e08018ad0014f88048080065301d5a8800a080130d001bb480063c0ac8002c08008ef006ca0804c0206e8005c3bb1f002a00258d0008a0817fcb000854824c08008a50b3fec8366096a2800225eb7d4002c882c5c004c08b705500009c805a083a3000183789c00006081426300036c800616c308006e0807d4d009d1c8028,
  0x82e92b00029c804cb251ec0198080fa9d00044484745f8c5c00320809eb3002db8802a08027e30e9c1481cc080072700cd8c809008062ff0136d4806c1000025a2d9bc80020541c00006080064d00cb0c801608172070001f8802647480c0016778ef000623a5cdc00c605e1c0007c0ae4f8003e01c8bc01000356c4009e02f3300070080163d000c3080620384bc04de080f02f0014d0805403dcc8000c080149f03f5708090080078d090ed0801a080ea110049fc800a08002950072d88014080047fb1242080040aee580006100f2c003208029a100101880122d3d9c004c08000e3019efc80082bd35c010e09f680003408009ef2d1578801a08d6c3f000014804608001cf47a3d8805c080a39700e4e0802e0801357000cfc83180b70fc002c0800ac111f824802810aa24000e080585b003ad080480803f910125c080b40808ab50006b8800a080025901ea8c8002,
  0x800f7f0273cc80960800dd3077760800c080a723001c988012083e49700005480200251fc01304f22c4001850a4140014080013320bdb480484125440118080a41d00030c803698e5c000a40800853109478802a080a2af000514804808000fb6b4c8c804212cd3001f80802221003760801208003e5003b9c803408739c009e0805c05012ef883f0080808d001228816e0800d0316120480040800e590018b4805a08069f7000420803c08000df1f6308800c0800097027c90805a083ee4b00012c80140842a25000154806408000ef080016f03c65500129c00d80018080033788db38806208025cf0099ac807c28f91400bc080036d00e17480dc08dbded00005480064f8ba0000c081dcc300007880720800f5900fa2c8008ce1c5c006008000e908001370e35f500100a9f2c009e85f588001c080008b04218081940598d800604e5818000408b530005008010390615108022080563f0004bc801408001c908004eb0140550024,
  0x5d315400be6649800008080007f13c9f0800a5ba69400d22f8a28000e0475c4000a1b4848002608000970534ac808a0800f47011788827608000ad0b764c80be0801655042540803c941538000c108630003c08000e3019bd88002022814006c0ada8c000c08c254b00001c80d808d15cf0000148040080041b004bcc805a08006f7017460806c03dae800240800c83001440804a0810ab70049648088080df2b000c9c80180802abb00a8e4803810db84007c08059f3005afc80e608033ad001318801e08026810006bc804c082c3d10000cc800635c418007408004c70194b081fe080578901cebc85b608004a3003258804e08000830dac64802608007eb002420806a0801bd100162c8008250fcc000c0b47f400400805e8500045c800e080265300f818806ad1ec2c001a0d0d000036080403f01c4b48010080055710155c800e69dd38002a08006f7017444800a08013430325508012,
  0x853a91000184801607d370006c0b62f8004a0c8cb4002801b39c017a08007b504a4c0800c249c4800020817eb500043c80220d7d60001e0802b6d0a33d480568c81480114078af002b2080044f0283ac803a28d7a8005408010911726b080480800241454740801808005fb0028b0837e01d88c001e08001374144c8803008003b9013038804a09f244001808013070010c480467d82d80050080f77900078880820803c6b0004d480c208088a500580080460292bc00444da904003608000430fae80807c08023590681488032080010d080017b00f7c50100080fb930009b480540801b55001764801408005db0479e4807835721400060800eb7002bd881680800aab110c1880a6080008b06bb5cc1340806817009dcc802e59df78000e080a55b00040c804c1712dc0030080064703b334802a080263500bf108032080ae4f005774804605c6a0004203e45402ba0800dc9013eb88216,
  0x806839000e74807808010910072c4802ac9d3c000700802add000f60801e3a66bc001a1cf25001080bcea000e2080003b7e354c80f0070c74003c08003e500c06c80080805d4700d24c809c0f62a40004080038f0048b480960801c9905d5888114095be0012008014e3000ba08050081fdd50004c0821c17dde801920808bf7000584801008005bf025cec80020803a1f006ac08034091cc8001834417800380ffaa8000608000970623cc809a0af3f8002408002650a8570806e9f400c003a2f7de0001a026f24004e08009350b8cf0826a06aacc0096080735700041080040810229004a2880904925880096063da40092080045502e138810010d808001e0812b6900021c803004dd9c000e07d020000a08024af0237fc801ed1805000a20efc4c035c080065b0248b481080806f4d01c2f4801808026ad01cf6480580ccf9c0044,
  0xa8b16c004802826c004a08074b9006b5080cc0801345000f68803c08064f7011fe0828008003ad004aa08018080005908c610806c0809145000ca8836e0335e4037e08042430099808010a9b4e0003c080c9af001db8801a08003d728bc94802e1958e8002c107300002e0802f4b046f14803c080002b080004f1048d500365dce40003c7b6a9800320bd5f370000048010077394005a080074501815080365646b40056080d5490003e8805e1dc214002608110410002f080703678300092080b0e9003d7c803408009eb0021b4805a95973000921f71d4018a0486d80198080011b080077300e269000c0804d95000f9080da08c44c00280b9ab40054080041900816c80186d7244009208006231628f0804c04954802a208045e300112c80c6080046303d3a880600809c0100344880189c61d8001e4eb69c004c117684008c3debb4007c08001cf00a2fc8008,
  0xd484c0010c39bac00381f4ef4007808007090262f4810801bee4025c080156505451c8098080425b00181480100853bfd00003c803c08005d50ff1a48020b3c53c00460528180008083ed79000118806401d1000140cea6800454080ae2b00433880240a6530002c88d2d80052080004308e9a480cc050fac00080bd2b4001e1b33b0001c08001250131288030080055d06fdc8801a02aa0c001e4ca4e8006c08017cb000f70806c08000492cb07880a8020df8003c0936ddd000010800448013800200820345000f5880040800923013da0802a0800097057abc80020802fe706ab68801c08021f1016e9080c608023351038fc81883fa1ec012408003d74b3f54817c8d3f1400d004e96c000e0865b43000158802e0e1dd400202c0c5c000a294fd8000c089e771000030800808043f100dfa08076d8ef64001808093b30010bc8018,
  0x7b4d04008c12077c001608060bb0240188012080065306ab848038274324000a1af1600038080062b039170803a0805fc5014f04808c08015bb001da480420878cc5000020803c0805197000a48815020b6d8007c082bad10005d081ee13a5ac025808420f70000c480104ea97401980866ef500006c80380ee10c0042af6580000603cf8c00540801d4b000a7c80400804327005844801a06daa800065169a40034080017f0e58b4809c081895500009c805463ab84001e080a039000318824c0b3010019204b1ec0006d5ce4000240814b01003678801813be28000208260990003ac803c083333700015480b40800859002a1c8070082383300078c838008001250bf3fc800a158070003c08000170a1118800e6ee77400a02835240042082237f000138814008004eb03785880280920aff00001880020816a77001cfc800a08000250e01f0800808009712d75a08036,
  0x8031c30004b0804a0800c8902634480280725f40006085cb670001e0803608188a5000c9c802402b41c0048c53ae4006008016c30009cc8056245f5004ec01efe800f4082a0d30001b0800e1df71c001c080c07d00201c8012080286100ec28805a2b52c4002a0800d0374f1308078a2eb80008c0803e290102e8823e0cc1bc00420802333067ae8800c0803fe9005e508006082b87d00009c80482f621400087e012400360aded8004271ae2c0060286d8c0006080008908001c11dee59003003d598001008000b50cc978800608000fb01656c8144080026503a9a481ac080031302665c8084095d5c015c0801b59001334822c0cd23c000208000df08005e7016c6100340806faf000a08800c91fce000da2c7274006010abcc008208470bf0000d8808401a9a0033208191ad00052c803408110bd000834800e0491a8005404b010002208b165300006c8060,
  0x80b91802d0359ca80340080003d07a9b8805a26271c000c08005270a82f48014080048b03fae481f210f400009608000bf133abc800403653400c6100004f0bc940807e080867d000894800e0804fd9000638800c08016550639d080060801549008df48004080008901dd24801218f888001e08070ab002c64804e080095901ef0080087e845000dca60218012808000b3013c78809c08007eb012070801c072a6800360814e09001134801208883cd00007880660800b8d77dc84800208b6e801de0802e2d0b53a4809608038b7070e308066187ecc00bc08022db0044a482a608004eb0037a0821c080006508004c10656f9004e0800757009824806608035a1000a00800cd08f98001c0800905203eb0815ec09914007c1cb99c00066a81500032089952d00008c80280800aab01773c802a08047870003a8803c04b5100008080031301522080be0804d51009114801e8ef5a8003c0891d3b0000f080f0,
  0x8004cf0f72908198080078b50190080720c33cc0006080a29b000e1080201595300030080c979000370806c0469a8002e9884ac000e08011d123a9208024080044f07137880180a3e28300000880a208106390005b4809a873ab0001a08593a100006480f0020f4400c60b4310021c0800925001bc880220a5b640006080ce0b00037880142f1b200088085c9ab0001508054080017545e5f8832c080a129001810800a33e604029c0800b2d043144801608009a90044e88002b4d16c000a08002f910e84080060800c11011d9c80480801b7f08997c804a093f8ef00001080760801d3f0756248024080181300753c80660805f7b00069080180800d550c64208006080329f00065480260e3ed800ae0801f85137da480100bcc9400840802e97078b7c800ec22cb800a8081f4d5000248801c0538e0003c08002d705cb98802a09c384002a08006a10087c08044080016f00ec08805a840fac0006,
  0x8190850001f480120800d0f2cb558803c08009a9762c208004bf1ee800660801b910027b4809608003550deba080061ba224004a08005a701f60080a00800851052d4080aa080032b308bf4814408009eb01a7a48040036c3c002a363ed0002c080035f004bf883180802681007a0880180800be9014f38801008001a3011238807808000290a0de8804e067434003604e54000bc0803a2b003a488288080cedd000658810844cf68003c08006b9620510801c080041b00886880260551140004080049d006e4c800c080004305e8fc8006080035931f3808012b9348400180804a4500b5148078045804004232da3800ae844f74006c080332b00cfe4800c080040f01d454804e080023904b4b0805a908364003e0802ec3000520800a0817a7d000a5c801e04749000060800a8503531c806e0801b3701020880720805bd500898481900800fa302298c80e4080cef50026ac80c20804b4900725880460806f9d007614822e,
  0x80130d00f738803e09af263000014800a08000350c00a880661095fc004e8dbee000187c9470006e080051b00ac64804c0600cc012608004bd52491080446362d8011408005b3589e8081240805a1101e438800e06221c004c5ba43c0342081345d000600805a0a6eff100000c8398080153706b91480360807489014390802408003f1011548801ea6a42c004e2cee500010238bf0000289d2e40040167fac0006080009d0c7920803e0803127000a54802a0800359157f108010bdaa100030080004f07d6708168080018d0246c080b60801dd70ae7cc801c605ebc002c092a1c0012080028163b6e080520801c7300195c803008005a72b659c802608006a1043790802408040bd00f45880106b8938041c46d05004061d295c004808021350c62ac80420800db7001d10800801d48000420802861006c2c802e08001af00d7a0800c063a68001e09e6dcf00000c8008,
  0x3194ac00120800047080025903fcf1002c02d7b80030730f48000a0826b2b000984802656c63800180809947000548806aa62bc40336261b5800ce15e3a40036422300000a10814400ba01c7e8001808000530849a88026080024b0ed2ec80b20806557000468807844e608001a0803901000a94809a080098908574083061c9b54011425fa7c002c0886cc900001c801c080008b08001eb16d8d5001e0281400008832ff0000663a81400180e2594006a081244f0001208008080768b003a3080461198d40006080206500b778805c08001c9240f408072080151f00e62480ba08045490061a882fa080032b68fd2c801208002c500aff0853a104df4001e080e095001060801e0823ecf00055c803cc5da6c0024084212700007480a04204ec008a080009d08001df0ad73100020807ebb00207480221577880024081a2f30000c0801e0800aa907c6d48006080b69f000d988030,
  0x801b9d000924806808b1f250000348022166dd000380805cd10079608010236f40006c041a480020095d0802380800d03089ef8819208024f7064884800e0a76d8036a2199b400023e1ca00034386b6800929252c4000a08000438130008060080285d02ba408026080137b0acccc8012080198100811080221428fc003c547bfc00680800a3d099c4c804830efe4000a05cb20002c081f759000b48801c02a63000b0117110002e026bd40056046a78007c080341b00ddd0801a0800c910037dc80360259f00030081497d0001d080f6211e1c00340814a2b000384828843fa34000243db18000c080f5c9002a50802e082d4ff000054800e118c7800060b7539100000482a008008c302fbac8256023940017c0898b80022080299b0009b480120eeb600066377a84008c081e7ed00025c806019303c0004,
  0x8007139b88a8801e200000daf7eecc01e08001a5080063d013d4100480805917000e10804e0509340018080d44b0001bc801e080b11f001c088012080016100e22c807803da7c002c609be4006a082bde70000788014085ef1b000140801e080002b08001df05cddd008a080b713000d30807e076e7c009c01a48c001c08193450000fc8048167574003c9451ec00080e2ba4007c01ec3c029a0803d1f0009c080363c25a40014565ccc004c020c1c003808030d101fd4480c4080327503959485ca080337907b558804208378a10001d48002db3080001608074b90007a480b0327824000c25c11400520803f5f00a3c8802608c400d0000148022959b08002c081fe8b00007080420262fc00ae132df00066057b84000c0aecec0006080036d0fc680802e0800db7015ec48074082c195000154801c08002e721c23480960800af30022c8800e037b14018608005d1003c708166,
  0x80010f1bd9b0802628f0ac007e511388004008025270457f8802408007cd01abe0801803b19000b00801acf00d030801c232ab80024022cb000028700dc000c081417d002e9480280a7a52500000c802001fcb4003c0801b6b00b6b48040a65f84002ccee6b4007608043f10425b8803c0823789000a508072080f53500017480c80685e4010c099ee8d00000c821c0886e4f00008483fe14dfb0004c080606500160880721aa474009002fe440068081b9910000ac80481c7bfc0018194bfc00040837ccf0000e4803e086d061000080804c08189dd000ca8801808019fd065b38802c0800b5d2dcfa080c00804c570006e080ae20393c006018c734005808381b50005f4805a0840600042080021d047f9480a8421e6c002013e83c003c20f93c01720813373001290829008404e900005081ce02f55402940802b3f00092c804e08001cd01aef0801c,
  0x803173016b60803c08003ad0070688030080628d001e18809c08008050072f08024080050933ab4880600801cb704ed68802608001d370711c807e0800ce5011b0080a6080082103663c80860810399001b8880b885e1f8004a184dfc032832330400fe3b34e800dc0361e0012808004b1003250810c0807c9301744880249cfe7000f6082f8c00da136d500006080029308c4dc8024767cbc000401dc94006c24cedc00140802b6d00ba34808e0890f1900004880ce080224f0012d4801c16c50c004a0edb500034080fad90003a880387235a80052080818900a314802615bb48012607ac8c001e080047f004ee0806a08001f701a43c827e04313005ac0800f590741f880041e19b0005a0800a9fb122ec80120f532800488eb10800361d21c40006080038b08004a900567100c808068d7001d80802203876c001424141400100aca25d00000c8042,
  0x8000c5bce008806808034af0009e8806008026650133a88036313934002201be880032080861700326c80220809f770021f08074080003d03cf58801605a4ec00c003f9840006080028323dff0801403b728000408113330016e080020d4494004e21f40002dc19d1b8003a083003100042c801a0fac6000780872491000130808212c2c4001a277238004608722ab00009c80e0350a8c043e2c929000d80808a3500370080580f4cb0001e5a12cc000202b2500004083fa2b0000488072080143b145aac803601cb1800b029a1e8001013bc18002403ec10002608026f504aaa48010550344001e0800095062f8880540801f9d004c208108083f1000780800abd0031208006a7937c002a080009d3e3640800202bb0400700801f750127a48050025f3400780370ac00cc0815a910001ac802a0800ffd046fa08040,
  0x800d21001734803608005f30c8f888030440568002626c2e4001e0bb4e0000a24bae4003e0806443007430803c3c70e8002401ab7000480800be1026200800a0a36740008355b2c004c2854d4001e1c3218004208041cb002e2c80681e7c54003a0800ddb018fc080080804ecd001130809408000ef4e89b8803c0639f0002c08047a500c5d880f0080247900114881d8080538f00361880b008056d500066881ce01ba7c02a60800dd3008a20800a026fac001201a5080014080048103fb00803438f568003008e12db00001880362afe1c00da0808dc5004a3880707d85a8012c0801583046fe080c60800c77005d0c801e23b7e800cc080123702808080069f50c400260b24bd5000008800c0c4310005408509530002d8806c08017f5000b30802e0801855001c8c819a0fda00015a08007d3018cb481220801a2f001c88811e100000b0800017b7a3a5423a,
  0x4b28000040801a7b0008588038075788004e0800c89002974802a080146b005cf88018080fa9d001268809008007eb0062a8805e023c340012080040701cea8800e080310900b29c80880882b2500003c808c080a03f0001cc801e2120780030047588001629a054035c0803c85021494812008028df00065c801e0800b29363e08806608036070062d48094089263b00002480ae0805e2b007f388048a07bc8006c03c99000d21dfd0c00d2134e68001aa7389c0034776ab4002c4d9e6c001c08021a1000aec8006080007f345810801808001c191fec080503b22e0002a08010390a5e3c8024080391d000eec80280801b3b055794800e083328700008880240800c731b0850805a0800e756631cc8036080009d080029501975101960800083080049302153501984c772400560801afb014228855e03eb6c001608005b303cb40805a01e12c00140800a610f193c801e0802f75002f08801c0800bfb0035d080de,
  0x80002f08001750e91b10058080078d0035a08068046210001008254b1000090800c08007f7250008806c08263ad0000c080140801229000f0880060ff37c0028080364d0030548038081fb91000b54813801df6c00b2032f280192b443ec022208027c5014f7080980800133024d60801e50837c004e08070bb00029880061a1efc002208009f7002688805c0802e1901e280804608640c0032080026b0a3930800c074f380016080beb50085ec804a38a5c8000a0a8647500000c802008339f1000064807210a080005e34ad9c003661c848010ad344ac0006d3ff48001008049df0048a8803e02d0440048418e64015a080004f69bdd88372c568bc027c080b467006b7c800e74ff6001b4080191b00409880e6080031d08074c80100fccfc0032084a0c30000e880462077ec00140800c25002cb480400a0464001a0807f4b0022408024080011908001250dcb69003c,
  0x508ce4019808008dd07fbac851c080457700e11c81080806efb0013fc80161a5ad000721a424c003886a5a400180834f4300082480420b59f63000008800a265b3c006008000b302ac24800c08022a30503dc803008006fb114aa480180831d0f0004448006218d60000e0803bf5007564807608b7b1d0000188078080048b9d3c3880063e9a84005a0805ed90027488024082c3450004e0808a020e5c0008080336b000f14800a08000250800283167e99009619620c005a08002090800685006d39004a079b4c00040a18bc900000c8018022f8c000808108170002bc80280801e9500b3c4805a0291a8006e3968cc007c08005cf0036cc80f8080044911f00c83b2080bef3000240803e2c30bc000a0801505002fd0806885d1a0001c080038b066318804e2cb17c00140805ae5001d7480540800ed10080ec8028082bb0700008483f208011450053a88036c28eec001e08ae200022468b640026,
  0x8000b5199f68800c0272a0004208024fb000a1483380c2744038409d6ce300001c80040802513005934807208016eb031cc880326c4384003402f40c004a023c780042082b9390009948022080008304deb080361e9564002ab5d67000740800e6b0a1248800a0802fdb04f77c808a080142f1c8600801408c9ef9000058809c08016f7000e20803084a540001008003a9314a60802aa5fa8c00480804e3d0008048122b77dd800d20800a3126457481ec088772d0000c480fa080307d000af882361017ec02a006769400100b930400540856e490002dc80bcdb851c005452efbc001c0802335074a848048080363500303c80180804d8d000324802a1325b80012080004f224eec802a0462300054090a98003060148800a210014c00060507a8006208016750083448018112e7c00660b70c8005a19b9bc00580800c8903a4c48050,
  0x80019140e570801e0802a5f0247d4805a025080006e08375c00301d485c016208001010800757015c81004c0801945025cc880e60a2d84035e08031c701f4a081a6031b44030008013870046b4808a08071d1007c0080ac0817929002418801e245e14000c08ba053000054800c0aba3ad00000c8060084046300003c80320800647020ff8803a5ff964007e0a83a80008080d3c90003b8801e4c4a4c002a0268e8001c022e30000c081b2ed0000a880ae08002510ad15480900811a550031a4803809e47c0180080085100e44c801e0803c5b0015b08010081d42b0000908060041430000e0334f40096515708029e08080ff00042c80140813f6d00173c80700800d030c015c804853804400140818a4300020c806a01e2e8018008074b7009f48801408005290ac690800c0c1e2800100831f1300016880620fc1e400880800097105e7c818c08005ad0946748014080040908078c8016,
  0x382840026e2322fc00b6ca3f5800580802807033be8814aaabd94000634b8e8007e08013930797dc800608018851f3560802cab06b8006a080823f000294820a085a39100006082dc0801fbb00cd38801a03ed140036504478007e0442dc000a0800a7b1b5b98802c0802b990198a080360895905000094801e1715f8000c5f51e0006608118cf0022548016080137b0064f880503867c8000408026ad0042c08002080363100512c80ca08a76450000d8803237d5dc002ab4ab1000120f2a64001e08033fd0038f0804e085186900017c805a100008b0ab7c08256080ca39008244821882637c002445480400540801d4103575c801001edd400020c58300136b3d1bc001e217c68005a080370302255480120800c5b0069f0802c09c4d80054070250001808001fd080025f019de100120800949068704800c0803167010bac802808113390000fc8012,
  0xd2790008208093d7001bb4804a0800257067888806a08006b94060d4805a0844e0f00009080060800d1f056694800c080059500ed3c80265e4f20013004b180019a04f87c013e24e5d0001205349400820805b250065b8800239fde4001c080154900f03c800c080029308005d100e36500b4080130d1003148002082989d00042880100800223023c58803c3798300032080f10700422c81a4d82ad40156080179b000d88829eba2c0400080821ce5000104801e0800dcd002990800414b398003204645c002e080072706bc888098080030528f718835a083092f00006480300869da9000094804c0a9fbc004208000f15785c8801e080247d099e94801e20193000a808000ad9a9380801a379b44001e05c0b0000408082f10003188078721f98002a100003d906834800e080c0d3001f4880f092c878006c0800ef90055d080280c6d20001e01a01c00a2274aa000b0,
  0x299d001ac080025908002c500e6f900941365f0000c08017c92007a88050080038b00cfc880303ac438001e0a274c0022024af8001ab417d4002a0800ec3002470808801bba0002017ec60007874bdf0001e36757c000c08780c700002c80820800cb51fe288805c080028300632080be0803d21013194800e5d4088002a08070ab005b7c8046080045508005d50088690030a1710800b608002a5006694834c08005578fd5dc815c08353ff00006c81e00803ab70162e4804e08000a30800359060db1002608059bd00050c8046080069d45c5e8800e080519700601480ee08005cb080079f0032a1004a08032c90010dc802e0800047155a90803c2ed448005c08000f101e800801203064c014a62e3780012082cce30006ac804208002a10161e080060a218400120483d0003c02fab800541b1c90004e03dd2400f004397c00cc082dfa30000c481980b23c401cc080009d0709bc8002,
  0x80df67000e9c800a080210d044430804e122c7c005413359c0030080013d0800257031ca502700801145370bfc8026080d27f0002e08024025388005203000c00541ed524004e5053b000080800cb90078a080ea08037df0004b4803009a29400242173f4006408551d500006c800e342d0000a608024bb0aa7b480203956d400300bdff400720801bef013b108318081053d00220080ee080009502c60480e608018d9214f48801026b608007a080043f03131c8256029f88001a48a37c0024098fd690000148046030b1000d2080546d00047480b6080060d004a80803c03800800340cfa20001a028a8c0034306e1c005a080031d006ab0808405adf800aeb6442c0014024e2c0034020db4000e08000b5061b4081e422ced8015e080017b043174803c50bb8c002a16f67000e87051e00048080044f8b5b7081e0,
  0x8000c10800455015cc5003041cfa4005a080026901cf6080460534b4002003b35c0012208db001aa0802531001a74813c080092f00612c825e19da4800500801139005a28845a83397c00360812fb300229880a4081ad4300052080300800cf70017c080184755b00010080048101a8b08008088a085000020802a1c447c001c080972b0021b4802a082eb41000780807a2deaac0070081ec7f0000848008380ccc0058317f04006c08000e3d58364803808a425d00001c8036024178001608000c7206ebc8014080052f00e434803c080011b0591148016cbea40002019e500034cba4548002a08046c700c594855e97606800140802a2f02045080065391ac003008011830f73cc801e08003d10355d8802a01cb4c003c080570b000514803401f1dc001a5c3ce0003401ed980044096670002a0800f31007d148096080102b18c5908004080033708003df0049090092,
  0x8082b1000490804c08006f10af1b8806e1b29fc07a80555b40162080097700b328804a080b4dd001b14800a0801871204780801801fe30005a05783400200c1751d000004804e969340007008005774d19608014080e48f000ae8807c0800653046a408002080008308001f30a94fd0012062378001e0807a6900088c8024080035b08003df009bcd004c08065b9000c6c80480815fe9000a2c800c080046300327c80060800c11003a98801408001c97a06208012251e9c000c08018f50025e4803683fe5800120801e2f003fc4805808000a708004cf034b0d0044081dcd50008ec806008001910d3e4c804641e050007e17b4ac069c2f97e4000c0801d35042e3480389282040070410d3c002426d69c00061f28a0000e0861ed900002c800683a848002416805000480804a810004a080161a2f8c000e08004a303060880840800191059dd080040801693245d18806004c7e8002001dff8002a,
  0x800dd50011f4801a080004f08005d105aec1009a019e0c00180be46400020803d190109588072080a585002614803c022fb4002408010250a13d481a817e6ec01a4080177b000a748420080462700da04817a080129700d9c8805a232a34003838e31c003650d9e8001209aaf3d000014802ab39ce0001e074e04003c080080f006c04803a0d9b48000c080116f00342080140218f80096db3e5c00608d5774007e08008e120ddd08006080c613000bcc80520800209046b60802002b220002408072cb0006688004035fd00038080055d01bee0808a04aa4400421ec4a8005a08008f50056e4801e080eadf000db880220804c070279548020080259d01f8c4800c0800e590f2b6c801601a1f000080801e13011f008012d0c294001e080018d080026500c26100a0080a0bd0005a0805c08160c90002c8806a5c59bc000e17d368005208021dd001b9c801a085b9a90000a08018,
  0x80010f1f8edc801a0800f5b067ca080b20802309010cbc80180803ff100bbec801e080045d0a7610803c080163d0023888032daf9b400161875a8001a08102ad00409c802a083bd1f000040800c080ddf5000a48801e0800fd100448c808a080011b0313488058080018d00c0a8804408008bf03e7a080100228000026081fe530007fc80340a93c0b00000c801231edc800a808000591ef438807a553a24003a0804465009510803e03165400a608000d308003ad017cb9009669bde4008407ba5c00c208007370d4cf0858052b5d0006601d97c001808070c300c2dc8024080006d080009d02cc6500a4552a0c005a08197b10010f0803617473400060805bb100e6988072192f7c001e029fc800060800335080035f00b045003621baa000060acf640066aa6c98000c08036ad006af0804e2cc7d4002a2741c0000a06711c000c0807a9f00024c802c08010bb00d7848046040170001e,
  0x233ac00e608003a104ad5880040805b1f00d68080120802a1d00054c806e083b5c100008080a60800827015fb4804a5b8520000606be24006a080028d01a6408122043cb4005e4aa840002a0800d134fef0c806208006490075288004080039722ba20802a0801e130146ac8032084cf390003c8800408001f310f32080f23cef74028208149b700041880960803ee7004f6483160804445008760808a08002e7058fd480f8084379300013c81243154d40072080a4f3000330802c08011fb005f98807e9eecfc00460801f49000e70802c080002b05918880460807f330024fc8056087b000010080019922542080362d0d2c00420803701007cb08050080159b0302f0801218d25c008408299c9000244804e0807267001a088064081563d00024080982596d000b21bd6d4003e080038b07eb3080782ee640003a09788ef00000c80860831ee900034080ac0909a470000188182020404070808000670690148040,
  0xa18b3c001808003470064448056093ad00004080013711e3088024080005908001a50357010032099eb770000148034080468d00fda4803801e6d401960801c2b000f18801408018430069d083f6096a0c004643cff8005a080d7b1007c4480020801615001cc0800c08080ff012a7880460800577003dd48048beaff401583e2ad4005208066d1000438803c4f4ac000320808eff00175c80d60800053185130806e0800101194eb482040929b7d00001480340801d7d04d1e48044096e05500001480285fb554000c318e4c00aa82856000280f65700224080230b06eb1880fa080050301f464801e278058005c080cb870007a0803403631800360845f400380a267400283acb9c00442a572c003a080035b05f3708020080033d0af630828208002f500d40c838ec48bd0004e0802333000e648056c8324800180801e4900555880340aabb000608778f0001e,
  0x80dded007b5080240a296070000088010080038b03cbb88026b0f3b400820801b65016e48800607ac04004a024e1800242488100252080247f001dbc817e080003d406f50806c96cc180042056064002c9cfdf4001008029d7001d648024080178d1b5d3c8020080170900755c80a80800b5d00e63c80b2080271701a280800231b17c0004082b567000b4c808a2c14e0001e09e83cb00000c80260805d5b001888804008011a1006be8804e48f3e4002a08001c9008fb8800e080527300855480420800a4900611880300800d3f002528800c0802e5b000850800a08241630003b4803c080003b08000df1d604d00ec04165400660802683013660813695100c01be07ab180004080cff100141081460807baf00353c827002eabc016008005db037464823659805800046676b00012080fe7b0003248024032784008c0801625003004800a0800241080028d0098b9002408001f7009e10802608006fb91fa44801c,
  0x8022bd066db8804e3eb8040018cac6fc004608000fb3ebb0080862a583400220800515003e70807e032904007e0803dbb0004c8801e0806191009e1c8018085833f0000fc802a1b84d801701267580036281f24027407e0540110b19fec028230cb60022c08005db041028800e191f5c0012080023b0f86f8800604129c003c080092b04c13c8046c3c138011a96adac006e080082318bbb880180b626bf000008805e535104002003055c001e08000e90800281011f81001608052ab002c64805a0f6a20002a0877285000024801e080059580e2f0807202b644000c08004ff0ed95482526084900180b477d001d002da30001ec68584000c080003d08001a306e87d00300800b7b62ac4c806a0800455024f48800608006fb009414802408000bf02e734800208018c10010f08016092e21b00000c802c0800bf5020d7c801e08a55000e2080037103569483ce,
  0x126d68006008a2e6b00007880aa090e1f300001481723be7a001520800fd9012dfc8084080042d00cf1c81120802239068c1080d208003590734648042dc01b8003e105c7c00480800d130711a4801e1935e0005e080027708002bd02a0b50038042f440058029e7400240b583c02ca11bde8005005519800160800827ab0c6c8008082afd100046481420806d7f00094880ba19125c010ea4da0800501733d800dc08018b90097e08066403ee40026278be8000c08002410bc690802a0812b8700156480120801e170196a881e6099fa4003c0d4a8c000a080087100246080200bac2002080800611002c1083020805d6d00e4d480640803f7d02d12c80aa0801d7500a4b08096054e5c001608f570500001880300865141000258809008033b90006a880144f4830003c0e79980088049cc800a808001cd13c0f880b608012fd00eaec8022674a180008,
  0x8110f5000918806621d8fc000e0800287875bd0800a7b08ac003e0800aab09a4c080769a4a6c01b20267700204080006b2f3458820408007e10025a0800401d9b80036061d1c0008080049302ca74801c0d461c007408006f7005df480c44734fc001408007bb05fa8c80340800f4f01ee34803287e6c000480961d00004138ee80018049998004e0805eb70164f4801808010f317ef8c801801ba8c01c40838a1900010481263ef948000408012fd3d91a0805a1210d4000c0800dff0047f4806620ad3801ec08003df0048f08204080096b003138802c110290001215260c00060476e0000608021e900566c803008002f5010abc801605adc8001a08004cf03b36c80280456b4000e086cfef00003880100800be90208c8804808006b90c0c4880622097d4026e081ad7100139880565a9494004c12858c000808000c10147f48016,
  0x3c778000cc04a6a8001e6cf1b40028086c317000054803899045400a00801f390f17c480320802db3002a38813608001075b0adc8074048fbc000c60f21400fa126be8007e080017b03bdfc804226fcb80044080280d041fe0822608006d300e21483de372858000608096d1000fcc804812a1c4001e0802635000f008014080067904779880720804c61000f34800601f01801b0080015101445881668e92840014080378d0005b4800a0800061079680808047c6800016082aa510000b4800217a790000c0a51bff000008800408f79000720804135002c7c811a881088005a4422fc0134d9f93400e445a394000a5521200350085ffc9000080808e0341ac00cc080006b08007f703315d00c2081930f0009f881cc08da50003e08212b300024480e81bfffc003e080d51f000128801c08028810224d0802008004c7007f108006270b140016,
  0x51b4c002601fd980058080021d1ea938800c082acdf000060804808c430006008448870000f080023f3df4002e080105104f05080660f666c004401ad3402461aac7000280800167057a80802c080079d177658804008154ed000498818808001010342888066068b6c03400802ae302b91480120834a800261deda4000a08009a30524b8805c08091db00619080700849f3d0003f0802603503c00647bfc6c004e277680000e0806f2f00a9b4800a2ebb10006c08008ef03ceb88056d1b904005e0800a7b27ab3083502028d001480d1ee000140a0798000a0810b2f001c2c802c134ccc0340080599f00c03c8006080037708007450056410002028d14001e0f5f80004e080bd710069dc81628d4d60008802eb30001e077b8c007808837970000b480a208011ab0152a08030345e4000300572a0006e0833d4900022c8042,
  0x808143001260801e055cd4001aaaf9b000042ad5a8002426b1a0003e13bf1c001608011d10eb4b880361ed74c003c080001d07c764c00c088d0f500003c801e08000e9614f40800c08fded9000048801a04477c034e186478009c03d72001a42494880396080238f00680c806608001850128e080160fd9a4008c916f9c000618643000108d1ef000600801f0d0995708018080004fa25100801a333c7c000a08004690260e8805a4dbc8c003008006a34afa6c800c086979700003c800c084d8750000fc8002080351d014a70807e0857a5b0002e480160239b8001e01cc44003008003b300990c8018080433702db6481260392d0003cdb02280014370330005e0760bc001a0800e5d034ca081c247263c05a609985bf00001081360801237004794804e0800709003ee88014080234500a420800c0d6ca8000608000970237448004,
  0xac8d800006025cd4005008000a7517504800a080c8f9005c4082240809dc3000268803002064800220800a7b00933c8006080023361de388026022dec000c083718700058c809408011831a4c84803210eef801e00835d805920825723000b6480ce0801c19172348801608058730008f480080564dc00341a75c400081420e4001c0e9e74000c08007db07bda4800c3fb1840128172d3c0004080020b01899c80f20800e3508e90080180804be3000430801608001674145c4803e0801dc50024e880b408008bd00784080100800bb70038a0800c0800d1f09a128804808009c7beb048805c141ac0003608066e300a78c802808020ef0012e4803e081d9c30004d88058613bd8005a08003c759711480fe0fdfb802a4080a2950004e082c60802f5704605480d80800e2f00130c802208000c502d8a080a20800b9b02978480540806ff50057fc800e081ba0100060880a60804be501f32c80243863640072,
  0x6f8d98000411a4b0001a0800209019a8480582b90d400080800cb901976c80181ae9e40078048f2c00c69dc730008294aab40030080632f00047480e4080ac8b00a2fc800e0803bcb00d61880160826fe90000fc8050079d6c001808009f5001664805e08136bd0001b08008080044902da00806408008a5163b18800c0800be910dbe08020143ce000d808022910039d0804e0803b110007fc801e12723800d60800259013284805ac7504800b40800469d96b90803c0803d3301828882f0080376105f5e882e02878c8013a0bc89c018a055170002c019d38006690907c001e036230002408001c905354880dc430e900066081a0a100078c802a080007f0551108030083093b0002108008080047fad5c00803c656fa8004008011e700c4f880060801591009ccc807a0800481019be8803008019a90d2de8800a08009590080ac8032acba70001c3f5a78003c,
  0x35b64017e1533c0000e38d734002402ceb4001208007c3151c5880b2080001d11d5dc802a0818985001500801a0569540064069ad4019418cc8c002a0b535cd00000880064c29940022080003d044058809c8ceb0000b61047ec01a401c4fc04200527bc002a05c8780016080061700450c804e0800137535e30805a0e6154001e113a00008a41b8e4002008000df8843d480121cd128007c064770001e08005cf01d5d48008080a6cd0006048012080269b03e0e0802a0b7f340030050b24001608004bd44a0c0800c3fe0e800c0080074b005a4880360801f0105918480500800edb00290c800a17dac8007a080029502326c80704630ec00ba0e07c0014008a940011e0800419138834805a50319005a8080356500fe8080100807c730098a08084080383500430880c8080348b001c4880ea022a5c001e,
  0x80b0150006908014080002f0ff208805e0805d5500069c8044081f2dd000364802807c32c05d002ced40072080028d013b9080424a838c001e080b6b300591080020835abf0000ac802a080016f08001f708e6a9005404f550007217ba44000c0887bc001e1aa2d8005428db70002a0873cb10000dc800a089dc6d000078800e0802287009004802408056ff01cc64802a080042700f9708012081596b000fdc80540803f3d0007fc8072080ca9d003580804808006bb015c70803495f5f8000208004250d3604814e080024103c408804a083cd6f0002b4804248fa9000dc0803eef01c848803c01c62000b630064c003a080052900f9c0808c0806e33000bf8800a4769340006dabcf8006e080015104010c803672a540000c1895480082080245f00099c812e08013ff0021c8806608151ed0000c4800608002236c74b080521b8b5c0390081d111001134800e573c7000700809527000c30807a,
  0x80064d00621c800c08021f101415480320809373004df880ae05dc74004e0800de5009b90809408003fbbc11c8802a0d20540084080f6ad00131480081148fc0082a653a8008004dfa8000c3544c000103c25e00024080002f05d648803c08142810013e0800808001b71db490804608030d100b40c80083503a400360805989000ef8801e45bb3c006a0800fd92d0d9884a6080150b002d6480362e6600002403b0d800220ed69c001a08002b301cac0809406e9b8019416df300328d51920009e080574d001624802e08000c50c6708800813fb08000608017e904c37c800c1776f4000c08153a70016848028052aac006059ebfc00480819dc9000834802a08013f3002568801e0b3a6c000cc4aa8400182c3dfc000673be8800120801ad7088224802408002ef0151a4802c13190c017408024dd01271c80180b342c0016,
  0x800ce30acb3c80240806e150132548012080cf3700196880481000083bc92388002099b6d900001c81540800175769f14803848f9140048080bfad00152c803c08018490092cc8048080010103d2ec81ba06eb80000e411364002a080341b0007d0801c0803ff1015d9880183e32c8000808068c50004d8801c024f6000200800b1b7adbe08082539c4c006e080071f43774083b401fd48009a0801b23001f8c82b447a1340072085c76d0002c8800a5b920c0024080236304400480560a5550003a0800c83084f3c80660557d00002438fbc001249d88800a008028610034f8801ec7dea400e60800a850b4aa080340b0ad800080800e5708676880120c73cc008e03cf780026337d6c02aa080073700e71880a888f4880032c7d3fc002a0805527000640819c1a278801a4080311901344081281b70f0001e08100e10002b4800c08003f50b3e34801c,
  0x55459401263e95a800e80803071000618801802ecc800305b0008003c021c30004202f694003e080018503593080120c28640028066114006e0802f4100c2c082fa0800a97010b948172080015101ed98811c0be9d000280f76e0000608079cd013d94800e87ff68003a10000df031884816a9bddf002b633b7b400240801c33005634805a08027b3047988801e0800c0b01e5f4800608003f50b784080260802d1d0771c480105a393c002c03ce0c002e0800eef07a6a080420886be500012c80124833d8000202119c01360801a9301f608802c0801237016910806c08004e10800745005d89001c0801723204720804808043690003f08044483b68015408004a96d84e080a202fe7400840800509007b5480c20804e910026f081f80800241031ee08100080e78900012083260f5764004e0800329080033500bed9000c0245200028216b10008602689c0010,
  0x576e8005e080220300cb7c80240805d3d01101c801408004fd01302480160800f7f001890803808337150007c08096066574005a091bb35000020800408005b3016e7880300ee548023c33140002ec0802be706fb5880980800821050b888124551190019a0805045005194802408002c568ce3c800c158c6c0052073128000e18a3840004080867500039c806e085c8750000588030b865c8006c02ac40002808016a9002a9080fc080149f0018d8813a063cbc006408002a5008b8c804e0804c730066608006082f357000084805008020fb0c787481420801fb5070e90839c080229100067880ba5c1f0c006604bb580038048898004813db4800120800049034c6c801807006400060c6f68003608005cf008384808208016f7003fd8804408e8a00036080802300c23c816e01ce08001c080051b1a69a080780f1a70003e0829a2b0005148034081611d001ddc814c,
  0x8027a70025e0801e080227501140c802a2cc550000608008dd3a2834800c08362b1000204801e03ff30007e080187d0ae474802a08001d3080048100b221008ab40da400424c1928022a7c743402d631e4e8022e1b005c0094559e84001208184130007e0800265d16400043ab60c0012084a6cf000030808c01d5b8004c0865ed50000c0802402626800a40800871005bf08028102960001a04f534001c080010f08003ad01e7a500b6080e81b0001d88024068ec0000a0880a4005c08002ab025124806c0803f5f027efc804808002332d14cc8028082f15b0000848012080002908003c72621b9003e0b93563000004805203b20800500c3a8800763b28cc046a05af380276080432703c8e4817808008bd01fd94809851c304003a0801733029f588084080011b230190800808000e900f88080280802983001a70803608052ff00033c802001adbc001e080025108002ef0389390060,
  0xf0fb4001880e9d4001208001b705097080c00800c777487d08090085d84100021082580800f5b178e60807e082082100008480080c485c0006080078d1279b8807e0a86140036080035f080040900ac6100a68ddc14006e0800f4f0033c880b80801c8b00715882280a58e8006ed174dc00120806179002ea8800c080045500c3a080ea080059573178c81d4027194001c0800d553d584c8012151ba8003ea61fe40046080d5c10025808104083476b0001b880c00373b8001c0801319007bc0801208038dd001df4804203223800180800b65058ff88018080090704a928806e07f8ac040e06af400180021f40000a2b317c001237669800020800fbb00b23c80040541d400320c09e800480879dbd0000c8813e081d76500058481745ce96400180af09c002e08000955df4f8803c25c920003c080082702f8c8802c0eda10004c0809cd7000258800c,
  0x80020b080038b016571000c8c3a380072066344001e01c148002a08002ab17373480040800067444aa4804226fb380090082605d0004f8800e080d7a700098c828e0447e000280800065060390806e080090549a71c81ec0800641b7586c81de0800d2b0a49a0800c080136d32b93880060800709024c848026080c18d00565080401220d0004e08007d3006a2c81f4080595d00dfac801e120f70018a08010c900a1ac8008414e2c005202ba28000608007510047f4800208000a704bf688064158c10002a08023d502334c8024080005910e99c8122080240b000910826e1574c400c829536c002419162c00220801b2f00211880060802ce90028448024213ef4000e0803cb501a648813219d51c018608001010800577030dd9009a08003f10103a4803202e6c0021404666800147d479000180927319000040806a08e292b00003c80120939ef5000018804208004c70352a480120802fab0802e0804e,
  0x5cf8c000f608f96bb00001481260327b8007608009c701ac04803e2a86200010080061f207600801208009a9003dd4800e08008512096c0804c080138701480880566c58e4003a78fdf8024608014a10cc51c85a0044b44002401ea140044086fac3000044800c2b35040052a667d00026080269b00970480820808747005be0802c068068001008004cd9a7b08802c04ba10003002f270007037a8b00012084ca4b000264800cbb01c4002605504800424c328c00060eb9a80090d7f58800e8341ef80174089738500006080300bf40001f42f3bb8000a1142ac00504240b40030080010d2f5ec4801e08055790247b8802808050930139688324a20750003e0800abd12eec480120a3af0002808032f3000cc08014080565f01c358804604d06402d80450c40040081154f0000e480068908500020,
  0x8009e3003de080500800d8b002bc0816c4cc758038a08018d7082d3480681013ec001e08000470543c880064f0bdc00c60800c9503f05080240814513000b488024093620001c080605300fb58806608127a9001cd4806c080030512234c804a1de51000940858d21000078802a080eedf002874801a080040701c8808072083c3f1000044800c080033d00fc4c802298964000180801af300c2d0800c08000ad02e6c880e0072ea8001e0803bd100079c802844a0540002080024b01dd58804008065b90004c8801408014450026008036598bdc03cc0805245001c3480120800da30223d88556082cf5d0000fc800e080071f06d4b0801016af10002414d4f8003c1caf7000200800f310418f0801008086a7000390804a0804ea1003db480ee0806e450005a080142c4278003601a224008208049030249a88018078228003636cec40008080273500a4248018d41acc00883427a4000e,
  0x942127000038808ed4fa8400080804f19004ba480b20800f0b001518802a08036b9002f4c81a44045a4004e080003d08000ef24aef1001e08002bd167394808c0bc78c004062a39c002c0811d310001c4803c08001070152e4804808000a7023924802a68d308002a03ea7c004c080249b014c1c809608011d703bf10825208436d500018c81c20800bc398a5b883060c7a04000e080078d06e300802408021d7037d38801e704c7400360d6df0000601f03400180697c40012024950001808009ef002680c03c4bb9f80022b39f94002043a92c00de083c5bd00006880304143f8006ccbcb70009a080006708001df049a4d0002080017f08001a501e7190024080c50001201dd34000a14eae800480800c5f00dae88020080079d0067a880b20800161b88abc8044083ef9b000044807008008f5d0c794817008f474b00001c800a080107300121880324a227400e8c5c31c005a,
  0x800f0700309883d823eb98001c08005e79696c08006081041b00132c800e7e7b08004204a0fc001060da9400320800d2b12f8508024080018d08001a5018089022e0c3ea1f00000483246b9d1c013664cde8003c08001fd0474c0801a0819fb100016c80101641cc00600802335000b7c80301e0204001805487c001e080146b001b608024080012504840880540800685013cb080240821049000d38801a0801b37029da4801808d176700001c8010293d9c006040635c003e0800301042808815608046790005e4804c082b17b000744801e2136a8001811ca78001a09868400360801b4f0095f880d20806c67001c9c83420801edd0764f0812c080e0d700027880ac0802a0106c840804808014cb026670800c081b487001128801a0858a400340800f53005c4c80c608003fb01bb708030d6fef0013201faac01be021c50003608179bf000224802217e50000020815e4700062c80a2,
  0x145b64003a0800337b59aa080120800713009534816408055fd0027d480fa300b400498025cb000f81efca00004027138009c08002e3045c60800608130690003cc80260800bb9001a0880a6080006b022d648020080040706cb7480120808ca7000f08802e081673f001a1c800618b550002008005db00e63080060837d7d00004480220be0e00098080036d175150809c080625f023668805204a7e4003c0802b4b02898c80bc13e7dc008e2df888003e0809d010045348018091190500004c8066080013903287080542dc5d8005a08088f30022848012031250000a0800c5b01be348056270b900072c0e7bc003c08b3ef90000948034080012508003d7012aa500082b66c403be08000170cb340800e080041906ea4480240d4f4400480389cc00c413d3ac00a20f2580004a20d634001208013eb031ce880700800095393198813e62658c004802ffc4001a,
  0x88641700008482720844267000118802808024f7000bb8800208018850009f4806c04c48c002a0f6a28002a1214b4011e2a7e4800f80814e8b0004588048bf7868000c65e160001c08015d7001c98802a038634003c047f4c001e2a2be0000c0800a7f09a3c880260555a401560800407367190800a08000e906b3c4807e080002507b0c0804a39494c01a4086ea9500013c853801cc14001209bf10000c3faae800020804255008be48046172a8800140b13800078a00a9000b21000065bdb85c803c080b5990001a4803c01e12c000e08000c744ebe080300801183027040803408004cd00a098801833964800387922080004080a855000450807808001150510c08020081dad7000280802a0934940070048a5c0096cffae0002c043f2800f66810340004080079f0265ec802a1105800068080d5fb000290804e,
  0x80018504f440834e0398dc00120808a19000a808072083c4c000808001071e116c805e0803ee1045c3080bc1e2098001c023fa0003208d195f00001482500800b6508c70c80c008002d7009a2c8014034a9c001e0801c33002b18803008000a30d2c28800c08002e3080040900c341005e08001a36d314c80200800a7f002f6c80180800679003d24801e07485800280802fc3075c18801a080106902c2cc8046082001d0002588014080074b03c0a080ae0d873c003c0802af10018648018b550bc0034080eb5b005604806cb859240002020af8028008001190b8c68823a08017f314337c82520801cb700b1c0803272686c0030769afc004e24ad600064ab2a48015e0946bbb000014803a08011f5064c6880140c50c00024080096b0028e88096d9645400240800b150a669480400800257111f24801e8c4d38004a0f082c00220801e3d017d30801e53216400320814c390025f08052,
  0x806187008110805a0800925004664803c08001eb043f6c80a810aa5c001807e53c0012080076d7d7b20801212146c002a2f2588001e05350c001e0800239090470802808007c905f820806601d604015c08004b10086c480f8094785300001c801008030fd000e6480180804f250028bc8056081db6f000310802e080006708000b5086de5055e578598001a1db0b4000a19677000980c3da000127e03c4000428587c00140800b8900c6048072100001387f9e8804808a2c8000c080446f000700803c4b3d8800300800a991103c8806c0800029a0607081bc9a3978000a956394003c01c1f400420385c800720800e2f01b8ac802a08000fb032f108068080044928814080ae0815c0d0002a4803a127b900014080385f0057588012080033b00c784802208000430800101d51c21000231a76400063186700012080166d00a934814e4e5a90000808055d9000c808220,
  0x80dca90031d4804a08419e30004288006141ab40024080bd9d0022ac800464511400ae049a4001ac080314502b4088078080949f00039880700802b8d0014b8801a080012508a1cc81ba3c82500140080092301f31080cc0807dfb00bd088064080fef50015f080240867e0100016880300800a81011a7880540800251015e40800c21d758009c137c7001a6127e14002a080188f0044b08042081b9790008fc805e4db410000808049ab000380816e022a44002a1d94d00018080025f05eee080100800059041a00800c91dd780012085da4500003c80120800371005ee08014080092f026cf8809a0806df70022bc801e082f54f0000a880c6080010f017a84825a0809133000308855c08018b902bf50804408001011253f8801c1a7b10000e0802e2d003fc480420801231054dd08016787d34007e024c78007e24f5c40006080009508000df313f810066080f791000a2c80060800be9003c48803e2b2104001e,
  0x2a7504003426f6dc0032500a4002ca08285df0009a480fc08000e3083c8480040222fc00140886fc002e0800527003f488030080019901a4d8803608004fd0171cc8006080008308001752f0f110098080160f005d2080220813a5700015c804e0800125015240803001ed200012081151900039c801a20207800c609d57c01b0081a4c1000cf483580c45cc00a4158b94001008005d50044ac80080800dd30b1574800421ef64003cd0e57c004208008e91e141080c008010bb003ed0803238e94c00ac0801d99001d648024049224008cbb966400e2085f489000150824caedb78001a2beed4002e06f0a800441a1c20008a080b8070025e4800c02791c002a0a33a00184da479800380801591127888811e36e8bc00800800649022a6c802a0e4718004c836940005c08010790024888228080043f04aca880c40bc0700012,
  0x8009fd005c288038080159b04ff488018083f2ad0002c8800c080043f01342080460801ea11601348050080e7cd0005b480761649e800480a3db800c008010a3050808809c14f1c00002056c84001c080009d08002bd01d0f50056081eb29000358843e08f35400a0a48bfc0300081212b00024c8018076b0c007408001b7941314803c04ec0400188ef924002e0874d1300018080b65d48dc004001db2c00680c5a6400400815e1b0008c4804847d084001e080007f08000e53bf899001a0800727014e248018080179f03bf4480ba10cca00018080013d080046900cbf10004089fe4b0000a8806e0800971001e04807e082834b000950805846e720007a047e94003622a080020805535000020800f4d0133e4802805de1c008002e81400b819cd0402900805c8701619c802e0805c75005070800601b24c002608003b30c7f4880ae05402c004682a4900032,
  0x81a69300060c8072825f90000c080008301b28880a21c001400125014500110050290046c0801b05057bb880540805707006cf080182e25a000380688f0009a8498640062080127d07f41880180800bcb00473880280ad6b800860233cc00400c7044000608000e9200ca080f05b86c0000608003a11ed104801a080002b08005e70e1c81005208008e900402c8044080f1fd0002bc803608011a500fe788186080107301f45c801c08108170003e4805002113c002e080035b370d888020c4f298000a070044020c080358d00ae1481bc0800a57009ae48270af0714028c081a953001fd48030080082300b28c802619df200028080015b03aa70802c08e63e1000058801c08008ad0384c080120d848c0018092b0b7000024805408006f702c3f4802a08679000d208000df080022d05652d00c208037f7009568800a9ac26c000808051f500cd9c8010058d34005008014e702a14c8046,
  0x44a6c004201e798000e1979ec0018146174004604f9e000060804d0500114c80020809d6100aaf0800a0800fef18108c804850b92c000c08000470800125102bf5001a50c260002808001c109105080082315c000181bb990003008cd36d00005080120801e71066d0c801e08005d50490f0801e7fadf401720f381000b00551f002200808321003a50822808003a116314081b0080015b080036d0382e100080800083a88bd0801c02d828011a081794500012c805c0388ac011e1490d0003e08cdf13000014800c0810a0f00010c801608ae70002c08088d300f6c88090080022d12f2a8801647a444004a080194504ed8880540804451048b5080460800e2105d0b481320800d69001aa0803870fdb000f06abb30009c121768000c0816c450001c080100802c5900a9e0807a50b9b400e4080a931001684803408005fb501f54801e053ac000180801a7d0010b0801e,
  0x27b160000208016c30d8eb4806c0800cf1072fd4812c0800e2700353c8034080050b05d3548012080fcb5000120800c08012970061f880025a66f400280800f0b120dec801a080020b01ca8080060fccac0058080bf89000dbc801e0e0ef8006e12c9bc0046080065300b6a0810a6796c40112080993d0001c881be0802983001a4480eaae551804380800b230017d8806608007db00cd248010080755f0006cc8014089ce3f0000648022080064d01e03080ea5ea904001e4920c0009808001b702c6f080842c47e8005208000950ca41c800608004b1022038800eb9562400066969500040ad10900014080016f1478688010080a60300c4688030080089f02584880025379c4006408005a70c2b8c806608000a308001fd028351003e1017bc00b80270fc01da0800fa1006e1083b40800a3948997880262e765c0010080152902007c80140800b2900179c803c08f8c4003c0226f404b4,
  0x235b8004e080010f018a4c807008f49c00200801c4f00133c80420801a11050528800c678c800006080b32700034c802a275ce0009496b3e8024e088e4f300001c8070081e0790004ec80180b736c000e080052f0045708016080042752da3c80320800313156da080640810c33000348811a099c40300000c80ce3589a8047a12a66c001e21a888002408001cd0151d0805e08003770117cc802413fd94001478e074002a08ed9000be080235100b1fc807a0804ec10300a080540a2ab8004c08007bb04d6a080360825a4700006c801e08006d3002898812e080085301c1ec80be302460000e0803bb901682c805805739c001a056de0004008000970558608024080079f002e38802c08010c102fd4080060807c930004ac80520805abb013dd080e60800a491071c4837c0e0e14002443824c00f2bec760006c0801b5916440881140800c950324e080e208db1c013e,
  0xb2a1c0026242ad00066080179504b934805a029f5000047e8d18009c080033d03339081bc19ba3800aa1fc76c003608014e71e08788010080010db3e6f8806e038f9c00040857ee900008480444ba67c007c0800a31001d1c80920804243001310801e080795d0017fc8052080d2fb000330800608011fb0015b4806813383404f809bf2c018a08001f7131430813208007c003c080545f000a5c8014428bf4000608000537600c080180800b030079f0802e080422f000a1480327106b0003c08003ad395968803668fc140060029d74005a0d12b80046080468d03d4dc8044058b5c0034080210d007bfc802ab0305800fc0801ff30017108054080101f08eab88014417560014e391d94027cd6c5e4036c0da04c001e8ba3b80074705490005804bc60005008000bf2060808018635a70002a0809085001afc8012,
  0x3c2b8029c0800419007160802e23628c002a080030500b13080441ee728001608007c9364c1480180bdb94002c035ecc000c080577700cc74800c080189d0b21fc803403aa64007e0e42a0000810bc50013c0800b23068028801a95f114002208026d50ad22080080803ae1000950803a08003ad005244804e0807d77006b408024beb1c800360806751000cfc803801de2400222d0198048208012b50513948012081bce3001c7080220346ec00320800191660538809a39a02c02f008111d30010cc800a094b6000080d7390005203c6cc006207c918001e0802ea3010e7c804c021654000803553c0046080004308001f70398b900d40bb570007e401474007209fd7000360cdf1c001608002f502230880ea08484f7000144813208008db1a41e0802a0b2fa404221be24800be080976f0002948014024cd400f4,
  0x80abaf0051d0802e0800e4b00369c800208006bb003a9080060800c5b0597c4807c083f8710001ec80f00800565779004812808005bf016e4c800a08088cf00301880320768ec01b0080650b00940c827a085980100009080ba08019ed0051cc8008080019904730c800a0800509003bb8801a080a7fb0013b4801c023d240006019920000e08002570afd2480520803e3300a0e080440800be100a838801008241a90011e880240809a4b00039081b2080009708003a1033e9d01360dcb6003e0022f600066199bd4015003496c0036080383300de88807615a554000e0814dcb000100804c08000950441d88078080397905d318803618000116ededc8072081b3850000d880aa08001cd0539b4801602659800026d97a4002802205c002a088800001241a0840002082687f0005f88060080083f8fd56880a2080120d000f948082080365302d6308032bd0784001e0825817000fd0843008027530ea75081a0080090714bdb0807c,
  0x300f84078e0801163003e98801e0800e1d1deb3480040802aeb000edc80060805b97010ae88068080d76b0050d8803410c2000068080004310000710a42d100400803071021270805c08017ff002eb8800a02b6ec005008092f3000d84800c5b1fb40012081bda90012988028080082978b658804a0806439003f2c801c080160725af64802403d50c0074019a0c0012080e80f0001d8806a08101c9002dfc801e080052f3db5e88018042eb800260e485400cc080004f09cc4c80220800611005c7080500821db70001308016080096b0023dc80f2080db2300038084cc61c3f801ee08b871b00001c804208042dd01083880dc5cbc5000440810f610012f880520802cad00fa14801208003df0121808092080135d00d1fc80220805f99026388800256b3dc007c186a4400240806965000fb4800e0801aad128e488030080114500a31880240836f250001f08006216c6400760e50c8000801f978001659efa401a6,
  0x80089f074aa080820875a3700015c80202bb75400160804e1d0067b0804208e71c00060805dd7000ba080420c0f6c000e08020fb0037c080066a5824000a080007f0c0c608036a829dc006eadf3d8002e0428c40066045b7000069fbae40014080562f00235c8028080259d00900c802c08790d3000034802e0202c802c60801bd900091c859208008f908eb1880306d7a48001a08001a30534a4807e567f380010100004908dd388012217e6c004208147dd0001b08068080074500d960800c27a0d8000408018850e31008018080010127e79080061a68740044081c4400280803b03000f848048080380b0015fc800e084eb7d0001c08018080069d3b8630807008001250521108038287bc000a20a1ca4001c0800097378c3c819e8108e8000808005cb09195880240801777082750807223fefc00160805e0d01b420804a5272dc002a100003b81c8d8800a,
  0xd073d4001e07fb20000408f95e9000018800e026a74005408008db00c68c801c09faec002c087db2b00002c804002562c0002157c00000a0ab144006808034ff0147ac807c6515c402b82b191c000608001330a75f88672ad370c000e05a6880010080c499000ca8800c088b94500003080083404e0007008001cd08004c7010c81003ec3dc9c00940801609070f2c8062080025fbb6a98802a0800511003a9c80120803991013f60800c030118005aa54324003408421c007408008cb007ea48040087de1b00008480860232780018ae2fa8001005209800980a7dc8001e023bcc00f408064090006248056306f8800f4080ca39000240800e0b9fa400ca08004c10fe010809e0ddc740100090477300002480261a6f7800dc08000c70484b08026da4cec002208001b701ca4080140800d2d0777c883b4080047f009a7083a8,
  0x8005291db1a080da0801e2b0018f480301773d4000a08032ed002c88800808045610013e88022d38b4c0008082cc030002bc801e21c398001c08005d5185ee0809808002a5036d30801817f380009408001c108002090142c9002408979000020568240072416698003c081c46f0002f080940800281031ab8800208011f5002d048028080f863000594801a0d8e00002a0806b9301bb5480285579dc001403c7cc0010080501b001ac480500800a1f03e0cc802a100000d48b7a0805a08018d700260c80520800611003be8801408052810049a0841a080808f000f7481e008039b3013d8483d2a28708003c1391b0004001cd10001e0814e43001adc800e105f98002443cbb0003c08002d7055088801c022a4000480805a5b006570801a08007b5567df4800408002c514b62c803008006530652bc8006081dc5d0002b8805408064670015608024080031d064998800608017770017dc80120800517414fa88026,
  0x801c19018d1c80c6080e43b00036881da080130703572c8010080062b03cbac8098080030502416c803408000650720b48012a9ef4800c0080006b043638800c127980002408000ef393bb8802a080940100d95c80e408001a5068cf480480800fa70040d480b06dd20c004c60ce34003c08061f100b124806208408b3000328801c028e600350080110b42d58080d60800655033f24803cae453c0014081297d0004cc803008000610f73dc80363584180030080a1530001a8800c1e7b1002100805bb10083b0819801d7e000900802303002380802e379e84001208000530f6c0080026db24400a20801271204728801c023280004e5bfa4c0042080035517b7a080420814a950022ec8008081c3cf000694802208005993b287880e60800443016f848052080006508000e33fc1990044080373f00b7d08006080055100fa4c805a0807e61000b30802201b1a4002489d20400060973f8043e079c5c046e,
  0x7530c000c01b18c00749ef80400cc79af6c00ba080e54b000280801e0988dc00b40804553002594807c081415b0001148056080028d008ea880be01b4a4000e153f200022997bb40110080011b02989c804602da50000e07bf44000a080002f080004f0ef581410214a624002408002bd01161c801a0800c9d005800801e08002e3008b1c80287437b400242272d4004e08005ad057390801408026cb0246b8807e08045af0011b480e408457ab0000a4825e038be800d8080042d0087b88216080386f00086c815006f25401360800fb5006c00802408000671d4e58806690ed6c00060800d8d012ea0800608019c70133a4803004e4d4000604e1c8000e782f5400a23e7a280010087d51f00016880fc080365905bdd0800c0802a01047898800610a43c006861837c00be2c68800054080189b014c288002b1a79c020a092668f00004080c6,
  0x115b4800444c00100018080635f000d40804c736fc800186c32b8002a0872a6d0000e4801a08048a100037080400800f6b0014708068080007f08000b5166ba101ec044db801ec11c2f0000c081e8cb001328804008001bb008cb880060806053002dcc80240800e7501babc801408018070155548058d202dc014c0a236401e40801c8d0038648062030b98001208075eb000e9c801e08000b5080049d01dd09002202a36c000601cdb80014344b30007cb1e0880018251f88009612de0c007a0803455004d0880e80800ae50033a882be14280c001a024158004608002510092f480203249c4001e092db4d000020801c2a66d800440801cb70505608064080274d007f98800c08000df022740805a080bbdb0006548012080484700a0988092899d14002e08009ad0a3188803c08000e507bed080f8080812f014b0080fa2a336c001a09c6d6300000880ee4e768c0438,
  0x5b82c01320804cfd00122081ec0687c803e4086b23f0001c0801eb26694002a080016701f8b08004c81dc8001408ba80000402ac180074080010d0733f080a62a13a4002c022a2c000a08011c5016488809024ba4800380808c0b00350880760805d0b0025d4800c2c66640018080016f3db99c802a0800035081240805a080020b13886480301d13b400b008009558ae12c801001d6dc000208055e7009748800c08014750090d080a00804d8d000d5080180807eeb001f2080420801a8900384c80240804997005d0c802a080bdef00018080240806e81001ed8800ebfe4cc001008031ed000c0c80360d38f000800821e4d00037080b8086db0700006080440800bdd014d88808e0800c913b99c4805a0802795003cd88014080018d060260820e23b20c000e08016f7002bb884322024b4000a968c10006008002b319d310800608001af042fcc802008001d3043e94801c31383c005a,
  0x2e8f004f80800061080037703a681008a080729b001d64806e08002a1139490802a03dfdc00128cba98001e0904dc00700a1664d00000c83a88a30cc002008067ab0042ec8016080009701d7c0800e02a1cc000c0807bc700ef74809608001c124f9a080300800b89002980803c026f6800340556e0001239e214000e0249e0006003b1e000360d775c006608003010a5e7880420803cf700161c802a0e5cf0001208260b90003ac800408469570002ac801208003f100c3c080aa8dd2dc015c54581c00be08000174a62f881ac1e23e000901a30c0002a08010c9002054803a0e6f880078041748000806fdd800ac08002f506666080660800727015f6c807208006411bab30800c080001fb8c33881080801c4f025218805608028df002e7c81a40875ec900008c8064081ef6b00056480262d5bc0001008013d90d0da080060804b0703096c80305ce56c0038,
  0x1c328001634b5ac0482080115901a2188058059b38043a0803f5f00695c8060080204d072524800ca30e3400120800065080078d02f0f9000c3328f0000a33ba54000808087710006a4805a2a1b38002a03ea7400700809a55000cfc800608043af049ae8803608005ab0244bc803c2e2a4400ba08006f1091500804809def00078beb480000808001076e45b080460804253013ca480800375340036228e0800480289a8004e0800ec32caaf483640d517402840520b4003a05626800442c218001c2032924005421ff040010080f2a70032dc801e080160f1232e88050047ba800700335e80150033678004a080610f000df4806a080013904cd70801e1edd4c001e0801d530ddef8803c0c5280005611433400065ccc18001214974c003601edb8001208bacf10000148046069e88000c,
  0xe0c14001c0804a45025ecc82f60803dab004030815603b43402320266a0017418000470473e88080086794f0000688048080128f007c18800a157efc000e0800bc300209880106d5288008c31edc0001008001a500ae608014080266f015838803a081f0bb0001bc801a08020ed0047f080780649a0003a0801a3f0073ec806014f10c013201ebe803601564c8010a0cc622b00000480be08001cd2bccc8801a080010d06f004802a11947000240800b99001648805a0dbdac0006080013902e918804608023a7002f34809009f9240192080a349002f5881b608008e10ab384802a1eeda8000209ab2c003c0800d550fb0fc8024082308d00016c800608056890004a8802e08028c000215aa3800240805c51023660806614fe9c002a083d4000467028c40042093a50003609bf2a500000c805aa1175000f6080396b062c7c801a0957e4100001080cc,
  0x80d1d5001d208042080bee7000afc811808078d9000e0481220801d87000a188090625da8002819486800144f429000666ad9440022080068300330080140800c5f006868807c1424a00032080acf90003048166080c0bb005370801282c6a400fc0800d0119a334805c47f1d40034556a4c000802e6fc001038db7c003608e098002608003d1012f5c801e080260b0444d080be064104014c0800ce30020748282080040f004c5880280800df333c198805a0800e270aaf3480a4089b24021619594000a26c7a9c006a0819afb00205880082303a8004c6f000000060819ff700021c805008066eb021b748058d2744c009208522bb000080803a08058f100d02c80420800259077e388018064218001208000c52c0f4c805a070f80004e080044905c19c80b40800e7d024c3c80900808cc500a92c802008001b7264554800a7f1bf8008c24cdf0004e,
  0x1b49bc001808006f7685014809e0801ca30bb378802208062650042b48012162990006c9923e80036032394001a0587780016080f69700197480140802d0700148482f408028f700272c807e7c4c60003a08056b10034d4804808b4940024080064110b774811a080267b007f20805a0800161080049300e70d00081a3ccc001c100004337faac803e080d823001478800a454f5c002c0f90ac00124476c801d422ff10003c08009712a9ce88016cf7b0c00080800593002abc80223980b80072082386900066c800c233d54001e23c580001e01af7c0054083154f000054801802fc1c0054080058100b994803e03e678003c0800c911c62508028080007f03168080d80801a69000c308270080173305e9b081da05b83c000c02f10c009002d72c006eae3e38002e088554004413a50401860800191019c788048080060d0082788084,
  0x5d288009638798400262f035000848e982800ba0801159000ddc80ca0801feb0486c08500081a0ad000dc081083bf89000102edd30002608000a715a0e480040801b2f00339c803208132d900413880780be648000ad368cc0120112e0c003c08000df08002570563c500180a09f3900000c8024a54a4c003208138cd00014080fa0d39140180105e04009008007f7026e5c801408021f1001f3480b40c260c002e109740033c080045d005718801a0810073000134802a24acc00072080092b00e0b4807c08019cf04893c82c60888d3f000058809c080230b030ee0803a8b710c006c081653d002d3c80480a03e0f00000c803803be240022080017f080022d010e3100320803533022cfc80305ef9340016080a0b500072080560804cf30005248034019f8c0030985cd400b6080db11003ac08072054ba403240a106c00a208000e91067b080520890f40024,
  0x8892fd000044804008014d50166a480c60812e47000f0080200808509000d40803c01eda800248cda00014e01ef6c031808006fb0027848144080366d033444848041e1dc000e1eb87000181de12000846a0838001e107b9c000c0354c4004208003fd0050808034129cd8000e72ba7c000a4feb580014081e77f000440804e0801fa500110c801c08020690ccdbc8026149e6000185768b000300525d0000c0803eef001fa8803c07048000060801a6903af64803602e7d80024080028d0448c08010ba4c20006e080015b0702d480760800f590010c880300800f6b015978800808002dd0050a8809c2eb650001e080238301031c810cc7ddfc01a008151bd00137c803601a6b0007e0253cc0016080ce7b0002588054287a6000684c34b0004608008f52faad480200f620c004608000532b27f880ae0249fc008a,
  0x800293cc8544800c080033b049794800c080c491000b1c800e966230008e0b7534002008001251fb19c801073845c000c0801afb091104800e08002f51c4420809a0ce4cc000e080e7df003eb0802a0806155000ddc8004080933b00341480200800c894fb85c808e29d9d8004e08001eb01f73480125d0af80050ab3ce800de02db54000a08010730d57c880ae0834c1b0001148062058a68021c04081007060800cf700524480185a417c000e0801a230081c88016080098fc7bb7c80300802fab085b54803608003dfc5acc08006080390100087c80200802327002d1480580802501002e448054120864001e08006b90062a08038080227f002390800a081345d001f14802408037f70722dc80180ebeb400660d73e8001408072ef00aeb0800408e7e8001838b458003e49e47c002a32873800460804de100e2ec802408192e500051c801a0800b6f00b1e0809008008ad00b440805a,
  0x483568000c091cd0006c080fe9b0001788064080c4eb0052b0802c081a9c9000088808249f2fc00ba058aa000488fee90000e0cdcfc0028331254001409907c0024c5e874003a2834400038630eb0005a08525bb0000bc805a04a00800dc106770045e0434d400d8080060700378480e211010000da103d9c002a3c23380076080933d0003b48012218a180036028374000e080074b00ed20805408884a1000038802a080038f0163248010071f3400f20800a854488e0804e08010c9144e0c8012080269f021fa080100274800018080030501797080ea08046450008048006080049d0f1ad0800c090ee8004a02093c00d018f3fc003858c214000a0800133010920810a53216c0312080c487004178845a08004097f1c0480ce0801b7f004d088016080238f0646d4802a0800757004f68801a346fac0064,
  0x82f1c100024c800c0800c8906339c806038e4c4000e08000470d0ea08010169e0000a801cfb000140804db3000f68801808009ef004558803c08145490005e0800602a11c00b80817b0f00033c804e0afed800300802b4b004608803e080dded007454802215c0a8003003e7480002080a5a900074c810cd12e24001208127fd000438802a06ce4c001202be30002a1999a4007e080098f00a2c08084080aa6b000168802a080d2470002c4804408019cf001edc800a01c188003c077b500008149d40006a0800a49b947ec80e601b920015408000a30372d8801e0801231000e94808a080073778abd8817408004193444c083c00ffe4000bc0a4b6fb000008800a184a7c001a032b00001e07d92c003672efc800480800c2f001f28801c5c8e30003008004cd0a25d082a0080024b0215d0809e083cbcb00026c803a3a1ac000180502500074,
  0x109a9c0498d92b3c00520804ac30074288012b272bc00c0,
]

theorem S0 : RSFrame.seg 52065411000000 52065411999050 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004510404010514514114001155545140555515454415554515411051551455451555514410555545155055555451411515555555455551451555455555555455515551551555455555455555551511555551555455555555555555555555555555554555555555554555455555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065410991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52065411000000 52065412000000 52065411999050 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004510404010514514114001155545140555515454415554515411051551455451555514410555545155055555451411515555555455551451555455555555455515551551555455555455555551511555551555455555555555555555555555555554555555555554555455555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065411 * 1000000 ≤ n → n < 52065412 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065411000000 52065410991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065411 <= b) (hhi : b < 52065412) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065411 52065412 RSData.cov b hb hlo hhi
