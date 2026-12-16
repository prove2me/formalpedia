-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065241
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:05.328636+00:00
-- url     : https://prove2.me/submissions/4de734e0-5940-44d0-b4f7-62df8d535170

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065241. Every even n in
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
  0x403254029607677800361f3f04001015ec94009ed473b000240806295001ef8813c068790007a02fd7c00160a2e70002408002bd0315d8807807249800800803b4504e9988028062928011cbc0350000c5ecc58000429d1b0000614d48c00780801c5500bb8c801808131e3001164800c082136b0013ec80140830cc044471c5c401860801f7b00383081840c0cd8003e0824c050006c482400801163066b8c800a0804d9b002778802a170afc0032080e1bb004ba0803c08005b3027b788036786e4400043d4d9c000c0801d89001f2c803c0817b4f00021c80480802d3b00c4bc803eb0406800400800f430013f8802402f7f0001a01b81400220800125015fa8800602eeb400120c4578001ababda400d608008830358f8800208001a518895480220800841010740801e02b794005608035c307401895f0,
  0x56c0c002208b3c69000030806c0ff228005c08001330831a080fa0800883a4dcfc80440812761002c3c8066080477d0423588204080d603000550821c080a141003a4881800809a250013488210080010f00e0a8800c06e5600030031b80000c0655d80040d3b40800185d1098002a080283f004bfc80120879f3f0000c0802a2bfbfc00c60bcee000060255540072080017508001c90bd811000808000d304f060808a0800ab5cc542c80523680580162084eadf0000fc80c6080064159c1d880380807f43000a8881f605849401341b9c9401e640665800be60294c01e8112a540012081aa410000c880042a45f000240260e800680af0d80024080f2ff002cb0801c0bb998001a2f104c0012168260004616c6d400086d3b5c006408057ef0074f4806e0294a0005a067624000a6cc9d8013e0801fe708f01c83fc,
  0x7fe7840022081070b000fd8802601f49c001202d898001e565b94003c03fc64001c080222b00215480020800115019d488040045a680024150540000e0314ec00060f03e8008408011fb064b10802e2f046c00d408006550143848018088312500001c803c0800bb76e5abc8030080524300097c800a0fdd7000500814513000130806604da14007e05a5c8009a96bd0c03ce08001610654b8807c29afc003260800557006eec802412388400ae1becf0002805f880000604992c0008080b22d001a9c802a08002a501f610802206455400540800b47a61f7c8030080015102646c80720801ab90287a0803008f28000242e2948002a081739b0006cc802c0801ef70034fc804e178d30003408080c9000828802607945c002e082ccd500006080320827151000df4800601a57000240983e0b000028804e08010c12da3dc800c,
  0x8024fb01e98c806a0809841001ed880d8080c437000df880325ad0dc00fa03294000140f88d8013c080149f2300a080081d7bb0002408006074779c8801e04c0640018080453100244c8124329b8c00a2080f0ad002d3080ec07e5d8024a0881afd000054806c0891b4005691cba0005208002390267b4802005b2f4002e3cbca0005a0800eb7020f7c803c0215dc00360801085072a68814a0be8cc014a15df2000c05e962000ce0801b590009ec802208a60000060298ec008c026aac003011c4bc010e080ba650010a080063c3a4c0030081fd270003ec8012081cd93000190800a080058f00963c80c2107d880004080166d065cd0806e03da5c0016080050b022f38815808025d905a698801008005990cca3880180883f8022e134dfc031e080074b004dd081c22191d401b008237830000cc80080800e7500463c8078,
  0x92721f00001880060800a8b001ecc803e8938c00018030b30003a0801f910444cc80200800dbd0024d4800605d250008e0807a230002f4803808096d100a88c80a6080069d002e38800e03e2340036072050005a03d5bc001008001f30479f48018080c1bd00453c80380801d9f00847481da0af5b3b00000881fc0809e5100087081e0075d5000a20c654c01e0065a3c018254e66800043000003da8c00800208067c1002644807209c3657000008800c080016f06e500801c02c32800a2a7259c0008428144000c08014d50b93fc80480800f5949d63c80a8080b105001dec804008127a900024c802c080ec6f000c7c806a0814467002c70805408004070134b8804825744800aa08003b31d126c803a08030a90019b083fcc2de28003e09a66400340800aa900420c80260800593004bc8800c08007cd05ac50802a0efcb4000a06595801dc08193030019f08028080006d0230a08002,
  0x19f09800d8129ee80036274134005621bd5003ea28814c01b00801b05010bf481aa253b38000608030e50007b4804c080113902709c807a031c7000fc08011e7002d9880103d26d8001208072e3001044800208000d396cc1080760709d4002a080136d244b90805a082a0b900074480020ce698002a0f1084002206c9600006b3dbdc002c08015b50010fc800a080acab000798801e080cc43006ffc80069649e00006080dd39003804804e080144d0021d8807408004ff002ed0801809b3775000020800a128a8400320843b730002d8802e027dd4001e080a9c1002eb0803c5917c8024008107290008e8801204998c0066080014b04a44881bc082697d000b708356080100f0898c481ae0809a55008f28801a97819c001208000970576b0816844bb80005a045d9c003a083db97000078800808026690c3958802a080389906f89c80040212ac0012,
  0x5cc72c00b208084470010508072080043f235824803084b4e4004802217c0014085bed100002c802408000b5080011b027bbd008408087470009c480b805235c00120b811000121000035534b34819a080161501ad38800c1f7540000c08010934c6088803c4dd590009a0801a51002d848114080006b376bcc850a0d17c0025e0800101080024b05c095002a08257a50009f0805a080a0570020ac801e0800251054fc0803e4ffdb4002408001eb103984800a08010fd0198488014080835d000dc080180ee8b000240851d800180800e75034d6880b40306d0003608004553024348048a037140066080baaf006598806c08003c70073f080820257c4000202774800be030024001208033350034f8800238aafc00820800db70706e0810a58348400720809ce90024c8805208041bf00042c806c0800469013494800c0800c8346796480260843c63000428800c080485b007e1080900805c75008090807c,
  0x8001f71e2eb080de1488540036080458f00058880ce0800653104c4480ca026658026c6b44c00106080008908005150624cd01ac08010fd043bdc80161199d0001808005c9009180802a08002d70227f480265d78e0003c2c3de8002a0807f610002e480663dabd8004c080129731d310813a08096a1008384804c0806d2b009a148006197c580014031a30007e08017a511a1fc80e41d858c00d6160e00001e080008b080051b01fd35003808182b7000af4802e08002cf092538801e46e0cc00363a1430007e08094a50003e4804e21b058010a4727ec04aa9e4d30000a01fddc002a01d77800b0080c25300020881c209d7dfd000014800a08042e3000870802c0806dc1005b58801008000e908004cf0142f9003e3539a40016080062f044cd08050225350006a0ee8cc008c17b40c0040080d95700105c8054052a6400601bf7bc00420800329080035901c4590032,
  0x6ade800200801db3035408808e04a0ac00486acc4400720804df90003d880840802bf900681080f2082654f00049480881657a4002c0800a81005bc4800610000ad08c788804c080a74d00dda08074cec278000c08029bf0284e080ee08004a9009bdc80c20801a510239c0801c2149f8009e129e540018084bb40040033a5c00b60838f33000190805a37f924003c08011a1002cec816c1bf6cc009c094f5c03de0812ef500034881da089a1e700006c80b0091f3bd000014800c081c8fd00097c800608001df04d7808016081ad3b000a8c8026560638000a1109dc005404767c0014577f6400247f9e04001e57e6e000be02954400b608004450cf008808a0800a3d00208480c4142b6c00cc08002e706b67c80e608055b70337788010080039706106880ec10784000363a18040072080013d2294f080e272468c017002089c002e,
  0x72b4a000cc08193fd00015883045e644000f8083541900049080280802231004980802608001fd1bea2c80580800e6b014c64806008013d9003d7480320800373005ba080120ccaa85000004803c08001190800233080a8d00760800199008a488020885278004c041700005c2bfa9800a80800ae50158788114081ef77001930823408052bb0022e8804032d94800260814e49001784802209f10810000188036080008302df84803808019cf00172c802202db280006080ac5700c7a480120f7368002608023030a80ac80be174e4000f0080025701536080de0801b47058f44809e2a99c800ea0eac64025624ce280050cc4018001015d758000c08007eb007e90800e1f6da40004082537b000f5480b0080176309aec481480691bc00440805cd701534c803008002230800269016d55006a0a5e40005a08079f3005b74804a3bcfd800b46291d001d208009ad00a37483140882f6700005c802e,
  0x811db5000e1c804a730568003408ee60001a08028f7000b2c804602ac600080c7ae6001d808010e72076f0843a3f0524002e0803841001620805c08016c3299fc8805a9db64c00ca0284a0009c080b8c70001c88098478a380016212f34005008018b301e5bc81a2080078b0a2558805c0f011000340800209013ab8801808035650006a8808c0803bcb003c4080282b6f50000e0805e8b00028c80340801549036ec4801a1dc7e8001e08015c5000adc802a090ed800e8024f4800060c222c002046f0ac000643f00000180aa11000300800dab008b1080520805747010b84813465395c00e808004cf00e3c480ba0811e00180212a6002e2080023307317c80480821bad0002ac803e036cd000100875d9f0000f0805c080060d487228800c080189b0119608028070050006208006fd05c7dc8012a8b7b8006c08008510564708078,
  0x48d1c00120801471185fd8800c01e80000de080035900dc7c81d2180000539dce0c0500800137597e008004080b3cb00049880380beca800700807f330050b880a8080029300ef88801408005d5002cb0801cd9a4780020081c83d0003e881ae0800c410026348180b67c9c0378080064700b6dc80a20802afb0014b8800605c904001e080112d010fe0803e0801b37001d84800c0c90f73000004801208013d900e3488046175eb400620803eef0014c880120802e1f001f6c804208012fd01037080060800eef006b6c80300ab674002e08d215b0000488008081b6e90003288076080062f449cc48008080340f00360480a0080ca9d00051c800c128d9c002c063bbc003c080bdef0006bc80120802da10009d0802408099ad000fe8800a080986f0054fc806e0812dc1000778801e080020b00d1e48294080c82700257c802a08001bb00bfe0812008b2ded000020800408950170000a8802a08002a100708c800e08029f3000ff880043047a00042,
  0x1ebd0002a37cfbc0020109b14001e0800617221fc080340800d87023088806808061790035d88028080032904f158802008027b30bef7880946e43f000f0080201d00255083300fdb3001a4bfc8f800e636e48c002208016e1026508800208002bd080083f0058fd008a01f66000cc827ba8001c10fd10003e0803071012ae4801e2ac398002a050c74008819e4d4008c040ed401cc08005a7017e44802601ae5800720c2fa9100000480460f8538000208851b30000c480124a1520003a07362c0036080a8c1001140809c12b7180078412698000208001dfc6b6bc811a0800de500146085e0081df8100012080060801f97000e04801e5cc5980014080b839000c108022179964000e080187d01a2908028080026502d4808038080089f318110802a29629c000a080002f1146a88032088d3c70000648040080129701a81480300801a11018b048014,
  0x80eed50004a480200307dc00043f470400120403b000063246e4008608ea6e5000038802e0800c9d002e74807808006d90411e4848805291c00042e28c4000c0825fc00323dcac8001206adbc003c0800511059f0c80c608005b300f55080540214b802e8080026b01bf6880d8a545e8002ebdc7d40012080048b70c9f8808408000e9084c60803c08031c7023e38800205eae40064080834d000d44800808012df00debc81366b3460000205965c0016a03ef0007208002cf020e4480380800f4300358c84de08045f50010e080aa0800a4903442c800a08025f90cc2b8803c080016156a5408096080c6eb0040748032083636b000190802204755c0074080271908000c8160231a7401be304b88001808533a10000e8800682702c000a0ab7f80014039a1000160807b770006cc800e4dd5980058a284a8001a7fc6e4000a,
  0x460c78000a0cb9ac00d2c52b600038815dd00030cbac10000402b788004208054a90191dc80b60878c65000028814a08021130142948082080016782d700805a085605d00003c80082434c4003c080011b00d454800a299d900018080040f032580803c01c428000c080005309d65080f605c9f40116023f080190080031d013458802a0800833001d4c806208001010e88e0802801b8d000e60801475000e2c825c27ebd400560f76a0007e0804e37002aec80183d0394002a0800371004e2080b4080032b04076880220800f250391a480361b6858000c100001fb15850809808003a10112c0803c13fc8800300943b8003a080366101cdc4800c08002c500783c80d41186dc005a08000f11e6580808e296fac00120d224000560fe0a4007c080005908000a34b11dd00ce01fc0002aa0803d7b001a7c8032080082193c538801e080007f080017501ee250058,
  0xe9e9800a8080008308d8b88030080bf5f000f7880140c4e5000160800a21073a0480060800d3f001698801a22a47c000608fbd8004811e4a80076083ca250000b480260d2ad00070080016f099ed0803e05fbb40124080c2e300a2fc80aa08011a5001d98803014978800de3beb2c02fec993c000140800aab006ba880ca2cb77c005c9b863400c40ce2d4004410ddec006601e9b0005a38f5040082082063b000168827e02f81c00220800ae73636a880200801f7b000f38800a080070908de94804e089688001208011813abc548084023b740008056b6c005e0800f31377190802c080080f095908801e08254e90001dc807208017e102a92880647e3f9006aa497cec00364069d0000c0198b8003a080470f000984800c70526400060820a250001e0802a080063d07d2148042024618000c0818c9d0000f0802c,
  0x8052b1001208801808008410044a8807e08098dd00070c80c408000d308003130174e5049e08254c9000198803e08ca7400782e380400220801f9d098da8802a02b6ec00320815593000c80803c0800761002698803401ec60003ccc8bf800800f1108000c1cc57000349ee66800aa08045d900c17c80300805e13005e3c81b60800425004678804608000ef10a70c802028dd64001c0802737000834801208000c108002650e74e1012808005cb2cde5080f41cf8a80290080008918b30880c602120c00120818c170005c882580804045000e388072082277d00007c804e08013f93be34880580c4ab80054234210001408076b7000368801c086c10004e080008b08000a75902a5001e08007b5005b6880020cb650f000004804c110a84000661c9b0007202b95c00ae0804e2b014bb084acc47e7800400830295000108803c08000ef01236080300808f83000f00800c08003731767a8804e080c1cd0069b48072,
  0x837a9800fc08029f3001b0080c6080011502f3dc800e08003cb0073d8803c0800281762220803606d034009018b954001608013ff002388802c0841b0d000070800c08032630298d8807208006bb1e76c48028221b8c000e08020ab015d78804c02d1b0004e08001b10cb06480c808012af008e7c802a080050977a430801808003771bffe0802e0e5464001a08001a5327df0801e08001c9019b7c800c299d7400ac080159701ce84801a080011b267b90808e080926b005f94809c1ae7640344150cf4000a080032908003fb0057c102520800277080049d00a77d00680811cb300022c80760800679082e60802608234c003cc9d62400180802f5102107c802e0804c0100aad0800c16da78003e3728e40070080c56b0001d48330087652300003c806201a5d80022080443f01e48c8038047254000401f7dc0026080078d010090801608002d70330fc802008036370009bc805e08026cb023178800608002230156548032,
  0x3fe1f00134081ace1000f6881560801d890017e4804c03f264000c080035500d1dc8060080067908008ad002665003c022c8c0056c28ad8004009b928004a0c4f28d0000048028080020b0559d480aa08000b501ac30803a509f4c0014080051b71c104803a3f46e0000208005d50244dc821636f8f0001c08024fb00e6b8801e080070900d3ec807e0337800018080183b21ce70806c080018502f9b88138080258d002358801a0801b05019aec8010080130d002d248078084f5730000cc8096114468022a09c6f6700001c83580805435001cbc800e0800cb30721b8800408001f30291f080080e2220003608008530b9224804c0803857065a54801436fd940040080061705916c801a08bd80003c08006d30035488030080017f03a19880100235080180080dea700013881740a4e20001e49947c0062d68d600016080016100d32cc002080928d000490804e145ba400821c1d3004ec,
  0x51d58000414094000b6040f9c000c09cc2c001608015bb08e2f08096045ffc001e034ba8006e080c1ff0056e481b621256001aa0800d2100301c80480800517005b5480040806ef300035480061000035145a28801205e11c0060535524006208001f70692c080828b32cc021e0800b93035380808a0a15b40322bd073800440be4e00010068580005a22ad8400060800347159240802c0801f8502b538800a06ae0c002a09150000320831fcf000064803408003df08006cd00584500840800a7500596480120800139027288817008003f17c1a28800a72207c002a08031b100f54080e603c784011a0538c002ca080397901b3c480600802b55000acc803a0803ffd00046880c60800de700dfd480082b330401aa0803ab700339880b40800f0d4bae20804208b024002808cba4000c080069d06789c8006037968007a0717dc0112,
  0x10000c1014d248084080035f01368c82120abd6000b208018430362c4801415991c002a08013d9234880807008019db008760801201ae1401620521b802ac08004c70424e080c0072060002011e7e0001608000fb359c1c80b00800329028d0c804008003773861e4801a08000ef00f6e08004aa26c8004a08142bb00034c802a08019b5003c50805e028b24006e05b0a80018081984f0003c8803c0800d2d1726d0804808000a71bd960807208018d7002efc80ae082afaf0001a0816c083f2f900013881dc0808ac70002b080fc082d40f000208800408020b90a22d08030080282102469080122138c4004e08039410025b080b408000f10e23f88036089a0c006c0800a8502916c8176118dd80132080003b1d79148256080009708006b9024ca9006608058d3019794800258a998000608003df00b014800c19a924005e020808003235ca340042080496d0090b0801608838d90000cc802408000e5b8d7cc801a,
  0x3e614000a0806d310012a8805c0d606000780825a0f000af08090080e6c5003b9080be292c44003034503c0030080109101a61c805a13c86000fc0800a750065288134d9f9400310430320010a06791c00960800b6f07346080cc08005030e73c88058069a38002a08170bf00081c808056428c0058080017b13db5c80200817387000224801604c00800ba0809d2d005c1c801808003f100974480a40802e5702578480060800337a3e770801c0869ec5000198806c0862e00078080a5290040b080da08003970371e480f0071d4c05560800359011eb080725d105c002c06879400640800ec35d0abc80320801de10799488046080254b00df8c803202b05800240801aa7003850801e182e840072080040f192b9080960805b1901765c801608130690013c8801a09d33c0064067584000c0801a2300368480300851c4003091ec24001803e7b40024,
  0x62e7c00960800751004670800c058dd80022080814300033c802ccd0e0400340800089065cf4800e08005db01b0b8802a0a3a5c0118451cbc040a08001251f5fa08240057da0002a08007db00464c8016080254f000c60806cd087c8005c080154300bad0802e0440ac003009ec02300000c8002094bb0003a080299b0d39ec80420800f4703283880060800119159834804e08cdb23000090801408014330105e8800a09f15c000c082da8100012c800e080dbcd000340827a68898c00140800b6501eaac800c95455c001608030d101e120803008000c7080028710b301002a08007ed05601c804208001af025c6880720800db7317424805c0b8e7e3000004829208094670008b883ae080bbcf000594801a08002dd19e5d88030085df800400c40c80020100004355c4088054080864d0006508078922b20000a2545ec000608008db005100802c1922f80006080bc410068b48006080acbd0009108012,
  0x15df2c00de05c50802c01682c8001808038ff000748803663d43c00de407dd0006473261800120800acf0017c4802a08034810016b0805608008210046648004080229f01431c8050c3034c001cce9b440024080c71900024c8038080050937a4ac8004080193100360c800c080089f006c84808008038dd003b8c809c1ffc9c03be080cf190001988006082af770002dc806e0803cc7019030801e0865b930001e480fc297d7c003a0dfa28000c080f01f0000f080cc080c0370001388060a22448002c080063d003a40809c080567500192880647b78c0002c4d3be800720f020c002809023400786eab64005a080529d0006f080980848b1d0000a0806636bedc000a08012b5034500801a0915f8700001c804c0821bc3000e0481400801b91001b4c80fa06ccc0009e3bc80c001c08004e1012d2c804a080dd390001a88004080006d08000e9c92a91001808008213e3b808032,
  0x118464002a022c380072082245d000444800c08053ab00198c801e08001c19acef0802a0801d4b0034d481e26cad08002455681000821afe1400021054a800c408c9dbb000060800e08037070096bc801c083b60300003c800e0800cfb031550800a0803983027f6c80600800c6d03951c805a0801253006888801208006fb026d9c800e0800a57050ae8806a080026922305c8176080042584adf88136080058f3eb47c8012061a58004408136bd00059080700c5c100068234220005422dba800d61000025080003d147b1d00061416c004d008003c70056e0800408dbf91000018801808008230b1d3880240800049035fa0801208bb0c004e080010708002810d4b21006e39baac003008019ed006c448046550428007a1d40ac007024324c003e08295c1000a88804e05145400ee0a005000127e240c00ba0820b5d000a6880a4ab9a700018080b46500554080160834f130000848108,
  0x15dd94003c08002e301692c80cc864c84006e033c40003648649c03d001f1ac0014107524004606150000241878d8003245660400349dbd5c0048022044003c0800cc7002bbc802604b81801c8080010d0512f880d81209e8000a080074b02c8d4808c0cd63c00640800fd900a1c482400850d40048020694003008008bf048a4480208ce6ac002a0800ae501e3e0802209eb4400240801afb164e5c80063c80e80014887b6000760618cc005008005d1070984807015bb5c00ae1363f80038543e6800aea5a12400b408399f100004c8022080017500b76081a4ad1f78017c0535a000360806c730007f48064080052901d8ec80923e4b3802280800c9d002918800c08037a9005da080b40801327009ed88186133b8c016e08a30a90000b080482d9880000408003771774c8804e,
  0x464cc019e088393b000160802808001f7578b50800e33d414003a08001010b4f00808a5decdc00365a9a80008a08005ab009024803208000b30a2f08804e0321d400040807b3b00042c800c080017bace6fc80c60825c0000c174a9800381b73a8000a339ec400120800071a9410080480800e3500da70802c080ba5f0005388094080a3e5002b50801a08034370009a4803c0da53c002e0448380044080017b016be088bc0800d1307b94880aa0deeb4002409e7c4001c0802b5500309c804e0829611000bb8800cb54160008c06e218000c0800b51007bd080103f95d0000808009c74534008024082c897000098800603d50400180803635000d1c80460808c53000b10803208014cb000a9c80301970ec002a08007b56a3388805a01e4fc0004082089f0006fc801e086aed9000060800e0a36040010080017f08003fb0256a50020081bae7001004809a08686650000308042,
  0x20558002a08021af02c824809608004cd017e48802e08021970a0254806e01ba00000c08035d500f2a8802208021e9009d7480c225a0e0005e621a8c00f8531f4c00b20801bc510f2f0800c080045d3df24880680802b3d0016b880041a322000960847bc30000e4801a2bfcc0001c13cd58002608030a3010d9c806c05c8c4007e022bb801a8327108023c17e76003720df90c00d0023424004a08b9a8005801cc9800a20f588c0056c96aa8001202725c000608000f1024e38802e0824b9b0004ec803c0802987001af4800208072b30005e0802a7f172c013208000d30c6f9880400800d210e0ec88006080029300963c803602ff1000080800529642ce080245a3e180036032efc00c408019db0026f480420dc3e0006801d63001141a1a28005850185800a810bfa8027808004ff05375883ae,
  0x1802dc0012901488000e212e6401fc75e82c00c001de14003cb0e6bc02660b8670004808298130000a0802807125000081bbcc000a20a78dc005a0800a7501a158801e080079f003124807208070bb00d4d8802e0800d01008fac80021a2aa800a008023590044b88008043a08001808001bb02ce5880cc0801343005330809c29bf2802f8081a30f0010c880380807bef000d48803a626154005040410400288a9d5c00860811a5f000a5880a6075ccc001e0803dbb000720802a0803cc701944c806c41994c01942089040124081d82d0016d4800e9d274800840b7020007c3533b8001ec8624400385fbedc001c2caedc0018080eb5b00063c802008469f900010c815a0801f01000d20806c081bf910003d8803e078c44001212f6c8006a220a0400604365fc023c13bebc0012,
  0x80063d02a0fc80de03f3a8001e21f1bc0018063bf400206ec0bc000414862c00560854c410001b88066236084001e979d80001c10001c9007c38801e351204012608006798c8a4080260b9c8c0006080002b2f6d98803608000e946e6ac8052020a7800c2086445d00002c805e0b578800260800407003d04808eafb6f0008c0a4baf700000885f831abc8004e080016103f1a4802a0800fa3387c78800201cd0c004806c814007ea5ab680040080035908004b1006ac9002c0742f001b062e210004808680590000e080060f3d3400520802f4d000870803608010251a487c8018140b14002a081737d0003c0805c29ac2800285c71380042079f5c000602e9080038bf6dc8000a65f52c0044080552b004ab4805208001010263b882be080094d001a94802a08000490f079880260839ec005808086c3002f9480c0,
  0x52565800220d54a4000c080251307af1c8096080963100cf30804e175f7400020800833005f50804e08004810481cc8006071578004c08ee9000622d6c4c00781729f400540801c2b1432cc8190080009521ac2c8026a2a32803420807a0f00acac830c0805d4100223c80040800883316134800c080008b08006f101cb9d004e080250701c3b0802408001e7036e5880080800edb591098804c080194517280080a20b796c00c20800191080025f0466d900f608081df0003ac801c0a065ff00000c802a074040005a080006708000c50320dd004a080669700042880100800ffd048dc8802608011c33b6b24802e08001610db870806c173e9800de82ef3c00506d451c001813a3d4000a03a8a80036080425b01b03c8020026cec0006376b8000400800dc908dc008204080a70f0008e88320930b98020808002f9739a8880d4080202900440080a202d044002e08139910001e0808608001a50169c48058,
  0x800971042e3c8012a1c920005e0533dc008a0800959a520d0800e0801f670033d480040a0fbc001e02a630000e3b17cc002a6d2c40006a08001f7074874804828a52c00920803eb9000f68805a5c89ac004c05e13400362bf08001580820651000490848008005c9022cf0804c1b730800300201180212033d7c000a08087f7000660806e2f9ef4001804bb8c002e059058001430f470002a912bd40090034cb4001e022460004653f9f4001e02ae58004243ecfc0012080028100d7708006086014f000114807208002f901e9008048080003b080066508caf1011a0801e170008f4809e0802dd301630080760201e402ca080058f00378080a21000ec027c310e0c000e080013708002ab01776900104dd07800485ee37800320800713008b1c802a08ad8d300004080300812ab7000160801e085c8750000bc8156,
  0x75f98000a0a80a7100000c809c636924008608049b50019908058080288102f34080020befe400c608008a52f8bb0802e0800095042e34802404251c046408010c900118481da15ecb0001c08000350cd4888048941028002a0baa74002415e1cc0002b180f800160800af32d97d480380816ec50001f482ce08014d5026310805c1c5598009a08006470e988c8036080005908000ad0320b9002c0818901000bc0807608049d30080ac80020cc370001c02b6380014082e27100005080280800cb32a35a0803208002dd24f0f4802a1e9188008408dc26b00002080120917f2500003480160819cb1000930804402bc5800fc3d2830001c0803229058c0880480800e271b17e88026b94eb4001032b974004a08006a3aab02880f0080063d53b2f8819c0800dbd037e9083ec0800cf1026b7880ea0470440262755c40002408011ab002ef88056080094d01f31c800403e0640020,
  0xa465c001c08000c13083dc808a0801bef071b388008080164f01ea5880d208047c30004548406080006b08000f1189df9000607a574000808004192c33d4800a5c9b9800240c966000b0080838f013f408204093b9f5000028817a27dda40156304508000acd206c0012194fa0001813aa3000ba080123100543c800e244a20001008024cd019f80800c08071db0007f8802c08002510178f0807621be4400300800ae702781c8066080aee30001c88024916290000e051ab4001208fc665000050802a0bfce4009c0800e2700d904802829f9f40032081196f00457082522ca26c034612cf0001c401db4800464f4c3400063b1420005a080630d0009e4802c08013430177a4808a08001a3281a40802803e2b000080e5fa000cc0802fdd0a1cd880106b9d18003c02d4500002023c6c00280800abd05ba04801e0385e0002c,
  0x95da0005a080015103581c804c1365b404820807a1b00709081ea0813b6d0016ec801808114d3000114800c6e2404000808006410075348018080148d0013cc8052085ad000140f95980028275568010e09b3c4003c08005ab10148480560696b800721abf340178080006108001992b947d0020905ce4002403560c0084080085faae0c4803a112200000208023d500940c804008051f50008dc802608fd7e700001080160800aa900696c80781d4e7c012609b4c3f000018819e0858a35000084845c1f6b6c016e080013d044fb8808608061f10030f4804c11700c006e0801a8705fdf880120800fe9168f04801c080023b0936fc80981e2f9c007013f764001e08018c112dd708026082ad21000c7480280800ffd0058ec80440801d4b04e5d4803601ffc0003c0815451000ab88018bcf198002e08c4b40036080021d273330801a19400c0004080011b08ca9c8038,
  0x959ef5000018803c0800089080011b0832b10002080405d00934c80044e56dc003608005110fd60880240813c39000db0801408065a501b3088028088938006019fc68000e080d37b005ca4802e080009501fb0080ae554d3c00181e222c006c08072c70002948036c9b310005001cdf00040993ed0007e080063d024aec806208079ab0039b08030328610012a02615401a0080273500482c81843a707c0206080152904b4d8804608012c1052b0c803c0806e1700657c80260809b9f005e7880160802e250004ec8018080044f161cac8014080b62f001564820208011a5019e9080aa080941300ca0480fc080035500e2f480280800a5700cbac805c471f4c0016080085f158490804408015251b0fb880d2866e3c003a080006b08000e9cb9df100a808000b501f800800c01d088001e08052c70277a4800201f808006408000f1015060807e060abc00480ac0bc0104028064003401d9f40002,
  0x80075103ca9080840809395002ff8808408000b33a694080340801159000d6880140800eb1001b108028682260001808038d5020970800608836ab0000cc803218ea4002ac7988c8004002af780048779c5800080801a690062a8801c0800a9f1d3fd08030887c70002a0801d35023f6482a808006f70047a4823e9ed3f0019a0474bc005406f3940024080111500142c80220856a43000108801e3ca86c0024112fd40026081ade3000248804c0b7240000e0df8ec001c082d0c50000b480020830181000098800a4ae20c003c78e0ac002408007db5fda148060081b2ed000324805008fe7c100002c804c08018d718987c80a277d43800600809e8100394881820e5f84008a1b5980001e19112c001002f4fc00180410ac005c080f1550001fc87ce084bdd50000e0803a08006bb0196a480181472340044084634500023c803008130d90003348016,
  0x14b4fc00a0b2cd640008089799d00002c801c080007f098274801e083929b00016880020800dfd1740f4800a08008c30992108002080268f00ac048024080095f00229c80040812dd30002ac80306c56dc045e0800b8d179e4080f40808d37002ec884140801e25003db0806e18910c001e0801b41082fd8800615f91c000a0ca218001e2e6df400600800c5f90b58c8008909b0c0156084e5410001408016080075133e364800808004c104cb9480160a61e800020839cc100016c806c08023a7000b6c803a41ed58000e0802dc505870c807284330800d2629dd4017e4dcbc8021205a8d400480813a590000d4864243caf00004080f2ef000888800c08011c5001ef0803c0802897020aa8804e080312d00bbec802a36c018002a23c2a4002a0816055002100801208004e1192b64802a082ee0d0001f8802c08011fb004730800c08004cd006e7880820a54ec005c01f63c0006,
  0x800df30010008190080003d08000438bff2100840800cfb0107e8800808008710d4338804808001af08001f301c04904540804159029490809c08002830095e880502e6ee8004e0b76d400160819867000ab08018173c4000660327e4002608002a5056098800c9ce8700036080443f0041fc806408005574686848068081082f0002cc804609b400001a08023830066f48012080c3d1002768802e0801d630009fc808c89834c001608006f104c8d88084084dcf90003008062abf96400660800185080026500a33100a6b3a8c4005a07ad9000c00ba9f0008a64623c003e0805bd5000fa08034030c4800260807ed3003e44801c02c88c001802d90c01702e052c020208077f9002fa08284080891b000cc88406080390104f23c800608008cb3b7b4080140800a3949df08801252519400480b4d240042080474d000460800a08027c1003a5c8014080900d001d9c80540800925021bcc805e28d7c0001a,
  0x8162a300117084560a09d6b00000c801208008bf01296080b06a2040000c01af680016557994002a1111080014220b8000240fcaa8000a0e757c0026080a6ff00041880665ca904013e0800ab5002d7082e61fe834000e64d348003a2a1644004202ae70002097d830000a265b24000e0800a99044cc0803024cd60003c03fb48008408081bb0007a082ee080020b0779ec834208c900000a0801b4f0552b4800658ea2000080951b0002e3d00440006080a17500b508800801c618001c0803611000960802a094829d00000c80c00801f9d182b74806c080109d136bb4805a080002551a5c080a2080144d1f1afc80080800dff0010948076080004f04308080d40800ce50011d8803a080204709bc1c800e08075a1001688806c75e4d0004c0a33c8001a0800233080023905455d00a00817fcb0007d480260803d33007d188058104e380134,
  0x8004d50134d080080821c4f0001408004080b7470001c880247f5f3001680806ee9000d20818802ca7000607afe3000b408013571a4c88805e080017f080038b01ec9d006008009050029dc80180800d0300e01c802005cdac001c3bda14008c08038d70248b4818608093f70089208024081a0c5000c288084080013708002330bbd5100280e2680000c0820ac70002e8800249687c00040806d0f0033e4807e0805f990013208014080fabd0022288076880c44001a0587f802f8100004f075c4880489a60c8005406da70006c15c078009e01a91400520800265073728801a080150b000d2481f808081c70003a48100b2f97401da080b80f009d2081500800cb9263dc0802c0800c738fb7d880120cfe2c00122be3e0006627167c0034080463d01a454800c4f0bfc0036331f3800380800a93008b28801e08132b500253c805417e16c0010708bac00ce0dee1800f4,
  0x8001df0ed190807c0fbb38000c08004eb708d2080180f32d00042080e95f004a4c80480800cfb07a22c804805f6640012080016700a0f8803c0802597006a508002399e0c0090a7e5440036040be004f60800511003d5c806c080ec6f00128480c00d3074017013775c001608008dd002010808a58302c005c05d4cc004208001b1ca63c0802e0802add01e39c805a180000b4c50308024080008308001af0a0c090072084e8c500015c805608030cb000e3880a870c978000c0801ae304777080ae08039a700e4a4809c0800419003cdc801c06ff6c0228080010d08001fd1023cd00140804133000a3c807c080980b009324800e01e308000c080055d0cc880800a0807a590016448080081097f000bd4801e080024b00d6d08004054168007a0826939000284805e679a88005a029b5c00566e5d38033c028ee00364080035f08cc588008080a76b002a38801008001a30800259072979004a080614b001b648022,
  0x4e54800460818e4b0000b4803c0bb92c002a08b350d000060802a121bfc00300800c25290bd481200bd114043a080678500114880520800a6703164480380807db7003b74801e08001993c6658802a080010d01379c8048032ad4000a08031f7000750801401ce28005a080494500043c807801f64c001cae52bc001e08004692e9590801a1e9884002a082fb490000c880220800d210fab8480320373000088a3e21000488f99a00122020384003c0800e59045a04801608008f9007a8880180a31b8007e39525c003c08002810959c4801e0808acb010d28802c031540005208000a701ea148008080b61b0015dc8016080049d17a2a08072080088300daf48050a60244041e8080200158ad489001d4042b08001e080187100e1648102441c88008e2defc40044992edc002eccb8c800386ec5a80004061e300050,
  0x80906d00381c812827edc401c80802ccb0010ac81b4080e8e100021c8120082bf150007748042080015100d8c080420800b9b0035ac802c08018c106c5ec8082081afdd000360803608001330529bc837e792078000c035be000321658240006215750001c9aba68000e9aae640052080052f00f1f8800608001af080034702cc050026dab9a0000c033518009004eed800420804333002bac80300810a8300142c80100f89f4008c042a24005a044e8800300d4c4800429e849c0010080064d290ae4812805959c008eb877d803800800da300d808803683ef9c000c23ad24001e0841e3700005880107da52800020997fc00a0b52a4400125973600098080337301a0f08060080022d2d93508022626dfc00920825bd300053880be086589d00008482c60d8c80002e081fe530000e480381027dc000a08001250562208014,
  0x9e19c003e82b8c8001e08004cd8cd13c807091065c006e068de0001208080cb000854800c01c834007208002ab619e80800a0cfe1c00c808036d10071ec80de080008b019fa082640801ad509df488048087cedf000098801c080701f0024f0801a08017f5000d1c809a089b38000808518690000c8803603ed34002e1bc6f00018086af0d00006080180800a810093f0801e0800641080075700318d005a080009501980081c4080105100273883960803c6501522c821c02bbbc00160839edd0007088066080061700321c8020020b2400760800aab002eb08006080432701680c803c24581400320803b7b0029488064080690d00024080489fbaf0002a08455f5000054802008068ef000fec804008027ef04848c80240fea84004a080001f08001371a1d41000408001df0111a8807e055944004a59eb98002a08086a7003ff480c608001eb0325b8802a08014e30042148028d417bc000601b9180066,
  0x803f59039ca08060828ee000c4a1e45801b20800a6f7858b4802e08000bf080013d012d39003815a83800040809e530004e0804408097b7000688801c0801b231492e0807a080114700290c802408001a300bddc8276080d157000f08805249686c005c0392e4001c25989c005c0808b0900070480c001b66400401ffc740018098124006c0ef40c02d8080303701f79c80360808a35012718800a134094000608012b901c668805408388af0000c080f2080676f00089c80b221ade8001ec24a8c003001bbac00e03e4e84003cb8e3ec00dc100006b9c76148038080eedf0042f480040683dc00260800269007e0880be6b0fac02460850f5d00006080600800e211202a0805a96a6a40026084860002a12b18c000c84877c006c081165d00175c801608000a308001b7024ab1000c0a630800a80804ffd000948805a080260f00069c83000c419401e0,
  0x6bd29c001c08002c50c581481d60801a1109e458800c07c25000b408003fb0118e8802a0803f3701bcdc802e080004908002510a5d990066aaf6c400a80802c3900e5ec808408037a90033248150c4a99400f00801d21160e24804808016a91ee934805c0802d61005374800c080095f1264648072032d500034bb681800fe6905fc013c1ae71c0026035bb800960751cc02140803e770007bc812c198ad40026155390009c08000e308001df0180e9001c08008a5ca6bc0802608049ab0314fc80540ac3e400409fc8ac00c00c44dc00800802b69053dac815039241c00ee5cdbd0001401c288001698610c006805cb4c00043fc48c00e6081e1ed001118803008000e5111e0880040800125080045d01da31000e080bfcf00061c802808038ff00381c832a0802209001cb0809c08009d902b998817a0800071080016f0a2a5d006208012373a9e408076080059f00312c805c080903100060480de,
  0x80ac450020cc8028122484003608021c703b98880660573b400aa04c29800a808020ef01f49884e6081ffe100158c803a080064d002c88801e080049d00f5dc8044084004004010788c00480815c130007148072742bf0003c7112e8008c0a2e2000240800dfd00216880121beb7c008e849078002c535c40000c025be800340800017080001d2283c10204141678018c0802975002fa08026020af40048080722f0029e48042d1434000ca28c734024208004692e75488004309060009c0803f8b0280c8800e080078d05d1dc80a8084508f00004480100802c9300510c800c0802d890019148078c737c4003c4f806c00081bc904012c0a39b400ba33290004a403ae88004c080006108001613d4ca1002408001c100a638804eb2f1ac001a9656480048c14788000402cc1000180801bef001140805c05fe8800de,
  0x45e300022081019f00035480020e8dc80018c587c8007603f6b4003e08236710006b0808a0804109053d948238096dd400c2080735b005d28800408009710be0e0801a0801e0106b66c803a081165900010880665e91ac000e0800581038170806a0800ae70036fc80503e6b940030080299b001cdc800611fc90001628f08c006c0462fc004a0aef98001c4d8e600050080152b0602c0805e084444004a360a90015a0c254401dc0801d2301304c822e08023ad00b54880220458dc002608002ab00eee8829e0f10a4028a080201d01d8a880040800bcf81bf40800e462934001642c408002a080a1ad000594802a080038b00d0b0803c0800065940698800619baa4003e5f38f0004e0c4f54005a0807b71012700801608001f3039eac80020805245000f70804c08003a9ac861880b6c517f400e208000ef013cc8800c080030100ba90800e,
  0x5f05a0005a043abc00b21746180048080130d002508809608012af01046480a804b78c007e0811800038088e079000050805a08001390861dc80163f3c9000020897a401fe08021850020f08004024948003c0800aed00b3d0800e08018a7023134803a0817995001fe0806608000650818ac8146cd512805e02c36b80038080422f01f648802a34cb14000458d10c00129339a8000207e22c0022087f5c50000308018082c9330002a080200800071080080f02f7a1002299432c001e08004e102c82080ba08003f101545c8012082197d0007c8805017d6b80052b343e4000e0801c2d024458809c080188f14e450801208042290011b4805208039fb00040880780800c413ea1c881340800eed05e370802401af380016080443f001f2c808c08003010dd5048144070d0c001208091c900fc288100080244301b61882be03c47401ec08070f90023c4800628aef80074,
  0x8147910000e4807405f21c0096080049314caf880180802ce1011a88807203c184000a0809aeb00018080d2140c7c02beb996a0000c06f528002608003710442b48078080f599000dac80c002fa2c00660672400186027d7c02c2074310013aa14764000a113778002408001c903d8608020337c60001008001d350b500803e085bb370001048040080267b02dcfc80082f7c4400422077f0000408ca48000630759c000e08051a30041c0801208006d93c7ea4808e45c000006042b4c00150081ec07000ea080a808007ed074fd08246097500300000c80e00800ac19a5c4c80cc026b6c04540800edb00189c802c082b44100039480360c6a000048080025700767080340805261003108802a4560540044b0e1b4003a08000a30969d880020802605007604801e351508002810bca8000621e7cc00200801b370f8c14801e,
  0x808eb10053a0803850c23000061000013a4bdd4807208005a759444080d601982400060896e410000188096027bc4002c085878300013482140800c0b01674c81020b44f800060802ccf00c2f4803808000e902568480362fe8d000123f7f6c002a0800c7300e818800408006413d5390800608003130142ec80143bf1bc007e080e2d30044c0818a0806efb0041c484520800f5901fe28804814bc28000c08000f12321e08024496858001615495c00261a8ba00016092c72d00000c8006080033d005a18800209281fb000014800a4164f0000e0800cf7098b54803602b738018008006fd007e58803a0801f6701fa7c8120080127d26e79483cc8a15240012030c1800cc08008bd0612c0801a08089cf0001ac80720808fe10020d8804808012bf068368801803c418001608ac6f900003c804e08005cb016f20801409b8b570000088016084605d0000b4805c22451c0012080021d036970809a,
  0x80017508001cd061135002608039af000830801608008e9001f2c8026085da800060c516990000048108081665500016c804837b16c00b408038e300e98480040808c3900042c830201f7f8023a3d914400d2476960006c085ca190001d880100f3cd8004a17ae3c00e220dcf0006e0801aa70440248010131cdc001a1f45a00004080006ba0afe8800e0806e17012bb48034080004f080009d3566650098019cac015a09054cf00003080a47f8a88011e0805a9500552c80200819729000d348052027d38002a080adf90002f4801e09109dd0000188018046158001408010c92499a0805208ccb5300003c800e08000ef0ec1208010080026906a680804e0800a6100384c81ce6321a802d21d741c00167e106800180eaca80020b670380004080368f01830080141e1268003c08292210000e080220801fb501c11c8006a998f0000e053374018c080326f0010dc805e,
  0x80531d00044c801c08026d50ee44c80180801d4115a494839013e90c02cc2e7b4c00ae0800e9b0011d88010080b01b00241880300802e7f00508881ce080006506a4dc803e081c2dd0000b08024a48c580042080094d00916c803a11a390000808ba95b0000a0805a71654c0016080563300af8080b008077b3003fa0806608eb277000064800a08007130ecf40801808013eb019710801a2376ac000c0302ec00525e24e00008168c50000c0801669001e58806a0829a370000b4803229e3c0002a7fa894006a086415f0000d8811a080124100c33c80200cac339000004801c08002c50dec2480d4081d4d1000fac83940800265063e1c83ba0800b151c7508815602d27c006c080ba070038dc80020804177006be0801808011a70a14d0803c080575f0002c880285e26780020082f879000938803408001b712fa8080380a0c201000010802e080faab00180c815c08037c903b25c8008357424000c097d3c001c,
  0x80c55100015c8054020c64010a08007d3006ad0815a080037702c9ac80186b667c0026a617a0000c080067901c9b8801c0a91d0001a56ca64027a08013f30011e882e20800089096a8c8008080024b00d90c80180802149002f3c803408067e500153c801a0826b85000c08805e0821a090000cc802608042c5001e4080121c224400a0080510700272480720804b3b00c7f88026081c5130001348138a54cfc016c080524302495480c0049b9c00ae0800101043068803812f1d8005a0800509004c7c801e080100f1789788048444b0800423b07bc003608007e1001f78804608002e301ab2c818e43c600016008000b30bf1c081b0080079f00252080b0080028703f980804808021dd00c3d0802e0e877c00180958d4001e2519e800920800f4d65b0c4800628a21800a60800cfb01cc8c8008080118302107480601cd47c011808012290135fc801a080aa5700b248805408005d10a1cb08006,
  0x993e4700000c80020ba40000640800599103308806601cd4c0014080ab01003b1480427c15c00022037ddc00de08005fb00f84080e408032b700064881aa08001a300872483f2708340032e08010870a4a6c802a08052c9017550803208000ef171fac801e1f5a70001e0800337007bec8060080ea6d000514802203555000380885883000140800c080108500803880167eb1540024836094004e02f868003660bfac007aaae19800301a12180094082ccb700087080180802405035880806e8fa974001005436c000208003d7009f80807608000b5224d54801e086718002c01ff0000c481c6a8004412541000160800329006e64801408009f7007454834005942401a00c03bc00961158d00232068a24004e080027701845080200801ddb001090802a17af44004c0ac3e9100000c8002080065527e480800c01ead8008e,
  0x46508003602882c02a613c4f000340800a5772b538806209d0e4005a72079000361fda7c00b408006236211f4806a080da090071e8807208042dd00c57c811cd6f00401a408037d502446c80402fb44c00140c3fc400580800e7100b8ec801208002090697c88038064718003c080076d0e3aa0801030d680000c08004a30ec208801203797400a80807a9f000aa480de0801e2f11e51880a408001c13bc470808202f93400180807cdb002f7c802aad22a80030040ff80050d29098011e57c8ac0032036dd8001808615e3000068800a05def4008408006b902c22c81da084fea30000d8825e081ab81001554819a080061100af2880f00801639046f788016080229f054d7480d81a9664001408082f900ed2c801e0800ef9003218804654ac44003803c3ec004606ae30004402bcd80010651c7801a02404d80022,
  0x15c2200048060d10018a06beec02600fb5c401aa10b8180006080049dc2ac74806a080076db3b578804408028db001780801808016090044f08012043274003a0800f7f001788802c04972000100800b89007d4080902f4660000c08000a301642880065edb5c001208001a300d938800e03886c0006080035501fb7080cc742fa80012042a04008e38a1980038d6d93800a602d0cc04c208000a701d058844a081e05b0000b4810e08000df0ff5288002084388f0003f480120800de70625c0801208073df00353c8046080013706549080325107640024080006537e64480221f76a0005c04d5a8000c092390002e6041dc000c089ef7700003c802c7bef2c001811404c00041beae40044081ba39000b2c80120805e9f00076080040803775000b58803eb435ec002408009e32aefcc8022413c1003300801f910266108044,
  0x80b6b300036c80320851900010078f30000e01b4fc006a08002a199b760802008068b10092e0805e0803c0d01fcec806053091c00ae0801093003648800806e4f80046080280d007d7c800c0fd7c4001e03ba7800c60889f4100005480620801aa7001928803a0bbf7400d4082aa6f000064808e080820700051080300821505001590815e08a514b0000dc803c0801ec1157a0c809a0f9198009e0801393001ae480a64c67400126097f87900000c81c2109a7000140800d7905a5188006080b939001db4800c08201790000dc8016080565d001398833c02c100002008028d900b5c081600e7c0000e00803f670005c0800a08002ab00c5dc802a0804d050172c8807a08131ed002dac80160801c2d0031f88056080183720303c80a008002096910a4803208000fb012778800c080281f07f910801635ca54001405541400540823bd5000a4c801e18ac280004080085300ad108014092d680024,
  0x14ef480168138998022c080c457001d40802002b700004008005bf0d3f8080427349ac00121fec48001a07e6a4002e0800e350614b8801809c1293000018810a080113900673480540800abd0077bc801208004d5991d7880280800551011598806c0801fa50f4290807808000f1031ce0811a0702e4001a5dc6f80016080009d05562c805408006f100572480f61f79580014080082902233080b408042e300039880041613a0017c09168801e60803d0d00dd2c8064083eeff0001a4809608006bb0029b8821c08000df01c2f080181b9fc0001a064ec4003c09a04c001c08001cf03f744801e4f7be000aa1b37cc002e08004c1033930807428a93800040872e03000180800808052eb00365080480801b73033ca080d00800ad902ebc0801408005e732436880420ce65c00340803e1d042dec817c1bd06403d8082cba300065c81f21a866000120819f9700008c8034,
  0x2cf0d0002408030950645a880242529000074080188f018088800a785fdc00360802cb3053448805a03bf7c002c080ba530003bc8018080562f011434803aa74018000c1bcb70003808016131612608070020580014c05aea801c801ff48041a0800517080077900333500782bd014002e4331e800080b6e48002803598800d408010a5002b308022102144000e94c9d000940800c31009858804808089fb003a688006082827d0001d4802a0801d99004998800842a808005405702001b008016450478c0803c08058c100036880183c40e8001607fcec004e0800de511b170800c0802b4f0041288030080003b1749a880321481440064288edc0036080010d080940804e08001e7008f34800c13656c000c080152b00eafc80aa080738100412083e208000d30800115163a7d00320ce0f8004008006110100c880301868e8003e080025100ee64805a,
  0x97be04005401a7b4000e080021d00d37880a622c5fc001e0874047000030806208001c1013bd482ec1c2fb4014c03f25402b808325a900023c81d2081a94d000df8800601bd14004e0809f6d0004208054080051b060738804e172e240002087778008e0837def0004d480384c3c7c009a080007103ba48800875c6b8007009e8a83000018803808008e104a768800c30c92000160801807001314802c82bf1c00400800679008e148026025a30001c0803ba7002ad88042080045d13da9c80080a90f4002ecdedc80006082fa37000684800e08010c10050c080d8d600f000dc0804d1b0066d8801a080018d013664817201a7c002f0d594a0018c08008c302f9f8800c0fbb30002204785c0038080037300805c805208037d503f1c880d80800b1100da5882fc1c5bf0002a246cd4007608002510245d0802012c6d0005e0e4bf40072,
  0x80161b0665a880ea0802b270005d4814a080002f0aad40811808058a302fbb0800602d21c000208000350f0400817a08088d300044c801c0a884c001e08022e1006768800c080064d2eab80804e755604001437d924000a7dcec8003c14a9f0000608039dd0466bc805608003d1057c38801ec6af34000a0801a51025968804e0800427006ef4803208004a3005218820a0801c7300088483660802a55015bf880300a0778700000880ca080336700dee4800c0801f7b002afc80120801ee3001c98801e080026501dcf4806208015f7009ed88004080018d080037700dad1000603a1340042080012501908080300803cbf000de0808a0884a3700003c800e08002ab080042700adf10028085fa6d0002a08012022974009c08019b1005cac800c08018d91d22fc8072085ed8003608004936807fc8042080227f000f18802c08008bdad9f0080fa08351070000fc807a0808bf7009b7880180800b57001c588028024bb8002494f4d0004a080463d0003748010,
  0x403c8c000e06085002da082298b00015c803608c1fa3000030808008ae4a3000050802808004ff43170080260804679009eec805e0288d8003c08004d50184808012080b8f70003fc807a081edeb000f88800c08001f3032db08198b106e003309b57c000fc0800049337778807c0801231015510808a0800167146b5c803e09a6c000280800773808f5080360456cc004254a50000082fc9b0000a109a9400020ac8b8001c1c1d60001a6038d40034092e42f00003c804808002a500dcd4803c02886c002a08000bf080015d20c989002408402970001e0804808001a327df5080c64b0ec400f0054bdc002609b30800040800455004e30806c080008331cba88044020150002a1ab42c00400cf56402c4080011b3d9ca481aa08008e10b0700809808076690014f080940800239043c0880b0056be8002415770000540806d250002d8803c082a7fd000160809c,
  0x7a5bc03de02aaf801200804efb00073880fc08002f900834082e20800067080017f041f7d003e080080f17570080280447f00012b114640006080dc6f0001808008189c10004601c464003808012cd000e2c800c080bf8900026c800c08051e30004b480420801a9305e7c08018927790002408007570039888072081d9ab0002d4800a08053db0010b0800c08008f500b3b880ce1702dc029e08009251be5e0849e125c04003208009e30043c08042080029329f4bc803608012730087b08024080410900038880b42e5ee000220bb08c0048080112d0061ec80e084347c00820800043080006d047d490054080205102a42080020801c4f003eec8024080283d00bc0c80820801247045330801802a9600014081d8e70000e8802408005c903c19080520801d3518a1f480660800905001f8080146f1768031e080009509bf2481f20822543000118801e080014b00c094800c0817aef000134801c080cf5f00675c80186bae340078,
  0x8100f1002e4c812c0802bcd00079c809a08003351e6ca8841608009350688848024082800d00016c81d40800b03001bd4800a0803ca700562880120ad4e40012172fe000323a8c14007c08319c00600805ba300063c804a080051b004850800609712c01d2080001f080025f0c7d41004a08002bd00823480720854f5500012880a628e9b4003e080112d32b400801608028970b567480440800ac1001b1c801e0b09f0001608002ef080035f01e3e5004868cf1c004a09464000f008047a502ae20849c083091d00079881260800d013ee0448002249d7800100800259005f28806e9be3e4001e0800df30015e0800c049df8001c0e0f10000272c904000c0801b2f001ea480460800089080040707fbd9004e0b2f7400121f4c5800c60832e070000cc801a1b4e8800820800101080046301b805001a0811135000190803608003a90176fc8012100003b0d9460801c08022f70a9308811609b914009c080085d00ac7c8088,
  0x8ba5d5000028800cc637f00030080030102e3108012081a0fb000bb4800c08008e900f60480580abda0700000c821626f8380276954d74000213db280006080022305431c8030b97a2400340666fc002c88388c006c0802b69000eb4803a080051132a0f080260800f2502a554807221a780003a0806f9d01d04c822e044a3001fa091edbd00001c8060080009d06d9fc8058070e3c000e080005318b830800c08009a97cd4888028080051b02a9a88012834e7c002008018df001a0c80540487f40084081fea9000d8480fa0800ec308bec081a64e95b4004e0800137505258800a080018d00d1c480440800199043ce4808e0803457020b2081b03147c000620be58c002a08003d17cb038820804af28000c080013d08001cd026b81003608007cd6a19ac801a0800071080025104f521001e080061700c68c80221b9660005408004c100bb98804e080008901f7348008080264b05108c804608001af07cf80806e,
  0x8015c106d50080080856b63000230800a0801279004d9480180806917013854803208387b50002d8801c0873c0700015080140821b57000608805a11663c00160808231007c68809008001510142c88084080011909e8e080360801d410ac14c8092058cf000f407804802cc01f090003c55499800280d81f80026062d14001008032290006e480ae080038f032940802008002c5049700805e2cee8401a4080004704bc0c80320826df7000a4880c40800335011a308068080892300fec0804010000890246c080200805bfd004880800c08021af000698803a0880a0500003c80140800ed500733c804608001c99ad94082a208338d100014c804c08000a308000c709f54d001412c154000a0806367000708802a08002770107c4803808028d5000634804c13488c009c080093504ea5c803e0805047011588804e0823bab000a64802a083e2f90002d885140800aa90138008030080006103c960815c0800d7900505880022c293c0016048ee80008,
  0x8020b1020e38803264654c03e80806023006da4801a0814347000380803a03c7ec00600830bc5000054800c0815601002544802a08001e74e43e0803ec0f02c00102d0dd4000c2cda5c0060077a6c002008360d900053c80160516000012080690d0002948078024a2c001e0802467003b108054122d78007450d7a0002a0c1a23900000480280819b0b00147c80c809135400b208e5a803020800815002a44801208018fd0039208070080796700078080843c0b28006e08adbff00004c80ca09ef6d7000018803c08003cb82f0b0800608004270076d4802a042ff0000208964fd00001c80e20800175a2f468814c0801db706ba1080d0084f4cb0002d0825a0264a4001008002410076ec80200847ef9000154803a0802f7d0209e8803207a76400cc0854d8d0000ac808a08004691632f880fc08022e100086081140802af1011de8839008029bf0025a880162a96fc0012080003d0537788084,
  0x80a27d0003b0801e08004d500ff1c802e0800751007b48807808006531959d880e4080127300150080422084f4000e08002590a2aa0818a08003972b950c804808013ed0dfc2c800604cef000260be78c0046081fa330006d882e808004bd08cdd8847c080676f002ad08108080071f0043008028080037303a7d0801e08002dd012024800e621a28000c08009230ae7408018639350002ebe3aac000c055824002008060df0070f48064080352d000a5c800825d56c001c02df3c0020db2a1c000a0800f0b1183c880840800ad90036908024cbc4d8011c7e75d000ea08013df15226c826e0dd040000c0aeac8006e12aaec003a5e576800960809b5100030c81b208013eb015688805408034f1029b6080240801549034c7880042c4f9000860345dc0114020114016e080862100f940800a01e87c008a0846e730003a8801e0801fbb099c54804e080033b6dbb40806c,
  0x5343000a4d6f19800180bcc18002a058354000a0802a83009c90804808003f100edc08006080020b00c27c816203f150000c080010d02f1d8800608137e100030c80080cdfc40060067c24002e08007b502ec20803e08003d104078c80120826819000280800408024af05083880440800a63d556508006027a8400e808054f7018aec803e0a8d551000008804c08003f5005d00800608006c50ddebc80260199a80016043554005097c4d400b87bd5e404b28711f800a208001330275b481b6080006110f748810e1783c4004e0800869041a208004080058f03e958802a3c1a4c001e0800a3d01276880300199c80042080026502e3bc8024080024b0071dc80ea080b69b0003d8804a08000710e9194801e08005b3002a28801c0fa50000180850500008057c40004c0800097068bf8804820f418000c080e72f000180803c08009434e2b388002080262701ae6c805a,
  0x8009a30117d880200801505000f98800aa3f44c002408009fd0061ec8086597c500034080326f01e79880140800fb300806080d2080a4f30036ac805e33b100007202847c00c011481c00140f04040012755230001c08007e10342d8807838d3a800860a81f4006a085c2a9000078844c0800821cfa67083000802333099b9080a60304a4002c0800f310727848006d94b00003008158930004a080d808037f7002e10804608210b300081c805408001330380ac801a0801a2103b91880d8080011515b6c88028080014b026d48802c080159b005030800a08000e90bca3c800cb23824001e0803745065bf8800c0801b230117908006047c4c00c00aa76c000c08001c9038d3c8014040d3c00662b0588002e05a21c00f20800a130974188084083f4930000d08046a74a740006080125f0074b8801e364f5c02060800ec307d95080340804b43002aa8808c0259900460,
  0x8000d307d094802a08001d30a911080903908d000e608002ef004dcc8010d42aac00920801ec50019a08298080074552c9b0803008000e9018cf0807a08013ff00433480301afd940042080044525094881c6080094d02b80c806c1f8eac0062080007f080013734501100242aa298004e171ebc00a208001b1194b888178080055733817882a008000bf604ba880140809fdf004f7080102a24f0000208004a3009b14800c088b4810000f4800a1a844000382aca90002e6e949c007208238fd000090803808005ab024ee080be08ec95100005481020803b23000ea0801a08003370f8b6c80060800b150ea160803008000df0800265068a81004e08001e7ce890c8034080a3e700a56c81c402d9bc02800800757114dbc80081d2424004c01c974005008013f328ebcc81920dd51800580800233a0a2c8802436285000ae05d024007a0800d811f2ac0801e43c484005208026cb00de6080c808001b7054590801c,
  0x800fe916e93c809803571c001e080008908000e5041f0901480819df300016880860810a330017148022074958005c073cd00142080103d00843c80e4080cb870007bc80a4080045500667c803002ba1400060805045025630802208000a71d0d3c80060e1a80000e024224006608019db10a0a8801c0d66e0000c0800577025ea880083b4508005a080812f0068d48028083034d00009c80a20d29900302094a8c01d40805c09021fbc801c080010d08002e3015c0d0126080b11900114080546ea588001808006fd0067f88042080003d08000ef126685000e08156f1000f68807e099fec00960870897000020809008005a700580080240a1c380010499938005408003df0104108098036ec0017415cd78004804ed780108153d48006a080254300168c805401bb1c0006080068500687080f602aef4001208001df08004ff017461003c0922baf00001882ea02ac7c0024b9c4a40034,
  0x8003590319b48054080a34900b07480369b91b0001e03f2fc001e0801c19014698801c12f84000021fd0a40250080161b0088ec8300cc8eec004e03ed00001e0800c3103672c8062080096b188e00802e08016d9000a44800e080035b7b91d8801808007bb018368801e8d1b8c03b49c1c24015c455b7c0070080095f4d871c804e0643800006080a39700054c80300800be90081b48002057a90005e09d7ac00740a3f54005a0645b801aa0804a39001c84815401feb400260929511000010805e08028d900d11c804408000ad3171bc800a08345f700025880c208006a34a9554802208004eb00c33082700811d670003308002735eb4000a2e0008002c081abcf000800809c08002a1017d8882580812b2300341882520805003006fc4800408071150008dc80120582780068080010d080021d00dbb9006c08761b700002080d213246c0034080502900ac2c80180959f4900000c8048,
  0x3015c000608777790000f08030080132702f3708006053d3c00629c8120001201976c0030080f4c30042ac80b40b92a37000004802410cb04000408003ad13c29c800c02fe2c0012080020919cf38805a0819d870000cc800e0f0ef8026e08006113318e484980801307016a1c803208000ef8e62c8800a080263b0024cc8020586f7c002e0acb78001403a210005e0800233009d5c8002022810001886bba0002832b650004808003b303e5808068128b90003008267e500013080300392b000546720f8007c10125001b0080269b000690801204cd9400e00801d630c55ac80e8039dec007426aaac003c0ac1d4003c02524c0004080009d15915c823a532218010a080cd9700175c812a08000c7080018503d0810056080079f21593c8004084f59b00006c80740804c4b0032cc802403b86c003a0fa87800240800ceb087ae0806e,
  0x80010f01bf7880780800b6500310880120ac6f1700000c801a08aef0002a05cddc001208006ad052838800c0505000028022dd000541182d80042080017543056c805a08020e313ffb080d20801777004c2c8002155fd800240824a510005e080540ed4a800660785a4006c049ed40366023ab8035408000c53ec5a0805a080dc850021c48108081316f0004cc80d6141ed000240800d21020da88020080885100be28804009e2aa100001880083d67c8002e080009d080078b0196750084080446f00e394804e08046df01cfc8800609294c00120813d51000138802a0800fbb0d8c54800e03ff28002256d83400141e064c004624a80000b008003e50e26a0857c0804243006128806008023090341a880720807bb30127e48034058c440006781d100030080db91001e9080140348b8002434b94000ee084153d00006c820002e7bc004002b71c0024,
  0x8009eb3ac14881140801981159e60809a080550d000ad480ae31f950000608003fd00bae480120802c3900a0e080ba6bd93c00ae026b5000b00805347005dd0849c0800a9900937880ae08035bf021cfc800c580e84003808001c1146b948018080c30700040480a8080637f00a84c803a045060000203d68400340802659000a5c804a0cb620004c0803e65019e48804a08004c10120ec81c8080df4b00246480301014bc00120800be1030f20807008000a708000ef92e5c100060cdcec00240803b8100708c800e0800d7900e3f0802209bb9f500000c80440820e4b0000dc8028cea75c009004212c009208000c141c17080160802c7704b60c8030083b60900003c800c3125dc00c80801381000c5c808e08014b734da6080b40800b23611388844a08010b14715dc807a08002a503a01080040800595096738801429da00002a080016f080033d04bc1d0052080028d0ef6e88030080001708002770a0de900c80800a21017e58817e0bb1c400a2,
  0x16e66000ba4f20fc002c08006f70ba86c80be285fd8044a0290f4000c047d0c0080080078b882a0c803040b55c00460840a530003008068038830001008000c7319410805a080232f0084848056080170f006f10805408002dd03afb8800c0800925003d90809008003d1014f908004168be80048080a5c500133880da0800683003c4480840800b8900265c82f8083250100012c800e0800d21009e5080100800293ac3b90800e0a1e340058080fa0d00314481700800f3110f2ac836a25d07000620237dc001208000ad08005ad028d49003a04d9640002a32d700180089290001eced454007c7bec640002080444b000e38801c080003b081f0080140803d7501b60880a005626800360803091000f0c801e08046a901d43080020811ba9000284805e083fd1f000090801408004eb0043e8804008002e306643880060a794c007e0801df506198080360800755d81cd4801e080006d2714288128,
  0x8012fd0d1d7881525e153c059847f04c00060802c17001878801a0803aeb001cc4800a0511200030152880001a0800aed00721480220b203800121cbb64006821fe74000a308100001422d1f8005409c42ff0000108010912ab0004208007b50b0f04801801e8f4000e08004cd1e874080de0804c730395e4812c03988c0198082a1970004f4800a11fce80006080063d0056ac800e0f01c000243aff28004c0da16002c008049970042a083600f0020002e0ceb140008081a0b90000948016061ab800062af2c4004e5bd5e0006008000b3080015d454da1008039ef6000be0810ab9000aa480f238aec0003acc828c0030043b0c0026080015108003470526a100040802653054d98802a21a19400420fb040009608032cf00666c809e1b8858001e080496900031c800c081583500060480040800ab5033ad4804e,
  0x80227f028d8482ac1e7f040090089090b00003480a2080021d03a480803a137c4c004808001070800241016405004808000670307bc800c01c5cc002c73114c00460802291001230803208039a1073acc80e20815c31000648800608002ab2ed7cc80320801b31164338835e080d535007a4c8012080238f0083b880a80800107080019901aaa9012808004b1005ff88024080204d0293b0802a1306fc00120800cf10316288034180000b080004f14c91100200800dfd3545b080400803e41048630802a05a30c000e1f6180006a080050b07c2548396080a8970004808192080085f767f6480200ba74eb00000480060e327000221273a400803d20ac00ac0801c7314dbf4803c08001990315cc802a08007eb009258801214280c003e081e33b000c98803c0801d71003a308018044e60006408b76cb00001881620800f290374ac81fa1ea160004223533c001c08448c300024c80380801369008014802e080095982add880620800d8554bfe48046,
  0x8007db0a00b4836610f900001608042970047ac800808003d711c7a480541b7fb401620d6418010808038c50004b880100800edb034038800e080ac61000fc48064080b0870011c480060cf1c8001e6f76bc000608003a100aa1080260801f97119b64800a080178d0014708066080065b07f074808601d3d80016080011507ce0c8018080144500e55c8012080108500cb58801e6f161400500d544c002e08002c50fba00805408066f5006528802a080cabb002e74804208026d50bfb80803608019ab00098480620bd770004c0800d3d02d5e8807e080183b000d1482060800f0b024530825008005ab1764908024080087100a3988008054bf8001e0800a7b8a13b4800a080092b05b218803c2874f0001a27cefc001e04b08000220837ca500027c801808000fb080020901214500482de51400181e8b8c00687ad0ac00280800bdd0aacdc801e022590003c08005cb26a0a8800608148a90001148098,
  0x615fc005095bc9c035e0885e8900007880626a7d8c00840bd95c001e08002dd8534f082824f8fac022e035a7000189963e000060d703c00160805f650247388042080d17d005dcc802c321f5c00a896526c008a0802ab90009288016384564001208809750000a8802a080028d09abb480c61570080024086efcb0001b08068081c58b0013a0801608043cf0134ac8012080f137002b508060071010003c0ea5b800d227968402d608013c301ef7882940800a854c0fe081b2080d1e300064c8010080a28b0061448008cd6eec0060287aec001e099068d00001080280e4f00006c084f0db00004880202a22d80024080023b19a5a080960800199012494800a080010d0104a0801208023a701acdc801497f18c0070080024b029b4480300802c4100e3c4803e080abaf0002a880520800d8b00216c80de030d98002695567c011a0824ab5000d2882d6,
  0x80ebab002878802808012cd0628688002ad7074002808034370004d481500813987000264801e0801597015dc8803c08001b7023f7080420800133080016102706d00a4376de4003c58601c00e208deda900001880080b04807000008802e08090c5008a24803e033b80001c08009fd25c818808cce5b700016080015b080056500cd1500500610e401ce02c9f8015a080b80f0008948060081bb9500066c800608003010073c8804a0a99b4007687cd3800140804ec10171e080ee0805671003da4801208035dd007020807e0a75e1f00000c800e08012310c387880b4077620020443116800045d081002b2080c91f003684800e0801ecb056f5080280264c00024080098f03cf48801a49b37c0024035f0c006c036aac003c0905f4100004c801808017f31221c48082080166f008a1880780800c0b00988880387cd2b80004cac77000560fbe6c0016080010f036ee88008080032b0edc58800a,
  0x1a1dec000608003710494d080020f7b8c001c08039af0044ac801475187c001c0804b4900144c801e080001d080002b8230f9004808035c3042888806c08908b900009080d20804c210101f4800c09d29c0014062d7c000a046ed8003008005290548b880380b5c1800220800989005bbc8020080052f8229a480960811e3d000938800a080089f011364800808026d5002c84808805811c00961aa3a8036e0eaa7c0012080933b000cf880a211186c001c0831a9b0004ec8338c72254009c080052900931c81da14edc0006a205b0c0078080ecbf0001a480180800f0d0083648006080692f0092408008080041b2a4ab080224a1d74005669b3c0004c92785800680807759003da880400800761025938801e083ba40012023a7800360800e71001d3480183c0fe400aa08319c700083882a408012c11a9c40803208168970000ac802208053ab008d48807e01fd04001a,
  0x800a9319746c80061386c000860803e7700322c8012319550003a08005bf037f14800208000c16e7ec8801c080095f009060800e080028101c24c807e080565d00408880483f28180012082f9cf0001f4804e095f08002e079b24006c080014b04a37c807e08002ef1c321884460a54340382080019908005e700bdd9004e16217400ae01f140010a0800bfb07351c800c080bcab0019dc801c08075eb0091d480240811a79001df4800e08002cf09a208806a0800347008cf48032081714f0002c0801e09c3e3d00001c8006cbbd08003c080152900cf80803a12b07c000208004b1188dc8803c34ab7000460800755022a4c801808004e10036cc805a65b4a00012085d640020b906ec0060099e440046782a30003205675c00047d2df4000e0809161002de88156080085308008f50020bd02343477bc03fc08032c9002174810212549800589e68f8000c0902cb3000030802a,
  0x800e35412cf880420f78b4000202d4a0001e01b074002a2d85f0014e0d6194002407860c00546966cc009c080001f08003f11d4fe500620800b4700e428801c08054130013b0814009ea7000f4201eb8001401ab40000aab4fbc000e19b110006608000df00fd84809608003c7557eb8802a02a1f4017408016e10135dc802204186800140800097080029501bfb100160ea5c400b4256d7c018e144d400196080019108001bb06bd850042d35f9001b003b670002a1bf30c019408d67cb00003480360884367000038803a93a404006208f3f35000010800a5e0e54000e24fce0001c088cdf1000078802c08c860b00007080b80802ee70502e082c6065aec009a08646000085429f0003660bf54004e087710b0000f8803a0805ed9003cb480140805297003b248142080115910b168803e0801ae30b29848118186b940078,
  0x80188f00e3a0819e080122b3c953482fc0e519c029e05877000a2083d2850002dc802c0803833052a7480340803533000ce4800801b1dc008e08077f3003840801857cff0008008040f70007f0802408006fb0489f88024072200007808753000f008004630f3f10804ed09d0c002e0826fdb000738800655dc7c00080803fdd000914811e082d9f7000120803e258adc00160800565080a1880140c1c1000063c70cc02045bf0340240093886b00001480400800e1727b5d480121479d8008a080009708001190866dd003c080031d0510cc80500806b23007d3c82766c8540018a080156b2aa8e48036080042707284080180803bd7069ed0802a01f764003208388450000b880cc0a1740002208054eb01b084809208de3800ac1ffe00007a4b8e7c002a01b308001008000b301e5288020195278001cd769a000541e22f800423a1de404e6,
  0x800259075654813e44c46001220809301003fd4832e2c2c8000d20eeefc001a01b6e800842863a0005a0801d9f001abc801001a514005a08004cf01b0188018080080f03fb28838a080230b00801c800e0800dff0047388006080065b005edc8066080074f008de080123908a400540be06c00243d7e84001e01d5f0000a8cf22c00200804d05010d24802a08452170003088058805f98002c08e803900002080540800827003a88806a08101bf00329481142f036400c00800a7f0244bc803e080010105eb4080360483f400780803b3901d5e480c48004fc01f27035d802300802f27004b58802813ecd800d225590c02720805d19000340804c080b32d00022880060c1f5c002609da293000010802408004ff0102c8805a08031390055f4802e08096fb000528800e046ffc00120939427000038800a080b9cb0057b4800843b8a400460800161080040700fe890054,
  0x80248500aa1c80028448b00004020928002408000590891c08014086b5b1000028801c08021730478e0801ed1292c0096080eaad000468803805175800460802abb0037bc804208005d50092b880780803581057cd8802a56cf0400060800455046b488002080166d016864801cdb7bcc003e01ecd0010609aff6b00000c82b80fc6540048080003d0a5ce48002acd7a00066080ceb700041c801c18e8bc006208129830006b8828c080076d14ac0081980cfb700152080107b01a804805e7270500038328f00005408009d901e56880420805683000ea4800a0808233001bc0805a0800fd30046ec801a575848006c0804135002600800c0c3368005e0801993000ccc800c0801c810040ec803c8e182c006e08000bf031c40823a08b10d900001480e40804be5000674800a08001bb01c5f0800e17ac2c0034380e4400080802c41030c2c800c0802f4b009244800604ef98008e,
  0x80386f000f58800408096a90026a0801a0800277080047f0074b500ba080d4150012b881666bb9d4002a03fc4800b4080492b00399081f808004c117db4082fc0802ec100fe48802a09dfdc0006080b573000668807808008bf062278808a0804d2f004bd4802a0800fa3005870803c08000fb053e5880780800a8517e5588022139eb400ae093246700001880200b097802080800025068bc8801e0807b5f00102c800c0801fff002bec802608032e900a2f8801208772cf00014c80420800a8b095530804c081e697000078804e08034af011a8480743b1e0c007c08044ad00048c801810178400560806aa3003b808006374e4c004e8fa418004c36abc00104d60b5800b80800095028d58804e08003f5397d94850c998fe400a801ecbc003a0208b0001e08057d1002694807e0d9e480026025a8c003c0aa36c02400e4f7c000c081f9790001cc80280800b119dad3c802c029efc0040,
  0x12b6a00068080303b002890801c080009708002e304b76900780e07a801fa892fcc00f60ae298019856b718001008041bd0011b8802a01a5a4005a40b4b0004e0800c0b3747b48084088f10d0000b48098080321d04447480300849e770001cc806608066b90027d08006080694f000304804206afa0004e0832ab50000f4804e11c6c8001c082220b000ab08002db831400160800139b11b00800c036a68006016e1f8006c08049df002f70815001e9f00698a29280001e2738cc000a0b3430010e97f1dc007e080499701f188815808205af000a8880121b9914000a080007f03183080141f6738001e080045d011fe4801e38ac7000280800eb9004740803008001c900a9e080660800f47022f748014081910b0016e48004080187d001ecc801408008dd0026548018080017508002a101c8d5000c08026350014b4803036b00c0042080013704def0803a0804531000594801a,
  0x8000f102b2b8800408014e703eaf0808a08000d308001250576fd009608000291012b080c8080230900d840801c966228005408386570000608056085fd9100005c80600802351001dfc8006146978008e081609f00015c81fa02231800460800ac10afb0c80020800851010478805259742c00920801a3f005e00800a080b7f5000c84803603918000144e2af80024472670002808019b10b28c0814a9d34ac00060809e330073e080ae06ed9c019408006a1018bcc809c080268f0044e481da080259d01d450816e4e7acc005a03be6000701002c0001208007e1004734803c07fa4c00482406e4006e080377503d798803408020110279f080c6b453ac005008048550055b4803608044f9028a6880240800b8d004f108016080007f04971c801208010a30beaa08012080092b00b1b481c805adec01a00800e4b001004819c080096b38526c801208002dd01f7708032087f8ad00008c80040833bd70002ac8042,
  0x23290005a0804bf100fb24810c08b1827000054809208027550594a0829a08003fd02b58c800a6b5218002408047e101077080f0082a1db0000f0814a080022348006c802c081321f000634802815747c00121325d0001a080008b080010d03527d005e46d0a0003808004270876d08060080325900bed0804208006490080fc8012051908009008037df0011488052139f8c00c627e3e8005a08007799a02e48074080332f00070481180802581001df4803808190210002ec803c0802a1d009ba480a81c9afc007608097b700c46882520801e0b0ccc9c82d8020834011a08006231475c080100c62a0000e0230d4002e08003130234d8804e080009702577c8066080064113e0c0801406eca800160923e95000024801a804e0800280801bc508a588805605f2dc004e1672600012080038b012e6c803a080032b07d86880180808cf30051a880785e2c7801344ff10001d4c9833801e0,
  0x86f97f0000e4801208001c1008c2880260801c1900088c818608088d30001d082fac2de54004008063f500d13480060812c95000a508066080b465009abc80a219272001b20841a1100021480de08005a7020bc0800408005ab0762488080081143d00038880ee080399b00288c80480a6a34003c32bb3c00080800427007c9c8016088e7c300010880ba08018e5002c34807a1155d0002a08be5d30000a4801c09f98400140a61bc001e080566b001f40802202a3fc0006083214d0000f080c201a42c005827cb04006e9d0460001008000ad080037102a0c1021c055c3803c20804c93004dbc80640f5dfc0002080136d179318801c537780001808000170a761080420848e5300003c802a080917b009dc8800608004194cda3c80240e802c00b0051cac00820800e5d054240800e08265790009048022081df77000c608032080031d0051dc802407fd2c000622b20800fc080086900ff708390,
  0xf1d8000700800409021660807a0801c2d00269c808e08004550085b08090047bb00054d75f98004208003550f47348048080038b03be5c80180a79c40014069ae4006c031a6c004e0807277000208806c0be8b001cc0805deb000f48800e127dcc0372080cc9b00015882680298380026507d7c001e0801d890027e0800408001b1011e38809e08023bf000c4480541d92f4004e0814e870002488034118cb0006e083934d0000ec802e03f1380044045c100004080017f28db98803008107f90007f88002080a651006d1c80640800ddb2404a4806e08004430e21608010080026b080031d00ad41002a2de13c00024221580088080010700f3d88068080c395003b68809408008a5014be0804a0800815013ab481de0cb5500048080ce470021008060080b3810021c081d408032cb00ef5880200800cb500638880840800eb7006410804e084f6610002bc80ca0803277000de080380bbf100022,
  0x8ef8800061eb11c005808101c9000984802a08000b3080029305bab900724ea1dc0026059f1800e8193d5800741325e00054812098005403d85000e8080b3cb002d0081860d893c00c609d0e690000188032080430f002174800c398bf4002249b9d8002408fca000200804043044f608006106ccc00520801f99009150821e9c129402944d561c00880804f2500ab2480060801e07000c90806e08030a300400c80100800859015c84802c0800607023464805e08254cf00012080200597e000460804e95001dc48008080279b00112c802a08002f50059b083f00800be941a850805208009e3002db480bc080010d03df848006081a107000178800408000d301236080148fa508004c2071200024080351d003048802a080040f01c3bc80120811fab001860805428b7c8027e0823640030080004f10f2d480040803e1104a76c800603c8e80018039b88002c,
  0x82813300011c80221d0ac000c00800269080049300ec4100a4025c28001808000c1080031d012bc900ae939ebc0010b91ccc002c0671bc00660aa13e7000008801c0811eed00021080b01800007bdb03081ec1535d8016c080238f0223e08018080a8b5001ad080240800acf2467f880920800133534b0c801e08001df00bd3880120800593003ddc805e080010d393eb8812c0800551007c508020186cb00054890368000a38f73c001402de140078405494000608012371da35084183fcd8000c00800617d4e80080080800ae5001490800a08000650ab60c801e08002c59e74e0803e1912c40006174328001c08000a308000c7c32821002408dff730000488068499528000a494a24003c02829c00320236a801c80802d4d012de8827a080023959915481b008006fb584e2c8044d6d30c00a21a367800460800115010fa4804e046e00000c082fec300007880021295b40066,
  0x6a15c00c4bb8714000e084370f000290800c20ec48000a0800443006b1c80360800dd50352f8808a082f65d00008481b60801645189e58804e059e2c03da1037980028080026b012ee88044a3937000be50c4e4005c028cf400181e022c00340806695008034806c0801565215f4c80500801de1163f6c802a09285e1000028800c09fda0001c08002dd03031880b6080174111974c801208003d1005078805a0945d210000148306080078b00c90880ee01d58c001e0802e37047580803c39cd6801dc2fe3d0017e099e1c00480819b9700015c80663fe1a80008081a2c90001d88076100003b327c9c8018083cb2100027c804a36ed88015a78ff0c00d8143bec003e080139f3a3e9880480806cb30080f8805a63d2d400420800a49029b3080fc765b4801001fab38009c080010db0c76080ba08037a3014ba481260881a9d000060823a082a61f000a748014,
  0x8005150798008062080002b68a934805a05c738001e080124700ccc48012040bb8000408003fb004c2080440bb468016008051a70126a8817020429803f60758740006020800001619d57400020803209005b30802208014e3000dec8024097aa73000024805a0801021253dd0806c080016100fa088042081d4050003b4803c16563c02300802cb30139cc8088082e15f000084800e3283d0004604e0cc007205934001102d6520004ca110a80008080268300116880100bc8980054824850018208011050070fc807e3249700390134710004e0ad6ec00400806fe9006d8c80782dc12c00080c06aed0000048082080264b02bad0801208006bb00747c809e080309500595081da080ad5d00239c8052029b68001e08021b5008e8c80429645d8000c0809b45000a2080080b2d90001647da8c0014080335f03803c8016047430000e,
  0x29bee0011201a03400440809a7f002c5480d00815a0f00210c801e0e8878000c08001f341a840804ec6726c003e08029e30044688012080020b0800463021d7d001c09de71100000c810408112210005cc80484d7164039c28277c032a0800e3b0010d8804c081c4b30000f080300818775000b7080240cb74800120836040050026a44001604291800060800b93199c2c800e08e0b03000010800605e13c005a08000c5080020918137100301e83b0004806b9e0018a08084470008dc809c08027ef03f354800c080127339eeec801208000590fe08880320803979002d1480ca09b3a003980804f8101beb084b60806b5700cf1480040a38e6d00000c80300803347007ecc800808006f18e72dc800a0a2888000c08c4600020032c20001608018370132b480121036b000080802735001540800a0802ccb02aef4803c08068b101683c80c60800e951637e8801e05631c00060a1be00030,
  0x809a4f006304809a159498000c01eff000080800e9b005600801e08033ad01d9ec802808001b78c825480c80803ae50517c4816e080095f00963880400800be1321c18800c6fd0b00020086850f000070802ec4c2e4002c087e0b500002c80781d4a6c00e208141110028688042080074f04cdac8158378e3c005a0d8e600010080063d01ddc080540801e890dc9f8805a08ef2fd00002481920803e570012c080960800611006f5480729a023000680abda0000c0805c0b0005c8801e0802b1302a45480b408077a7000f8c803ad0f95000380800e2f00b9c0801208105a1001c7c802e0800035055a4081e20800fa1029eb48028080006110a5a480320d5bd8003a08160c90000fc83863b1f28000401d7c0005a02dd8c002c0803c4f001d54807c1c3a34002a094a88000e080201d0018f480363d3660003008009ad0e650080ee0803bd70011c480060800f6b3c2a1881d6c864d40006,
  0x7ae2401840809bbd00882c806808000e508005bf01bf65002e021138005017da1800400802f5101ff388018080f1af0004c880aa080193103be1c805208007ed531f608018080062300c2d08026080962f000a7c803c078e8c00583aa82c004a080093506f008807624747c00601c54a4000e080747b0103a0820808013ff00153080ec0803fdd000a5880de086574700006480ac0800ce300b13c85064811a800420800c4102f764801c08006f14f6e3c806233e3980058082eda7000228801408005cf005300807008004a905a96080180828643000630803c0805f7b00c858803c08000ef01e300801e08045a3005ebc8024087c8fb00003c8012026ec8001a080177b02ca64804003cccc00660c8208001404a330001608002cf018084803811836c00e2080037336a3b0803808000fb0281e081388af8f0008e35fdfc007e080008917d4c8802c089500000a65cbd400560806b87000dc08072,
  0x72d5a803ce082349d000364829e0d88a000447e4af8003abca0fc007278f9c0001a18b104007613d820000c163938002c04bf7000060800d2b01994c80840465ac0016ca629000080800061080006b0321a100520996dcb00000c80180802d6107131c81100801b2f00088480540820bc700023c809a0800c6d04e3f08002404624003c75478400a00804e79001eb480b60817131000ad8830a08017e1001194806608001b103922880506f28a80088080089b00694880de080134f003e94800e0800443162580805a080472f02e49c801c0801de10041948012080003d7d1270808a080345700d31480060687f0006823be8001600800097080015104614103020803f67004984803a08002330b0688800608047890007748008416384000c1a39b4002808003298ebedc80721b01e0000208000ad01769c800408005a74980e48050098d1f900001c80a6a8c258004a0801c8b06c76c833c,
  0x86fbe100013082bc0802eb1000a6880780800359070a2880320804a810068e480420800329008cc08006080bfd50003748046080652f000be88018039858006e08007d3013ce4801608231d30002d0808a0487a400ec6bdc7c00420800a97009b0081ea080792b002bd48008080160903feb48016080013d0800265069c3100620803ffd0005fc80163ab600020c0801ec712372882880803acd0553d882b804c94800220240e40002080050300416080760805a3b003024803c8d61bc00080a07a75000014801205721800280f79980054080a30002a08003e510eeac80240800737010e3c8008023e54004c08002091c9fd4804e0773100012080392901b3b480ae08003cb13f890806c0801039395598800c08211030000c0808c0b0d097000008804e3a0c84006a064a88009808004190100188040abd158004e0800b8900663c804e08001990168f0809858006000120800e1d00bb6c801e080b40b0076c08064,
  0x80285d071d88801c08000470396c08014080112d0ba9c88036080247f00122c80720801697007b58806a080067f0c1f14814008016f900111480780232cc020208000e301398082341a2c3800ba08004cf04efe480480a224c003c08011a10010a48054329cdc001201d6100008019b40003c0846f6d0000c880a2080127900f57480120800b9911896080de08a86a700001c8042080014b4b7d608034080b14d000168804e9a664400aa0831ee50001a8808e29688c00d40d6c6c00244061d4006408003d1007a34802abf6b20015e18298c0190a651bc0032078820003608000df070844805e08089cf000318813a1a39cc004e53351802e81e48b8003a028efc003c08003f50fad1c80124b421800140800959003ca0807c0804109002e988050055f58003003bc38006a402f6c005c08092e700896c805e8b90e000a8895b300140,
  0x8034af001ab480587ac7540012080f8ef0002288014023ed0002e08004490cb5748008099c92500001c8030273f4400a06c942c028402564c007e0a23a000360800c95006a3c8054080011902732c822837db4c0052085d8410001f8804808c9c83000048802c0c50f00028462ea0001a080582d000efc8046027de0001405e73800220807a930173ac802008000b5c40c84800a063060000208043af01fabc802e080040f02c700802a08007db01200c801808001c908003fb01b56500120802ba3011688805c0800eef0108a0803a0800c6d7cc7f480800800de70019dc808202ff5800ae080022d00e51483c608013930fa14080de084771300006c8012069d20006e0c5a440028080161b09ecdc809e7473e801ae08001df1de7c4824e02d400009c081a75b001d1880060801949011a9480048d9a7400140df6dc00463cae0000180d8b100014036bf80018,
  0x8131a10027d4800a0804627023fb8808c2fee10009c08386390004a88022080467903afa4804808127130009cc8074080029301d2f48040080081500276c803c0801b2f002afc8306081836d000198816ecfaf5c00060803373000a50806e029a04001249663000180805615013840801c0869a5100007880020800bf500329c80600f673c0018082089f0000748006432278003c15713000dc01ac5801fe04220401aa08027950013688120026e68000649673400020801e71000fc8801ec40e8c001808b82c00ae02671001380cb2000052ac3a9403c03475bc003c7eca8c003201df000048212510002e01b8dc002003a06c001208007cd0054b0800a843a1400080442240006c86980000a0801f4b00075c806008016d90b708480c6080d355004da0802c158cf80028084a89100010884a4080137b0dd1308002,
  0x8018670013e8808e08001150188f4801208036ad006378805a08001c903b3348060083527f000804802401e42c001402857c01b66e4118001c0800955214cb0803c0800a219cad88803202464400040aaf67700000c807e08058ff00af50829657c73c00a254292000220805ad30004a4801406ad2c01ec0809fa3006bbc8052227a78008a0876a9900003c81588155fc00a05ab13c017a080ac9d000300803808000b3016b1080160802cad000bf48044093bcc00100808003001044805a979008002c0329f0009c08006650046a8804230a3540048080095f001f4c802a08004a302cbd080040801e2502a978820a100006b13ca04812007cd4c02820808771000c30803608222a3000114800e0800f4d239ac88006080013308002b307fe5d000a080349d0185b880320819621000634808a969710013e08003053bd22482940800c4100547480b808405130001148006080043f033f908018080127d1076408062,
  0x81e137000c78806e0821c0b00014c8004104574000c0803cb500120c8050064dfc00c00813e010007dc8006928690004c9b7318001e028044006e9afac00006080032900dbc480b208006850527708092080019900d90482da261f18012c1ab7a000c209087f10000448072024988000a0803215002ebc8044081eb15000fdc8082080e0f3000bb880e008082330011c8804c7209c000c0c1374002f01a8ee000240801ff3004858803c0801a6b1d00608018124370004e088f3030000bc804c7cc9bc001e08002e32c6d008002080103d1ec5bc803a026a18002a12e90400860819be90014d88004080006b08e920803e0811b37000514804e1f3418027c0810a4100035082e20805d67005194801679542000960807e6b009ce4801a08001910d0fc0800c08014e7001048800a093dbc001208002abda16f080360816513001a9480600566940008080005908002dd1e082d019e,
  0x8000e3171420803e73516c003c575edc0006080074b375c208016083f7c003e02dfe8000c16ece000060802d610326cc801e43c358001e0771dc0028041dfc002c0704ec00641458e4004208002cf0242e880364129440012099d98002a13cc8c0062019d000012083bdb300067c80a801c244005a080042d080061f0065390018080010d06633880460df5b4000c04f2b400140385c4002e0801b6b0ef880800c08005ab0030a88066035e8c003202eb28000a08024df00ba9c80060800a7501cf988002082ecb70001348076080003d08001670ce7490018021dc8008008090b9000358821a08141ad00371481f846d0c4018c2fd74400200276bc003408002b35969ac808c08020b905bd3c8076080158300219081a408b0b0f000018806e1e2b9400160e6c4001ee08162ef002764801e30fd7800240802acd00a7608064,
  0x6a630c000a08098b9000828800617b98c00240807d45010a04804407775c0040081aaad00015c8008080086911fd6480700843f3100009c803e11bee0005a0801b830afb5c8018080458f03f6bc801628000058168d0c15c0830547000138835608098b100070480300bb60c00400801a6b0010ec801e12a050002608002ef02216c800a34be700096080004f08000610eef750098080071f0491fc822c080008902e8248228129534006603f8a0000e08012df0010948036080efc50003688118080033500a5a88008bf3f3800781397c8000c0800c8903e8d0802808003770768c08012080201d00ba54803c05489400300893703000024801a0800f5b0034f0808a19df1400583f9a44028e08002f5008a30802c080020961a1b8805a08009fd0026bc8016080023906934880480800f170035b8806608001c1080030103be8d00080803d33016acc800ccb6c0c00040800af101292480c8080028d02608c803608002330611f08508,
  0x579edc000e080058f017d70801c080065b03c7c880f80800abd80a4a880040801af3008ee080420800ad9016d64804440d63c001826beec0028092b2c00a8080753d00a35c80da0800679541f30803c25641803425347cc002e08027b30c0bb885d8d5c128005a212fe40046080aee50011e88018041568000c08001d30198c080147623e8000c03fb00006602bc94002e58a3b8002c080c5a1001d808010080055100c4e0801208000b5a0722c800e01f420000a020574003c08016eb13857c8048080134f00cccc810a080094f005d70808208001cd80073c80302f0844007228a2c8001e080fe75000114805008138650005bc8078080058100f764822608002e301a55081342000007852de8800a08003fb0283d480cc0800b1b02249481fa47d71800d00812b6b002928803808606d9000128829809f258003208609a700011c802208009f51198e080620801b9d000b548030,
  0x80034700b0448070100002f0d203c82a2080141b012c4081d2080c02f002a6c803c084ce830001a4803e303818000c082e5010007f081785a4ce00002082fd830000ec80520325f8001808006c5068508803635c9ac002660e2d0002208000530c86dc801e08006470329d080260804e6701a6a4808e08026b30250c8800802fae800ac08001f700c0c0829c2b1cc8004c066e100014080179519698880104a7948001808000f11d88d8801a080f73100365c807e08b858000c09bee1500001080160803d1b002214801a021f700022080217314cb8c80080800827051b8c8016ad685000aa0803f3d00b45c812a099fa8047a8dfd2c000e0820063000178800a156a5c000208145b700070080420878c7f000064803c038c5c00704019dc000208005c90113208024032348018a080025f0449f480c8086e7290001b48040080394d002844804ab39fe000100fe700002a,
  0x8046250003ac81ba080a9070029e882903d779804a808000b501411880020801e71005bfc8028081853b00084c8006080b165000e2880060d71fc005008d05c0024080629f0006048004aa6f340038080cd9f0009ec800a080002b1f7e088044094af0d00002080780802ea300305080160d6d1c000248dc0000783c3170013c272028041c081ae99001d6080d208283e500044c805e0801b2509de00810a081c4a100015480168abac00020080062b1db58080120800cf1113dbc8028080018501026c80120828535000078802608035c3035a2c80240800e6b0097ac8004081e44f00078c8084080082910935c80360de6a800a408016930c20f082040836f2500012880105ee9a80012025d04000c1afd24001808065fb00ef94803c08043bd03a5e48012080267b0029a080307fda000068080065b0bb51080880513600014080011b360718800c080397905d9e080343cdc0800141450300036,
  0xda6024003a025e000048080013903b7908050080191500479080120802f81012f4c8006043d60000604af24001c080103900b664801a0a749800040292e000020866b4001c080004f08001af039c6d002c061dfc001e080048b0c9e90801c0801d690d7c5880302916d8003e89059400520356e80044089ad0003008015bb009c50808808009d90c3ea08050086afed000100802e080028107245c80f8147914000c84db7c00480c2b1fd00000480104ad2f4004a0802209001ee880c40802d65000990808c082719f00006880e288d9640212ab64f0047e08000bf019b6c80144f645400580807993015bdc807e08027c5001800801808021d700129080060802eeb0011c480980365240028080004f10b51c801833b1540032097a12b000010806008009f53b08d0800c0801951046ce8801e080014b2656cc8012b6c6c8005e080083f001bb4801827f5040110,
  0x516ee0003008003132b8ec0800c0edb48002808003730bc8688018080052f07a6b88038ca10480022053844002c7d052400060800c410926f0801c080ab73000a38808a198264005a0802fc308ecb0800850f800011402081801d2080055701ad9c81740a416c00029c608800c408014b7010a4080b613f68401ea0800295035b80821008000c5015360810405cd28003ad21fbc000210a0e0000a3140ac002c0801c13000cdc80220909900036080035b0800551006c6d000804fa740012ad1590000622ea24006c1f1c2c0028056124006e08dc80004c08058c1006498802c053330001208098830012348016080068506714080020311bc001c0801b83166c5c803208055c902362082f80842d0011a0baa14003c08083ed00789c85dc08229810004a4802c05700400600827d9700005c802208001a3472290803e,
  0x800b3f00262c800a08090c50014888012278274002c080102502d134800a0800d791e2ad880302ed6b80038080143307524880de0800a8b01e8848106080d1810009f0819a06103400241e377c002e080023347aeb8801a080328d00544c80f4080b13100582c8482080bfa10016d8804006de78000c080af2700018080380835599000050801e021124004603af980014034b20006c08002870184788036080116900149c801008000e302dbac802a048468001404a9c0001c080074502a07880d2084da400480800199009204801e036d08005cd5ac60002a08114eb0003bc800a080260b0181f8804a36d81c00400421a400060802f09009eb8857cc9a9e000620864d9f00008c804608010f10020d08002080258100682c8016080014b043920802c0800a674f0f2880043db48000985a9770011817e1a002d808009890ecc508066030f1c00100800d2100fbf48032,
  0x800af18fddb0806815940001720839ddb00009c80563edeb0000408024a1001de880420802113077664801e08011fb338358806608023c5000bdc8050afbf4c002e061e600002080f8b7000104804e080010109824081ea27591c005a086825700004884da080159100335480b4113eec0066082c48b000210802606692c001803f574009a08011a5001020800202dbcc00042c517c001808098290002dc802008007eb01c7148048b95e140030080079f064ab4801208e032f000070802e24702c000e189808007e02087c001e027220005e080729500239480501bcc340048095e0c00180800e2f01505c804630ac08003801a9c8008e049c2c00809f03bc007c08018d70b8014840408111970012a481b42bdb140014066874007c01d8ec0008050ec400840199e400c40800c77001b5480ea0671700032,
  0x80032b01013c804e1615d001ec3ffe98003c087b76d00008082100801bf7000d6081a4080006d080015d0e5bb90028080337f0483a8803802d8a802045cf4d0001c080ab110010f88006080003b080004f03cb65400c0a1004004e0ab9a8005408002ab73437080ba01d2440018081f2d70016ec805a0801bc50016388012081f6970000b4803c0fe5ec006c081e2230005f4802a797d90003c081503d000f7880180d0338000601bd8c0068085c64700019c806408062d700180c801208687b5000120803c1405f80026337cb4001622df100038080e29d00044080ca90a4ac003208000bf0766d8c3b4080281b011720800a04041c00547392fc0002087e9dd0000208022080013700c3848068080373f00ac04805a101168001cb9dde000480254d0008408020a1000be880380800305210778801e0ce0540004080002b08001bb055a4d000e08009f7001708802808af9310000a8800c,
  0xd71cc005008009fd03eecc803a08384a700072080c0080026902562080080c3fd00066080314b000b2c8066085ad63000038805a08579ad00004c8006080375d00f0f8814408001b70920b080060806e4501e37c804c08000e5020fc4804ed67190005c08003b32e2b4880a8ab13b8002814077800de0445bc0326085efc100019080640802ff907cf3880086e9908000a45bff4001438aadc01a802ad5c026c2a4afc00340800f7f10ed2c807eb43930003662e3ec01c808016d30632f4808003da740006081f385000f58800a080337300b9c480180802a1d02ef44801a2f773000720829615000164801e0800ae7003cd0800c0800fa10089a880048e5690003808002c500b2c0807008004a90052208066020f04006c0801445008664805c0255ac009a084ab0000e11f21c001001ef6c003e080050904580880dc08020330ab7208062080151f003e3c80d8,
  0x3591c003227fb50000c535508003008001332919688096030d7c005208000f14cd2f880ec184e100090100002f85abf080281133a0001466cfe8001e059cd400ac1bcb0400320994c00064085672b00031881b80de628000608003f504e7dc80460805111003930800e44b964004208005a75e097080282de880004a8e0c540010081d66b00029480440801ce10014ec8250043314012004203c0156080004708000834f0d59003c298ec0009042fd2000e012c4a0018a080357d031b9c8050082161d0000a480520800c9100cbb881f801aa4800d2210aec0002080116f000d708016080016100d92c801a172fd0005401b398000c248630008a08047dd000b0c806c080097100355c8136038478003608036e301a73c8144080299b001fbc8038084d6fb00003480126977f0001e44422c01a2370b90001e,
  0xdb228003c019ce000420800883a2bab4803c34b054008c080abaf0001fc801e8218d0002414ceb80028a2d0c8001237cf8c00381886e400300742b4006c0824d3f000e74804e02f4b0002ab9ce7c005e0868ce30000c08026080115f00101c80280800f670027b4819202dd8006d208027b300297c8062022478000c08003b301f400801e6b73bc002a0803a31005090800a0278dc00566662b00022080015d05be9c804211779800ae05622c00020800259d492a8805e08000b3a7bd1c80320800c25001d788070137928000e02f5b40030080051500356c801601a520002603ea3401ce0848ce3000268800a089c9401c20825caf0003608072080598900b37c80560800b6545e5908018c1cde00066080063d00616c802a0800cf7001280844808013ed1c185080240800a7b06b028807408004a322394080ee28c1f40048,
  0x801d4b000a6080040800edb57475880147c09d0000a082c4d10005f480020801a0500087880240801e2b0089308052044e74005a129c7800440800301015770808224848402be0847fff000450803e080142f04e2248024080857b00229c800c0801105074104801603ea48005408010a3013a4080140802923000628812c0800cf107fb4081ba18e21402fa08422b30000488002068af4009c08006491be6bc801c080738500c09c8096056f28002c776fe00010080006518cb40801808055d902397080564023a4007208003050d97008010943aa00020019be0003c01b0f800041cfce0007e09c2ac007a0586d001fc080010f080018d0a2a0900440806d9900971080160800a7506d5248014214ef4002a08073bd000638806a08219a1000b1c802408032990010bc800e081067300157080c00800de70158b0805a080175d0049ac8700080018d056ab480020800e9b004e588010080025f0090d88030,
  0x80055d00d418807e079dbc002e01faa00038c6a930005803c840000e120bd4001e0ae6b8002a043bec010208000530b46d0829408007db0317a88010080007f13f158800208260d700024480160806f530002e8804e0800727003354803608001e701be1080300800c410f50d0806c08002810073c88030080cb9f000468803e08015491c63e480e802676c021828031c00be080241900090080060803c6b0554f4808a08000e380ec208026080050b0194ec80220802d1d00867080242286480084080856f000600806e03f914001c0800a9f002c4c8048080567101113c80ec0800e3b04812480060c5ac80006080ee630063c4804008002bd037704802608b20d5000020802808064090018f0827c05b00800ce3367cc01ae44f2e0039e11c45c002204d5200026080271900106c801234e4f000280ccf60002c4379c8001c0802395001cb0806c0eb75801ac,
  0x10edbc00360800281028470800e08000e5105514802a2393000022080017b0b2fbc807e0800bf5503dc080600801c9904fb00808a11703c00184d4cb40002080214f0050488030080221b001d08808203723c0048080038f11a6e480120801e3d002a608098080016108003130672b10012a56f14006c084e61700008c80040284ac0030022c7400060800a7506e700801ebbab44001a080e7e900449080544d531800640800b650175e0816a44906c00fa080013303ef58803e0808777009734821008005ad03832482580807baf00cf44800408178e700273c813208133c30005a0816808003c706b670800c4b3fd8005601b5ec002208005c9003858805c2458d000720800959006d7c8036bdf7c0001008006a3019c20802a080003d1279ec800e08002e32f7170807c03fb58005606d61c00d604b8a0017c0c8d6800ae02a5a4013608001f7074fa081105800002b4e390c0e4,
  0x800c770083408012080026b08003a900b60500500801aab00df3c80040f0dbc000826b54c006408006073e565c807a080024bc572d882ee080def100040480d2028e08003408040b100054080560800c11001b94800a08090e9007800806808006d90035908118080a7b1000900835c080560f013b58805e11dd8c003808257b1000a7c8058082868700018c809e08001a50d93f0804604d6ac0012080279503108080426aaae40026080ba07000350801c0800241024798806665741400303dfc5c003208000bf08001af01b0090064080007f080025904362100660818b290001ec8012c917100014035d680028097248001203d08c00249bcdfc00aa08000b31ec0988004361a10005aac96740066080178d0062708054070818006808029d500054880540581900096050bac009c0801369008644805408002657f8a7c8294059714027c5b2c2c014e0d2ee8003c0800083021630811a,
  0x1147a000048a7f6800502e51b8003c080016700a70081da4bdb640228080048b01e5e4833008044bd0031c4810e08018c7016a80808a1fe23c000a081533500022880240803e330141f0803008000c701ad908012080226301d84480320802ce300089880760cb54400420814083000138801ecb91cc0018080715f006a5c80140800ce5088f248004020694006208009593d2548806620615c02d008001cf0e03a4800a08ed67700001880120801d09002bd4801808054eb029a9c8024080136702fb5c802a080428901ff98804227e424002c050444003408001bb0a9ddc8006080dbf70045d8802a080041969f954805a081be7b00135081aa08002b3006654823c08059d10201d481ae083bb51000168808a01c044002c08018370033748010080046923cb8c803c040c14002c080015108005d100ea150006080327700a600800610cf540006083b7f50004d8806c9ae7d00052080028700fbf4806c0d5b64002a,
  0x995f48006408026ef00e5b0815e3c5bf401860a5b68042c26d5300010545e5000420291e4006c09dfd4003c0800d3d0af47c804a080017f0185a8800a0583ec00140e2d14001608028d50007e0801e22704c00182a345c002a0b1c60002c08009f70b24488054211de000480800119325a5080181bb4200076081eb5f00027c805a08006fb0c2b80806c04cc98004a038bac00040800167080017f00c145003602cbe0003c0801fff0d56a88452022cc4001e023158002808020ff000d0880240801a4d00279080500b719004ba0800241020a24802c08033eb02dd94804629e51800920800f530085948006357c58002208018f500da4c80240802239001af4806e08023e30055a0801e0801efd001d74807c09e10c0006080325d050be0802c15c658001c75969000080213400046083cd810000b48030048324001a,
  0x83aa03000280800a0a4b8c004e0800d03005f108068080006504850080ee0fe0c40048082149f000ad480b45eb98402a808079cf00ae7c82c8081962b000bc4800e0552b0000661dc5c001004086c0066080368f00553880b404b8d0005601bb2400660873b530000288052acaa3c006208010252a7010804637cc74000e0800ad90061e8801c08cbeb5000030800608000e90130bc80560201b800300804faf01a2a880d810c708007e02d91400041ce6e4001801995c008434566c022e08000a30f4b3080ce081e92f000394835e25e1f800144977d00058022c80002a08003fd00675c804a14d808015c1b7c60002e38f5d4002008009d900f6f480640448a40002080043f01a04881066508bc0008080078b005e1c80167b3d50000e69342400f6039b18002e08040f901d40c802a080d62d0002888080,
  0x800d8d05c0ac845608000ef1d310080480803ec501551080080871d6b000020800604c90400221d16f000020807beb000d648036080106901a7e080c0080c349006fe080580808dc50017d080427f17cc004a06813800780801ee3038d088024051260000620614c003a0801faf00576080201000059054e208048098d70004c0807741017208800e136b94002413438c006008000a708000d30bcd150012d17fd0000c0818073000098801208009a3ab3f7c811459263c002808000f1011064803866bd5c001202fac8002e0cdbb40662b56c580178049c08004a08000e5080015105e25d002a033070001c0815c13000108801208d39c00501fdc2c00480254fc001c8d390c002c08008bf036e7480060800b15006ba8809a044d0c000e082b897000608801608018e5000dd480da08003f500f99880480800a97005a28816c79191000080800239014b608030,
  0xc14a000180800c250247b0803c080111504393880480801f9104b1688036080337f02d1bc801e0b6b8000300355e0017a158c04002008001df009b6c80702057940006080064703390080180234f000501c0cd0004608003ad3cbb5c80860814167000cb8802e03b514027e0817419001ac080f007f720002a082bc9d00007480ee08002ef08006a3004cb1002008001cdbc3530800a83022c03da4eb76800480319d801d42ff3500034080064d037cc8801e0aed2c0024062d9c00aa0822d0f00007080040802a8301bf1880240801c45005520806032ac60002469f528002c0801ec5001100803c052e28006408a2d850000c080780cb4f0001a080004f54c19480a20805d3d00152880845ffe7000100800d133284d08032070f6c003a05860800380a4048001e080245f0a89d4804c0800dc901db1480cc08013370043a4821c082048900018c824c,
  0x206d9000360801127059c948030080b1dd009174800817807c00120801837000ef0802e080020b129c54801a205300001620d7d4000608edd39000018801813dbf8001a0806e150115f480700800511005604809021c7d4004208002dd15dce0801421743800c008a639d000038812a08003b3095d6c801e4e59580054024f0000960802ddf001df4801a0803023006d6080120808cdd000a1c80880818b270000fc80c208011a50016488268080a427008aa88014081604f0004908022b3a2c40084023ab40048039e1c005a1b7c20005036f140004e53148400220800b8d00eb208030080011900f4808024080031d975d08805c0800ceb00c080816847dfb000c02b423000700897900030080485500d59080ba02cbd400980800edb2606ec819867c96c00fc0b12ec03000800751351c1480ba191f30001008017e10393f0801203a65c0006,
  0x8030950054ac80a05a60e401400801915000a4c81741030840024080055726f4bc803408008ad003f54801e24c330003c0802501000eb8805a0801c09094b6c8002080f1ed0001c080040cad88000606db6c00061d862000122c6c0401382e5c8400480800d8500753c818e0a492000ee0941631000024830c0802ac500e6ac80200806ebf0086248022085938006c0573900038029420002a778abc00220813f990003d880441bd8800082080a76b00024c803c6da7e4002a0802813062670801e07c50c0038080062f4a3954804e0935780010ac0db8004408685f90001c0811e08006411c8d5c818c084a3a70001ec80120cfe8800208bec08013e0800679b773c4805a8f1068006c15680000400800a63028f8080080f97d0000603e0840018080590300335c8012080094300f23080300800655002ab085b8083d400058,
  0x3cd90c00a00800ddb004aac802a0612d80054080184900d41080600aacd000800801a6b002750800a170b5c000251aa6800be080013908001cf02d99d002608005e711f65080de6075340076a6c248005a08384a300020480185f180400560245a800541c18f0005202a294003208169cf001ac880f4080188f00d500805c02762801720d1c04016a10309001663d5f540224052b640124c0498c004856f1cc017405dc84000e080326b001960800a04920c0020080151703f9bc8046080020b0ea9c080020823de500059c802a0259e8001e081666900073c80420800425500078805e871434001e080008b08001c1025831004a046c04002a0821559000758803a0801073006744816808fa65500005481b250f2a0006008108a70002e0804803c910024c0801ec7000ff8812c0800611012fe0800470ddd80080080230300ad98802a,
  0x243cc0132024f3000f279a8c402080660e401340798ac0024035d6400040803a27004adc806008257d5000ad480e40800c772eead4800207cf48004e0801a35030cd480600809ab7001bf4808e080460104b780808c454958002a090f2b500001c805208000b308000bf02f371004e080868700054c80200808f59008254801c371634005a0cac6800b61444c4001e0808329000400819e08056ad00ce7480a00b13cc01560829f9900025880a42ffe7001a4080467b003e3882680800cb502b81880fc08019510055808006c1d5d4005c08006f700439480340801a11027cb480380810e8f000f2c80240231740046080563300b19080060803ec300aa64802a046e900012ba6b34008a080819d003e888042080582700a31481400d2b8400a090f1bc002c08ab69500003480060800989162730809c105bf80192089a1e90000d483729d97b0001c080045d08004e1003f190056,
  0x251fa0000e080b281000374800a080356500225080207de5b00004828798005a08a81c0006723198000e082a99700023c8082080204d004098804e206ff4002a242058009021c4c800369f480c001e0750f0006e0955e400ba0801a7d0259008010080e363001e60806e07606c0082080007f080008b0ee50100a808008f50084f08354080221b058ff880d21ee85c0050081004900016c804cbdb67c00a4098f8c004e0810b95000338833c046ff0008208001eb0079a48018506cf4001207759800387779880004080166f035a00801a02dcac003617f1a00012690ba40036080010d01579080421e0bcc000a08019ab068088802008000df02be68806c0801d3f000fa0805a04879c031e132190000456f718005c52cd50007c30a4b8000cd1a060001209db9c000c08007790026ac8048,
  0x802441004b28803c7970c0005a0619cc000c04681c00a6080258100625880960800955050364800605a99000ae080006b1781648024030eac05e20806e3b0138a880022bac6c007005c82c0038b284b4001202d490001e0b5e2c0016080012508006410116e9006c08098fb0046b08056335c44007c080009d08000df1a56ed001e09e2b00098080bb9d000640806c0861d7700015880360783a4000a08ddf80006080c3cb00152480a20c78a8002a080187d05093481c20832b5d0000c08002081a8e10017b48018157984001e080033b323f30800a08080d70007d4801a58ab48001e0812f1300031c803044ce3400300385f4005801c52400bace389800ae087936d00008480ce16cdf000d206a5dc0558081b90d0001ac804608000b31019d080a808032b3000b408020b1830001205a794001025b4224002808005172ae3348006,
  0x800ad9003354808c0652ac02460800b990a6b70801013a6700024339a08007408000bf028be0807008004250039c080120800815015f54800e08000a311b2808022081210f0008c4804208001679879d8808c0804a0f00272080580317d000240802e1f000d6880840800dc7003de0805c08020ff00a5f8800a0800083080024b1d79e5000c08041f9000684800e0db7a000fa098d0c0042080d42f0038e88006189cb4000e65e60000222c550c00600dc5540018080371b000aa4811c0802dc700c10480120800281005b90812c080962f005f7884e002303800e208178c3001e9c808c07a7a4013c080637d0012fc801238826000200801003001360801608006794c6374800c5fbc2c000e0c1940000a0befa400a208096a1001d888030080177700238880325d03ec00460c46c80090081289b003438803808013af00602880b40201e0008e89ced4001e0800d55018b2880c8,
  0x80019100b694805c080009d080033b01c8150010086a32d000054802a082c6b70009d8806e09244d5000014801e4ae5700036084157f0003ec809c080589700094c8046080029300f96080180bfcd0000808190fd0002208016080f4a3000624802c08013bb000b4480220813c930015d880600801c3309ffa8805a08002cfd647fc80240800557cc2b14807808000430b0db4819856f64c008ac8cd7800de08014e300c02480325dbff80024128c000064080009501c428811401a9d00006080bf4d000474800208008dd074500800c1260280024030b60007828c990001808010a5001880802eac9fa40080033b54008849178401eea30828003605ee4c04da069ce800589e485800620802dc006401cb9c00120a7fb8007e0460d4003008033a1000d44801a0801979001ca8800c0806253001a90800c5a4e0800340825e230001b08032080055d03274c804c,
  0x800f4302efa4811c059c6c0076080078d972f30800c080143b01fb18801a080105150704481980802acd02237c843c08beb4007e08006410336c0807408016f7000a488012909a9c00840808a7700280c800601e320000a080031300dc1480200806d39001c3c800a050418000c1b5fa0006c3cf138006c0802831001ef08306080061f02384480f63e1318002008019a917b028804e0800cb50544fc800c0808f830001b4801e08033eb001058800c0802f510170b080460801a3f000ffc80140bd4def00000480f608004e1d90d5080040802135000b28801a080010703ebfc802a0811c9b0022008076202614006c175a1c00b608007e100253080b208016070322d480722c7348000214f83c00540801da700633480ea080025f5b0b8882ee057e24017201e73800240800757003300802a08057050005dc80260800da30281608070080002b080015b658381003c0806427009b288018080154301828883ec08664ab0001008016,
  0x1fc5000260ea7f400645a963c0018b2a25c000608000b304a880803208000ad08003010274fd007608000590800107b31b71000e080f6eb003fec803a0809ba10001e08014030458001c0609c0004208186b300009c8024080059f917f1c80120803b2d000c908048081edeb0003c0805014d160005832ff100156080217d01ded4801e08001b706376880140801e9501586080280800373096a50800c32b66800020800269089144808a08000a712e0e080ac0d3b18006808005d537643880400f9b58001a089b53900002c808408006b9a3343c801207d7e80126080ac8b0009148064080004908002390e39c502dc0800c2f0047ac80ec080e53f001f7c81922d6fd0004801cb80007c080008b02e63880c8062768002a14524400160aac880012084b52900003c800e08adc83000098801004e13801f43cb63000b80d0ec000446fa538003008003d709c1a8800a0807efb000fb48078,
  0x41c640002a0826b990000b4801408150a300017c801c02dd4400540839d4f0003e4801208000e9080031d014dc10036080038f1cf614804e0802bfd0090a8803c4c9440000c080002f080007f12cee90012080285b00090c8042063c00000e08001bb507c64803c0806f1700e15c80780800a93074684804c8d108c000208004ff00866081a808021130038d080bc2d23d8001e565d44005212d758003801be68026a080005914004482462d8f9800a008009590164b88048081438002a080b79500015c80120889c59000060801408132eb000338801c0a35c0002030e48000c0080091dc8f600804650e824000e080031d00dbc880340c0b7000023326b4001008011c300a59c8018080800b00a86c803c3be6bc0024080045db97bdc80e0a31d640064086792700018c80ec080b747002fec825e080006106e240802e10f4dc054e080b8cd002948800c071930001e0efb640052,
  0x800acf0a15b080a401c83800c0563608005e080282101ecfc80021ce6e800180807f63007498809a7e97ec00380e1b74004c0802afb00de6c8030cd2a14017c30a27c01ae0acae800660800f1702187c80ae0805219027540800e0803dab0003f4804c08043c701680c80ba0b79a8020aa290fc022e023c58001ed4162400900952b3f00000c801207bfd8002ab0a534000e0802f7d0086f8803c0e2b40003408002bd080045500e269000e2427a4007e3cdfc0000a080094d7be094800e3cf2f000300801ae3016630803402305800080801d95057b1880be019d1c00026bad1802c40800d87001c10802e128514001808249d100033c80080803b5f01393480460822ccf000258803e0800283112154819208006d9a3dff8803628ebbc001802da4c015c0814a1d000adc8492081fb7f000370800a08045e300d854803c03843c0012,
  0xd3e7c02e008013f300122480064b6c48005c0800ceb04f570804c1b2f58001a4fe6ac000443419c002a0989b8000cc57ff0004208002399e6b4480183777fc0078098ccd10000248056080040999b50080a22acb8c008a32cf3802820800a67c8d3f48022080887b002e2080a408002e7099ab8807e0270f4001208423f700030880280816e5b0000a880262175640012916aa8004c4469a0006c0804a7d00be38801a091d67900001c80d60ad7a800601476a801760802f2701d5e482b0029f04004808332ab0005ac80080800259afe34480a204077800be081159d0004d4801e080205f0303c08006082c4370008c4800e01d72800460814bb70031a480060800949244080806008001150800233086641003c0763f8005602ac4c00400995dc000e415d00003c0229a80064324cc001a6081813d0008d4804808a734006a,
  0x80013300d888800a7f17e40014080138b001354802e08098f50012308156190f8c002c080b58d001754800a0803215022e7880560801e0b004894805208007cd0f6228806e4b6314004c26685c0056080033d00f2c8812c0800a850a32d080040800b5100ee6880206dc658000c09109001565ef5f400d202392002e2bfe36402e2049b3800340c12300012ae036c001208083b900bbc8812c05cf70001408001010800139031fb900340802e93041a008002b3230c00160827b830007b08006080455504509c8002364b4000160800095023034801a0800a93081920806408011ef001ba8801e0803aeb008ebc801836d2b400ce5d0070000a08000df02a1d480860b1f1000406d39b0016a2ddfac008a0875347000038810820d158001208003fd00493481c008000530357e480420ab4b000c807ff400010084a2030001e0801e08001fd080023b010d4d01e8,
  0x800425a865a0803002b2c000a20a3a0400089fd5c4003a080295d0016f8807a0603f4003c080975d00bd8c800608021b3027400804c0804b3100934880240805f95003660805c081b353000188800c1afe1000100ab090000e029ecc009a080092b50e4a080600800e2f01eea08518080102b22fc1082040800943014c988082095b5090000248012059dc0003e080023b0eabfc80060800aa9005488800a134bec004808018370726fc80080827571000064805e0878ffd000048807e0a13c4006e08029d50005f080dc24358800bc080048b06c4c0801608000530800097048e7d000c0231e4000801cb4c0018567844002e0800061583860c066080eaeb000114803e080b0e100243880101eee9800300777d8003c4cb060004247982c005a0819780024caba2001760804efb001a84804013604401e608012d1001758809608003df00615c829a090fd80020,
  0x80036d0098848034088d56500003c8066089010000c080013700f378801e01e45c001a13ffd8012419ec60012e080f78700027480120801d39138f2080820801b650008dc8030120ffc021e100006b51c7c0811803b3700056080098f002564801ec88b68003463eac0005408010a3005e9881760254bc00ca0801b3b0bddf8825808016d30361c8809608209cf0000b48012080599f015648806608001df1d95d48036080535d01bae080561d0ccc003008000ad017254803c080565d00079c800c11641c005808007cf7a7444805c51c23c001608000c1080013d06b911001a08110bd0001248006035990001212790c000a8a3c1800320800f67000fc48070180001d0fe4ccc01a080083305a64085a005cf8000220812f9b00072c813e055d40010a030b54016808140750004ac8040080071f247134805a080098f0058088024080058f045d208032080020b01d404800408001190359ac802a,
  0x80038b08003d700441101280800cbb0019a080840cb94801ce0803cb50019cc80823a79e800a80229c8004231332c00c894099c0052020670006208007c90066ec800408b97790000248026045a8800c07743e8007003277800e44bc2d0015c0802b6d038568821c1e690001ac473f980082478194003e08010870c99c880045e43a000380809b4500c7108048d4b5a0002a08038d70004cc801c0800b7b003c6c800812b3bc001c0807f61000dbc80b0080d53500218c80220800c9d06136881ee0801d5d017e0c801c080001108007510f945d001406bc240148080156b27f444805cb00fa400cc1654b4046608003e507ecc0805020422000280800175027c90804828d040000c675df8007e0805189000ec4800c081e0890000848080085c65f00008c8066028af8002408001fd670000801e080089b002fcc80a66843d8001408111ad003ad08036,
  0x53810035408042c500272880100800d8b2d11588020082b661000068804e08007090206fc805e29ed10002408000531f1058c04e044d24001408065c005201e3c0000c08001330200888006081666d00026480240806c2b020cac803804e4e400120235c000247887f8000402b29000a2081f037000474806208063c5016e3880460806f1f0033b480a208003b90045d8828e0800c61023bec80c208004fd0eb888800408006c5083610802a080790100d8848132080011b033e28800e041ac4001e080021d013820801c0a45c8004408001510800185087e61003434a4a8035001a3d8001ea22074011208003fd0800469012949000604ca7c00260802e0d007d6080280809c4900309080020339dc0034081e5270006fc806e0806421002068802e080ccd1000d7480560807b5500094080180331f0002810e840001495e11800480805d47001b08807801db7800d0080021d0383288024,
  0x9e508009218df04019808095750113a4801601d868000e6ca2440040665874003c06213c004e080038bbb61888002064e44001e080109d002f48801c08018d9002940801208014cb04cdac801808019a901bad480385dc56c004608020330134d0800e0a753400100800347131bbc801864ece4005a0ed450031e08b971100003c81220b59f003700801619090c9080482507a0006209719c1000014802a138a88004208043ed000b748022080006b08000c50a5481005024b4a0001e20909c001c0804465000e4c802a088bced000108812e080ae05002cfc801c03fb64004202310000b4032838000223918c003008e0dc006a0800d79022b6080a8104fd00020027710009c080154902316880227b8094005008033cb00da6c802208013430080108042080035b22722c801a044f98008401bb50000c08000a70a70c884a4,
  0x2a4a4001e023a78008c8f1970024cc25868001602b32c0026080115f16142080361ec07c000a080085d007c2080481440300008080051102c000805a05333c0052080955700c94880bc0b62d002e248cc7c03220801cf30041588060111888003c0825921000810801e08c49790000248086080064d4c0c88801c0cd7d0005408008290ce2f8801e08025f7017a3c804a1433d80036560974000c0806e9f008cbc8058080293f004b84805c080c42d0001dc8018560b54003446d12400503c1e8c00d64d16a801081951080032085fa8f00002c804035bfa400322676d0003008395c3000190804e02f80c00222b1af00032721b1c004c2ad7ac00ec039fec004018747c00b602e090007008003fd00ee50845e08010f12ac8bc80aeda9de8001c0801ec500486080780601b00024,
  0x80094d0593b082d003301001300800335030f9080060323c4002408049370387fc80020331b8004608001370b7a8c80a80c64bc0012082bcb70004688024843d500006878d54007a08000b508002d703a091008e13df3400da01ee20024c02f288001c2936d0000c080095f0e62088054086d6bb0000308074028ac800362596ac00363fe27000160b124c007208000b3045180802408076db00034880ea0807f15004014803802b91c00a8026ef4009a2b82d00030080064d05b9508152ab95ec007c2ee6e402000806641001f3c8046080155f014178809c532050006e08414fd000064800a024cc0007818d71000fe060ebc00040800529010e9c8252061188006208a23c00900431a401120800a971d23e0803c0545e8002c080026508003f101495100a8081a42b000500800c04fd48001c07f8f00096,
  0x80052733bf5880021040fc00525f9df0069e0800a3d00232480789e81ec002208002e3006c0080240739c800020801aa700085c804008002a502e794809006c054008caba9cc011e08002f5008f40801805a15000020800bfb00eefc801c026004000208001fd07a8f08018080d71500056080060bda4c00340803a7900207c8132081d66f00055880204e2348001608007730e925c801e0db360002a08011052657c4801a0803bd7007fa880120a8d3c0018629a2c0024d314dc00a6080004f0436508036046b0c014c08080410008d481c019910400f0075ffc002c080095f13e11c8088080128f011484801487a6fc007001af04036e08031f700098080f608a867d00002c800a72078000540800b930954d8800c0803103008340806608f7ecd000024811620366800a8bc7cc800180800cf70063e8801c06aef0008c08001851516e88054,
  0x2e41400400800ed512af14806831d7dc000622d308007808030a3060d1880463db53400600801391001a048068022654003a0800761020778800c086ec4d000060800e0382dc002216df4000081ba0d000640800565098e68803e04e8b4000a08002230166f880ba58f164005a19c0500006ad4654001e1d0a18001408000716dfcc0809a4a61b4003c08113dd0030e48068080bcb90001ac8024080006103457c800c08c3fc0094080489700171c8192,
]

theorem S0 : RSFrame.seg 52065241000000 52065241997774 0x410400000110500155040114111050415410015410514555441115555114510514504011514515414514514154541444514555154555544511555544555455555551550415554515455555511551555555554551555555555554555555555555555555555555555555555555555554514555555555555555551555555555555555555555555155555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065240991808 0x0 D0 7574 = true := by decide +kernel

theorem F : RSFrame.finOK 52065241000000 52065242000000 52065241997774 0x410400000110500155040114111050415410015410514555441115555114510514504011514515414514514154541444514555154555544511555544555455555551550415554515455555511551555555554551555555555554555555555555555555555555555555555555555554514555555555555555551555555555555555555555555155555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065241 * 1000000 ≤ n → n < 52065242 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065241000000 52065240991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065241 <= b) (hhi : b < 52065242) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065241 52065242 RSData.cov b hb hlo hhi
