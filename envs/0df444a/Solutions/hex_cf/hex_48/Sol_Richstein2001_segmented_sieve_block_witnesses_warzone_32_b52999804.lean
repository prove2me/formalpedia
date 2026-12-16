-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999804
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:01:01.569758+00:00
-- url     : https://prove2.me/submissions/213845a1-4371-4197-bd1e-2274acd31b04

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999804. Every even n in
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
  0x8002bd08007610065f5009808070e5003c7c801c2633c400620800161047ce0800a0930525000024803e083514d0001908064c8db88007a0801aad01540c806404abd400a80568ec02a8029c84000a0802195010c9880303111a8002c08000b5133660800a0800139080014b02cf3500084338ac0036443f500058080018d08004a901aee10138083250040e080148d0045548006026c58001e058e24003608067df001e60801a1e675400640802a8300a2fc80560800f950308f880068d0004003608049df003f808004263fe8001e5cf85c00500807aed0077448072080349d02907880a00800853003d38807408005db0dc21080180803daf056a20808868553000020270740018c177f400a07f96ec00440804819008ecc806437f65c0008080262700373c801e0620c0001208002dd2cac8c80044636d4001408e6a5b00002c801602acc0005005fb601614,
  0x8218ed000f50806604ad0401aa0800469050270806418e65805fc08000c70124308046062994002a08002774f36b08096054c240026031da8009406a5f000060800b0359b11c803c080042d080055d00bab50014c6b62c002e039eb8007a08012310011248016044c880038031498002a0aa584000652ce880004080bb27004770801e8b8504000c080824500150c8018020a9c000e04d5f000341366c8006e08002e700efa480060a4ce0009a81480c00121b86e8002a080015d03a4ac8006080010d0190c880c60f302400720c67680030080004303c8e88062080a0fd002dac821409110400e41ebf4c0548080006d0bd9ac804008072430011f4801a2d69a0003c080af1300039880ae0800f311a099c803c10048400360801565038c0880280dcea800020800ab50326a48022080039708003fd009571002408005fb0037c8801e,
  0x8010fd013b488038046f780048169958006008d8f801b0087a7c5000118825c1860600024080011508001c90115090014215cf0007808194990005008016093fbdd0000248014c6b65c002e0803533003090802a08020890036248020048284005208008ad00da5880f8088772d000068806005a358010606edfc015802d3bc00ee0aab50003c14e8d8011008fe8802f40507d000183a2b20000409511ad000018803205a1940022b012d000140800d8d009d88802808006f795851880aa42637c008e8f67a8005a080142128c4dc80ce01cd18014e1059840042080020b07168880180802d65004bd880180704e8007406401000f4080094f32ede8802c7a0770005a245eac00880803f59039f2480060800cf13f7a408054080236b006cd88002080e0b700071c80220800f29001050801a0691cc008e080037303ca808008,
  0x809e5100182c802208000ad01cc98804e080018560eb2c8014080be270010048022039de0001a080023b019154811a08007e1180cc880f00804ab1007348803a649bb4002a0801279002c7080660800b9b04427480e60805b1f000ef8802408000df04e6b081a8080922f0020a08018080469d0021f080243ecc28006208139910012ec8076401898000c0890ca30001208026080356502c4348030080163302a064804270f4b0009a9bda44001a0545080154af2f6002e2080e34d00024c81ce2de580008a7f32540030080076d01584c8030084301300045c811094daf4000c080083fc56bac80062f83880054081f859000940800c01b868004e0808023016e34800c0a5dcc00300804561030e3c802a099140007c0802e2d0026b880ae096ca9b00002480600b4e9403e0028244000c01c63c000611fe28000608038530011a4800603827000702301f0000c,
  0x30fcac013c087f5c500005482c08991640088bfd384006e08002e7ba1310806a08180e500021c802a01ab68011408000e3036c0080de08000898c373c8050080048104fb8c806408003d700756c802c5027bc002e0800de544248881523fd4ec003608012370c2078803a0800c25008214805c2f2d14013e08073df0007308096106cc4005e080637f00e058800808003d1022ca8804801a9a800d6080149f000edc82f006a14400a20800f430020d8801c03eee0002003206000640285d800060800ae70a0a9480380800b7b00a0948010080014b014ba4800c043dac003021fbc4003c0800be18413a4804809a13b500000c809608003050075f0811012bb10007e080092f0f760c803a0800115125a0081a00801e4f000ec081000800065170ac081020f2fc4000208009a3086308803408005290109b0805009f0c8b00001080ba02a5ec0106369cf00162935e4402c0,
  0x7279f4011e080006508000bfc1a25100cc660858000808013d90537588046080dea1002574800c2ac5f4009208024d9017c00802a164ee4006029630c00180803e6303797c801c088194005003497c008a0835cd1000430807c0c1608005c0800c73025520824402b1280008bad388003a0fbc3400301acb5c00180805fcf01302c8006071e98007a885644004805dd0c0016080241700628882240801ea1002d8080fa09e6a2b00000c81c419c61c01c008000b50243e480320d622000e4068858004608000df080038f057abd002602ee8000040e4d380006080035f00a74c806008c8740056181a0002a0080010d043840804208b58c00400437f4007e698040009c08005d50800727002689003c0262b0001a0806901002e7c80580800c1114d7ec801a0804c33001918809c0842767000140806408009551e44e8800c0800a31004da08056,
  0x5f2b0000e085065300023c800a0858211000060805420ae58004e08001df00a8fc8072a67a7800f0083afe700004880782f3bf801446d80600050042bc000e81c8db001162746e400360800be9001688800a080671f00045c805c084bcd100023c80060799000012044e6400543648dc0124080125f002bec81340800223007d8483ccbbd41c006c0800283066b24803a080018d32bfe080080804f19002ab080161f0a7c003603286800605f4c180012080ae710007a4803608002cf3e0e08808a080062b6a8eac8080befd2c006a0537c0011c5442b800180804133030e988058084ab4f000348800e502394004c01c23c007a0803847009d008010080004f080006b037c2100b40649080054265a100020081a1970020b080d609c90c001e05d5b8006608004b10726b480620459f8040c0801db311610080a80800463010a108002,
  0x1a748016a0444ac024601f7a8032801f2d801160802bfd004e348046080092f052da0800c08156bf000228801408003fb073a6080640d3188001a080080507d11c800c29db3c003408000ad8b2624803016d424003205df200066400e1c00481f0294001038d8940096080067f4f6398805c1086400148080009d08000b30827d10050080195b11003080220800b57017ab4800e080134500353080402d97b0004808fe2000900805d19001980815808093a7003770821c080015100fb4883ae0ab8bc004003eed400723d3098003e08006a11dcb048036345c50002e16e15c000e084bd8001009a6080024080015100c030806608514790000fc8080080e1c100240480400800f473716f4804e08002dd0d5e888030080078d17b0388008cd8308005e080006508de4c80f2082e7a10000588060310ad801600800d3d0ad148800cb6bf800078,
  0x8052e500674c80360d781800960805b970013348228080123735961480760800c890045c080fc08005150129d8811601c2ec0256080153701a6d0826c450f3800a8039c0800281361e8001e53636400500800fe907c06c80160809ded000870803201becc008e080157f03acb08002b11c84003a01c7e800061f5da4000c0800ce300567c80140204a4007003b61c00020a1c18001808f504500003880420863fb3000044805443bd1c00dcac8624018001d514008c9665840190080022301d724803e082e19f000080803074c6e000a60802ac5001d1c801a7961e0001c080013d011598807a081191b000b9c802408047cb008584801e080017508001eb036291003408002ef009e888044080003d31c400802a08007c916e514801c08006a30049d48162086959900003080181de6800014be8118003c080aa0000a8443d4003808059f50013f4806a,
  0x2d3fe40024083756d00024c805408340ed000054802609128000162c98bc00b008003e500721c80ba02b580017808004e1002df08030133c5000063da6ac00060800d2b024d3880140800b936554f0804803b4a0006a08289d500057c800608010850d6680800e080426101be9c807208012fd02f78080760d10c400a85c7e1c01b20800ce3001fa0806a01d634002c081386b00014c808ab4b0e00004a6cff8006808000b3080016f07c8b9000a04b93c04b2080019908001cd0586110022081fd3f00009c803c08006ad0208bc802c0e348c000c08087c50002bc800c029a6400be0800ac100bc108098100b2000c4080036d3778c8805a0801aad010464802ad126b00062029c0c001e0f19f0006408000891164a880300802405021a38809008009ad017238803208073f30196e4802a0809d3100107080642c23c80024080017f080064d00ec410026dd382400ac08021d70b9e748044,
  0x8001b700d854802a480510003e080348b00725c801c045054000622fe90001808099c7001da080201397600100023460020c08219730001e8800613d42c00ae075ce0003a0800eb703bf34807a0800e7101f4d8804008cc2800860802335002b7c80067b6b2000040800abd00a9f8803008230750001688020080060d01dc988034a03f5000681e934001e40802383071b9880fc0800185044880815c59ce0802c4120fc0002c0800e5d00693881000521e800de8863ec00080801693002b0c807208000b50382588064080dbc700015080560802ec100fdfc809aac563000320800bc300f91c80ccd3213c00180800209008324805808001f300ff3c80020805ebb016010801c0832bb700007880080845e5d000038802208046cf0038ac80120802fab016800812203424c039c0803bff008eac82920802c0908dd208012080002b08bb3c809e080009708003b3065801001021dda00012,
  0x8022671078f8805a08006d900a0d480120801ca5118770802a07c4c4007408005150053d4800a08003f5006900802c08023f900104880600800c732e5a188090080127d056ee88088080006b12a638802a08adbff00005480060803607001ff880540808a5b001bf080120800679b7dc5c8048080485b019df48002585d2800060575bc0058891ccc00ba080052706e5f880a4080ad65000f808024824888000a0807f6d00024c8012080ca070006008006c08bbc0020042004000454d17c00780987540006080f8b700465080780800287006cc080023fc95c038a38415802b2080dbf70005cc81aaa36070007c0800d6901e49880185cba8800020804783002704801e0802f810203a8801011e428000c472dd0001a254e1c002e149f4000060802597023e7480127e561000b008005f3196030805e08b129500002480eab8cb60008a0ce34c00aa1637f8000a,
  0x773a0004808007000082b07c001080801c81001cd081f2090e12b00001483161a2020004e0c0b1c000e08085e1005a688006080326307af0c805a08047710325b8807c08001a5040110801a08063eb00f65c811e080b1e5003e4083380819aef0004708004080daf500013880324d8cfc001c0801625203dfc801208bb169000048800c083d68d0000f0801e08000c7082014801e080715f0074b880080ea98800041eebe000080803a15004010801e080010705512c80720800287080065b00a5110036080202900269c8106083e7e3000078807201c77c017a080035b0260a0804e02c1b4002608051a7003a7880042219d0000808000a3025760800c0801b590478588048080041b0124e8805a025024010e080d495000158819e0800ef900a784801608003e5005a008008080094920e6f0812601dcb403f0081de85000b2c8058080124100249c80020801697006130800402f71800c68f28b4001e0345c0000c,
  0x803419005b64809a08058c70065e88012132edc005c0830aa90006d4800a78cb28001e0801127026f7c801a0861721000038802a0278bc013e0845b77000308802a0800be10058ac83de0b65a8003008023450018988004026e5000420803fd300045c801a080358f0442a88022197f3400420801ad7007470803808b92f90000a0805a01ed340172255828004a0800e1703ba14801c02582400020297b8001c080016f47454081a634fda402b001e174002408000d316f70480664d76000018086c7000c2080122900487c80160802b990023a0800e08062170016f480460801a050021a88008080511100be88803c08007ed02ad3081ce35884401c8057f9400780805003006554810e08923b30000288022495894003c0903dbf0000248062080083f013118800a18249c0012080009715f900801208046810065ac8090080008301fcec807e569040003606e73c00ba,
  0x699200096581f5400de080230b0b30d8801c08019a3003600803208050fb0016c48064080060700c48c800c279bc4009e0242800052afeccc000c080059300b46c800c08014b7019bfc80180800133109e0c800604395000320a8c2c0076080045528e12081e808000890257b081fe08c495d00006481267e4798001008054d10006188072080795d004fa480b07ea57c020202f2e0017611693c005208438070000f08032cd3304001c0861ac50001ec805403729c003274b958003c0d4db0003a0800049041d84804e080065b043020800c065bf8003008001370121c880142264c00072135c34001c182a5400de07309800662c241c02de827f20004c0801c2b12f49882060801633001384800c08029a700412483e2080612d0061e080386cdc1000100800283045c9080141a7ae801180800a61069168801e08ec0d500003c8008,
  0x827adb000aa8801004ca88001e0fd3bc002c01af9c0022080004386988080480800a99014fd080120809a7f0016ec80200964f400180868ac00460800a1300585082d2081273f00053c81ae08003a100a05080440af00e3000008800a1b963c002a4129e0003e030d4c0016082c1bb0000a8809208058b502876c81fe3536080052080496902fa248008080001d080048b1458ad008a0bf870002e08002230092648018a53ccc005408ba64f00006c80124a9778005005421801ae0436d4005c38d034006a037350000e04aa7c008a01f5400012086589d00002c801608013eb0bf6d0800205b8140010086d8790000fc803601b7e000300800cfb15270082820800191019674819a1c6558003008011270966b8807c5cb9b000d8ce5a4002d2080014b9bfbac80240b67d400220475b000029e8ccc002e26e5300008,
  0x80017f2d8328821808068e10002a8803a020694002c20a44c003c0cee5400161da5b8003208017c917e4e4801008012793050ac81d0029da4012ac643200008080002536c3b0812a09539af00000c805a08007554b5808804208001c9319a04800e082bb71000548802401d7a00010080006b098580803623d8ac006e08024dd00288880120800e95028eac800a080013959c700804e0801c1300981c815868acc400ba080050b05b040814221fe0402f002106400461fd55001b2088077700001c8060100004708000a30ae015012a0409c8002a0801e4d0144fc800e080098908efd880181837b800760378fc002c6a742c001c01dbec005a6abf7800082890d8002808000e5080059302e9c9005a080025108007090085d500260425380028080a58b000228804208059ed00708c806c08006d3002214818e08000df060d6081060801aff0b175c8080129bd401ae08475ff0004388080,
  0x83e0830004088020027e98001c01e2a00006080010f3c7d1c801e88b04800420800455034314807a08f692b000020815a0802e97046824843eaf245001625472e4000e081248b0013f080482892800030d8c6e00048081dcc3000310801832746000340801139001338805001c9a8001c08645a1000060800c080003d080028731cba9004a0806fe900065c80100803367019e2480500ef18c002a081f8250014e08012a70d640016080410b00b910804218000114089fc8032080062307ff28809a08016d9019d94812006a7ac00bc080078db805648042044ba800d8080263501e98880ae0472c401f008000e30c0fe481520cace800dc945510000208b55fd00001480161f134000480800053337d7080d80824b1b000f0080140803d6f0101f880580f41e800028b4e9400220800335008be0803c0823c590001f8805443884000140800d557d6768802a0a42cc01c6,
  0x8014cb000bf880a6081c49500017480540801e4900bde48002027380002a0a6c64000a08c16030000188008080015b011378803a08fd9c005a1bf1e0024e08004a904ed6480700800233080032b00756d01860b4618007808080e7000ac88054accd40000805bbb00006027b74000c08008cb006dc4807606e5200020081a66300032081660f98f400ec0803335010c6c80045faad4001a08048ef00188080643828a800b008000a762dc9880964d6cb400780303a4002208009ad001e488036080292101d94c801e0955f33000030803801a020004e080497300104c802a082fa37000070807202828c0258342b7401380d34b4013e4c71d000fc084430f0001188028080011502b8188008080023b00de98801601fe3c002c080b7d3007fac801c0d02840012028398002008040a30041388030080139301a068806408002a50825f08156080080507802481e6,
  0x8002a503459c814403daac01fe7d8680031810000177995f0810808a1cf50000c081c8080fabb0002d0800e74ee44005a08df200012080457d0354a4802a08234cd0009088036080615b000b44800c0807aa500049c80542f22dc00280840d6b00009c80da1107f8003a080006707e2ac805a08005d132e65080087d4800002a4d2aec002208000c1080026910bf79001a08001cf03ae1c8018081d82d000644800a080006d0a1c10801a50d30400340a392e100000c80b015d7b403de08940803541366900040d0425000140800bb70bcd5880585c161800660a5fead00000c802608003b90cf460806641310400300800a9f15035c8058032ab400020802c9f05aec0808e080028100984c801208001990171008012080098f0e52cc804a2580f8004e08cb9cf00002c80ac08020ef0190ec8024038a5400661d634000140df3e800280806ebd001c68808a0b70fc009e,
  0x80d92500367c80e20808293000c3080844f681800560800e5d0034f480786d99dc00100fe6f40026080023905c2a080066f4d54004c0851349000114804abb99e8003c0802861002930805a080017f05794c800a08028d50bbbd8803e04342c001208002bd0492e8807008032e9020e6880480359e800620cd1a4003602bb0800600801e710aea8880ae080a85500289c800a01c698001e036a44006c1477d402720b4040009c1072d800940800dc90a7be080500801c99001ac082b823a29002860852925000054808059f9140010083a0730000e4802a090510005008028310a1bd0800a0800059080010d0fc06d0012080013708001d3019f6900180802597018258800608000a308001510c4df50066dd06d0005a0800fd102718c80441ec0dc0042c31d5000880802a55010c20802008005770252a08060080019903f9208006080655700025481206d5b9c00640800d8708535c8084,
  0x30215c000608007cf0020b0802a091f3c003003a27c0042041648007230dad4003c0401e4000c2de524000a08005771295d0809ebd69bc006408002bd1a6e1480c008019b5024d74800e0819bbf0001d080d012c27000c801a380034008260ef000900801401cc88008a020edc002a063e30003677dbe40016080247906b8c880301ef5e800ae0804e8500654c80f8080013d0fb0cc8082080010d0abc488212080280301813c80a20802b4f0007c0810e29a97c001c0803f0b00120c8062080425b002258800c08228290003708046050eec002a05b83000247d7f7800060252840006156d50004e0806079004a64801a0bd6800040080028702eb00800c02bf980012cf606c001a080067f00cdd081de01df7c018cb85e04002a254dd800120823783000ccc80f20842ec90000a081ba084a55d00018c823c,
  0x8003b3005850801a0801fb504ddbc804c4404fc0006080088302014880725e659c0018333b7c003608020fb0371e880b4099c90003c080103f01e6488006048edc002a08006f10046c880080829f11000188800c081082f003070802a05485c00660800ef9009250803aaca6dc01dc03c2fc0636080217d04608880540800dfd0020908156ca679c001e08033b9001898802e080586d0298ec8026cf316000160801835108dbc801208000b30d221080ec082d985000058800a08007db01fb0c8006028de8002608071c90095bc8046080003b0732c0801a01f3e4002e08009d90040b08020021910002e2ba184005001c23400700800f4f1037f480180800e7d004464804e0b36e8002408001c935418080fc0c3f7803666cfb4c00fc4cd90401563fa51801d4080031300aef0803808018f50c20008010021420001434199800306b72a8001e,
  0x83b783000134803c08005f300343480060e84480016353e8c002a0800fad01b888800c08005270e60108080218230002a08423b900025c800a0800277443b68806e0801931001a4481c685f14003f608003df0070a482642613fc007e09e610000808000290ba280803c25d31800248590c0004e0b83837000004804c0758c40006278e800036388c7400560238b800281157580018080023308005f3007ae900482000005b0c7a8806e080259f0b8a9c800c02dafc006c080069d003e4480040802501000c3c800808001eb1e1214801e0d776800060553c4001e01b8900006081674004e0805b6700c9e8809c080112700ead080180812a870002e0801208000df02704c80780895940094080026b0821c482780802c170016e48456080755f00a4d881fc080015b011cd0804a04cbc4004e1e38e0001208017b3035ddc80b80805f6500abe48002080017b080025701af49001c,
  0x8062d50070dc80460800b153a93688212680804003c08007cd3496dc81560800e27030b60807608001e702a21c801a0808e63007340806a082f8c023a0551b801fe0800a81017fac815e2e0cc0001608037ab031134800c2b14cc004e0800943011520806206b56c005202afd80026087cb2f00008c802a080052900e1f88028584bc80020a15e58001c080022d0095d0804e02cd6c000e080159b001958804e080ad3f000b6c801e058400002a12701c001c08016bd08de348032081fc49001030801059e47000722da56c00e658564000c60577c4028c0800b23009834844c0804e0b00334c801c08001b100a26c801e080fe750022b0800e01d2fc00e404fea4012a0802e07087618807215b94c000601d808000c478710000208725c004008006c5a999a4803e080095f00217080d00812bbd00081080543babe8002602d8840048,
  0x80166916577481040800b0372aed48072282b900030d7d59001b0080931f005a108060080041b008110821607f6c400cc494dc400c003a8f40090080336707c01c801c08001331965b480489b2554002c064f24002e08137350005708006080715100164480c003987c002432ba3400360870973000030807818000174a4ea0802a138534001408013690508b4807808008dd0b1f4c81f204217000d0080003504335080cc0aba380018080122b2069b8802a0db9fc014c0cf074024a091d84500001880420806f2f001fec825e27733800080805bb1007408806a3aa34c005610000832a05088028304d28003e080224b00270480be082388d0000908044b55428004e0803c350544248018080474b0015c4808425c21c00060517e8000408006530254a080501677800006080a2bb00c634802a0ccaa000240b0bf99000008800431737000ce,
  0x805d170083b88066080496d0126e4806c6058ec005033a25c01f20804f090078808018080009d08000c102c9510070a6ed50003c3c9468000603a854005c08317ed0002d48076080065500c91880301c6b48002a081642f000a8c80480801c2703c0e481ca36bff0000c036a5800460807f8d000ccc801e472b30002ad907640072583cf800180802f090159d880060b55840018082232700015c802a08001670800481021d99001e08148fd000a5c8014081174f00296c80060fe8a8000a10523403660d720800800801c81003c688042032f0c005808075f500e9c4801e0544080038080540d037058802a08016cf09cb448036080153d000c2881fc08002c5080033501d31100605411d002280801327015ae08170c662c000462bf074007a6eec4000180803f41002410805808003a12a7260801e082a5e70008f480089f23ec0028080015d07335c8096080d2e9001068801e,
  0xc77f000220800c9d002d5480560800101060c80811a08000d3014adc80303885940078080025702fc6cc02214cda800200800d810ec878805402485000640814b7b000108814408063ef000a8080020768bc00c440c7ac006c02b5cc00b00806ebd01a43484320804b07000958808235b1ac002a0801813045600806c0818e630016988078080694f01eb58800e0a5bd4002408329e30003ec805e4f5f780150bf14380020080d44b0005c8802a0801127001e94800a08015910035d0806eda44c40024081752b00166480ac22734c002a0800509003300800208cf0e5000034805801dafc001a085b0f30001888280080062303823880ce058a3c01c811883400220fa78800ba080157d00263481b20801273000e3081bc118dd80060080758b0002c8804c01e00000660b8584000c0800d2d00a58480722bc6c8002001c7c8002208abed500006c8006,
  0xd80060000602ec5c006c080b82d00b754810e029760045295e934033c08003592a5edc80f60372b80022080044901b48c80300801b6506fb94801208002330074d0800e08004ff01b3a48006080007108000fb1136790028a28e6800320c90940082405270003c01a238007a0a24cf900001480460801a171ea668801808001c111d7c88024080005308000ad38b081000e01d46400060800517004ad880a008040f7044a48801e08002cf00576c8096bb86900026029aac006408012730af52480e0080c829000754815c185a4c00fa0800c3107bcf08048080041903a1a080089517300034111af80062392ac4027a08249430005d080ce08082fd001b44816616bdc800240800fb5004bc080a803a6500002080d25900096480181b430400c008027c5008ffc80fa08021dd002058800221bcec00246db0c4002a0a9628009a08010a500261c805a08013d92f15408068,
  0x803dc100682480a204ff9000ca0802135010dac801223ce0800504114d80010186c18000c0801ec7000780803012012000aa3af1e4004604bfc000660800115012534803c080122300b2d4806601a0d0006e02408c0046082fe150003188020084213d000218803c0236f00012080028d046e8c8052082386d0003d880600800089dd96b8805a0246e400441e56d40090baecb4001e0916305000010839a08010af0039b4831e59fb8000620800fbb53b18c804e1008e00078a2a37000040800d1f0017b8801408279b5000400801608001750244ec80146eb12c0054081362700013c8042692780003a51e0f400560800287b3c1e0800c080085f9a607880360801d8700bbb48006082d20b000050801604a28c00d408038cf000efc80180804a570349b4802e04b390008c051ef80006634c3c009608008cb1c98a0803a080138b0b190c8006,
  0x80050b041b30805a08043b500487480460866e21000090803601a0ac010a01ae7000340800edb02b72881ac05219000460801e1300384c800c080953900783c802a09c82ef000018802a0802e1901ee348044083dbf700004c822e0801e2b03ee40801208007090134ec802a02da2800ea08038d501521483ca0847c7d0000608024c2bde8013808006bb015918800808058a902db1880180804eaf0004a8809a0527040036080024b09dab880240800a67006600800c078d98003208056f3015cd48036077648018408043930085b080d2080cf89000264800c08009c741dd44800e0804fa9005db8802a0801181000e9c800a036e70002001fe70004c080080f4bcd38800c0800265024ea0800205251400481334fc006005ecf4001cd7ccac00a408002a10328c4802a080271700243881fc081a5930000c0802033f58000366f513400700803581000564815e08174fb001478848c0824b9f0002208006,
  0x80a82b006b88800e08007e100a82c8024b002e400064b91d8001206013c004e29d628002a03709c0024080161903174480240800199018aac807e083555500066881f6080771d00dca4833c080044f1d50748008028dbc00340800b1100380480083903a4000c54964c006608969ad000068802413a9e0005a04d4bc0028091dc4001ade0d18005e155bec006010c5cc00ae080024b00fed080c834edc000600445000010080c22f0001e0803e080015b00e8cc80121f07c000545abaf8001001e9d8041c0f64400030080006108000831cdea1001c08003a100a638800c022830002c080112d0e0f98801c03d800008c08023dd00c62881480836a250000788120080398b01936880c2126f640118080010f080023b07ae15005cdc03e400245d6f74006451104400141699dc00e8135b040002094f9e90000208018,
  0x80496d037c70803c219218000419c7d000480800a63008280801a080079fc4defc80fc20cedc001274da100004080059500adb8802c0a174bd000010805a0800c070b0f1480de080008908000c502cce101fe22462400401449cc00500800d3f254444804608001bb01ba38800608070c300021c802c059144001c0805bb10006e48066178650001808000ad07992080060800757004b54810a08002bd0d070080820800ac1393384806829f6fc00880af80c02160800af100387082f4080064907fc38802c0803a1f000f70803c08000a7036818804278e9d4003402478c000208e4ad300003880220803e0f01a85c801459b3e4002208000654e4d58806c40b3c001ec4c0ea8010e1e50ac0026080a28b00028080184bab70000614dcdc009a080f35b004230800e92c19400100800481084eac806008001eb00a9ec800208b090006c08085870002f8802839be080030,
  0x10788000120809401004ca4805401a424006008006f70080ac80300805897000bc4804808002d70067d480200806737013624804208003ad09d3c0820e08006a100432c808a07b6f000262c117c023e080040900391880185a523800142143d0004806b9e0002208000c7080018d039c85025414120c015608002a100b13880a274995c008a080a31f004eb080601800007abde10800a0911e290000248018080b9b700048c803c08006790044dc802a08270a7000120805a08019a3028ee4801808068bd0006b4801a08001fd180ff88006080010f010b94805409a84c003a38cee000320800dbd0061848010080a7d700024c800629703000962ecd94007e08017a50384788044080110b02266080e208001b707b6b4800e172f40014e0804f09003c0c82820801bf7007560803838e37000220227dc000608001a50097e0801255c08c00568621b004780800b5d01f3e080c208428450002ec8006,
  0x2573c00dc080024107b384809208149b7001df080a8080159b1e5ea0813c080008303e3b8810a2b1eb4000a058740006c23aeb80012080047f02b8cc814c080254b00099480060800ae70189e08016081a16d0000b48098080065300c88481fc0b9b2c013808000f108001d301a4e500800800a6135fffc80120808551000248806a6fb16c007e02e518011a0833b9b0000e4808408047e10074dc814aaa80f80008080036d00be18802a080383500a544801e262ad8001210db34006002a3bc01ae0b96e800c20c6394001c02aa44000e4a8d60003c08001c10107c8800a0803e8100045c810411f3e400060d96c000049ec688003c6098400018080092f008a3082b2080013d101fc48020ce55a4006c08434410000d483ee082545f000be8800608002dd53acb4800e026830005402f2a800540800f2504a140801e080037108004b100536d005808040430005dc802a,
  0xed2e0003008087dd00248080880a91d0022a0c52a1f000004810208019510067488202a0c5fc00a80801a2d1b8cf4802a562410006808000fb012fe0800a07028400840813b6b0005648012180a20000ec897ec00480d439c00d80803e6300044c81f6020658004202409c00920800c0719e190801c4fcb480038080260b0304b8802408010b1010580803c080d355006398801e080507100291480240806947016e2c80ca0800923007e308468080149902a120803e0803991006efc807808044bf000ea4801008133c30021cc80067a6bc8002408000b508000e3132cc1004a08665b10001fc803602adc000180800fe9541d9080d80987e0001008000f108001b70c6b41010804acd0027cb42f880038080025f045038806c248b7000fa3b1f54003e0805539001b80805410efe800a803a7d80030080040708a188801205734400042fc424002605e6f00012,
  0x990ed401780804eaf0131f4805c027614001601e840000603b07c00380801d410564f4800a08012af05e9b0801a0f86240012251168001808189f5000188802e08033a109221480146a56dc002e080040f62fbc880c8110a3800409b0688005c08009eb003700805a08032cb0005b4801208021a10021c880700800a2100e808808a08fc541000054803608015bb010de8803008031ed00bbf880260800a39120244801e1c9f60003c29da1800b417870000160800c732131bc87081bbdcc000ed85f98000608868c9000104805a23f348000cb072300016080b2c700081c8012227e800038080089f42c050800a080277f02c99480060862743000030800e08002f5007b9480c408010c10037a480e4080a0d900612c8182081cbf700188080340804177059268805008337ff000208801c0800d134c6d40804a080042d0c8c1480120849cc1000118801e02d974003403ebec0002,
  0x807e4100036880222b48bc0012058b60002a080044f00dbcc801a02517800d606495c008008142270001548030080cd49000c04803c0853a4700007c80640268ec0048bbb9e4009602c0100032080157f05927c803c19de1c008e08000ef03b50880fc0801387002a60803208001cf0113d4865e3d5600002c07d9680042080c1030006ac80581a68ec00140803c0d00d7e4804808bffc00123488d8004e080172700337c806c889174002208004931070a0805a038394001e912ff000200800b47595e10804e080a70f006d04800a08001150444008060034140002c084d899000268802acf9c4400060803f59022088809009d298003a02313c000608045ef0111d8802c080028102f6b0804e4c43fc000a0819867001fe0800e080118313b38c80186a6afc009a04a3a00024061e780018087aeff00013886b00800b2d130bb8817a,
  0x9cb577000010801608005811a7f848030062e7400780800f170020648090080128f20a4bc803c0800a99c16014801a0806485001b98804808ba215000028801c08020a103fd80801a082cf0900007480460804c7302e140808c0266a80094080006d0c22808008080078b064cd08016080008325fca4803808020b10009f48006135db8001808078fb000358807e080083f119d2c80040832b7f00014480982c351c002a0801b3b0009d080780802419000ce081de0800137080019100c9cd00aa082db5300091080c6022b7401e6080a6e70003b884f2597be4001c0314940006989df0008ab279640012083b6210003488012037c5c0018d3380c002a08013af1fe27080420802ea3019d34806222f618004c02c910003623820c000208027370c3e6080520800b1b003e0480420ff0d80002080019901c00c8016078fd800145cc96000f0080037106eb00810617f04c007e080365304af8880f8,
  0x1aacc000e06c0b8003c0802d6100ed50802e08037f1000dd4807a080142f0d1f0080940cfeb8001208000e301d0f48038d3d9ec005408b26f300001c80540806f8f0016348010080133702f42480ba226b600050071b40007e080582d0016e48630081def1000fbc80106530c400180801acf07109480240807051013344801e080448f00f870801e0825e9b0001a4803e081ec550001288030054c680046080038f0844a480ae080020909c0f0804208024d700396c801208007450071b880a40801bd71313608070080002970674080300805cdd022c20800c087f4e7000108801e4be7b4004e031cb0003c04a748014c0594e00006179f6c002a358f00001c041b68001408002a5008020801212480400482ca13c004e2570f004845f65c802ee080cfef003b64803608000f108d6008002080146b00592480700a1bec009e08010af000fa0805a0802231001874804e,
  0xc1950c001a08075bb00b060806a0800233584ba480060eed40001e0801fa50bdccc806208006b9135a40800c080139f002e1880be249744018608278770001e0837e080635f00ebd4814a844bf0016e08014cb04716c803e08ace8000c2ac3e0005e10344c0002080224f0343a0801c087343f0000a8802008001b705f758805a0a733c006c5b45c400ae080fb2f000100800c083670f0000f88042080014b0ab1e4808a08002bd06a610800c08033cb0428d8800404b450000e087a9c000a8f2b00000c080039703ce88803608003df0266ac803208293c30002c886660b3fd4006a707b9800180801e7102575880328eb85c001608001670800503022f69006206217c00b402016401aa0800a7f0adee8806a0805b1f0003cc80d808000c1035a8480323276700022322f2c001209f031900001880200800065de24c8804e07de0c001002d7ec002a08020270025f8805a,
  0x80065b0e842880482e8c48001a0800c61001874808e08000833a28b880060800115249204800c0489cc00303da99400720800335008d60805a08243730003b480085bf1bc0084049504002e08043f10026b8800c0800cb90023a0811633a264003c08003296da6fc80900808f1d0043048052080629b022de8803c0555c0004e08072e3001fd4804408019a3000f8c80a0080008b080032b0395950084082694d000aa4810408006550122ec807e067bd0004c025ea800320c2bf45000004850e08df78005604187c00760801a170c3ae0806c080a7b100313880fc080008b08000fb1bfa510042c3807c00fe08131570004f08012080159700baf4801c080274d0192b4804a68e1e0006a7ee21400504f89ac008808011ab00320480e00800b9909dc3c803c0282dc0072080562f01b7c0802e080e60900737480660302280018080071f1ff93880420804b1f0005dc80201ce8fc0012080144d0a0f008016,
  0x8000fb080011501746d0002080073700dfa8809c01ee9000540800cc7002038804c08000c7078f90805c075b480070080d20d0002288120052d28000286bfe4002a080063d2bea00804606588c00360b188800c252d8f4004c0e9ae403420801241023088811435e5c00014066368002a08009ad112dbc8022080094347d48080080978e85000010800c080044f502048800608002a5008d2c800c05f3ec006c080ce930003ac801e10cde0008e4fdb2c0146080078b02315880fc0801a8700f280801e08006f147732c805804818c003807ef44018c08004a3acf15c80280da91c00020827b450002d880520810da70004a4801e2b9b78007e68edf400840800f31001dac80a2080094f001b90801e080a993001254801e081c225000e28806e0805b49009004857608000531deb508030a4c450002808243cd0010e0802c047a580040083c8800184dbe480078,
  0x87bf1300002480360568080006633e1c004e0eea10001e0803d330019d4805608a568029e08198cb0000cc8248080039700401c803a080ef950009d8803c0846e8f0000f08008080c3a700052080221a567400a2024a38005405c97003060f9594003203404000340812a2d000558804e0a266c0062071f4800ee07008c000e0800137857380802ac3f52c0018081c30d0006d4800a084228005c07bbb0005421044800300ab7a8002809b96a1000018806202669c000c0f7fc4002a08022a300141881c8602728025c1efea0001a080634f01147c805e09be5000140800c83030128800410000431a4e40806e3195bc00341f4eec003e08000ef080055d014f81002e0800a677cb0e4801a32ca7000b21a5a9400022ff9a8005808040bd000918800801c5e802aa08002a50f4d4c80ba033300002a,
  0x331bc00443e46a40004080574d002664800c0804f0700240c801e080f8cb0039c08050080e2750008e0809a081725b000b4c80840218f40020080da71001b3480dc08218e7000714819874025c006209d1b1b000008802204401c002050752c00060c5be8000a080046906b97c8062076c300040080068318ae30802608002cf00f424802808001371614e48036855be8004452a20000349c3288000e02ef6c0088364b54001408007570568e4801e1b1b68072c2ff170014408020c3009ec88036080259d0442548064694dac0060044724001e080052fd81248805489e350001e02f94c00200800be98ad504801e69a43800521645bc003c683244000c080010d08005e701cd95007406c14c0040032d9c000e080184300fd60801009dec0006808006a103aab080340823c83001068800c1ce39000140333e80052,
  0x73b24000e080289f001280800c0800377005078808408094010003e081aec1e7a4002008004070eddc4806a080006d3b4ed0800e59732c00540802ff900211c804c0822a270002c4801401e91c00823db13806c2080042505806c800601b1e8002a080015d080017b0149d5001207ca6000a06352e0000e1c8cec000407770c000608001070800161032e5100ba08084f101647c80480aefb400080802bf90033a4801e265de0001e2222fc00b80897b2300006c80ce032ca8001c08001b705c0a0805408033ad002e98803e38dab40078080017f08540c8012080152b004388801c080019948d05080781269c0001e9c01bc0026080a40f000728808e080049300dd0480de08024f70e1360800808000650a95b080ca08007cf02889c81c4080040900890c802e0801a890018d8808408016d90094b0807851de60008c080007102e708803a88d9ac00b603ea28044a0810585003a348118,
  0xa1d6d8002401fe00000808028d9001190802808009c7097da080f6063804005a0800ef9001b0082b201c71c017c080044905df1481a20f6420001a14de3c0004118f440038087f4c000c080030116fabc8054144e44002e1eb83801fe081587100012c81261bef10004aa3aa6400186ee8740012080c0f10007a8802a027c74004c055c5c007e080004903e280809208004c70e257c801c6c08c4003c080116302fdfc803202a6f8003c9aab100034080072700a1b881220803a1f015cac839a0f5e50027c0804459001b18804808009d900214880080419080024080036d4c381080ba7e2624003408000f119bdbc8020a032c400a8080058102762c801c0801475032eec8068cd78c4006c01fd8400c029a5ec001e4b2a380036080144d0d2394802e17a3c0000611b23c0048029e5c0084,
  0x469540096221a58001008034450005e8800e0800c6100d3dc8012325078004008c3f25000018800829ab38008808075970002e88032067c4c00042e4c34003e0800f0d069610804c0263b8003c08056230003c0803231084400e438a7e4016e03a29800960801d0900278c80f0057ee401d4080374f00b0fc804e08007ed0b1aa8801c0800095080055702b3b1000c082278f001158802c031fc001840586c8001e08003734795448060080122b09471c807873179c00361e6120001e14c87400d40800e170e5d0c807eab220000040f793800901a791800200800b9b1379c88076080021d00c78c80420806a07000d68801a08001b100ca1c81ce080017b0226a8847a08000e901580c80a208011a5004f608018080052900319080241cb088007008014d5123be8801a17b73c002e0ac7e8002408011f5005190803c08146a1000348800c4ba920000c,
  0x2e9e04007207a728001008cf42d000018802408033cb004170833e08003cb0245b4833021a62400280803bff001194803e081089d0004a8800a080045d080050b0078cd0012080025fa42b30802a0802485000c9c800608006c50063f0802008032f90009b080180336e0002e0810a7b00029480540801391190d7c808a94ce180042080118d00e21480140819cc900070c803cad3c3c0006747518002e0cd80c0018090fe4001208000a704b9a8806e81746c008408000b32e328c80821bba0000380800fbb008570807c9f62b800f008003014e6b588018415ff8081008004272219288042080091d00bd8480020800209c472a080285a4bf0004a02f2f40028080062f014874800608501050001e0806208183b90013b4800c08433fd000424802208004cd021d8080ae080211300a98c800e88b39800240829fab0002c0802455b4a80006080908b00134c801208000350a1ff880480846d710001b8802a,
  0x813d470014ac802c0801e0700538c803c080d2b30017cc81ce211420000a080065500f8348018080013d19af04801e080220f034aa08140056f60002edacab4004828a0ac0030237a44004e08006f14177c880380554a800100800b6f00bec8800808003cb0379a8804c08000c701e6008030032ca0002a0801f4b03c8c4800608026f5017ac080cc080010101a9b8800e3c88e400de080085f1919508046080011902097c815867e5d4017a08015f702e2e081f60c8acc00746ab0bc0186b674c0033c0809f7d000238800408000e308000ef1c194100060802a2f003684800c46e2f4000e0801369056300800412e4a8000e0800ec300e5fc804803590c0094049e3c009c438ffc000e08032cb003590800a08248f500006c8030025f44002603487000d6026eec0030025fbc0054080444500a0bc803c5192dc0026b5dac8002e7a8efc0230,
  0x75f80001808000e5212630805407c43801a808557cf000108829c0800185009920801c0800329080042d014cb9005026ee9800721e1e5c0028080643900c7448056080064d02d35880169be4ac00b608176270009d0800c080092f86ec58800a3f00540026080116f14a9b8802e08016d900f51c8038080caed0084ac802e0404700068020020001e09d67c0012d2220001a4080a5df000178801c080280d00ca80823a08c51f100003c80a89299dc002414fcdc014a0f8e2000500ff94000a809eb30005a0800d8b3b003c80e212db48000e0802ce9002674800608005e7278870800601e20c0024362464000a049188005c0805e13002290803c9264280064081dfcb0006f0800808029230366a080340808911004b188030080027708002f901b0a9002008041ef006598806a08045550058448068036d9c006008035990083d480a208011830054b082be080175d009eec8214,
  0x8007c900f084816e5f026801824f1af4033a080122300de30801e7b81e4000c02985c00840809f6d00159c804e0c895800081001f8001e4220d4006608006ad00cf2080062fd09400180828a8d00023c8010035ff4002c083a12100012480be08003a990387080200800137141eb080060aae4c0034080c46f00a0a4806e04096004620800337356adc81ae080011bd898408014080c17b00030880541fd7d001cc0659e8000e2696b40016080082303d8f0803803b7e0003a080ec2100035480cc0965ef300000c800808c807700008c802a080011901729080dc0583c800060800aab004d7c807a080b657000758800467c2f0005636766c0016082c23f0000d880020804369000fa480103fd824002a08000e51fc620800c08005e700af38801a081139500062c803a080f961001ce0803c430c6803360da4e400ea1d287802404c93980014,
  0x808405014400805c08004e100a0288012336554001008127c900018c80248e8e4c008008001990189a480047663d40006b0e9980002143ee40012080b4bf0027808070081780d0010e0800c0802849000f18802a0800259069c248080814c0400a66b1828001e06cec4001808058c10004bc80740800d3d0018148016080001d11d8e881560803d1f04efcc81f2b0fdd800d425a0500052914154004214ed5800a29edec400844926e401040806bff00cdf4803608001d308007c300ab0900480800a7b0042b8805284e58c03e40849fc000208027d101038880167916dc00080ca2ec000c0803e0f00335c8012080021d01c9d0805a2cff740036080044533281080900d9bd00072021554009c081106b000e1481e647f4b80196d00ee40036083fbc50005708030a7ead0003008001e70bfe50804e0800d1304bb3480020535700016,
  0x9cae7c00d606f16800061ede24005c08007cf007ef4800a076e30009808019811d87c080421b28dc00180806f170002b480120b27c8005a0801db700346c803c08182ed00152c802a0f0ef80228abbd9806a20a129c00345ae214001a2672a800341ac2b0001e08152e1001a1c802a0800fbb1c0bc080060a7b5c00180238a400260a5808001c021480000e0d2cd4001808000a30800551030a05000a7097a0001e0800b930299ac80a20800065080007f026161005408066890003788006085e45300003c8096053ac000140801aa70bc04880160808c810014048026080006108007370353e100160811d0d0000cc806265c110000a08000b5248fc48014080aa4d00058c80349a3f7400d2080a41d0001c8800808001f33021b8805e1fe09c01b80802501009a94804001e98400c21d0368022808001cf080035504a60904d49bf870001e96d034003a,
  0x80089b004ca080282cea100030080017502da50800e080793f0002a48004a2f84c0038080a88f001a14809a081cac30001c8805abbf0d4014003305c00f004e53c00b80849baf00005483980800d0f002564830408012530d56fc80140216ac0010c5ec5c001204f8c000064d265c00440800fe91c8164804c080010708003d701d54500a208099290013b0803c0264a8003e84815c0012307438000408003c727ad108054335538000e0800511020f3c801008043bd001a1c80964b5e200036080007f09d26c806e7d42d800f60801a3500730c806a0800101056e98808c01a78000e41ac678008a080296900538481302015dc00f602203800de04578c00d408045c7000494803c0803e05004144801e0801997018a4082080807a65007a10808c0800a8500a6e8807c0440a000981692700058080007108000e91d19c10036080031d7130c4804808001b70da58c8068,
  0x6352ec00500800a99d0615c80ac02fab400f024018c006203ba5000664e0e8c001e080bfdd00015880120806a670031ac802a080fa5100035080f0c7b5900078031d00001001b1200020027ee00028d31c7000200800f431a6750801c4b61c8003c4c8d20001e0800be1025af4800c080065b002c948012080011500fdf8801402c8c00148081ab0031408f668055621ad9400720801a510431b8804a0800125014374801c081228f0007bc80029c5278001602b92c004e080110b2209e0800c0807e0500613880720801b651cdab4800e0800e87002f18806004de28001e63300400840801e4d001c0c803608007ed001fe880240800c4186ddf0801c08008230040c880020827a9900067c801c12e87400245b365c002c14659c00b806669c00380801e950183ec801808005db016714802e080725500c1b080b408042290021a880a4,
  0x83dfcc00360801d99010020801201cfd400120800c07001b18803e080142100196480b80808f990002f4828e05c610020a08337190001a48558084aff3000114803852888c000a501ac80008080a535001e6880301c4fa8004e02dc7c000c09c246d000014801208834000040c445800300e65c8000c01aac00042424d7c006808041350103f4800c01ee6c00580805e2700098480065f9118005a0844d8900045c802c080e3c900016c801215aa18001829807800220638f400c0080007f1354d48008b6f03c00843a9c240142080b25b000828803c068ca0005004b040000c08168ef000b98801e023dc4001ea76a5000960801faf009274802e080024108002830208c900f0d39758012208007557a597c802801da2400f0082f77f0006cc8050029d4c017274d51002ba75847c009a080ecad002838801e,
  0x3793d4002c24c434000a04fc80003008061c70005a0802608e70c00040987e3500000c801e080026b008af0803c3901f800800d4c38001c1c2ea0001e080827b00251480ba080032b02fb508038080268f019dc0803a080010d2d88bc8068141754002e1670a0000c1877e8000c08000bf01c2908080085b02100023080301c6cd0005a0ac7cc008e0800907001a40809e11aaac0246080043f01e20882a60817a010005a481d802b9440048080d1bd00015c80de0804f19006a5080180800c89640680800237517c003621fef0005ab6925400a81f918c00700848d430002ac8024080014b030a5c801e080673f01a928803e39e1dc0030080230b030ebc808e080050300e7f0806222e3f400d608003e502b740806c698b68001a0800773001dd4802a0800cfb093da0803a08001e708002390170dd00140800509027b4480840b5d740012676fe80046,
  0x83610d00008081965adc8c00aeaf8888006c0800bcf00afe08020080024103e86080060982bff000014800408296dd000c24805602ed60003c08009a9011dc8803608433ab00022c803a084c1810000d880448d7ac002320d6f4401b8026a74000c0b2f9c001c79385400bc04cc340046080e171004d58803608019ed175e0c80264d692000582b4c10011a08021c101b9e48024080072700260480240287f40008050504001201aa680034080009d0e24d08044bd08a80478080621d00058880cc036cc0002ad2a8fc003e44df10001c086aa05000168803c08002dd01dc4080961ce51c000c08019a3006f24803007506c0020080153731484c80060244d0002408700d30000388004080df1f00108080060800c5b0524dc804a18e4a0007e080044f0141ac810226e420006c0802f270303b8839c080067900323082b00722d00042,
  0x1d5ac012a08005c94f5ff0c2100801079006090840a12aea40028da1924001e0801ec71002f0807e080006102fae48002b3c030003a0803afd0133bc80080464fc00240808f59003f4c800401bb1c00480d2e4c003e08000e91e59f0804e08000ef08002c50a7a45000408009a9004c1480080836b830004cc8034080a80b0032ac801a0a6220004609897c00540802bf9001884800802bbdc00781657b400601145d4029a0800ac100315880280804df90031c8804a034b2c000c057b5c000408b61cb0000248038080048b341ee480d05dd8fc00060603480060080002908002651fe7f900540800b230134d080c20811e570029bc803608007eb02c30081fe0b321c01240aa6c4007808000e5020a248006080033b0495c0801405a578003408002b307c4108008830fe0004617fcdc003c08068e100102c806e080d5fb000140805808012532f93d080180883e002f0,
  0x80220900786c8002081cb8b000730800c08041f30006c880460801cb504b1ec804208013df00139880560801d350ac83480062280d0003a08e428900006c8036080035b4211d080380905df300002080787121f0001604a664001208013f913f260803c03b598000e0d3d6c010caa328c000e01d608006008227c900011880c608018072aaa9c8046080002f63dc808038081f13b00083080b2bee39c00bcc0e48c003a6324c0064208099410006cc8072080004f080033d0501a9005470e690002a080189d266ed4805a51da8800360866a1f00014480382716f4000c513e14001608001250100c8800e083f27500011c80666429e00046080059f006dec802609acd8001608000f100fbf48002080c487007c488082086b39f00002480b01cb5cc001608000651070e880204f773800122831ec00820faaa000bcb7e6a8009c0b63b0004608011f50d47548140,
  0xec334002c12ca34000a080044f0e51b880020228bc005208567fd0000308020087530010817558000641c87680002080051110ef64800408049d3001d0480ae080327500b550806e0864cdb00003480820610b0005a254214016a4d1ef800780800047080033b0d09590058020cb800ea08013d90104ac830817af740096080095951809882dc080007f0584808040049b00004e11f85c002602ad7800361829ec0010080c98900012c8018338e8c00ae0801b05019800800c080e005001ab8805c05f650002408039a1002d088024116c200090600c800028080004f08005fb0353d1001a0869601000074806a080049d013a88803c0800f4d0240908020085d655000070802808003cb03ea60803e0806a870026b482e80802149012a9c8178abe46c03e408053db0026ac822a38ceb80046080240b0121bc8018340e0c00148308cc001e088a643000068800a,
  0x8001852be6e480f806ae140028080204700bbbc80022c824000a008085eb00af80801202b8cc00fe0a20e0002808023c900729080080800061073900843e956e6401fe0a84dd30000088018080071300209880e408125210009b0801c0ad448000628b3fc0074080417702bb7480a008004810b35ec803c08000d30e2a0480080a072c00160800b15002c1080c808031a9007b20805e08020a100daf48036820f38003c0816f3900054080480803055024450801206fc3c0036080025904b42080260c37940058080023948843c812808008e903a8ac85be08002b3038a38800431b6f0003808001df2d60a0803a0803d7501f674805a080376100c528800c0800923003d20801234302c00b00800a1f001864802e080b6590002408024052878003c0800427201c00803c080006b093828801808085d5008508808a08089b9000594801e080af9900bb38804e07c86c002a080089b096738801202e7340108,
  0x8002bd07e0fc801208001a500c888801a8dcf6400280802a1d0cefc480722f9c400062d881140070080d0cd000204809c0805219000e64806e081d8f9001508813022759801ec080008308003df0721b103f008cd9000b6c88894001016d1cc00080336f4004603e11800062a3d8c00780801b31004d7c80060800df302bd4080a402e44800d87d2468004e39365c0072080015d021898804203a83400248534bc00060800083025850800a01b9cc005008136c90032b480160800815433350806208b22c00c638e4c0004c01d5f8001a08026350070e4816809c27c30000148154082f7d900012c8576083cb6b0003f0803843b6a0007c0800e2f0123a880021b9fa4000a0801d35001590805a37c404000c06dbcc0014023344000608092c500079080842884a800ca20ce2c000208002ab02d5b080300801307002b108046,
  0x80003d1517a082240fd838038e08018e500615c801e08017230015c0809c0803e870008b8803c0816ee30021f0801e080be27000264800c080007105b6bc800e0274600040087a200060cd9c2000363595ec004808006f1024e6480c2080029500fb208006081d4910002e4802a080e449000b00803008018d1000e6080520801d5d000b6480120800ae71bb95880020f716c016e04811801080586780240d69738049e1028cc003a08001c10800295012c19001a0801391076684805e0800f5b140568807808000530849a8801e0800f3100339c801e08dd7cd000060803e080003dd81c248034043c140038d1735c001608006a304aa60802c0992f8004008004cdae9ca88018085fad3000198803c1eeee0001408003d702e2088094080417b001d10802a080a3c0038028b14008416853c000408000ad05b7048024da532c002ab40720000c175c98001404a620000a,
  0x2a25a4001408021c7047a34802e16f8f0004e0801a87006e7c815008006a112ca5c801ea86f1800307fbac8005608003fd004dd4802208061c90004c8802408007cd009b4080140802849004688800c0f9b000070083aed300012081e60700d4002a080000d2ee000804a082aa43000ae4801850f8cc000c04225c00b4080121f00556480a808ad7d1000094803c081672700241c852c0811abf000594800c187974001a1c2cd0005808004c10070e08002080016700c90480c080a07c001c0802903000654800c08dab0d0000848026080139303cc80806c568918009a04d8ec002408009590030b4805608024a1000880804008001673acb008006080a6490002ac80d8080a2d100a3d480506547e4003408042f100794480501d25dc00242b53d400ba080280700c6e081200209200028b32dd0000201bd6c002e08000df0800265024bd1006602c994000c08008f9126a148096,
  0x1ee2d4006c080aa83000cb4802650480800043bdd8000743af4a80012b240b40024080033706bb1c80583bdc0c0008080244d021a34805a085bcaf0000c881200800653300268814408000a332c1d0813c053568028e08002ab0fbdcc82820338e801bc0935a0002c08154d9000c68806408002c50078c0800201f534001c080007f01cc7480200222ec007608033f1000cd8804808005ab02c41880380816333000118803c662420000a16a454009603e3a0004a08028f7009194809a082223700073880740801bd7001150801e3a7c24004e08000a7931bc8806c08001a3009c40801c083a55f000198800e04d344006c080457f007bd4804e0320d803cc080028d08003cb013ba1028c08629ef0001f880f2a9a1d4000a10cfb0006007e450003208000e90e6d5c8036207ac0003a0800fd1010a4c80b601d5a000060c33d400281a8fec0018,
  0x2e5000038080080f021890801642210c006c08005770077c48048081ccb10004bc8020080134504057c80280803d7900444c80140d0ef4006c128bb400701115dc008a08169990003788120059ad80098080eb01002bd881ec030a90004e020a8c058291a1b001140b5ea6f00000880de0f1f7c000a207ee800320800125012d548022080383300051080ce2447e4001e62009800540800b8d581110800a080006b08003350ebdc500300436bc000808041090229fc800408005db014a848042080035902d1e0802a8fe6ec000c080019101ac04802c0801a930276c4805e0800035080009d237a210008090a1000640700f8001808301370009788036080034703bb2c809608082bd01314082fa0888ab70000b4824c6244ec010a080540d0091608010080036d059880800c3ec9b8001ebfc15400240803a6d06342c801a08001fd007870800608686c001608002510148688066,
  0x48f990002a08002830127ec800202d06800067a77540036d19420004203274400400800167080029305bb0d01b2026678011e080048b00939c83f8080bf4d00724c803409fef0100000c8038080010d158eb4800408010c10143dc80480806ff500423c802c090f81700004c80060a70359000008800a080122900f06c806c1063a401b03bcd54003813ea84001808390770000bc80220802acd0bc26880320804291000494802e08000430ad208807e01a25c002008373c100007c800c25bff4000a0803067000ea08108081225300303080780804b3b0007208156d13ea400263b136800b408073030182008018269ff0002a1d17040072324fb800f68d5cb400220800b470071588002082f2b1000ab4807208031f7058880804e0815593000134824c080167501384481d808000d30fc9e4804208c08800060f354c0056080391d005320805a7735e4006c0800599002a34806a,
  0x21d9800c0b274d801f40800551010310842c117bd8002e0b23d4000e080010da2994080100862200038097bd0001c080df33004458803e0fe8e40028082a94d000564809e080ba7d002fb0800608019490dc5bc809408000432404a4803ca9cee4000c080052902ebfc80ec08000d308002e702f9cd016c08003f107a0ac80120800f4701c3c8805c275aa0000608051df0395e480a2080046901cdf08070087becf0000908060c61fb0000e01cd6c01000801a05001be48014080a8d700116c80342156940008080127d05be648016058c08008408002830800511005ac101ac02a90802b00824ed50000788090080ce4d000eb882a805bd180166039aa40006080122300114080020800df3007ef48084080532300785c802a0800137029b6080240809991001888806c080b2d30014c0802806dad0002a08001f71906a4809e08178c3000ca0804043c2600024d8fbb8006822586802ec,
  0x80007f080017f1b0e71000629087400d265d600000802eb7000a60837c5b00069c801a0bff90004608019ed020db4809812d594004840f0340058080312700167480263c327800280800ed5282eb8805a6b62140012080002908008e1067801005c688378005e02799c00a808002d70348fc80844adc3c00180d5a4400b40803bad008f648036091a569000030824018d9b0006873ba60004c309078000c0b53b0002003fcb0001c08107e700034880a8076a8801640576e0043610041c003c08006ad0b36f4800817aa34006c02d544000c0800071133b348046080ecf5006630806808078250003a0802496e5d8000c663400008892e590003205de0c003c0800d815a56fc801e080025700b8e8812c0e7580004805b310002a0801105000f34803a080089b0045d8801208079390005f4804a128f50013c,
  0x8021f1001428803008009a3367308800e0813a2d0037fc80240599140046080015b0be278801ebec284002c1abc1c00120fdcf0001613f7dc00621a48c002920801d3f16d43c8368082537b000c1c801c01cadc000c08000a301cb9c8008061784005434e41c004616aa18000606639c00180b37840084080107900417c801e080141b011a48800e033094002e080675b00b4c080300809887006c6080803cd66001ec0800d1f03e438801208002cf05fe4c80b80805a4d00347480080801b3b000a7c8070220584000608017ff013c6880022a502c000a080158f0011a080e613fa1400525141d003f20806c5f00023c83060849a4b00008080247577c800040a62900018080015d024c0080120806731000564801e0808e0006610fd1c0008080015104f18c802a7aad30004c7c75f8002408002a1020cd0807e0804e790007bc8072,
  0x808e7f0005c0801201f7bc006a08012bf0073988018308da800fc08a66750000608050afbc8000a608002a104f0ec842809737c00c60802a2f042e18801e08008ad072dacc2280393bc0042080064901c9a880340800c61012c608060545be0003c08001f30c00d8802a081355300102c800208010250013708006027ae4002a0805d050005f080580803119001140808c08005510ce9688054080014b08004cd02ac81000a6cbd9c000808011810c24d4805407505c0028026ff40072cb478000b40804dc90012188048080448300d0988084023e80003c0862ce900004880320b9251b000004811408007370101ec83fc13927c02520809a550097a0801608000ad02d8dc805ac4c500004208031d500be148036080326f079170802c1f670800340801e4f0aaaf0802608004ff02f2fc802808009fda506e4805a06840000de080ed55002904800c39c0b400bc080061f0d35a4809a08000976184808024,
  0x585924004473ec2c007631bfc000060800241080043f00761500360ccf78000e081ab0900046c80122000007ceb418801e026f5c007c1005e4003887427c03cc2cd9ac04d420336c0072084d74f0002c0805a07766c00167ca760005ace5b3c005404e684008c13c9f400102b8264004e080006d08000ad1c21b10002036f14000a04a238005608009050ea704801e0817263001310800a080059f1e03fc800c080071f0bf6c480f60801f9903fa6880020800a8b0056a4801c747c24001871d5dc002abdee68006c9e940003d408003010281d882140816579000390825e082f1f500021c80200c0c495000004804608113950002b8804408193e7000320805a088aea70000dc801637a7c000022210ec00220d06f800aa41dc7c003c080bbf90002a4801008001f301c5e48014685924001c0800b57018444802408000c508002590178bd0092,
  0x10fd20003c0800191045b38803c0e59d0000a08001610101ac80380800eb10749a480b4060cec000a080427d0003f0801408071cb00047880341323600018062370001404de58003a080097100f3e4802087007c003c0800751077d04801808415d9000454802a08088f30002088012080092f012dfc800a0ba4200084119ce8000c5088c0001a0fa75c0046080063d00390080680532d00030c50710001608092c50001d48132124ec000780801279076e90807a01cda4001c024bf40074080570b00603480be0800d2d180540814008af400262068694028a6d08e80256080220f01581c80d80866de50001d480e60847d050000408018080047f0037708016080044920d8dc803608030df004ae880140804115001b50801e0800d2b001d2c800c0801d2100e8e48052757968001a0800305009a54801e2ef228002a33267400044bb3ac006c,
  0x2a01c0004080151f01be1c80260800223015700802e08006b9005f348018080642100063c807a065a80001e453d84001e0a4918003c03a870002408004a900b88880900800de5003128802e37ab2c0012048c7800d801dc5800602a21780054080145900b3d080f84cd7a001420801b59014f1c83b085fc84028e0804fbb00086080d0080009d08000a3039301001808035e701c7d08030081468d0024f0804e080701f00f1a480260804ab10155d880100802467000d08809c073b90000e1388d4000a176400006e08013d500289480ee08000c708e9c88006030294001a0803fcd000788801008010c9013d588014080085d0148c0801e08017bf19cc9c801208024c503aa6080520203640018080361100051c803c08022ed0135e4804401ca9c003a0800359018ee8804893e4480008d09b98001c0810f0d000cc084703bb8e0001004fec004be0805c510101748012,
  0x80089f3e89448012dc488000f819cd90003c08571c3000238800608005e71b56448024030b9c0016080057700e118803e08008a50487f480540230ec004c08025e10124d480bc0803cdd002804825802d82c023208080e100039081bc08058270033d8811490d590013e08019970080c4807808040db005b8c801e07ab3800267568a4000411b04401220800655010ff0804e08016e500287c800608058730031188024080159b003f8080180807f6100b930801e137dd4000c08039cd00832c800c0677d400100d7184001801ca1c00de0805035027bb88024080276b0be7d080320837f250006f4803a0d9c08014696a90c005403bd04004c03ba3c00720800959002b0881940821f190001a0830a32bd4c00bc0830d4900022c802e13b0a802d60807597000bf480141f598c00c0080ca250056bc801e08133690004b880347c7a00004e080015d01a6c48008,
  0x80a2d1001708806a08154f10022a480060819e77001248802c028a900060089cb0015c080ecc90009288226080015d080042502427d01b206f238003408005f3357e40808c09b6a80004080059303fd2080200800a9f0091a0800a080019958ce24801e08069470004b080123beb54002408000bf06e1b4801a0800bdd09d2b08108080064d0e98a08252080363500085481a4080028d08f1f4801623bab80018080026500ea1880cc080020b025680800c08003e522e138800e0806a8d00112480c4110ea4011601b178000a14f574009008071ad00c89480261d7ba8000a08032cb0932c4805408000d329a8ac80780802f8301148480f6080002f0800611082c8100e0087c40001e08065c5000fbc804203f200002a080d6c3000bfc802e081b9f700081080ea4bf6b4006e080004959cce0829464b958004608017ff0e4324802405c25c00cc08022db0f8cc480424aeed80020080033b0b53d8803a08002e700627c8018,
  0xfff8c00c00460e4002443834c005a0801c3d003970802e57a77c00180800623029fc480540802b6900566480067eb6d0003611568c00600a8a44001a08005db08008ad0036d1005e08005ad108f6c8222083497900027081220ad7a4006a0805527015a6880bc398c20007808092cb000430804645570c0020175afc0316042e28001808059030006d8803699702c001889633400d208000b3080020b084b59002a17ff1c00260855e6b0002988058080013d015d38814c082c89f000260803008007c301ff40800c1641e8003c191290004208015370021f4804009210c0050080976f00a34c801c0800071278c4c802c0d354c00180476fc02520806bff00033882da0bf094005a08000a70d0bc0804e08001eb0486fc800808083e900151c801e085792f000088805e080032b062acc807e0800445051a208038080095f002f908022c378fc00061a9a60002c,
  0x8000530b0f4880120800fd9002a44803608033350033588064080002b09a7a080a48315c80036b9753c000c065c8c003c0800d851881dc8046036e10001e746e5c015e0800f4f00503880280800d4f0190f88012080029300750c8056a25e48000691f664002e080008908000950824110012665c34000e248030003402263800500821c2b000bd880d20802287000e5c837e8b38e8030c080050b932b308024ca65c800960806e7b00fb5c80040803ff100039c8060080112d0466ec80121a409000240826eaf0001988018d88748000c05bf20007e080050907e75c802c0804e9b00214c804e082a90b00007080a6be398c000c080107901f734804e04af7000540809f8f000648801a0802d3b0126a480cc17ba8c001cc05d3c015e1de0e8022808003b321444881360800ef9487ddc834a1862680042081056700125c800c0802803003b2c8076981ed00032,
  0x63cd8001e08006df0090b48014080051100e554801610000d31dda08800cb6bb30009c0800d21001ed8803c08000170fa980841c23a3980030c520e80028366d080032080009d284cb480966a81a800040841ea300030082a8080122b03c49082be08001750f98848022080009d25365080060419f4001a08040f7000410800a05148c009008092e70016d4801e056640001a080203304e1c4800a08002570800727006b59002602ce5400240802267001d3c803c3f45ac001c0801b0500e9f48146081683d0002188064080e75300642080b0080066517300080640802ba30010c880da7e428c00580800377124bfc803008018df23ff4c80663dadd8004e08025bd01218c82d2080332f000a28839a51b7e400240809025003d44801accfa78001e0800eef4ac30c811e08002ef00f3c0806608000650cd0ec803e08043cf000ad8804e0800727001f9c8048082fbd300029c8024080188f0077248064076b9c0002,
  0x8009f719e96c80680800fbb01691c810c0801a3f044214814c08417c00342e8cfc0032be9d68006008007f7003bd880d0180d380122652fe401f00800841008cf480260800a13094b58803a080008b0e822481a4082b2f700021c80a20800949003888810a08004eb563cfc803c02905c001808280150000ac8010282d5c009c29d50400c6899c88001e08012730042e4803208099490005388006734cd400f4842bd4006c08021e50279fc811c08c3e8900005c800408002a11b4f5c801e14aae0002008004cd037460800a0a3764000e08010f3001670801e080258100074c803a0800aed24f780816a021ddc0396037d8000d208e9f8700003482c858611c01460801da70008c0803a080134f0014c4801a0801a7b000f88801808049550009e880040801f51166260801e01bffc0044080002f080028d09068d005a040d080004080af5d0011a080cc0570d80072545d540006,
  0x80048b2e2f1480106bee3c001e080002508002411c4d01001e08036af00f03c80120810ccd0004208084080002b080017b0bc869005a08005cf00cb348026320a38002e08051710008f48008080033d016f0c804e08001a50b0f90805808ede4b0000608054080012500eb6881100802e0701b0c8824c08021f5030280800c030f5800180f29a80096080d235002d74805a30daf80064086842300015080380800e210929e0801c08000df080018504a8690042100001d87d47c84e61be8680122080111502e114801e01aa08000a0800de70018e480300ec7fc001e01f518005c0da8f000e2080254b0013448018054f84003208f4df90000588016084b83f00039c800e088676b000070804649d4fc002c08005154c9acc8088d5c6e4000208035ef05b8888274080017f11d6f0801e080486d00d4f48014085d637000274802a8e802800221e5b5c003c026454000e082bf6d00056080e8080c1e70002d0800808008bd22a3c080be,
  0x34ec800044b570000020a187ef000014800409f841500000c8006080021d00f7f88050a044e8000c0806193003530801208ca6df00008c8046080003523e380800e0828dab0001348010081aa41000474808c093c3730000148018064184006a08001250b61488018097536f000018805608dd9c00c60800cf754c4408018128e70001c0405d8003209737cd00001488a00807dbd005eb4800401ebc40020080130d00904480a008103e100422480300800bcb001e54800c0352ec0042080335b001d10802621340c000a9e21d000ae08068bd0156b4802402886c004a681658001e9cc76c0016b236b0005a080149f07626c80380521d4005e0800b152f511080260805fa10003c480060801f75000cb88016080003b0800047299a3d00200802ac5069a9c80d20bf728016802c4b8019c08001c1076ce0857214af5c002a023ac800940b7780007a05a1040018,
  0x6d761000120804c1500aecc801e2d381000080804f87000aa080702a084000300800e35003de0806208015c5124ce4803c0801cf9007dbc805e0f7608001a0807e9b00eda483ea080041b00a46081da080e70d0004dc82c40b0224001019523400606b552400240816c63000384800c09d194000c08003f500cb1c80ba09a7b8001808003d709d9f8801e7c86cc000e080035f0b1950800a28821c002408422f9000264807401a39c005a095fcb5000028803401e750000c4584a8004e0807c1b00020480140800dc7001e74801c08005510276b480020800511011c08803a08001fd014334804ab9585000280814545002e80804249b3e4000c080d837008454806c03267c009e24b6b000d608003131621bc80e683304801cc0802a250018c085ba081794b0005cc80280803e23000684803e0800059d527808016039264001ab48ce00040080888500eca0814c,
  0x1f380005608018c102ede4801c0837c630002c4804403a8a4001c7e3fcc002003212c00660802ba500151080480806a690002c082800800047080023b096841027628c584004293bd90032c04bfe80102080008901e1048036088a08005e0800175019644801a529138002e0800c950c3564802a0800b7b38c0b8806608112b1001df4802608510a100031080a808000610b9f00805208001b702472c80120bd6780044089eeeb00007080340de918009e0a9da400ae0802e930024d081d808002336b7300803208020b105dc948010080123104b474801e16ddc0000c02e818001a4ca36c0064080099b020ebc8246080067f009420805c03ee780034115380035008001bb0258e0807e0802a6d0b6c4480641642bc01e2c29458005456bd90001c0800ae75e36f88008080160f00a8e8800c080028100c050802813140000783518700012080075500396c80ae,
  0x2f2e84002c086cf1700002c803005ecdc001c44532c00080bc20400426a1728009c080c56b006400801c223b1800480800577006e2880b687083c00a6422580000e0808a0b00423481ae01d7d80224759f4003ac08b57c3000078802c0805fe7000a70802865a0c0004408001370dd7b8801658653c0074b6d67c000408002d776185c800e79d30000225aec94003c080bfcf00135c802a4ebc10009201df7400180801a7d00546480244ac6e400120800751178b7080b80801ef7001140804e080059f0279848270732f540014080a07500359c81440800e7517293484d20acd7000f0a7f8b00020025270000609aa115000014801e08000530800709035409000401a5800044251f78000a08247090005c4800c080574d00048c800ea664b0009c0647d80028667f98004e08017cb00aca480020688480004,
  0x8086ef000594809c080833300036c806008188b90019ec8062080069d04983881fc021750053a706a94003650565000061d6a54001a080092b002c30801229151400066271000004080221b0be9988050080988100d16880241de19000dc080037184a458803ea38b6c0046080bcff0002d080b4baac9800802148e800063c6b3c001c0800649005e5c803008060df000b048044084a4e50000ec806a046ba80032043604005a0cc710019608c1bc100003c802608018eb00308880180800f4d0c5668801c078870000e0805d6d0009a48018080685d018104807208001191eafc08084040c88070c5275e00002048e2c0004ca134c000e0826ecd0006e880640807af9000b108006088416300015c806008003d702349c80720800355006f00809c188c88000e8dc3dc000a0d24c8002401bb70004a299ccc00c4080009508000e30eaead003c,
  0x800c2f4ecc6080240800125025878805002352800967a4bbc024c01e5e40018082218d0013e480e80949e0f00000c801246e930006610effc008a080232f00909080240800aab20f4a8805aa9ee3400d21c1df000480800151080015b02e2c100e602da6403fa08000fb6e4480803203b854000408204400380a3dbc00460546480002082742d0001cc8004080103f0f5bd4805a0802b330077e880f6080443b017f348068080c42d004c9c805808022e506eea480ec0801de101b754802a08038990049c080181bbd10003a0800a390035c4802a84ac0800508a27680024b725a0016608133f700024c857e0801159021d8880601fa5180084094fd6d0000108024cf84c800286b7918003c187d40000c0802ecd000bb8803e0c700c003a0800f0d0c6e58803c080044f012840802c636ad800182baac800540800905034090802a08007b53cdd3c801c,
  0x801c13002310800e033e2c016e9e825800ae080093501330c80245a1e5c009a0800d81019c20806c59431800689738e8002402c65000460801bd700a4c480308e1ea40048bbcefc006ea08188001c0800cb9005ee0832c0800869006bf88096148da4023208009a3004638802a080015108002dd079f5d000601bdc8000c0800ec301ff80808a08001a3087a1480c2d06fe8009c080068326ca50800408004c1017e38803c4b93f000180a1d00005c080cb05001b58812a0801dd700081c80d224f150008c0351b8002842af980036080115924f2dc801a0800161080017504df690060080059f033f38807808004a303c65880186a3eb8010608079af0031748228080109d28ec6c801a65d898002208029ed086c4c826403d7c40140105eec003019f24c013e02a350000c0844d800a8080035f17aea88084351700004e0801c8b000a648022,
  0x313850002202dbdc00060806be10104a0800c0804a5d000768800c50a4500060047130003c44068801da99c234021052b03c002a2cb47001ac080082300267883cc7f6fa00006081c4950003ac800a0801a170012c0803e080881b01125480941d004c000e6f94000046080008308001cf2c84dd00061ddaf8002c6a0c10005a0878abb000044802e0ae6000048027c3000380800e17002900801e080154301c12c800a080052f1e6570804209ecf400c20804625020488802e7718640060235a64001e080008308001991718d1004a08005ab0a38d4801008000ad080014b01e5650008080010d17ea0c832e055d1001dc109c2801380800463739e98805e3a99740018080370100789c800608001850169508018080d55f0017a0802a0801ad500954c80c20aa91f90000088040080585b0041b8801808978c70000d8803c080050b0048608012080009d080010d028c45005401b2f40072,
  0x20ff7c009815a99400100802e0d0006cc801213a1c0000e05338c003c08018d70246ac801c08000b30740f480300804819003d44801e080013904a5c880420807c3700153c803c0800e17466d7c801226221800500801615000ea8802a080265906748c800a9df830001208008dd49545c801e080982f0005708002080b0690068bc804c0a161c002a08006d90029a0800641fa6c002a080004308000e9061f81002c08376d30005d88042080333503f8a48030083e7e30001fc810850896400161706580024023640008c0886323000028820a33e82404d4100004714f8e480a088bcfc000e080118d01be3080840811c0300047880600808d91002558802208002e3c0d13480600838ec00128b78e0000c0800257014a7880861846340004340adc002a08007ed016260801208018f51564ec80380802867014ca4801c75606c000c4d73540026080275f00c0b0803c25d90800e4,
  0x8006d90258c8804608000e9011db4801408053ff015874804886993c005202154001a008044bd001180802208005bf091d1c8026241ed0008208012fd0026048014080017f038f5c801c0419c4001208bd287000048802008018b9017408809406a50000fe02d5d403fc0600d40070084804d0000fc802c0800287009b4480ba0800713949460800a0a58ccd00000c803208005b30048988010080f5f9000708800c080016108002230dfbf100481475a0000e081b7d9000464802208000fb0204c0805a80c3f4002608027b9001cc0804010ac4000440800593280e28803a0800053080010705184d0072080002b0800049087de1000e1ea124006408388cf00009c801804aa0c00200820e2b0009d4805e79fc50006e080a8c70025fc8010080481300381c80e608000b3080011b0583790078080046900344883ba08058df001ec4832a0b4fd0004c03f3d80018080006d02c238802408000a308000df0239410006789eac00a8080181d00129c8018,
  0x8038d501341c809808058a90010ac839408001a508006fb00bb45000e080380b059b58804221fb24000a0800025078000806c08009f706fb88803c0800199026850805a6bfafc001a089d38004c080047f01cc5080c819a32000220ed5ac0038080089b008674801e0268900136080b5ab000dd4813e0800da3270e28800203410c0030127274008208000bf08002870932a100563ee46c002404153c002a08016330702f8801e08005570a1e7c808208e510300004881ec080c39d000600801408004430104d8807e059f24000408149ef00078c801460185c000a66bcb8022e080edfb00039c801a199688000695a3f40022080003d133a288056019e8c00040804c0101191c801a08001af0088f0801e080fd67003e54804e17511801b408001df00a2f081dc08779b7000068810008029d5009768801e0651e40036080269f0547b080500ea070003020993000480606e0027c,
  0x37202400c21131f8001c0800af141bef0804a080017f012c748100041fdc0048322be4005a080191b0927d880141129f00070080215b00075080080804297015820806408000a7018fa88002027e140004085ecc0114c8018402227a8aa000a20617ac00c008004ff021024809e8e98a0003c6e1868003c0815b23000ad08060342e5000fa0fbe5c001a448bc800240689c000780d3c7000700872a39000150800c080283f000cd883e45fb1d00072030864006e083de07000310801c995838008c080073713be00801296233c0094082f9530000848002080b4dd00023080180875e15000080804e08000c1023fec807618ae48000e3b8e6400060230500016080426100782482720802a8900b14081c60801cf900f2ac801a3f76000010d01220003c0800af3006d688026081b5ef000704801e04b16001ea,
  0x80aa390062c0803c0b489800760809b27000bdc8006281610005a0e64fc04140435b4026c03eda400720800c4100f218800a0804a8f002e44807e080002b12d968803e080214f00f6048078bd851c003a1f9548001e080022d0205a4807208005570273d88014080150501aa808082022bcc002608006c50bd83081200802b330022f0807e0294d400220800119042f30804802d1e0000203c16400121aa0b8007808001e7345e18805a01adc4006616d79800d86baad8019e17218c000a08025190074e8807818000115ba05880d2080009d4b081c8116080a561000668837e080161902ae3c801208002b3080033b00f999005208009d901c644805405f6ac00140805e4500898c801608009890e9ef8800e0803b4500054480e429d8d400b40801d39181f3480340800e3502fa54801e36a278006054e598001808001d30125888006acf83c00140801f9d125d2c8094,
  0x80247d000e108036081755d0005c480560290180348080092516ec988120080022300e96882864c7ea40078957444000e0250700054048898005a6d952c0010081dec001e0800029091f38800c08000c7014a00800208004cf01126480e8ce943c000e08004e12eaf308072080025f033c0480580819115002364802a444528000605e0bc003c1eb0340078587ea400f602d0d800cc080077900eeb08104066b3800be05fb5c007408008bd0065ec8076080006d058488826a0f1734000e0b6a98700000880240801d4b003ca0806608029750411dc820a0801efd055340800676703c0036c6e7c8001c409a10006008008510047d080fc0800833001f6880f8080003b08001cd2918a9002e1639a400aa080025f0071c880240681500052080253100908480240800d2d04827c8006192588004a06952400fc51acac008a0800b5d002ea8800c,
  0x81ca7b000dc080820800175080022309a1dd013a5d50f8007c08004cd00ccf0802a0800e27228bac80480800883017c0481861990e001ce08a64cf00006c8030218ae4003e0813711003148802e080280d000c6c800e084a575000170804208018c1032f3c8012043318000cab71b0006c0877b25000038802a08002cf111214809002d6640036a794f80124080006708001bb22c95104a608006834d254c8028280cbc00205ce0e4000c08004490133ac803608ea7f30000108066d1958400340805449032c34800c1fb144000618df08000c08006530b5f20801a0802a5500237480160801d6301ab80809e080163d007144800a01d8b0006844c4e0025e080006103aea480f608045d9000788808289d054001a08000e30800151224481015c080f02b004b3881369ed3b4008408002ef49f3a4802c08207af0002a4801c08000a703d05c80b407ca7c001e03f8a0006003a6e0000e17a65c003a,
  0x8000831f99e0800c0800d0f003c48801e080a279008a9c809c08002871873ec806c0800191033d8c802a0801d9900e17880320344cc002208012df000d80803608000e308003d102df55002c85be2400c008221db0000ac81d411367404900800611005c1c8012080178d00999080987685e0007208402a300040c800a484908000e0cac040022112608002061b4e8027602408c003028e824003a080044f46d0e8800c343650000c08009e3104d788030080663b0022f8807e0841039000234800c06e064000eaab76800a643d42400a808001b15a9b04805c0480bc0040094ddc003804caa4005433be4c000408007e102424c8078080de830024fc803e0800347025328800a08006c501d3948048027e4c0032080a26b0004a080ee080380b0055148018080028d00a32c8054099342d000024802a080259f000618806c0702c000cc8207b8001e1e0f540116,
  0xb4cbc001804640c003c11be7c00d0080296900057c8062184408003c233660000a0815fe900012c80de0e1030044a08053f300cef483a208001a502bcc8802a0802c590017048012080069d018240800c080007f01ff3880663f2bbc00141dc3cc001808002f920f9d48022080e053000cc0806e04724c0012080446f003d408046080034700fe4c800202dcb0000c0a08c8002808000d30b66b8803001be58006204fa9c00364babf8003c3c3a400024080032902ab9880c0385528001232b75c00961a0d38002a047254012019042400721e353002d604040c03f60800e27001048801202053c0028080082755b87c80780d9c4400140d7a5c00520897f0100001880180bdd38000c0800bb9003660807801d79000b6b9513c00f6021b48003c08003fb080052f0071e10016198da4002a,
  0x2fbc6c007e0288380024080280d0400c081f00801cf90af6e082120801e8f0030ac802208017a500b5388026023584000a08003710156d88056080044f486af48046409c2000360800de509e5bc808c5e8934002411546c0078085008f00028480880800641007b24806c50288400f203228800040820eb5000150800604829400c2080007f08000e3025041021609775401f008000b51efc9c805c643804000a0801ecb002c88802c0800a9705f1d0805e0803079007d0484260800025080022d3fdba90008080445301f268804608001cf0091ec801a47c7580024147e90008e0800b1104112480120802141003cf0812e08111fb00013c804608001bb08003f100871900082727e8003c080004907c4c08004080f1ed00145880900804627004fc880140802921000c108072627e6c005a0800c3101f2c8800a31182c001e08007790057788020022c280018058298007c08008330c8520803c0664c80062,
  0x8035d50584a880f4100006102e3808006080dc27005e7480960805fe700421880780803fdd00cfa880180800e5d0cbec8800e080179503c20c800c0834867000604800a080015b153420803e0691b400acb7bea401e602814000200816f61001100807008002e30058e0806c080701f0008b88032080009506148c80309660a4001e08000d308001370e526940960807c6900132481540907a3500003c82ac080011516e18c800808071cb000ae4803009d9540036080004304ff40803609208400040dcac4004e0800ae5020df0802601ea6c008405fb54000c08000fb019d24802e986178007e080bf3300116480680631ac006005c7a400721f5958007008004b100ff7882dc0800b65004fe080260800dd5015be480660800935022b388012acf7ec001e12bfd8001eaefbb400340800167080019100f90d007e0800c6d0019988014186b20005408006cd03afb8800a0801fa50050ac81e608005150082f8804a,
  0x8007610ddd54800e045e080028084512500019880028a16540042080690d001a90805a025d3c012602615000720801db300b2e4805210ab080108080069d00bef8802c08b3cbf000020801607d154003068c04c006008003a90048848102080049300bd9080e40840b2f00007880180805921011088806c08002230a7e80843a08008c3003344804001a1b4000e0d8430010208144e9000424802a29252800420814093000934807208090fd00461080241b332800a201defc00404420d400bc03b374003c080025f03406480e408005cb0261c480541cfa24005408009ada0f36c802e0805273009b40801e080170900beec8036939e58001e0bf214001808004c115dc8c800c08000bf02a78c801e08041f3000b888194b39e9000340800a970589f881b2365a2c00dc08007e1065cf4813add198801080801931011cf880a00802cad002bc8806c2310900014,
  0x90e49000060e37cc00c80399340022d651b0004e08012bf004614802a06ae6000140802527006da880100800101012d08800618e3940078080038f049794803808048130037dc808a0a2c91b0000088016080040700ec0480540843b3d0002348006aa6388001e08187210003fc8030080008308004cd03468d029608000d308001c1037a51000408002f907a388802c080043f003f5081082346400088062850005a615504008408073930038f4803e0dd1b8004e73931c00160814ea500051080b40801949002838809c094d7003ec0823dcd000098801c100000b08001158160010050495f2000302c2f00001608001f317ebfc8048080669500024c804891b2040012a0d4900032080020b0156048060081638b000bbc8022c0bf28000c08000a704779080321e1c6400040801a210010bc8092c1a38001e605102c03ba02edc0000654831400300802db3005c0c8028,
  0x75fabc003608e35f100004880080821fc1000f9880460801d7d00417c80203d459400c608007cd8a0040801c0800a3d03cd9880261e679400281f2b7c00240803fd302d0fc805a08000ef080018504cf510008020ce0006c2d32c800222c415c00248213c4006e08002a10597e08048080df330012d0803008009f713f150809682d8cc00b2092ca0009c0803847049b48813a90cf1c024a08fa600014080189b06b31883a608b8ea9000024803e08036af002cb08052210c6c005003d0dc00a2080018d04ed88800a17adec0032025c70008a4d4df400a204afc8013c08000430f50a0804e03b9640024082705f0003b48044042094000a08007d37c98608014080a331000418805a050a2c003c31421c001008250eb0001d4804808306230000b4820c02736400ae08039bb007c4880c00801709129b488354080033746d18081d451ac480034,
  0x8cb7ad00002480360807361000678800808041b7051518801c080673f01da30802a091c74100003c800e08046cf006a6080300805ba30002c080520800161025cbc80180801a6b00c5648054034bb400081e0c44007008005db00c30c803807b10400222836e00020080033b1cfea080280805afb01047082ae0dd9b40396083799100014880180656480210080439302b3b8803608217f900088c80584aa84c00020800dd35456988040a9e978007a4a9944002204b06000600800517d837e08032026e940034080368f01a64c8012020850002a080021d1c0fbc802a119f2800360804fb70118ec801e0801c8d0797a080962775fc00c8c83924001e0808717000788804c2c5050002c1921a8007c232c8000f2080ac9d000d1c81b408000b304e69c84a4080b65900321c8048ab1f44012206d2b80022c6225c0018080c3650041ac802c0811fe300028c801c,
  0x2f0ac00066066d8003c08000f10800119446f41000e08001b70e4344807c0802ec10ad58c809e562bb0000c08122b30001888006080010f083b0480040389c4001208025bd01b12080c20889f4012c15314c02ca0801d69024ad08606080663b015f7c801608033470015a88012081779d0012fc80020809e47004b10802e080637100f8048048080060d37134c80020800101080011b00e2a100a60807861000f0c80480800095033fcc80120800151063c6080060538d4006208011c507ca508010045b10002a0800761006324800c0a804f300000c8020075b8c001e0808ca7000e6880fa578b44000e0800e5d134dc880040801a2f0064b0800208012df03d9048012080cd09002668801c080006dd1a33080ae4cc61400ea22c260019a056b04061023445c001813aeec001e4a99a00014080130d008cd88024042310000408002bd8c8b48800e42097c0048097dec001808006cd4c780c8004,
  0x808981005430807414dfe800c6081058300022c806a08003f50058f88044022760006c080061fcb4e18805a080035b0067fc805e0804409002868804e457e5403480fe0ac010408010790579ac8096084f9af000038800c0596e0001203458c00c4031a1c0320080a29b001b6480341bec34004423bf64007008065210065048012065c400024080032900901880124798bc0002091f7e30000108004081146100019880320800e1700866c8018081a82b0008cc80640802aeb00252c807e080f689000210801a0800ae500c13c802e312ae0000208867b900004480e20ff018006eb8f5bc0124121ac4005a08001a3030fc080e00802419001280804e0801e1300716c83587610340188080ad3f002c748034048d440014070a3c000a0809e2700dc80804408f25b100002880ca177174008a0c1c50002a085864b00006c8062061fa8001808002ab0103788022,
  0x88b9e500003c8014073c1c001c7592f4003804e6ac0006080018d056ab8810635d444001e16a610004408004c7573b188072090cf7b00002c80ea080127d0016f0801606d07400321342a0003608ae2ad0000bc803c01f4e40004080089b003dd4806008003cb04619480320859a550002b08010080083f00cb70800c2aeef800020801dd7000d0480302c05f401960800119080022d058d89001a080395b00d0e4804008000fb08002870bad15010e08014a1006948828e088e47d000084803e080c8e3002420801c61b67800989b86280010081b089000708803210999c003a0801337001f80839c055ae8001e07167c006e080871f0004d0805a08051df0008e4802a243698003c04f69000185a7b8000220802141007e6c800c7ecef4002c374b04002a08005c924dc1880128fbdd4000c080031302202480640876dd500012c8036020718011c634c700010,
  0x801b470049d8823a080081562584480a6080e72f0003d880e4089715f00003080620fcc4c003a080b50d000a68800202e3c4003608018e5001318805a0811bc90023ec802e08006cd00a0c8801295e224003e777dd8003c067a20003a082726500051c803c08000a308001cd16f8cd004205a3900038029cc0006408004d501d268800c32cbe000127805dc000c080263b036aa48002085be00028080690b0111f08042080055134a5bc83e608152ef000200838e11e2b4008c3eac6401cc0800dff464d9c801808074b700050480020896000046c2f96400140831f4f000764802e12d1d0004a0805413001b04810081a4ac000208042070172a88030114ce80016036d8c0044080738d0089bc800a162c90002611017c0022160aa0005c0880a0b0000988018304ad80052081eb0b00030c860e08012370070a880a8081b9e30004288052080018500e5748078,
  0x80040908d550801008a04b1000030805c0cfe68016cae48600042080059902234480a8080008308001e706f59501e60aa70000e66725e400f608004450118288142a1418c00bc0809995003f348046080340004e0806785008844802c4308d4008e8d56100032086ce401120fce88000e0b0c14004c08056ff017b2c802a0804945026ca080aa080122b0140b480480800757b6414c801c030b4c002008057ef011a3480060800a21053fa8802e24540c009e0a6820006c02cc68015608070570007f483fc0808ef700064c810c0800d6901127480ae080044305b410806e084333f0001648072080014b00eb30800408177e90002888026086407b0001548016084750003c0a1da8008408003b91e5c10800e0ff8b4000a0802c8102f040800e0c2cfc00060808d5f0017c88046080438b023c4c80780802f4100c6b4802008cbb810000648058043e3c028a29c39802d0,
  0x60a4400064b2070003813ef20000c0807a7d00c48880120800ec313a254801e080044f84fb4881d8db3678005c080a40001c08ba6cd000018844c0801ca3001730818c08001e72dfb4881360800259094dac802a080110b005b68801408000890da930804e06383c0018080049d00f1dc804208d2e0001e080712100158c8054080178d001d6c801e02998000520802e850106d4803c16008c001408080ab00947c803a08013430398e88012085784700003c80180560dc003c01bc0c00a80af85400380800c89001b4c80180ac4ec03460800449005280805008001bb0703a080cc0800d010bed1881e00808341001168800a136d64001408019790128b4807c2fbe9c00062419080030095b0a7000018803c0803c650009908038080015b84140080540800577004e68803c080083f250060816008001330287a08108080351d01c7d0800208034bb01534c801c0800061080015158d4e5003208144250001308090,
  0xac9e500028314ac0000c1ee86800fc080002f2d8af080c208053fb000f4c83e85c784c01e21f8da8000a94ec9c0030080156b0346ec801a1a71f0004ecef1ec0016080c7070001388014080002fb5d200803a080d2a7007944804e10fef000622612bc003c364d14002a1a7ca000780612b0005803564002962721940012719bd00004096e58006c10d010000edd96d4007210fa50006a0e2f8c003032a5ac00060800a49006990802c2e7f680034081ee09001170800e088a7430000448088ad493c00c80bfe38100000485d00805f3300059c803440c614001e08006fd0f0330807e080024133e8d48014162fc40034bb503c001a08c2900112080565f0072cc816e0804bdf001110800608017771ed6d4800e08146cf001958802801b168000e0ab83c000c08e794d0000448004,
  0x1f434004e08b2fc300001880300800cbb38bd288018079278006809fde80016276f3c0048216c84001e39f5100008080092b003520804608068ef0170ac80140801fe700c6ac80040cdd1c00a83ff24c00842dccb4008c0bfce4001e0803ad505ad28801c0803ec50078c0806c2b7f2800b6080a3c7001124805a1428b80150080c8ef004d6883887e62e8004203e4e40018653544009e08006650aff7884d80800059a2d848801e08008530022ec801e0802353001e00800812ed10000c0815e510009888004035910000e5c0894001008004190154a48074821d4c007808007ed2dc4cc801e08000c51bb980800c08001a397e928800c04ab70007608002b308ac54802412a02c0006080357d0047d08008080064d01fa0080480810cd5002a7080360bb1511000004816208066d10007408154082301b000588800c08003ad00c180800608172c0032,
  0x800f07193084804806242c00101c8da401dc08be09d00001c80361cf7c0000c99932800c6080fa5100029c81f00800985005ff480d20803217001098800e08075b501a1d48070083a95b0000b484c2d3f48800140819afb0002b080061f1f2400040c296400140801115009e148022080076d002af0800204d5fc002224814800560ea34c001c083e917000594802a080d943002b50814605aa3c000a07deb000b408002ef0400388098088ac800480800c892886c8801c08005c9177630803c0921780074a87e5002d0080110b0010d0812c0800943013e3880280fcdf80096643fbc002c07c9cc037208000a30164208010080009704f740804a06d86400043ec7fc001e080def50003a880ec080044f003c70807e080089bb09dac80d60820b4b0001f8800608002c512db6c802a63f888002a0800955005fc4804e081ef890000a880f808014e700f0c88022,
  0x801b250016e080920823b0f00018480a2143f9801669b331c00321e7438000c08004cf0203508018080033708003cb01a9c10108054190004c08011390a4e38800839dd080076080eaf50030fc80d414479c002e0811f63000198803608f3721000054809608011271d9580825a0800fa1001184839408002a500acbc80129faf80001805b2f000121f476c0018037bfc001a08000496f9e38803408001f300732080140865195000088803c37ef40002e080bb4b000b34803c06ee2c0098083fb5f00049c805808092c3000b64802a080028301132880627204f4007282355001e6080570b014024811829d2640054450f0c00800282bc017a08075d1019f58808e080287500909c80c6080f5210007b08006a80414001e08018d1132588817ac3be44032c04a654003a08017b3002538801a08a440d0000c4800a080013d673980802a0815d630000b480721a7888001a,
  0xa59fb0001c0801b73118098800c03be20028a0801b2f0f832c81ea080a349000ca8800e080658f00128c80425d46e8001808002cf00c39880720802ba5016f9c802807d43c00020800e870092908012058234001e029830000a01b5ac043e08001250e874081b808041e7004ed0803c0cbc68001c02dba000140413f8001055159800360429e40006083010f00006080364afa6c0008640604009408381bb000084809806c9bc008208009fd8c09888012292f140018b71e2402360806c29005ab88048091ac8002a0806557000efc80100800ad9007f8c8050059aa4001e0800e3b2d26f880640a6e600020048b2007004927e0002a4bf87c0006981c00002a059e74008c1b11a40016080939500271880260807ba10002ec80100804091003aec8060080198101f494800e2093e0000c0633080034,
  0x37770800c407212000329fa33c00040800e27042384800cc57e4c000ed0154000100801f99075a20809c45fc1800320801ff3002b0c801608087a10046f880480800e1d0014b8809e0b9d90300000480d2081c369000d78806c080011b06b3f0800c0804fd90003388490080006508002950986e903ec0833131000080801811e01000420c05740006180000d2ff6c0801e08008ad0814fc803c02321c001e080201d002350805808001151ce360807e0801855005784802608000e9080018d0cd8f9002808ec605000018802407af400006022f44001203f3f0001a08b2c3100005c80060800313c8545080362d89ec0034080254b0043bc806801f4bc003a052d5800321e688c0034080134f0020f4800e8aa3f0004c081bfa10004088108b27cb800d408038c5050780800c080127d2863a8815a0a2263d00000c816e0804601008628804a02614400040800acf01d55c800c080022d00af5c801a,
  0x3153405aa3c0d68007a09b7bc00180801af300dfb4805897d9f400260dee180016080007f08000a3061fed000208005cf012ff8807c0800f4d002cd08050080057735d2308082080187f00122480322665780022080d1d700432c804e08000a7015e28808608014e7140c54803608007ed313d9080404b4e90004808008bf40f80080545a9f18023007cdd8016008fd18003c08000ad080020902bd41010808006f11470908024080263b0018d8801205412c007e025a88002c0826f8d0000d08036083ba1700004c813809285401203753f400fc52e154005a0818f05001508806a1548840012500fd000d20349bc010a87e90803600800c91013198800a080136d03c36c80720b0ac000120801afb0083f48062129e4800340771f0008403c97800300e0808003c3d239000620801a69010bdc802e0801d35024e1080060868bc003e,
  0x8007eb567a988014044e30005808000c702400080540802ab90079f8802644456c01682de63c0436080093503c33081046ca748009a8985cc000295b79000a00802345020d90801808005c90b4a2080029a45fc0016026310001e092dfc005c03661c0018080095f00f59c80100801d9900726c800608001610a1220800208002774217bc801e08000bf0637a0803038db000034080a17d00031880500803b03003c68801603b1cc00543553ec00c0024f54000c080044f008634805603cd60037c0800047086088828401d320017a0802cad0055fc80a2080061f1a51d880c408004ff003a20800ccec628006c08004fd0854d0801811220000aa08500390000448028540654002c1c99b4010ecd4c98000a0de3840020051a54000c0801549000d048070346614003001aa6c00260246d0004008486eb00039081b2,
  0x80207d05a8a080080242b00024ce6ca8008e0800cb3754fa4806608000610c8d60816e021114000e08000830800223071f6900242e83e0001008011a7052ec081700d72a000700a5a80019e85a9dc00de080018d080031d029299000211cbcc00520802a89007860800602790c008c851894003008047230003f4800603d5b00010080a09d009ab0807808032f30099c080629b4c34016c06594c03540a928df00000c802606565000120503d40016080429d0044a0801a022edc00280f8c7c00145bec8c0024080055d0a30b48030080d711001934813c08152bf0000fc83740801505009be48042b146e8002e419d54001a0804e19010798801e0817a0b000b54800408000c71942d4804216a0d0000e08035ef001904806c08063c1002d1c80c40801795007a7c80020800b3f045dd0801206fa940070604d34003e028df0001201ad4c01ea,
  0x80478700170480060800f67001020804ad1984c0046080010107020080080801837120f7080460800ceb1e198c80680801cf300b2f4801c4364c400c608003df007530802a1c1d84001408150e30001e4800a080a1c5000cc0805c080673f01dae88244080004f09690080089cdb1000600e9b9001260801459159c0480c608000970439b882200803599032ad882cc0800065067e808022081b5150011ac80301f2d14002a080037300c0d8800608155930000b4800850236c001e0822f910004d08028081d20005401a3e800ba115fec003c0802c9f00051c801a391478001c0800b89028f20809c11f0e800a43d0de0006408006830762d8806c4185c001620648b400aa0800d4f0f9758802228f374004835bca4002004cd8c0028080003d08000e39a4d6d009808002dd1993f4806c3634ac00125ce798015c5027e00496081a77100141c80200f3fec000a,
  0x800397080045500480d00020809017000ea8801e06f73c001c0815a9100018c801208019cf005fa08018174150003817b240002a0805ca702da24804e2dc71000183c7be0014a04af8400040817ffb00165c802ad35630000e1c41a400060803d0d06213880161fc80c007e5d83a000683d1a50005808001c1023460805408000df0305b8802c0806d730070a080283e80b00060364650008c0805197000b7880404decf8007a082dbc900058c80d00800955013b54800c080a7ab00c4a480a8080329900dfec8032080051111760880782c34280018a862080066080fd9f004ab4800a080042703d75880ba04985400120408c0001e019fa402ae64e27800f408005f3003240836640cb0c01e20802ccb000550801608058d500063c8044081415b000adc800c0800a312db1dc802a08001d301553080181c312000224c5ccc000608040db0010508072,
  0x8074b901060880268d7654002a03207801180deaf8003c080101f021b10804408001510bfa38800408000b5108000803e081b6eb001804802405774c00f0085286100015480949af4040014080004f049ae484de744db000327e644c0006244be000160800943073854804492818c003a387f18001a0844e750001fc8010080009d060b1c804a28e4d0009c0801003287ff880960800257028424802a3cf068004870d2280042058f84000a0800f0b012390800e0869c23000044800a080a0ab003e4081082c4210002c080005902f2a8800a0800f4708766c8026080348b0049e88012035074002e0800377028c38807408042e3001db0802a0a9b44006a0804f490011e880b6028b7c08b80803bd101177c80120800815004da880c61cbe54000408001b102372480a20803865002b5080140809da5000da8802e08035d50302dc802a081ac5d000b88801208010a5000ec4800c,
  0xb65f8c001a56cbc00010080037700456080f00efc40010808000a30898b08152804e8c04ec4b32ec0060036004001e0b1775900000880220804a1d01c374800808078fb006a0480be13666800780214f800124831ec009612f1f80014080116f0d6a00803c0808923013568800c0800d8d005e10803a2d36540072080023908002770085090098080a4270006088094080187f10164080aaa2653c002408002230279048078080044300430c8004080127d0071c48042080c25d00088880600806c1900b68881d60e22640018030cac001032facc007e080007105037080a29cc594008406819c001a0805345019190802a7eb69c01500530a4026208001d36cefe881c40800805002990802a236804007608012fd14b590816a3ed5ec004604a37000145eef08007087bf58000e02494c00460f4320002c08017ff0114c88058,
  0x7e2a401440815a5100259c800a08009fd01c9688080086362b0000c8810e08002d7476a4481680cea2c000408000df02e80c80060800233243948801e5375dc0012021c480032080224006416d97c005012319c002e08003c7918f30806c035538000608004a9007e9c8086083300009408011c301597880cc08341290000c0800e080017524ee8480280800b295ccae480240ac80eb00000c800e080327b002470800a1338e4006e0801d89005a8080780803703000f7081080d28800382080296f0e004c8018d8696c0104080531d0048a4809008005ab006c6482ca0800a49126310801c6e5ed800a408022a300c230800a08015d7019a34801208053990023b881f42d5890000a01ef0c001e0813f07001320802a080044359f99480380800c95005dd4803a0800ceb0080b88050647618002e170e5c0092080264b01da3880900a9822f0000088040080247f032508800e2be25c004c,
  0x800d1f2e09f0814a07f24c00f008032ad0036ec8030b3ede40060898714003abaa9f8008a26fdcc000e0807195001d78801c08817d90000c080080802d490014f0805e21ee14001408021730013f48036080161b00482080100805ad300b34080563f8be402340a5e8401480800d0f04b7ec80e4080003d080007fc34e0d005408008ef245364806008fb41f00003c80728399e8006c51705000060877e8100006c805408071d1002acc801a02c4f800d20800fbb0023548022291d20002a080f3190002ac80429ea138019208000350d5cfc803008004eb004a4c806e7b29d800180800a390019a880240837e5f00041080360cd82c00220804a5d00990080184473f0000c07f6c8002cc5752000a2080cc9b002d64803a030ca80002cd59c4006408029a700c954803269bd380004278bb00164020d280030080038b689be8826808001cd040b4881b2,
  0x3abf00062080749b00c2748048954a0400300812f790001f4802a138748006ad65d7401be0850953000178828e5c1004007e0800fb5034100803008001b1023f208058080146b050af080540301f8006c080132d22e9f080b608137c90011cc80300800607002944806605216800100801039001518801e0290f4006c0b432400240802cb302c2d4802601b83000c46a8978002a08febc003e6729c80138080038f0beb38817803865800120808d7100042c802c08a949b0000448066080004703b4d08046708aec004e080006b22354881b86c8e18000a0d5bdc001208030c7000b40808407174801a01b8df801a8080007108000a3036f79009e08078970011e4805e01bab0003c08001cf14569880360805f3300032480180c43d4002a593b68009e080052f0384ac819c081ed150003e48032080933b000250801c0802ee7001488800808018c1005348803c,
  0x7deeb4002c08596bd0001dc801e0804d8103164880040803dab01bb1080420224940048085b5650000b480081910e400280f7c2c00185aeea400240a083c0014038e9c000a85990800362e44540026081001b0001908016080105100d08c803e08019db001138808208052b10073d4810208003d1010ce080200800a851398a0805a081708d000ca4801801f97c002e082beef000ae0801a080363500c8b4801e05ff5000d01130d0003c28b7c8005c0811bc7004ba080de37c0fc001c025c740264387b6404080878dc000e088228001e1bb9cc00d2114c68006408046cf000ed080140cfcf8002212f47400020810643004460802205244c000c034fbc00500319ac007c080018508002f900a8b500ae0800c834dea70819a080174100326c801002697c002c0807b190047bc80540cb7b91000004803a085390b000078800c,
  0x22e2b0001c084b7c9000348800c0802f7d0067e0804e080015d0267b4804ed92f7800061f96440036080575f0046b08122291f740034080016f013d94803202de60000a5a51540018080085d0a8294823410b474003e08010a5053c78864226d50c001c0842aa500029480080806f0d00a0fc802e8384d00030080025f0092d0803c6807a80020081cc490004188078080067f002498805a080025100640c800621d298000a08006492daa6480660ae97800323011bc002e08005e7187d28800e0806b890114648076080002b172320803c029748002c0800071bbd2f080ba49b9ac019e080010f08002e70186e1006a068cf4000c081d4cb0002c4801231f290003c0ad0e8003c2cdc60002008084cd00272080060c232c000a080038b07f20081be25dd7c0574080079d00d6ec803c426f6c000c080491f04614c801a0814fab00065880840819dff0009b08022,
  0x48eaf8005807f96800500a6018003a021b1c0060080076101119c813a08016f9001210821698afec00c44051440182080125f0b5778802e0801a4d0042548008081966f0000f4801e049cd001003424b00036059d9c00200ac2ec01ba080098f0ada90826c08000fb080014b00e699001c08083530003c08044075b18000c080253d0524e0801c08091c9003fa8800c080226301b3f0800c5bfdb80048231f78000e081459d00099480240999f4002802b7c400060823959000168803208050e300a9c4871408000f101618c80c0080296500221c805a08bc5800040805227011460806008007e10128a0801408005c91649688022074cdc000207ae90002808016db0010e080449aff58008202e92c000c0c1584003034701c002a0fdcc80018080022301a35880383cdc7800541148000004965f88009c037a400008,
  0x4f7238008c084cea70002908036a5a90406fa087aa7900003081da0a61ac0020b7505c001808149c50002a48012080406d0004b88034249fc000807051400016025d3400065c1048002a08a957d000024801a0800139046b80800a08050ed00eeec801a0c4078005aa8815c001005922c005c08115cf001a6c801c0323ac000c7309a400260904ba300005080781ad9200028080157f0022b0800e0810e2b000c64800605d818003a02cf04003e0800949028348801e1921fc006c08005c900455c8040099e3b300000c83fc033f0c00f2028388003c082b295000610802e1486ec0080080922f00185c82fe080013308001fd00cbb900920c0094005a08009eb1faea0801208a6f7b0000c4800a264b88004236e85c00684fddec000408003fd003a4480260baa400040080006d04f44080783762f000380800e751207a0800c,
  0x3747c004e49b8e8060c08000c5598080813eae654c001a85ca90000608ae98f000064802a1cf3100012082fb4f0000dc80120802d3b0006588090080033dcb82b8800c082e92b000250807808001fdcae70080780828c87000110807c28c638003c0804f85000ae080c208072e300034480786edbb4001052118400148c5f6c004019c98c005a081725b001410800608004fd135ce4800c08017f501f02c80a403595c0076080b9990008588744080b4c10043b0809e1c9e7c0046080003b08004a30fd4590050090218005886b158000c08011f53de960808608044a101090c8004327e6400660817807001a408026b94bbc00160800b4701f8d8801e6faa04004ab068e8000a09ac67700000c805a0800a49006e70803808084470035c0800c0801e3d0bed38801e716104002e0556b00038062360005412b55800160800e17008afc804a0801bd70140088028,
  0x82c5a5000194807008002c50fd0d480260800a850d6d788040080042d106758800208124b10015ec803605cf48002e2b44b4002c0cd9f4002a0800bdd9367a0803c080174101f4c881180802231029dd88008080138700441880240800a99233ba080d8083a85f00005080340803f7d0136688014056c60007005388000120811bf100069c80563f32900006085a7f100002c801e22827800547dc8c0003c08015910541a8803c087b500052989874049e080564b0019b080d419f6e800583db61801ac0800757a48e40804e08012df00165480102aab9c002602e9e8029208007c900e22c80180802fdb00536480620261a0004c0803d37002bc880140800e09001760800682541c001009467400140804c15003cdc8018583a44001808492530000d4801802bedc000a08005d108a9d880240563a000927d7e8c000a16135800380816c80022,
  0x8015c5000c608030a74c00008008002e784fd0080280800c2501e690804e08020b900093c821e180e4801f208bd99700001c83720801181009290803c302e8801740800265061b10801e02de3c004811ac440058080406700f0cc8020795fd4001c022b9c002402a48c002a086f1790001e0803e082ba450001ac80160800c89051288805a33af8c0012080003dce12a0800683c0dc0036030cd8003207f17400460852faf000048805a141714002a0dacd000961529ac0006059088001408007550bb0d0800409b748001289373c00840a6cc1100000c8014080991700a304814e0b0988034802e09804620800af1035f3480324a43e0001e081fe530003d4800cd77fd4001e0202f0000a716b2c003208018370018e88010080160f005e98800e712ef400dc646014008a0800b9902b110801808000f1010b60800e,
  0x1e8dc002608079930044c08066080c6cb000b5c801c080071300288c803608091f9003c90802c99099800060800bcb020c8c804c065cac000c1702440080353324000a08000d3237dc880683b2fe80096080164f002e3480462cc6a000e0447760051a0568bc003002dbc4034e0800293019770803e08032cf01eadc80180801367002f54802e0b87b800080801079001f2880ca0dee0400480732fc005a0692400032080040904060c803c270aac0042080076139afa0800c30405800660d01440030080033d05828c805ed5d920001208000650c0b1c804208008f900a038803217fb3c002404bdcc0030080615500038c8046080166f0707a0800602a29400180d20e4000208002d72bf1e0809a0800a75001c8c809608000b5a22700803c0806cc70008888038080141b1a4a48801e08012b9000d7c801273f928002e080010701b57c807e,
  0x80006d08003a10f32a10078080990d00069080bc08000e908000f1016029002a03ef6c0066036d48016e0800bdd04c97c85100801567004a6c80120800359015028801cde2880004a080232f111a9c80120800287009e68800c054a300040080057703f990806808000ad2f0b6081980800709002cb0804008000fb08006a1023431004e0802ea5031cd4800619ed680006080023b08002590700d5005a080035f0055388024073500001811f0700042080043f03b04c80a23f61980042080018d6c30b480ba0804a8700051080360810127000804800c08040a300a5b48044119c44006403a044000e0801843004de0821a0802f7505490c824c080028108b20c8014409a5400ac08012b30080ac802a080006d025c8080622654bc000a50b24800080802acd0258888024080043f00865080220849b59000174807414e7fc00785da3c400541d40f4005208011a1022e488270095b0800540232e0008c0800b51124568805e,
  0x80014b01668080aa084e1e50002cc82e2080161b00101880de7c38040084090fa4009008007270369a480d608003fbac5c48809c0804243010f208018080661d00207080020817551000134808808000c5016a1c802a08ae89b00001880121490c4000c2c62ec0024080538701218c802a08003d72814f080ae0800c1100293480ba0804be50212a08050080016f080033500e9c1003c123d8800040f2ac0006c06eda80056080103d00313c80060828c4b000790800a0813297000bac806e4a08c0001c0808eaf00409881ce08020b100d6d4859a0800607013098801e0801f01000eac803e0800e3b07e400806c209678002a0801ab100094c8064080044922ceb48098081c5490002148006080902500137080ba36b3bc00940801471007944800608005f3c1e6d880504828e800240812a37001dc08010081c09f0010e0806c080b5ab000948804a201d0c000a02d42000080800f290128908018380320003a08247850000e480c6,
  0x1a07c000960800eed053d54801208004fd07ad9080141e36f80082080026b00f954800c08003ad03da04804408088ed013d8c801e0838b8d0004288004094c200092080268100641c8042028c78007c0814f21001d408050080021d02dfe0806008000a3080052f01c361005a0f002c025205f218023a0800b658a9604802a0801f9900244080dc08001250271c8803c0800db70064508008080bcab001880802e022dc4006808122ab000434848c0803bd70003f4802808001cd01e23480304d745c00120804dcf00037880600802fed079578801a0204f4003408002d7998cf4800208000530432b880280808e63000228803008003d122cd58804809ded8004201ece4002c1c01e400f0080029307684c801c080cfef0011f4800c860d2400300dbd14000678f990001e01ba74001ab8a120007c0800ab500ab488006082ad5700027c8042080080f305868806c08001fd3a4e80802c8c68580154,
  0x800f25015ea080186bddb0006c08016e104a0e880563892cc001e15d7b0001e08007db1f111c805e3fed480138023cb8045c0800083080011902cf11002a054a14000611bfb000140ddb18000a0800337d7537480200c7024001208787ff00007080184feee000e40801fbb005668800408008f9001a70801803d320002c08004498a6dd880a25c9684003c080753d015fdc803013e56c017808018df05433c813a08009f501248880e2080173315f09c801a088bbc50000d0801cd5ded800a2043fec004e0803871003768805a08096fb00423c80b60809557004e088072bc962c0006382918003a0808a490010bc805a3c48c0005c18914800f0080e46d00212882f8b7f888000808005bf02f2e8804608001d3d08d8c80064c90b0005c0845563000118818408091d90123f08360080ba7f0041d080140800329147ec88030072268002a29b7fc003a,
  0x8022850006f4804e0800f170eed20805a16dbfc00a250c558001c164c10005001c9700018080033d0648e08012ab3b8c001e08004070080c0802820175000140800c9500999880480804e950014d88034c5c8500056080011b2f2204803601e5d800540815557000a10809008008e9005bd0800c02c2e80132080044903370c808e035fb8001a08113ab000f3480ac4dd03c01520a78e8014230a584013e21160802fc08ecacd00001080a02efa100038048980005204d9f400023568d8000c080007108000e5022e41006c54200800100841551000048807208000f10af524800654676800ae49c6d4005c2a748c0018080247f05569c807c08003290097ec818e080051100898081fc2b86d8007e08000a308002a503a705000808003ad008c8480068499b0001e093f040004080047f021dec806605682000080800377011bf08058,
  0x1292ac000c59c3c4001e0800d8101b8a0804a69e14c001e037d900010080065b2e059080502ce430005e0802beb006f24801e09262800300801169238a28801201af04007876f8cc005a0800071080033d0237310048087b0cb00006080a216b6540146a6d650011a08003d700580482280803ec9001654813e0801e6d009df0801c0800269008688800c08002950c54c0807e743b440020099742500001482ce5b8c780050c7fcd80024080074f01bb00806409ad44b00001880860bab0c00a2080bfd50007a8800432b6e000421b20c400020801087001868801c086b35d0001e0805402272800421b006c02ee0a3ae8004e59034c0138080020b007044800202ab08003c172990000a08028c10036e4803e0800191081400805401a648002e365ab404e6164d30001e080a03f0008f48002148430002808009fd0023a08032,
  0x806cfd0032c880043769200092080c69100076c80e8080059f00f0e480920801b3700579880e8081a705000438804a02228c000697cc7800a0080be7f000bb8800c08013d50ffcc08008d2b81000720b966c004006ba5400661000005b4fc00c2522987ac00060f087005760800da32cfa3c800c2aa04400326f1d78003031502800780801b4f01f71880900803b71001088800608499330000948054080b9dd007e4c802e08000e308001df1a0d19002a08009c70196a4808489cfdc004e2a4d100030080312d0015f0802008035710064f08018090dc89000020804c08b19f50000788084080020906fc00804e02bb9c0002080636d0057a080300b3b0000d2080033b06f3c4844a0860c5900024881da08ea8fb00004480f01a5c24000a080003508000e344fa61001a080876b00d23480f408011c5004a04802409000c001a08f39b300006880a06e0bf8006e03c92c002e02da50004e,
  0x802d9d003dc8800cc8f5b0003608863330000fc818c08016f916c8b480ce0801d391556308082150fcc00720800e2f0018788122382024006aa81470003e0802a970516ac81361b571801b80857793000058808208000e54d5fec80420803383057a5080960801a050bc39480ae9522d8018ea76534003a74a8b80014034e700022080163d00444c80080af49c00300819c45000f7480240800a6f001cb4801c10a67c0002459d58009008107db001588800c1b382001740809af7000418804c08ffdf3000060829008001153255408046028aac0012085e69f00009080300802813002850805403dea8007e0e9034001e100001308001c91477b1012e12038c035e01bc4800a4080c7bb000b5080060804aef04009480540800409014f84804008003a9005bbc80840800b57393e7c80320349700006b1f01c003a0808945001cb0802a0303cc00180803701018ffc8092,
  0x80008b08000e914de95000886d9ac0016080006d08000c1ce20210008b48bd0005458b698002a1ca60c00b8080c46f00116480c2080232f0b27e080060d2644019e08142370000b880300be7080040155508018208107a500017c805a0cb840052c080204d0022088042080024133a7348020081ebe700112480460801f970289c8802608f9491000014800c04b56c000c18c9ec00b801d784000c080017b9e2bcc800e080b49500a76880040801fbb0308708032080a0610035a4809a08459bf00004880380d78d8005a2ed33c0016080098f749898808412618003360a4a47100000c81aa080010d0e31c082d201e4cc010010740c000ca8ab9c004a08005c9099b50807804fa800006080125f00c88c8018bf0c3c00120802ed307c8e0813e2cc2ac000c02357c00060800b8d03578080460800b15255a5c805a0800b89005340803e080052953e724801208793e1000160807c,
  0x81a0c50001b080080bc84000160852d270000cc80b00226f400460804fff000eb88024080020909b6a080ba0202740156089ccc70000c0809865bcd002f208cc869000024802c86f4640012203e10008488d7c8001e03ae5c002e226cb0004a60ae7c021009b74400640862bcf0000b481f408002a198b78c8004043aac00626150e0001c125fe800300802077007458803e0800e4b010414804e080011b010550801e0c36ac014e063d6800120801ce1001554800208005db002c90803409dab39000018802408005f37fff80802008000c10ab940808e02127c0086081605b00053882f2087bec5000114817408001911f9434836c080123703348c805c08004bd003c7c8034080878f013e3c8014080ce8f00019c80122d5ab800c002a5d8001c08c4a5f000030800c080035901c2d8801408a65cb0000d080ba05ee34001c0801ec10e427c80420599a00042,
  0x223340250080a55b00023481da520a88000c08018c10df890803008005d5024870804a08022ed007eec802a0884c61000128804c0800407004290805008010b10147d084903f4e30008c0821f710007b8800c080033d038180804008001eb00ab00809e0ede5c001c0263f40014025a6c001808051350052b4805408003b3037b1c801601d6a0004834539000120800b891f59b4803c0802f6f00102c800e10bce8004c080035b00ca80801e0803ad50407f4805a4e75f000d20803db5003444818808001a3170ccc800a83a918001a3d45cc00340800cf70038f48012080df130001f8803808074fb00f7d8803a080026900b064823c02ea0c009017bcac010808000c1080010f0303ad01961343d00036c0075c0278026dc4001208e08d900001080340804cf10017b880240813363002ee080080805a8500155080be0a72f9b00000c8078080040900cce4803237b4c0008ed7df0c002a,
  0x8021b512bb20819a0800b2300173c83460804e170005a08276c74034003632b2d8004e080a135001b5480020818a49000ba8803a36c1d4001a58cd00002e08009f540dfc480540a0791d00000c805024bccc000679d2300036080a9a300018480041803540026070490010e0c2ccc0076059c58001a0800e170ac744801ca38ef400740842f5f00047c805402d9a400120801843016648802a0805c33003cac8088877884003c080061101e1d4846a08004cd03f2688340183378000808000bf7572f88006086b62900004c804c0800aab1d84f4805c08000d301e82c801c3cc4a400504c08c401f20800e1d2c9a10807e081045d004454800410001e706e1b4802c404f24000c03bffc003a13069800240803d4303f96080181d2230003c0801df90575e88024080480700033080680d8020006408003a901e948808408002390191108060151710016a,
  0x302a4008a080050900c440802a084074700007480282d2b8c000c063bac001a080148d000d7080300838700046080332f000804802a68d990002608015b5052294801896cafc002a08009070079c0803a094ac3d00000c808a0800071044778801808003fb0057188092080485500259480cc080470f007f2483960800b2d4d79a084a40800e5918c068811a056044001005f4b4001e0709f8001e222264000608000351aaf00806801c4b0001e0800b89001eac8022348090002408133330018a8802a08046d50048e48018080026502d534800e6f32c80018027b98004c053a000024036c48000601b42c0048080010d096dbc80080800a8bdd0cfc805803356400840998f400080819c8d000314801e08003c7041e788082432e1c000208003a1029e0080400818095000180806e3811040022abcae000aa47b934001608000f10907e080c0,
  0x800ef9002514803c230c4c000c08001bb080072700de3d001208000890b4fd8802a26171400680815df7000d648006081846700014880222454cc000e087218001008027950005b8802408acd210000308050090e43100001080dc0804337012bb8817a63cda4005a0800e950afe90827e09bf0c70000148172de297002a606fc54000e7cf978002408003f100ddc0802a03cdac003624e1800078098e70d00001080902d30d0000a08116b9001cbc803c114a14003808000a703664c801208008bf00b0b0803079973000640800425007a588084080160700a260805c08181510001e8801e4f0a0c0022084e880014036a4000160808dc5000fb4805a03c5a000140800fa1018d588016080658f0007a48008080051b8634a480de0822cd90004c080101b88e000e0080d2c70001a080b20812889000474879e0802a6d000b40803208483c50003d4803a486588001e189d14002c,
  0x4d81f000d8034a6000f48a57a8010402c3b0004c080055d003d3880020809d9f00871480640800b51a59f2480801e6db4006a083adc5000048809e98189c008a08001cf336b48804608008dd01c674805a08072d90007f8803c0800ffd0aa1908138080044502958080b60803fcd0005cc81ae08a603900004880e40804601001110829002573001000800067740430809c10ef78000e3ed73c00363b97100004083a48000808005cb017098805e0c27b4001804aa54000c080089f0094d480020800d550bda908016035f4c000e084024d000188800409a9e0000850f9b0003c081876f0007588018316df8004eabebdc0042198a7800360800b9319fafc851608008150eaf70815a180001711612482c60899337000050803c0800b4704a5d88048052bb8001267208c000a0804897007e908086081509b0031ac8006080015d0d4d2880661b9fec0028,
  0x80044f00bd7c80ae087ca69000058801e6a45f4013c01f614037a0bb010005e08002b30355bc807a08000ad1a0320806a10000539de414800208000ef08001c901b6b9003408006f1de0de08062038aac00d0080029300639c81e0080029508f3f4817c080066509955c80ee025ed8001a0800251080026b01b05d0018bf2f24001635c118002c08b9e91000040802208e1c40056080454900b83080181586e000400800a7f008460803e0e6074000a08e4e8d000030800608000a30aeaec80140825dc00180802afb00349c803cb974fc016c099a9d700002480aa080de1900036882f80919f80032080227500100c8016741fa8004e0815cb50009fc80740800c250042dc80c6080653f0009f8800608018e500516480340563c40018080127d0317dc80302d98c40002080aa590008f0803a0800985009774801a0228280034080125f02832080020ed974005202caa8004408004b1d951f080f0,
  0x6acd801bc08002e3a70920820a339994002208001bb0a351880aa085bd5900002c80b843fa4c00920800223080033d019b21007e0805e31002d7480fa08019000da080018d06a3ac80060904ed5000010800a050b8c00240800b650ec454801e080221b05d288801a100016f1b5abc80044e4734005a0802903036ca88012d5fb7c01dc01def400340eb17c001408003a10f79cc812a080089f008ce8805c171d3000580802d89033c0084928651c4009009188ef000024806c080004908000b54720d5003e0801db3048b688070080092f0311b8804404730000a80801609001e5080180836815000580806008012370c74c08082021f0c00020fe318001c9e0e8000020260bc001c02fdb4001e080867d0081d8802a04db8c007e0a4ef800501ecfb8008e4c46f4000808093e5000cdc80060800ceb038f608042082206900008c800a2a38e8006c36cc90006e,
  0x8103390018fc80120802b970cd3f880620801271056edc805403883c002808008e902e53c80061792b000a8080044f0051c080500824e0000a080095900384c8036080275f0062a0805c080093500ff8881307deba8003c0800ffb3e8710802408008050279a8805a0804ce70036b4801a083e6f50000a080520800eb1038c9480447149a4007c61f0ec00560809851003d90802a080ee73002464802a063238006a347394007a2462e000d05d1b0000e00800065080092502d2c100580801079079cb080447e09280232909d440060080041b00896480500850d170000d480c408007db002d0c813401d8840102080052f0310108036080089f034a54800a08f86c300003080600d6bf0001204406400660800481082e60805c08009070021388028080a7d7000a38805604a534003c0ca582500000480f002f704003412663c000e080023b035830804c080003b080005921b629405401ad90011c,
  0x6fc0d4003a0805701000ed080020800f290233d4808208f2c8005a080044f02457c802c0803571015e0c8010080be270001a4809608005e7004290800e08082070003748030080071301727c802e08b32df000018807a0360740018080006b080020b100c55001c0a6ce7500000c800208113cf000f888028080201b02ed28805608002390f8b9c814e0800053048000803803007004680800aa9004f4080061d3654016e6335f801ec08000c50170008070080008908005bf03f5a100a8082b6af000b10802408000e50189a880320823ea30001e4804008003ad2e47fc803008008f9003174807a0805f5700e4d0801e028984001c0f6dec000c1ce1a4003e0800c9101bb388004b0574000a40800f6701d428800a01f4f4000c0288b400120800607012f78801408000a3210580803a08096d300585c80540c1a1c006e039e080144080059907cc00802808000c50eccd080180802f4d0ad580804404779805ac0800de700fb208052,
  0x2ef98006001cc38007e2285c4004e0801247028380801e090f213000054800c0a4925700000c80140816c49001354800a025a70000e0804423004424800a08468230000c0800608010210b5e54807404a3e401b60802ec100742081d20801ca50027b4817a08006cd1e1cf88498152aa8000e08008ad67d77c804208040250024288018081e38000608004ff00394c800c,
]

theorem S0 : RSFrame.seg 52999804000000 52999804997872 0x410400000110500114000114510400414510514514104114100000514414014414514104504414514014510514514514514554554555554555554555555514515514555555555555555515555555555515555515555555555515544555515555515555515555115554555554555554555555555555555555554515555555555554555555555515554114555555555555555555554555555555555555555555555555555555514554555515555554554555515555555515555555555555555515555555555515555515515155555555555555545555555555555555514515514555554555555555555555555554515555555555555555515554555555555555555515555555555555555555554555555554555515554555555515555555555554555555555515515555515555555555555555554555555555515555555555555555555554555555555555554555515154555555555555555555554514555515555545555555515555555555555554554555555555515555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999803991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52999804000000 52999805000000 52999804997872 0x410400000110500114000114510400414510514514104114100000514414014414514104504414514014510514514514514554554555554555554555555514515514555555555555555515555555555515555515555555555515544555515555515555515555115554555554555554555555555555555555554515555555555554555555555515554114555555555555555555554555555555555555555555555555555555514554555515555554554555515555555515555555555555555515555555555515555515515155555555555555545555555555555555514515514555554555555555555555555554515555555555555555515554555555555555555515555555555555555555554555555554555515554555555515555555555554555555555515515555515555555555555555554555555555515555555555555555555554555555555555554555515154555555555555555555554514555515555545555555515555555555555554554555555555515555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999804 * 1000000 ≤ n → n < 52999805 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999804000000 52999803991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999804 <= b) (hhi : b < 52999805) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999804 52999805 RSData.cov b hb hlo hhi
