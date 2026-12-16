-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065135
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:32.139017+00:00
-- url     : https://prove2.me/submissions/8b332314-6f20-4cba-aedb-04be3dbe875c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065135. Every even n in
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
  0x80179f0175c480100d2d5c00441de61c0004080089f11481c8020a8376c0030108eb4000a01ee580014065f30002409fce800e8033798001408002c500695080400803ab7001b908042080685d007314802a04bf48000601ff440020080335b00436c80280851ba100003c805c080a58b00095c8016d0bb58008a0800b470061148042080006708000a704cc810138060bd0024c080055d0444188126080033501c0ec83de08256c70011108020be7b90001808000b5034100800c0800a4952dbb8801c0b271000200808dc5006e50806408002391d45e88084266b2000aad7c1140078082a1370004ac80700802d65012c9c800e04b560006601b9f4000a60b58000260686bc000c18d684001e08005a71a6da080580800bb917ebf080420801c27001ac4806008011a1355a34809008086c500663c802402c40c002c3bb624001e3851f0163c,
  0x800199020bf88006080010703cbf4803e09d430005a2b98ac003c08385eb00004c805a0800c110ded9080100800dfd1e09f0800c0800095055668800208002e30a46cc80822a52500050d7d7d0000c1d20e800a00801e2b0070c8801a3c9ed400580e11ec0392080b33f0012b0806a05de040054080cd3d0003b4800808001f3031664807c0c57fc0182032348028008ba88006c080029508007bb005f11001409da36b00000880180809cf100f718800c090209500002080f00821a79000ac0806405fda800381ed598000a0a7f94000e52dc78002e0800049080015b03fad50030080161b001674803c0800035080004f08efd54006080980b00d248801ea9602c000608007eb009c9080140efb7800be0646a4006c080334700354c86860805b8700357881c80ec648000a0373a4000610000139d2fd8801808107a500085880a80800c5b002868808c07ea000082b42eec0020,
  0x1993b0002408010f1022bd8802602008c0006080080f4922b0804008005cb342e10808c08071d10015e880585aa1b802100800259034ab8800e08b9e0d0000348010080025f4652ac801a0800c73014e2882c2089634008629efa8032808000fb08002dd02455900b60803cdd0227e480581dacb4002a0801a510e55a88014086f1370000208024080059f6d4a9880ac023700008c8e06a8001c493d100012027c24001e0801357184710800e0800e8f05054c80420801615003a90801886798000a00800e59002dc08114080060d04de3880380806f4d0013e881140800257006680800a0800511002db4805a0808b090082c88014034490002a95326c001e08001df0ead0080ac0800ae5011a7880f0106488010a08016af0a9b14814e8019d8031e03aa7c0182080011b7f8d88802811e7b80002928a9c00160802dd3037818802001c6b8016e08160f700062c810608014e700ed90800c,
  0x803b81000b70804e13d604001a0800e2705f380802a0956263000014814a0a23c801441bf4f000d808002e30280a08156033ae4004c08007b5002c04802401c1040024080006b0800071061b0d0030082004d0002c48002080246704580880041000301004da080720801ec5011bbc801e080958f007e008006080317f00d2e4805a7e27c00072080060702ebcc80f207325802a608bc6c500007c80d22146d80010aea66800065a468c0002071e48000a0801a8703072c80c0452184015002556c00deab2dd8000202c1ec009c34457c0022080041b006408806c0800af101041080480824767000180826a03dd94000808025e100d5d4804858ff6400e2081599700337880561d3af400fa08001a5023da88014181480022c40d2380062087768d00003480820801a7d0896a0800208079af0001f480ac08601c00aa08002951a0510800cc0e2d80004,
  0x7def4000a080010d0800527018439001202a92400440801613027d1c80de153a400094080006708007bb0235c900540818e710006f082d67bd644002c0825dcb000af4801808217c10002cc80cc7cd464006c2fe1440502080089b253ab88026081736f0000dc805e23a54000242800007415578801808061ff00f88880424ee79c0026bb1998000a63f75c001411a64c0006033a1000543cb1c8000a08502c00680802a890006c4806405631c001e080043f010320804464a9d80012b36fec01c60816097002e3881c4283d6000ee1638b400060800167080085d00a5d901260691ec009e080052753f6b0808201ea8c00720819e31000828802602f99c000c18931c00960800283017eb8825208159070000a481086d30ac00ca0822da500099080242397180026082f70500089c802a08008c31e46288052080016708001f305b6150024081227b0004a48006,
  0x8012790d578c8018080ce990002f480140cff8c001c71b1f4002a9e84700036080189d00126c800c03c924008c081281100231484ae0800841002c2880140800aed266d708052197cc400360801c550036c08036d125e4001e0800bf5424d588002080163d06a43c8052081c0010000908030080033501e4b0823a0802e57010194800208009719b5fa8802408060f5004450808808172f1000240800e199ae4000401a9f400b6088ad7b0000d080b203e2a400060804115002340802088e2800004033318001a592e140052359460002a04f53c004ab885780060080be7f008d9880940914ebf00003080800801a6902297083064002c4017a080091d01721081d8080002f179d60800e0800d793d9d1480d20800ac1031ee080d608a4167000024809c03311400183def9c0042ac64b8007e086b0fb00009c801e0be65000301ed23000740ac330b0000088006,
  0x800dd50102c881440800233053500807e1cb8b400e841d9e400a208008e9215310804e39b19c00125b0bf0001aa06aec00100805f7b01b8dc810810e7a4018e06b9f0008808000b304a5e0805c080008305ccd8801c080006d080033b114391002c080080f074cd880580434b80120098e8b500001881bc08004fd3aa91080440803457001c48801c0804937005a3080380816ceb000f40807808005cb004eb0801e0806df70007c4803a0802063022860807408058df0016b88006a393c4004c076f5c0068120c94012008004a903010c810c08174f7000744823c080034700c8fc804c080096b00465c803e08011c3001220805e9ff4ec0030080044904ac94804806f1ec00da080671f0042808264080060d00479880f03b58b8004c0801337012840802608001a50265b480361b18f8006408004c106e940803c3c1f3800de080045d0634a4802608003b900fac080240804f0700d168804208b0ef10000448010,
  0x8001cf1b2f24803408654a90000cc802008004270c50cc8010080014b22ca048014080150b1b7b14801e080230902f030800c019f5800840ab230003a080531d002bec80140dc9fc0006084c061000338803c0806ff10005b082d603c86c00be0909bc1000048801408001bb028520801e0eb81400dc1abaf400140808285000e44808a0362b0010c08014590142f8804a080365304778c82ee080045500734880a0080203300cc48800608005290968ac8014080010701c00c802a0649a00052080b0cb000ffc80420800d8b100d88800818ae88007c08000c1017130808c0806217000328800a01f31400661fd7a8002c0802231001e20805208286b700012c8050253834005e191be00006524004002608012d101a1c8802e080e57500087c806c0802ac500125480b4080025f00dac483f808084f100ac2480600805e1300477480600801ef700215c800a08d978005a080011908001d3128acd0072161a9000a4,
  0x427b3c002c0800107a45814802a079958002e080f4130002948008080a37b000274811212d87802ae08d54ff00002c800a0800bdd001e18805c165b2000580b7d500020ca23d00022052ac401463677200244080049d0336a880440a0e2af00001080a2083b429000154812cd49f2c0036080028700ba58800a080082105a5c4801402183c0006020a800004539ce800140d8ad0006a08041e70008348026080de7d004630800a0802ba3000e648042080422f001a288072084a14003808028810010c480282c53a40186080075121091882e208047b1008ea4826a0808047000a50828204b90c005008032090034fc8046c3f420001408095e90055e8808413b0b0001806b140004808095cf0007308028080134f035520802a4e4adc004408013df018164800408025130007748024039594002c08029400300ce924000c0821fc0024,
  0x6cf1c0018c080009708006d902b989016c54ced001ce08150a30010a4800e090b98002805b3c8001a7f6a5c038208d6f0001a080f8050009bc80588a297c00567b7900001868f7d00012216fec005409f78400300275b400700800337039aa480360801bd700187880a2080044f00740480180ed564007201da0000b0080139d011ba080f402d8b800c202cc8401de08003e516fe18817c0381800018d2b2f0000a080eec900123c802608001bb08002bd01907100280a65600014b445b8002a23e52c0148a4d11402ee0355080008080a493000938805e080443b000a2c802c0e704c0196080032b06e6e88038133058000a0800a210589bc8012080e983000840807408075070029f8803c08358730001608096082a9c5000584804008053450002f4802009752c01301ae314009208c6487000050800c08013ed00b8e8806a,
  0xbc7ac0006080085d022d00800408006bb002118803c08002a1607c80808a295a7c0018b4192c00d2080156501f8a880140800ae50033b08004080e4e900094880720a27d40006081186d0017288006451404004a0801a5103ed98803c080243d00d3a080640806c91000ee88006118b3c00a808016eb000e64801e0eaf00008a037c44003ed50af000640802507002b08807e080077948683480421980d8003604719c007208000e50336188080563768004612f71400366a9b6001d008094e1000340817808001bb09f7b0814696ccec012a25ac7000b6658ed4005a08001c90093d080343c0a38021c080010f080079d01113101140800b1b8a0798800e080109100617c803c83bcdc0042081b4b70003b0802a080a13500017c807c01dcc400a40c0f74000a258f4800240b9b80002c032d28002eade16400603db4a40026,
  0x1f46800580802543000618802a087640900018c8006d456f80002933b2c001c0800017080011b13f1f5006e0800eef02f380805a0803605000fc4802289185800240609c00068080016f080035b00ee31003c13235800a6885d14002a0801c99006d38801e08734ed0001a481383769bc01500853eaf0000cc80240804c990123248036026ce80020080609d004948808a8bbc7c00660802fdb00aac8805806898801380a0a280002097dd402b0080ee4f0004ec80720fd590002ca88ee800600a1d9630000088118083bea90001c8810a92a25c0036991238001e0801f9d099c04802408002ab00544c802206abc001220fb3e4011208001bb5b66c88020081556f001b088144072310004008019cf017490800c08047fb00250880020825b9b00016480fa08002e71a2f80801e080245f006eac800808570950002bc80ee080146f0af2d8812269676c048c080068316e2ec8078,
  0x80051133d878800208007eb0264dc802e08023270d3c98802a08002ab82d1b4802aaba8f000cc0800125040398801808016ed0d4e38801208000b502a3b480300801efd0157ec802001fa5400340800c0b16c0bc801ea337a0004e080089f0245f4802a08d0f6f000030801a02d5e401bc0801597000b84802e16c098003e08001af014884806483f7fc004808010510105e481d401ae8c05de0807883007e50802408016eb0daa28800a0823f8d00009c806608000c50333d88008080fe5f000808804cb0fa6000081145f0000a3c8f9400381caa4c00220aa0e8003c0809f53005bb08006051c6c00a21ad24000aa0800f0d42cdcc8004080fdb7001104802608178030000f880484e5348000ad7b5840056080010f0c8618800c0812f2b001d30804608005b30028ec80d408000c108966c81c206774802b079c968005c0b5a6001bc09ca8cd000008811e02511c0242,
  0x3baf4800380d4a58000a30a9bc002601ca680064080040f422730803c540f7800504dde7800840824ee90005508174087878003c0286f003820822799001194807a22ed280034092670005a0800a210067bc80ce08069c5000460805a08030790049ac837e08006fd79f2d0820e080211306d074801208006cd006ed0801a3018740054081da3b0000c4800c801efc00040800cb93d437c8012186570001a0c63187000004805e0803fd3003c60801a20e754000c0800955b4314c8016985b780006080e6cb0005f4801899fe7c003c080020900c93c80146572e4003a08ae5800fc6500a003c230542c0498080d0cd00071c814403128c0024083d4090000dc802a7ebc7800160a0091700000c801a08003590255f8802a080150500275c801c0801e170a887c800c06198c001e088e4800200803703005e78802802d0a80030,
  0x8dac88000c082e9a900005081b601c34c00460806839000228820408001e702d5d0812c08001c900bc28828a08026ad001afc80100838c030004ec80140e464c007c0803e410064d4801a08028ed00497080041d74680024260ac0002608001c9175844800a0805d5b0175e0801a08795c00360800f4f0536c080e2a0e30c022e08022670598e0809c075a6800720ab27c00140800233010bac80580801f99034bfc80a4050024005a0806b23000830802810eae0004408007bb3a83c8803c0800d1f0075e0803a080867d00065480300a6e51100000c815e08ea31f00001082c203dd34020c0bb71e100000480347c1c940032080011905f168804808009d91ea68880f66b82ec01061b6a2001940808f590004e88006137cd400640800511007314800c08009ef0023ac800608007730156c0802006fe00000c048b38008e08001fd01196480540800b5d0578f48018080963b01095c8066,
  0x83632300008c802808001910800241016315002a7a69880080206188006c0328a000540802209002ca880300572d8000a155cac0008859e5c007c080044509d17c8042080875900d008804202e26c00129d0dd000a808000e30b2d40801e09f4d40012038760009208003b31d1bb4809a466ed8005cd419d0012c0909b11000028810c08002a101db208264b23608001208008cb00f66c800cda898c00481db05c00428d7e4800c008017f5006e28813a1a14ac02da08001150157e0805041df800040053a00001a0801517002234801c08005ad0921cc803813a0b40004084682300008480060a4910002c08005ab479f68801078127800540992d0009c08007130069d881080490f8005c080cf7d0003b0800674b0e4009608c92d10000288012086dffd00002c80ac080061700263480300801499347cac803208000d308001fd0149990078,
  0x5f2178000a09018cf00002480080849213000064806c44e6040052080000d0800083497b69006c080108550ebc0807e08001a31a927481643f229401cc08000c512c564800e02238800540801b831771a080460801b5905d7ec800e0800623027ef88106c62cdc03600de36c018608001a3080025f01c1a1019e080125f32b86c8020cebc5400100800049080016f2f7bdd002608001bb94e1788018044d8800060288040034071dcc004a123580007c0800d4f0348a8802a1ad54c005a0801343043f80804e081e66100039c801a114df0008a04b94400120569c8003449c6b00020080588d031690807e058d54007cc99954008c71fd8c03c0190bd401d402a10401c20800359015ea8802895e5d80006083ba4900057c8050080033717e4248022080048b009a08804e1362e401b80803c5302c6b4803405d39c002a08aec710000308018080042508c5e08002,
  0x99e1c000805e5d4001e076730002e0800565921054801a080012500c080801e0803c3506096481240803ec500098480963e4330007a08009a929e9fc810808071ef0044ec82f40224a402ee5b2d7801803256e8002a10adec005a0805d67000a008046087d7b900003c80140315c400280800251016ddc8012080074b1c7e98800601e7d400140e2de400725311c00034080027700ef888012096732700000c801408003fd00da2480820800ad902d91880020800f6735771c80160805eb701a598804206d944005c159eec000408a1dd700002480420800029080038f0f40b1001e08622d300003c80180e31b4000608005f364ed0880301cb22800b001c708003a02c1e40288188db400f0042aa4039c045774000e081b121000160801608002e709dbfc808a0cdce000560800a8b0790248024080a10b005fb4802a039ed800b405fd50003c,
  0xe0d900060080010108001c9027db1001a33926c00540814da3002a7c801210000c103b5d0800c080152b0df11880ae080253d0021c481ea0800f95030fa8867e080022d1f098c826039b654000c369dcc004e080046301a948800602798c00062307800016d8d854000608052a5030f18803c080009d01ad30800610df340014080c17900058480043dd2d4004a080038f33e900805885101000121d48ac002c63ebfc00340800cfb00411c800e0801f97000bb08016080015d024414803c06e2440014040a9c00165af2e80008080b87500165880300ca6180054522ac000123169c4093009bbf6500001c80760801a3f0022b080da0801f4b000d3c8004339abc001a080037108006bb006921001035d840001e44d8ac002408001e701dd6c80300800dfd77a0fc80600800971004e9c801a08017f3001a688004080107b004e608012080cbd5001b0c80140800071062e0c801c,
  0x86553f0000c080020804e370006a4800c0da83c0046080017f08001eb0c0d990056b8e31c0016080013d6faa40801808002dd024b708018081bc3b000660805408470dd00010880ec08028d50017e084085beaf00004080238f036ca88018176d78001a038a8c000451c27c003608008bf006a5080420a2504007e087961900003080386ea500001608020b9004ee4801e5d54d8003e080838f0014448012ade978002e08095e90001ec800e08000f102f48080461aa92402f01a767c01b608003132131d8802408001af08001c10b6b61000a42cabc001805232c0066080ae6700117080242612b800360800f1701071c80566646d0003a01eedc03f8080021d1dc63c8012080106900f698801618336c001e08006536ee800801e081e05b0002ac803c096e97900000c813e08013eb004e308008080015101f7c080040645d8001808d58800020e45d4001224a4200028,
  0x80c82900544c80180812bed000e3c813608001fd007d70877a08014d500e7fc811c0802a4f008fbc8006080de3b000cc8802e080009718ba84808008122350011b4802456d3dc0004d4ab7c000c081a4f100045c803c080312700ab84800812697c004e03b1500052070104004408002e321145c8054044a04001c0815d31000444805a080044f97aeb08006080bd1900014480b4630804000e12ecc0002a02c65c0076243300001e08018550bbf7480b401ba7400440800841004e34809602a5f8007208008a5082f5480ae081732d000388801e080092f01613c801607cb000084080166d02164880da089aae300008c828e080351d001198846894e2f8001c0801efd014460803008011e700fe408006c138cc0036080e609000498801408006fd06fb60800a0c8c4c00600806ee900063c803c6a3104001e0803c65007338801a08003d708004c700a9c501660665e800f21ebaf4003a,
  0x8141a3001ac4802403695400ea0800115044cb8801a6ca984000c080a59d005f1480c608000e302f7a080245e637800b8080075718103880c80e26e800a60800c912d734480425f908801c40815a570002c080240800167080044301f769001008fb01100004880080b7c8800de0bf474b000004809c0723440166082a31d000b28801a080a111000a8482380807a9f01701c804e080144d029a1880c008d8b15000018802417eb0000501b6c200010034ec00074055c58003002a538001e321f8c00b4237c640046080c96b0010c8825a080bfe30043e481c608ab157000048806001abf800360800851014484800608001a308002bd01ee110008165c40000c08989a7000028804e6e3a8c0052080004f3eaaf8803e08056230008e4806689fe60003a5e1fac002402249400660801f49040308803c08000470497a0802a06de5400060844de90000c080140ef9380066,
  0xb9eb8000a596fc400620800647019640803008000493ed7608040019ce0057608010af2a3dd4819e4e78a8005411bcb00050080252703cad0801808035bf081ac080248bdd08000c08010bb000e608016087673300006c8042080ded1001470803e0c2d1c00580801327008c7c80022a170000723e3fa40006080c2bd001270803ab00f94007e0800823006660801a1ba3dc000c01c5a4002e08ab4990000a88036046c8c0032080085d001d68800a0803dc901bc84805c76b0d4001877570c0024082ea4007e080e0710014c8823eaf4a0c0044063644004821a334006c080a34900385c80e206dff8042e08002e7080037100577d000a2d3f7800840d7dc0000c0880401000108803e26417c0096100880004c08045d9030228814009afd8001e0731a4003a08324c50000a880180801c13017a18805608001cd0d3c3c8004,
  0x1d50c0003622048c00120f5d70000a0811f75000b7c803008050ef00cf248018080158305886c801a080328d0192b880706def48048c0a84e000ba081260500021c81e0080f2ed00099c80660805c6f0002a080260800eb100277480180802485000ae4801808001a308003d702354d0024085d14000a0831e97000228800e0801f7b008f44805e068280005c080169309b818800408006df1bdec08128225670001201a564018401c584011a0517b0000836ce000072228e5c011e080127d001fe08564080189d079338802c1acb4000400800107080010d00e7c10014d75a98001808000ad08000c7082c4900120b39fc003a0847341000270805a12f7d400203a8d4c0054082afd90000c480184e2d14001816bab4000a08281890000c080380800751002ab0804615a9ec005602fa98007603c5940038084874500003481f8080073700448c803a080a5350061088020,
  0x81a20d0003f0801208005d14029b4800208002d70aa908803c06e990002e1715340006093b1bb0000188024b07840006e080598900420480c62eec38019606cb6400fe0eb93000cc080079f5f1b78807808138730014d8800a080c349009d2c802a11a84000300803f670004208044604ac80102cbf4d4003471ebfc02c0ae3004002271524800b6025c240250080061f04aafc8012080a207001ba8802a0a35cc003e080c30700a19880120800301a6f02480160803ec301891880900c7c080054080015102a3308038468820002a080d3b1001b1c80b2080020b0c0bb8801a08327bf00031c83e87085f400186853140048080013d105dec80200800fe90016f4800633a3a8000cc100c000a2039ee4021c0805d0b0104ec801c09306c00323b4458013e95a34c0130080115f26eac4808408014a1001ecc806208229790000808060,
  0x8abd68006a085573300015c807208020fb000930800208129b500089c800a0813caf000a98802c01e920016c0802acd05b2d882e202c57400020800043035000820808005f3002b5080ba09d7e2900000c80963387f001aa17c4cc00e608021af011e70802408001670101f88036036e6c007ebf6f80000a080009d02b944801408002ef00e45c803c0803707000974800a08014d5002d78809e082e997000544809a5ffa4800120827b990004ec800e0800b5d0013e880100807087000258807a08004a3066d0c801c08000950edf6c80440982dc007e0400a801440fff1000d808000c12ba800803003e96000642817a8003008034ff0007f880b62f2834012015b4a4028224c78800ca08006df00216c804e0800611003378803c963ae0001e08005570035dc80aa080028100fc5080340800335006af8804208011d70cbafc80200dd9d400e447485c000a0dba3800fc,
  0x82eb6d0000c080380331f0004c2709a800ea1a2794003208000bf36400080ac08006df018a388032374d4400040284f40008080d5130025ac8048080e1ad00485c801c08002c515e46c80b0926bc4025e16b57804980800a63001dd880fc10f120000a05e92c00260a1cc00018080063d010b70803a0802b6d032ebc80c6124350000e026a2c00400803d37000aec80680802c17009724800c037e94004c080060d01fcd480180803afd001314803201c3a0003a080427d029b5c80060800d0f00642080b608003731cfc3c800c08045ad00f494803408366470003e4803603c3a80090080399500f0d8800c1354b0001e052614003805cbac0082080a00d00942080080800a85011bd08054083401b000788804608001913765848044080026508002e701688d002230000038be2d0c0a408225bb000088806a0a59cc00ae083f5d10004f880020cb674004608026c90010688020,
  0x80037741a834800cd6cdf4006e080a985005b1081c808b62210000408028080158f00b43080904fbcf00014040c58004c182fd0001ac4a49400ee080028703198084d008206950003e0802808005d52e30508018080026507b5a08006394674001e0801c33000eb88036287d84002009176c000a0800067080014b0c055900180f505801320800dd50b47bc80aaaf9ab000160809f6100903c807a165ef000104b8070000e080080f001e1c80d20801997009310816e09563c00160800c3102a9d8803008019b50074b8801808231710010c8803808038e30003e880400fb7d8002c02dc1000600800935015df0800609af9c005208000a30224a0802a7e4dc40026081522d000e80801603a01401dc0803d1b01390c83b40a26a400fa0ad7c0002a08001a3441d44801e0802605067c50805a0800b1124c174807a080061f01e3f8802e2009340024100001f4cef0c8012,
  0x3a1c800061d10940006080377f000830806a080022d08004a90069b5001e08000d37cce0083900967200080704ea0055c081be8002008008e11323b8804e3077d400420e2da800160e3ae400261ab3100042082ff2300022c800623d3400004039858006c0801fff08ffa080029a9ae4000a080115920fbf880360800295009da48098221f8c001cb02974000278aeb000583abcc00002496ccc001608032e90075f080140b08d2500000880482351f802a608082490006d480be076ad00344cac5c801da7bb764000c0800e59034edc8028080737f0046a480c6080055d08007730035a1006e0803901000c34801e4287280094081b9c10009608032080031d134d04802201e138006c082b7c5000120806606096c002408000d301467c801e080091d702510801e08002d70095c48008080043f013bf4807c08008cb0b05d480500974740094,
  0x72880002208010f3419d24809003060c002cd550ec00642e416c005c141bcc00ba0800851001f90802a08003b30042ac805208098f90015a8801e0801ca3004c8c801e080059fd166a0801a090234d000014802808017cb0284c4801e0800b471e01e0805c667e8800703c1ed8004a226a0c00881335b4006c065ba400241429bc001a080b48b000470807c0a9818003c1879e0004808003fb03741080020f8bcc002411bd7400240197fc00fa080010f025938801e080187f014ff485d008019cf031eb4810e080205100849082e404c528001208044bd001004801c1b3174005045727c00660800265010900800c080166900519880061a0524000c0a508c007608004ff0380288014051b900004201ca80074ad20c0000a0801dd700f5ac800659d960004a080524b007c0480280802405004f14801e0831775000180802c,
  0x3811ec00782d4ecc002c08004cf1057c4804e080317f000a2881201257e8019608001e7009fcc819a03fb0800760801fbb0017c4801202f5f800502e295800840802c41001780803c081bda3000638800c080019908006cd00f8b100cc080bcab000158801608003554abd34805c044fec002a0800e2700eb60805804db50001a3839cc018608000e904ceb081a808018e50607e080320803d7b01ee3c80161b8a300024081e0a9000348800c08000a3114a5080de0800557004cd4804a0801763002e6080280808483000330801a08078a10002fc801008671e100021c803c080040f93ff6c8044081eb7d0001dc805e4cf140005c22ae7801e40bd84003e008006790064008004830ad8005a1a90ac001a08004e11d7e50800c909bf8002418a490004205743c002e083d0190002d08066088ac7100005480420802c17005880806608000e9080010d43f6d5003eb85ab80094080006d08001bb11337100c8,
  0x49958801ea08000e5080038f04547500320808bbb006ca08006151d240042100013917f4d080ae226f3400780fbf6c04f20809e870046a08028287c10004808000f10af800801408026cb005a3880160801cc903dcec80681e146c00061dc290002403b2b8003a081ee930018b4800c0679bc005a0809ebf0007f880660800cb9026b2c806c08000c506a0a4809608002d77a05f8802a0a5f31f00000c800c01dc64009c069dd40030080576d01ee64801408024cb0319cc808808d4a59000054810a0581d8001c08009d92b56908018084b75b000240805628f954004c19200c00c6181c500116080002508004930dc56501cc080629f00bbbc8002047de80060082a2090006f8800c0800a61002990802201dc9400360802653009a20803202807c00f62ba0300130087b7002a00800e1d0b7cf0801208016690034ec80540947eb900000c806e080071300a778804e2008b40058,
  0x2a4f80024080011b3904e080020801a89088c7c801e2f6720001e51fca40336080d6c3002b88837008002f51a9298801208004933474b480201defdc007e080c7f900525880460800d793a7c1c802a0800f07013e18808a0804a5d00c954800e0801bef0017c880420800083036614802803ed3c0014080709100139c806c08010f3001cc4801004d15400e42f7474002420c9c4001e0dd688010408051a701972080ac08009a902c808803c080cee3000870800e0800c83002be480467da3a8000e4b53ec004814a8fc00de4d948001ec0800493285b08809408064f900c780819808008db1099b080f2211d5c01962fdfc0006608023ef072dbc80180801345002b74810e080a4c3000288801208251090000fc80388b489400480c632c0016311aa80020082824f0001888004092ae59000030803e1000097260f0c80486d2e5c00ee080a82900a1b88144222d2000a4,
  0xd68b2c00d808009e309766c804608000a3019230801e0801f0100dd0480260a5567d000008807208065a501b34c81180826b49000084812e28d068023e080a97f00645c80e60804723002090813008000b301ccb0802608039bb00f0dc8022212ca0004e080023308003a901a9c5002a08232c70008d0805008002e30a9250800a086e7c50001bc8038080673f00e8948072083cb8f0005388042080c8f90002bc80d0080ae6b0001bc8032097c87300002080280802ce1002070817c32b0d8006014184801200e4c380060461cd80004082590002a080050b00584480500802273004124801008032170100a480300802fed00159c80de080042d02a8a0827e0b0974046205ef600048080207701ea70804c080157d0a351880500802605000bd880640807e0100d1d0802a1fcd04000c080029303f45c801e0803fbf0012a8802408003f517562080ba0b739c003608003b3008dc080ba0803a2b007434801a48438800120800c1100160c80a6,
  0x80026bbf4244808260493800960801b470049d4801e6b1cf0000808790d3000080801e0e57b400240804ecd008c0c807608578ad00003080089de40000228ef7dc0090681aec003c196adc001804fb2400120801a2d001590802a0822c5500009c8030080015d107994800c037e840024028a1c015e080006508001d3061a010034157818000c0802b3d006780805ad7b5e400140814467000f5c8042080076100e3608028228e70023608000830384f48004072c840084110f1c005a08080d70005a081ce0803707023e5c81ac041654000a08004bd0c3618822e0804d8d029484802c08049d3011edc8016081b565000d6880569363f4002a06471800a608001f300b934803c09da4c000e081d9dd000188800608cf94700002c80160800af11a81a08002061ffc001635f3100056080015b08001f700b8c5003c08131630008d4817446638400b20800f4f000f00813a,
  0x5ced40014d42f34006a080004f0d19e88014080ad050055a080160636cc003808016b5000c1480462d6d9800985ac5f8007608103c3003294806e17b6c002be080aa4d0017d4800a037050003e06c4dc004e08000ef045308800c080374500cb8080580800047080008b6c9031001e08042830009248066080033b019d8880200566d8001008027ef007f08803ed0d5340096114640002e080016f080018d03c9b500e0055024040e0b8088004e28fea4000c68f27c001e0800bb7001fb8802208006170571ec8030ba519c001a07874000340800029081df880143e26f000fa080014b00b0f4802008012df00346480ca05c388003608015250246b4800c0800a6101da9c80020a8b20006a08059d102a87c802018421400400809d9f00023480a808001611ae284813479005400cc0806377009a0c83b4024c1c01ce316a18002e0546b40050,
  0x139420001c0808e1f0004c8800609ae32700000c800608006550059d0801e1362fc008a08002f50f66008006139554002008003c70968fc81060b4a98003c080bd9d0003f0800c283398004a509284006608024dd0011a8813e0241c4002a1be158068e089ec93000054803608040a300a1a0800c0801ba700103880060802b6900585c806608071db00939080141e63e800943f2820009e081424300331c80060803f0d00ba088046080079f8ddb84800e0812cd900017080361166bc015616818801ae083fe9b0000cc80080804db302cedc801008021e90d99ec8006562f800026080116f03680c801e0800805002138800c0800e9b003e208058080ad5f008970808c080169705bb3880100802c0f000d388096080af990045cc866008007d301fdc4800808179fb00131c8006203ab000060b0234003608003d10055888010701ef800269dd8cc0054ac09c4005a0811900016,
  0x74588000c044b1000700846f39000090801208000b5080021d015d75000c080382100d65c80060890da90000d8800eac397c003a08009e3023f2884a608082250036ec801c08099ad00023483de08df33d000018800c08008bd008340800c080048b003648801a265744002e08005d133b3e880300b338800e40287d0000e08053ff00d2f4800a0800907011ac0804ac943dc00060803229032f20805e552024009c705c6c003c08ba6e500009c801a0801091014500803c08021c1003a48800a080039701c1c4800e06c998001c08201e90001208002a7fdac015c0a9bec003408019a907314c8008357b84003c08002dd2a0a0c8172085ef21000030863803e2a00132081fddb0009c4804015a41c000e0586a0003608156bb00012480280801169003d5c8062091be00058080c829000cf0802a0a4b8c0008239d140016080170904ae2080140802c170155688066b0a5240066,
  0x801933000a90801cb472a8001e245ab4000208403b10000388096156d24002208000c108004a9033dc900422147340068048b3c028e080017f080026b0460a903ac0800cb32ba64080de344b2c000608085ff0036d880188e9998001e02175c007808069b300c75c80c231c2580004080119b073bf0805a0290ac00bc10e58c0108080dc9d0008cc804608012c100c0d8800868e9480010080f5630008b8802a0800425005f64803c02c754000e080d81100025080245d7d980028c1f638000231ef4c007808ae4fd0000748006080028d08002a1005d3900280d963800241a0d0000c808033070012d080221c3a9400240af86c000e080f1af00026880a006f61800fc08213f10000f08522046f5c027208001a308002a5012ef900360802987002b04814a1865d8007e082208100010480826b9dd8000801b128001808089f5002b88804608017d504a0dc801a,
  0x80022d0c01e480120801867001b68801c08002e3045f608012080024b064e848020080ac39000fdc801c0800fb3008f64800c03078c0048080004f048c84800608016190580b0803e21320c00460801c2d039af880721c5fb4008a080146f00d8f082a0080017b7a5f5085880af8c0003c080026b026688806e01e1540016086063b0000c080080800d4f8548f0802a0534dc0010086be39000024805c083480b00008c8028084e7a300012c8002025370008a05abcc001c06858c00020524e0004801cfd00024080059f05f098800a087e7d300017480240a2474003814ff3c00a864cdd4003c084046500013c808e77ab280066384bc402a8c60d34034e9e82e0019610bbdc00a405084c005a27a1a8007e080675b007a14805a0802e93001918806008001670b0518802808003fb0151f8803c080001f08001eb0e4841002a2770d4001e6921f00020,
  0x11525001320d9c6c013604e54000060807af5005e748012080222b0dfdd080ea665c1c005047815c000c08008dd00275c80dc0db0b4010a1a5fb800c00802b6f00173880ba08009ef0e318c801e0a1308000408006f709930080420800acf00165c800c046dac001e0805da9002f5880a208001f3039f848080080062b07f77480703e1e640012080d6430001e08054489d68002c1be920063a08002f5529b3c801a080bdd1000188802a08000c1bd2eb48004080137b00c384805008011f50329b480048d14dc008608028bd036ea8802808004690034688050080babf002a28800a080a06100321c806c06a284001408005bf194b64807603904800d201b89400061effd800860802f2900ebc4802a0a3e580058080065300781880fc080001308000bf158881004a1e5aa4011e080057723e470800e06baf4000608005cf005c08800a7b6bdc0008723aac0114,
  0x8004c1008940801408012b9114188806604ac2c000a080048b0b5c98809e08030670005ec809628d3300064080673f0004c8807e4678ec00320824727000248801e2782ac000404050c0024128154000e067a0000240804789046cb880d20804121001c24809008410b1000394800a08a7e000061081a4001edbd608001a06bcec00040800653061c5c80424bb928003608133730003cc803009573c00980806c8f0006ac84789b6fc4037a0810189003568806a080019919569c800e2fab0800480800a8500336880822ff97c00140802a8b0af56480160a3aa0007e080249b02fdcc80360800223121578804e06822c0032080164f00e8a8800c2b5220000c3e21f800300800815789d7880281d00e8001a1dacbc003411745c00080800dbd6f93dc80161df10000541446480042030d2c013a1b06e002e8,
  0xcf0180000e04480c00040b16b4001a019a48002a080db1700107c81bc08001af016964819e0800c25002de08088080124101e5d080ec08016bd080db88064c29610000e111e0c001008009556a4ba480300800e2736bea4816e4d710800304b6be803e4667950004a07aefc00a8029374001608034370603c08078080266504bc908008088cc000840a64731000008802e082119d0007ec80ceba46c00004145038005003dd08001611081400143848d400843315ac007811dea40006052fc00070080408700186080e6037b7c01180800bf50aec5480a2080008b0458a080ce0805323001ef4800622956800b2032f1c041c08011ef1ada04824c08d7b0f00002c803a64a55000360ec5d4004408002d7052c7c800a0801073016b7880062c2524007801f10400869584c000d201c1cc002e,
  0x1d910002c0acd38002a20c05c002892850c00125c3310002008022db016150800a2528640024080033b1e76d4806c080328d001e5481f40d6d14036c080101f007d5c80120a75b800461cbedc006e9c88f000be177594002a0800259008c408006adffac00120824337000090805c336d2800900eb9b8009005b43800ea0800b9904843480120434e0005e28b63c006c080f06b003204801208001eb05fc5880662f1204026416de1400ea0800281150f0081ec5c8a2800140800059900b0080a00800301020940802a159954005a062d4800320833f8500007480e8080103f00276c80780891aad00006c813408377b300004c800608027550c69a0804208004550091948006080283f01e41080340800133080013901a32900d408de8000360800ac1001fdc8090082fb3d00005c800a080116f01542080c809aca410000108024086613d00018880c4,
  0xc309e0005208149f300030c80080823f5900009480642675340014289a440052b97be8017a250d3400a4080862f000304800c080368b018bbc80060800191080051b010b590072080121d00a72c804e08001995e5728800a22314c018608b4fa30000a8830284dcac03169d0488004e0800f5900468c802a08001c11c5c1880200825fbb000338805a0e201c00100800ef9245d9c800e4810a8000608057130008d4800a080008b0309a8802008211c100111880240800c2f308320804609c06c003201a7d00028080181d000ae080720214d4006207b688007802b8b800125e8764001808e815900001c82b008eecc03540374f40368081e4db000094800a0801e8917b5a880380800f0b34b3688012067cac006a0198600014080160f0a8208807608493c00b015370c001008001b1c6c57c802608001251d5f008058cc3d500026080024100d40c800a,
  0x7cf8c400280808119000f6c8026080060d01e36880120800293080051100cbfd000a0800907411090803c03dba8001228d40c000e08028f7000dd8804251dd7409b4a70b6c000c788e4c0018651bec000a0f2a90002a0c275400320802345000898805202dc9c000c080263f0051b480180803bcb006ad4801e0803e0f0027f0800608046e500540c8062080094f04f12080280803c1700117080420801a11008904801e08178790018f080020803a6702c9d4803c08073c900196480040321b4000608012473573c080480805293000330802ad871f4004208013c30d36f8802c081069100068080600818f3b0008c0803439e3e8004204371c005c08000ad08005b301db3d000a08001993f0d68802a08705400080802f090381448046bde778004408404210000b08010d3f0500380394e50013e9455cc00f4080c691001b5481160802159003ca080d009b0400042080dcbd000204800e,
  0x8002f91739a080a80853a13000150804203abcc00ba8649a804b0177078009e02be4c005a028148000c0f8cf0005a84a68400160800fa14538d0805008003fd0cba1080ba1edf3c007c082b14b0000e4815c080007f080008302a595002c080051552fc34806c1e89b4001e1429a0002a3b04f4003a0ec148003c15e2e000140800c310053f8804e09da4eb000014803408304c0024080062fbc907c801e01a490008408000d30cc8588002092bec90000448084080a05700203c81e008ddfe700004483ac684d5c00ae04c0f80020021f98003c050ff0005a080836f00512c804e0813b610004a0833608002418e24848036080a32b00a238800608011050064dc804674fc70001808000290bbb008044082324b000158803a0803b2d000834800c09b92b300000c808408002ef47a4d480301fb654001e08004198510b88012163a6400960812943002508804a,
  0x5405b8001e0804b7701b8ac80360834a41000810805c12c66800ea087c59100005c845007613c00d61aa0a801e8bed0980048db73e800640803f8b0165f08014080109d149af8803a082b0e10004ec803c080061f013e0c801e8e2420003e082e30300005c80c6bdd468000cb8318000a002d6c000020802fa5065c7480040a08a9f00000c800608009c700310880180801d710007988036080063d012ccc805a29d2e8006c0803457024900804e36417c0078080a5d3001c8c8156080036d0800779004a8901d608015bb004f4c80900804d0f00214482a6080a37b0014b0812c357fe8005208042d30006e480ae17aa3800203b8eb80018080064901e7e8804c08006f7016530801e0801391027e3480e40800c9d08481c812e080a7d1001310803c08038330034a880040802267000b108006080017b14b0a480620806b57013ca0804c371c28001e0218dc004a0817dc1001c88801e0818517000784808e,
  0x311b3c003c081b4870001248018a05544000c4d78d4002e08000c1c9187880960806607019b54803047b8cc000e38ac80000c08017e100ffe8802802ac78000651e6f4004a0804b070004e88022080112749349480200835251000104809405e9a400744bfbfc009c08060ad00ca94800401c53c0086080483d0032088018080130d0f39e880640833b59000060800c0740880012080041b045b04802a080f547001ad080140ee4c8006408016cf005b20824cd72248020a080025f0b4fcc83a8082d6650001a481440805623016854807e08095b70001e0800c08001fd00f3788012080589700099c80500800287080055101007d0036081e15d00015880060803bc30029cc8018081553f00047c80180964cc00180801b3707a5048084bb4764001c9f4734006e08071c3000860804e0803c4f00ae4c81a2080811d000cc0802001c480006cc32438001e02413400284bf8640042,
  0x38f9c00820803d2d001f8080180414f0000254d714001022b744000c09370b9000024809c1f5a44000c08001d303924c806608001b701ccf88326083c71b00028c82021fda1804bc0800d870d4b50801e0806ddb0128648032754b10004c2fe4280048080594d01d6b8801e0800c2501a76c8008080090703a12480120805b3d000aa880400807d45005f58804e01feb400301ae76400020800251140cf8800a080137b00198c802c01edc40006077600000a080016701f11c802608420cb0002e080222dcb7c007a3317c8002e08012790d401c80a4044bf4001e996cc8003a01c31400b017284400ae25202800421e8554005a08c4e43000020806008008c3077e608010080032b10a040802640bcd40006164198000a080048b03c084804408003c70235cc8042a5b34804fc0800653003210801a080157f00a4ec8424080179f07e0cc8008,
  0x8006d3004be880120813caf00043480a2080006d0588508010141f9001400806da5004ab080a29deefc00660ca9c000e20815fd7000294808c0ded3c04800884c8f0000ec8046035ce800123462b400300802f4d02f1cc808c17738c002a1a3128001c0853161000030803c043c98000235cec4008e0962875000018805008058550029d8806a01c02c00562354980022080b70d0001bc8048080289f014eec80443da61400b8080f521002f0480b6c7744001965a2094000c04119c00060802ce300b0d080200800061152ed081360808d0b0017ac8374081422700247481da08008e90bad7881900801bef00b8c8801e045354006002b0a4000e0804ea10079f08090080232902bab0803015c9d0003602255c00302e882c00660801d5300a6e8805e05ce8c0024080033b03f06c80180211440018080047f13785c801e08008ad00d398801a,
  0x80f5db00017c80186207c4001c5b8a5c002087f5840364028e6c005c08004e11fe9ac82d601cfe80004c06cc0006008017c9000f0080620806e1500d18c80240805dad013784804602ba5800601a3e9800509df0a801020800d3f0237ec8022080009d0800449017c410038082d6d700047080040b47c8001208003130800443010f2d006c469e6c000c0800047080018d0ae6b5002a08001f70325e08020080602f004460800a08009ef00a704800e348d90006004e8500004080159100376881500800067128cb8801a08005cb00e524828077e1c402e208b590016207278c003003deb401b008010510c7c44801e0801d8700c6f08012d7229c003ca5300c00960817c65001338804401ca0000240800833749eb8803a0bb02c001a410710002a082daf3000104800c01ebfc0012b5c48000121e84140016080038f080050900de31000e080a2d10004e4801e,
  0x80015108004930145e1016a0800083121eac803c080010d10aa2c803a029760002408b5b5b0000188006080281b00387c802a1a0d48001a080c29f00553480902dfa5401ea1d8c50049e951c54004a0aec80001014c9a000384bb8100016080010d0412148006080035f00e778801e01e024002c021484001608153c5002808802c080e6390010608070100001f23e740800208006d304d3cc8016028350001a44b4d40078080004f12f55c805201e6d8002a08007db003894800e080ca4b00095880d20805c890004dc82640800cb503ffd4802201c06800384dde3802be0800107044824824a080148d00e95880061b558c01500800053080015b177745000860db5c00240804eb302428c8058b8d37c0038080072726d6c48046699408008c207da0005216c86c003e111640005863bcd0004e0802051000a5c80cc0800dff68dc5480e4080969d00b694817c,
  0x801cb70061b0825e0812ac10040448020080033b01237c801c0800239b7b9c4804a020a6800340c9a2000563e7ac400b80846c69000084801a03abb000ac081fd4100010880ec08002950086e081ba2406e400f208028750054c88192080fabd0022cc801e1b48e8000a086e8510001448012136530003c080b735003738801a08009070704bc80420802f410038c080d60801b91006da4806e085be49000038800ca5fbe000b8081dc6b0001508030080019902adb08032080672700ea64801c080071f7faae4808a080017508002ef0274e1001e08021d7003eac80e622adc8066402f9d000e6080a6510035bc807208021c1041c208084080247f000d48805ac01ebc00220c6f60002c58f718000608091bd007b94801e02420000360b659c00040800f43025ac4801e10bc90001ea7eb0c003008c49c00720801ef700d7d08072080007f0778a480181bca4400aa08009a3296a8880c4,
  0x8003e53d74308020080d661000d30803408001bb0afc68801e0817b7f0002f480360806e450061e08066083dac300012c802003e9bc0052047d30002c080c6b30005a8814e0805c8700a41c806c080008368af9c803e181d180076080227305454c804e08006530151e08252080524b002fc481020800b6f00f9d880d408302f9000530801608b6ec009e524f3800600532480042081d3e7001984810066af44005005201c01de03cd38008c63f410001e0d54dc00540800557117f2c815c02cbdc003a0496e00096080b0e100aa7c801a08020a10029808076130f5c001a100007f04cba0808e08000e3014dfc807246ffe0006eb7346c00dc02265c007208000b301c6c882040801ec50026a0800814ce70008a27617c004e08210dd0013a0807808143d7001210802a080030500cd648028080add50005dc8044ae6b6c007808955f30000f480d8080059912e434812a,
  0x8bb538000c025300000408108b300013880620783ec008a04fa6003b8348270001247f5a4000e08009d970ba908036080539f000854800a13c1100014080d343001bb88060080028700cbd88216080b8eb001034802e88cc80005a080008b06e04c801a0800853011918803a221cac001a060470022608147790017c48272aa9740001e0f63ec0012034220000409d6ea5000018803c481320005a0686c40030cae39c00080843d7b000034813024605401d608004cd00359080581000005627000800c0800ec304993880240800fa70035a080ce08012470ce74c80d2778ba0021c01a49800584b8088001e080c181000354802a0818af7001e48800e6adbc4008e030750003003b2b0003c08001190133c880b6080fcb5000604815cd6534c002e0ff58800800c0638005208011fb000c84803608084ef0001f8800c,
  0x802507005dc880b8080016708001750b2999000691acc4001208006f70083e880140811e93000160803c7bfc380030264f080034080007f020460801e12d7c4001a39aff000660800161016db4801208002a1080044900a601007e1648b40028151c1402a608001853d4da8814a08009d9006834810207f530004a080009d080025704376d000a08127bb000558802c09acaad00001080244743b80006b98804001e08030d10008c080300800ce5230f60800c0801a4d000fc880180419c8006404a2b0006e019d5400b8080010d00e82c82f0019dd40048082184000c08043cf002bcc801208001e72567d8803a08000610cdbcc803e08067c101a9988034216a8000f80a00300124080033d00af3880180809e8700a428807e67f8e400960800083080015b2e8b11001a08001df080022d045665005e0800e593d3200828a64c9b4006a1ae758001e52c614000e08074b900cdc0801c080016108001af0ab0790038,
  0x8033b908d0a4800a2012a0008c0392d8001e0801639025f94806c045fa400ac162e3400f00248c4010e063f60002a3cfe94003e1a41f00036080254f0025ac801e078238004008936fb000018801208061570040ec805c08292090000f480ee05a2d002ba08033fd01b1c4828608228b90003308014850b08012a0cc1d400600800c61135954800e6d71c8005a0800083080009d6e34ed003015b74c00460ad95800140800fad00aaf0800c0803923033c688028288438006608003f1098a9c800e0800b3f021800802e08525bb00006c801808070e500090c803211c17000102991f000da03b69c004c03342c00242740bc004e066b40001a08027ef00477480600813409000c8c823e088cc8900003086426b12dc001208025cf00d6f88050058b680052025a1c001436dcc4001808510c00462b9680008c,
  0x435a4c004c0c3a1400540f10d4002439c27c0030080055100e9948348737f4c006e08001c901e04081a8080d5df000150809e16a15c03400be284002409fe4c000603ee20003210000530800059060345001c0397d40084855aec0006101c10003c08004810d360880966cbb8c002c378fa4006c04f904000c42580c002408ef25d000064806c02d2cc00720801c33194d40807808005a71a7230802422f6e801c6080258100081c8372080043f955ab8806008132e9000168809e08009d900667c8036063f700010080050b037890800e08cfa3100001c802a08005652b8020802e0800761008994806e08005cb07d0c8803c0cf2b0002808002cf008ca08054080058f00bd788006080001d56fcac802c03409c007c080628300591c80920801127002f1880725cd4f4008e7e3ee8005a0a46dc000e0800191051de8801208031670005fc80a8,
  0x5c77e000aa04595c02e817ceac038417e4e4000a08100b7000ae0800808000ad1dfdb0801c0805c89000348806c080217d002700801e08038d7000ef4802c08450e30001348028023ebc000c15b49c009c080022d060504800e029e70002e080d82f0014dc8012081fe1d000210805c081f7ad0007a8800c848620001cbd8d7800080803e11001078808201d454009004f824002a27582000d208070a500318c80380811bf10002bc801e08030c702a2b0803645378402f42e38bc0202080069d23221880380800ed50020f8801c1bd170007e0804be90273fc802c0c1d4400820800e270c3f4880480801ad702e9c88014b7a340000a08416ed0000b480360c30c0015208108c7001c6482e60800755005070800808001fd01c1c0800c0831721000128804c11fa300014080b3770002a8802226010c00328ef3c0002e12b1b400620820c2f0000e08006,
  0x8006175a4bfc80842f99c40018107c0400145e31e400b4059f8c00721d2510008a55fb7c00fa0800dfd07cb78815e0951e010000148058080050302c67c81ce08002a5005a00803221c24400223d168800a40801f7b105550807c0876bb30000a8800c081278500390081700804193004ca0802a08665db00002c801001b774000213c288004612b9c40186bebc3001e2417b74000a0445c8006008004fd048378806817b5f8003c08032e90012d08060080067901cbb0808e235ca400b604ea7801d2044ebc0032210b6000a20802c0f02ae5c8024080063d03cea4802a08003f55e330080342145d800200802cb706926880360801d4b00142c825e080013301cc30800408000e5020cb88054045780002402605800060b5c74004a080747b000c28800a0ce8d4005aab25b0001a080475d001b5c8046c083d000d8,
  0x8020e3003c348010085fa8f0000fc804a0800b29380bc0803408020470009d8806e0424b400280bb1ac02c003871c0012cf1ac8017a07682c0054083faff00010c804e05e0f0003027eed0007c0807a270033788036080247d00969c80187c7cc4001408006a1bb4c2c801208ab439000050800408004090157c8801807dbc800200625480030053a3800160800373080044300407500143c30d400041505dc01da723df8012801b868013208000e308001e704d9cd002a059e60006c0318f80082057594000c0801633014d6c807e0804d83004410801e226ee40018080023900c3e48012080623b0032a080180225f000127f7d2400c609c54001b20e2e1c02382fad440122318178001c028b900012081af8f00039c800608006650620408044080348101ea58800c056de0004008012970c02a08018086e8df000030805a,
  0x80049d0e439080360800b290036e4801808072b300084c80060800209c97968805a7c404c004208022b70764d08018080792b0104408012779fdc004e08079a3003480805a080039708006ad00477d00360808f69000de08140080101f016220801008001a508001f701824100720858ca300015c800e086c82f000040800c29c5480016080066505b04480020800b990e00a880220800c4103201c802a2eda600020148c60009c087ecd70000f881e4b1ca2005de0801f1b00641c8012087f40000a08913f30000248012077f88005a080008302f274806206b050000c080003d08000898060d90034100ad0009258481c002401a17c001c0800a6709792c803c06882c00600a63ef900000c800c01faf400020298780094080016f009e7080320800779001fcc801e080314b000550802a11117c00340519240018048f3c000e080235303eb2880d0080019105c238804e0800f17003e4c840a08048790003588042,
  0xb94c00024024a08000608002dd080032900cfcd00b408073df009e1c801a0840f45000190800a0806c6501a9dc803001a754004208009d9615e58801e08003f5096f2480240800fad002bd4800e2a6ce8001c092880000808002ef0587f080220801a2119cfa4801e08019b50108f0803c08bb1b30000188122062abc0022080782b0006f0811a02808c000e080010f01c0a08244022ae8027008001a507fde8801446bf50000c080013901e3e880700800a1300f0a880c0080006d0800281066c19023602876c001c564d44004a157760000c080002b0ac7f880120804e350013f4808807587c004a08006ad80ee8080a8080035506c7f0801803b800001c44098800aa01b80c00461800013afa08880c608f5d2b00003c802a0803cc70018188006084a6bf0001448090041a54002049d94400ea087162300003884b608ff74019e0808a41007e2080a218db340018080a35500548c802e,
  0x80030508008bd0065e10064080002b08001f30c8b69014c080035f021400801c2370a8003c08017a516a490806e08fbd7d0000148036395f1800300802b2703d4088046080a8d70007ec8038080d103000194800408262bb00069c803c08016a901f1c4801e123330001e08080d7000e94800647e6f8005a080810d0002ac800e08011c318d01880284fb228006208005990b3e34800c080564d000e3c88020804a3901b1688006088346d00009c80d208342e900004880200800d87002f08801e13bc44001e080058f005b40802a08008bf14219c8010037d94002408000612aae3c803608002e70669d880321eb9a400dc02b82400c008009ad1e8034804e32aae00042084140700006c802607ead0005208008bd21fd5c80140801c2d09b26480100800a1f01b51c802cbbae8400cc08008e10c106c81e0024ed4037e01c768001008000b502fad880b009584801c80805219000c58815c090210d00001080b43058880004,
  0x1b4bc0080413e9400180808cab010c7c806a08001df2262a88032350944001c05241c003c08018eb033984802a2d1d1000320805e27004de48064083f9dd0004ec80b608002b301883880b40800bfb0017b0871213f32c0020242a74000620d320002804b690003039fc90000e309b54003a3b5560000c0815529000108804408003b33ab880801e07268c000401cadc002405049c008c080005302d49c80d0080020b00894c80380801d2303533c8024080211300358480ac080cde500033c802408001a5008f04802c080010f0b191c80060804a0f0005808046081e29f000684803808060d900317c802e080201d000d9880500800b9b0048588022374334000e43377800160555b400080805a11017c5c8060029a440276080055d016840831c77b848014c1b1910010208003f50370dc801c37578c00726951f0006c080260f034008808c,
  0x803d750020048054080016183c52c80b60804a03002eb8801208efd4f00001c805e080016f022f08804e0801181131fdc8104086ec7d00017c8246080254f0035a881c0290298018e080290300aebc81c8048b8c003601be80001e02528c0040080160f006bf48066080580f00fcd880505d97e80022051a1400180800373016df48024080352d00f60c81bc051f24002008009fd00649c803ac7f950001e96b0ac000c8afa2c00063c1b3000300806c0501ec9080247075680018085c08000e0769fc001e08041ef024e6084bcc619a803f05104d80006be651400040de414002a9791a0001208065a1024f848006287550000c0778f8002a0800d550674c4802608000e9080023b094ef900940b0d90000c0460c8003c06a6800012080006106eb5c802a0fddb8000806ef3800341caf7000181915200012,
  0x7be940008080d91b000c4c8028080d69d0003b4862c08052ab005f0c8048461464005405f434003a60ff00006009c6c000248107c8004e6634bc0014080625f00092c80160801b050086b8802408000610891c080020805f33002dd4808a08006550b3998801c0801a3f010bf0805c08001fd029018802208019ed001254809e08015b50019e8801c080ac57000f00804808002572b059080f8080040707dc808082093a1e900003c801807143c005a07378800140ab8900036242bdc00f40531b4010a0341080100bab7a800bc08014e70013f081e00e7fb004a4080b8af002878800a0800083080020913e175000201c810002804e120002409a9c89000018805a02b8fc00025060e00016080286701cb6c80060803437018048807808010b150e398804a1424e4001c080c9410003fc804a27371800060755bc0070019b3c0030d3dcf40108,
  0x25f3800200ce1f800660bbaa4002a08013f909ca58805408155dd002390801808006bb480ce0802e0806f3d0007d4804a024f1000600818efb0001d08070080009544ead080660882e530000cc80d403f80c003611cc5000b4080060d00b788800c080d65d004330849008004b16d5d50812c037188002a080040f00a3d4800208004193cf9a080120800233029be48012bd7148001607af1c0054080ca4b007914804a08001eb007ff0804808006f10028a081720d839c026027e99c006a0800185035928805608002e317a214801c08079cf00357c806008b8415000024807208007eb00afe0802008012b91c3ae080280811c1d0000f08066080299b0019bc8050bb0dec008e046ba8008c19d410022c4a67a800020641fc0024080cbb900557c80d819b36400120830a5d0009c8803c040e400024351c0800180c88d8001c6f1350006c082e21d0001c8802a,
  0x30b24001208068690142d8802e1288bc00060294f00048080048b11a0608050080100303f40080100208200006082d7bd00008480363989b8000c0810a0f004830802c080118301b4e88042369124005808006cdac4b14808c08026ad0701ec800a249888000601b84c0006491880001e08008832737ec80201c98a40010024bc4001e080258d00556880240dbae0003003c300000c051198004e08002ab00b6ac809c0800f5b421efc804a0800cc7005a80817208012c105331c862a080115f0052f88014080135701a720801ecba50c00120802a6d002fc080249617780010080534b00dbd8802c0801a4d133400800a1b5c9400c80c7a4db000004802e08001b11ad600812008000592316c0800c2e4d48002a0e583c00a803daf4008008000e30800469031ec500646004bc002006f02c004e0e74600018083ab0000608018a7000bfc8046,
  0x8001b1014b84809008069e500c91c806a01dd48003c0800869008a00803837a0f00012326804002e08238e500009080246bf23800ae0801877000edc810e084b9250001508092080062300268481ce033050000a0d671c002409222c00500803ed70003f480340ba41400500804a39000974811208013ff003258803608259c900033c809c06231c0054141f0c0018080833f0160ec800c080003b1fde2c80a4080075507bcec806a04a238000608000e50302dc802a2d20e800129b53d4000e0fd3e80018069548002208001af2b641c8056084eac9000158801608e29c005a080006b05fb68805011a878024cbc27e00034044778005a0800097074acc800e08012b300a8688046080016f04b9fc8050080161508932480b40f079c04d40801a3f0e3abc817a080067908bf588004080063d007590803e02dbfc005a02cd4000280257d0001a,
  0x8d7909000018800e080017f08002b300a715026e377ee001bc080483d00550880804e002800120800463089a94801c0fbb5c000ca712dc00620558b000dc08016bd0096a880ba9fdd9400260a2617b000008800c08035c301cf608012080096b00851c801201cf480036360a34002403afac010e190ca800d60826f0f00015c804e0800f4300a740801a025214052c08029690044048168303474000688810800500805c4d001cb880420804bf1011eb4801002dd5c00f85e985c002e01e3a8003c01a190001e557874004e01d9280044088741300005080585151c0003602c07c002a0800e1d001500801e080161300336c806208004bd00f800807808007eb001c90800a22f0bc0020733a44002e1195e0002a080099b0017f4801a08011fb035a38804085abc8006e08562b70000748070088631100002481be080013700c9e081da,
  0x8007e1006fa481d40800c31031924805a0804ed10058108004080e39f000318805c080025100a33080ba0800df300116c85700800493080065500808d0016080002b08000950ac4d1000602dce40068169f34001c0899b090000cc805c081708f000a0c8010084f29b00003c802a200000b3b87d080b438d43800128e54a40012c48a80002a084bac000805fd44000408009a3011f4c800c080085f0bb0d4803004cbb4009e0d97600022097170300002480c6080023b010350806c3668e80002947344001c061cec006e0e79a0016208135c50012f4802208019cf00f828801e8ad05c0002080cef5002878806408dbd00090080928d002a9081c8080178d002760802c03dd480018080004f3dfc8880100866bc30000a8801a080253d033acc808e080089f0d8318800609eba3d00000c805a080214f02a678803c080015b07287081c4c8f0780016080fe2f00207c805008020ed0033ec80100808957001a348132,
  0x12a128009008004a300b328801a081fdf300098c804c5bae8c005a7465f80002080e4c003008008f50c0b84800a0804a41016260807a0801ebb002f14801601cf8002ca1f229402f4a43ed40026080061700a1a880280803ee70010988038390bc8002e03e04c01f21c717801aa080124100219c800c0822ad70001a4808c080016f9edc5c802a03e4a0000690a58c001679993800020807381009cac800c0818017000134808a037c18002e0845c4d000174800c3b289c006e0800761001ec880d20258640208080021d02d6cc814c08201b300018480163e5a7000c20800137080034702257d0010dc2edc000e0800773031c10800a70ef6c002a23b2480018080074b001f38802c08005292da7008006080047f00493c801e080010d36702880e408000df041ad0800678c2e400700231540012080006708000b36f7ce10018084cbbb00009080b61f39c4009c,
  0x2b9600436080035fd0b8dc801a02f3c0008e08046c7000b7c80441c56a4003c08c112f00005c804008146b7000a4480e4c81c8400140fe3bc004e10e248004208056e700087480420800d8d008c508028a64640001401c318000a080056504ba8c801408002950a60f4803a080058f6ee4b8800c05c67000480a314000420801369007e6c807a62f27800be0807ced001be4801408019db00669480340800a3928140c800c0804fcf002a54801a0800107033a90803a0811b1300039c802a080001d08005031c4329004808010af00ac688032080102534c94c80e4040c540018092684019e0807c19015100807805dad0076e0781f400160802f05000858805c0800cb5009050803607ff540022080193104dbe08008080f40d005a5080040283c800380812faf000118801c0804fbb02e1a080020aa53c004e0800e5d00164080160800fd1000e4c80180800cb909c0b4806c080013700f81c802a,
  0x8013f9001068800c08000e308bd10803c0800e9b011bf880b0934a78000a08011810b222480380849e1100007c800abd87c00090080033508003ad0049e10054080061f072348803206d814003c029584000a0810d0f000c788012088824007808001b101811480907cc4f40060080002fa3f764807a89a9a0008e08011e7075ce480c2081a0ad00130080348690e80018080035f8a1c08801e080060d519c3c80142d9e8c0024036bb400721461e800783d4818001808007511d316880f4177ed001ec0494e8022419b1100012097d709000014807808007bb03e22483340a4394004808037d5001a94802a08000bf034410804a0800f532e73ec80360845f310003d0803a37d82c01565315700056077fb400be080e3110008b88038080015101f558801c0816a090008a0801a08088d3003de48042080004f05ea68806c31931000100800de7007dd08056080262903eadc80d2,
  0x80156700167480c808ff6c00160801b370c5f58809601b8dc00120801079004f08808c01f280003c0804253002258809607ed1c000a3000003bbf128805c08019cf03a1b080c00800cf117ec70806604528c0022080116f001c808054080065300ef5880500b180b300000881a21eb0f400ae111ee8001208002ab080051b011b8d00149de68c00484b3bfc003a0dd8f80014021260003c0800e4b03e7c880580800955dafef88020080329f00c638800606896c000408001cf0086ac802a08039af000b7080b008076db0043d0809008045f50038f0803a01b78c00e408012b90255e4802003b26c00300803517038af480404701cc00601a0acc009e072908001e21231400181f8e54000c08003dfa3c174801e0801eef00137880722931ac01ec08068170009ec809a080045500cb58802c080139f2aa6108478080064d843480810a08298d500025480420d6a480010,
  0x800bcb0083f480260800d87004a688130055c6800320849a6900028c804c094644003604e6c004a608148a300028480ca0805e730179a0802608102c010e080623b005af881a232bb6c000c04f9bc00380b71be7000004804662fe20000209b4273000014800c0809f910001e4802a26b930001e08001f700942480d008016bd00e43c802a713100001819743000200803ae1004330800c0801709001538801c132cc0000ecd9aa4002e08003b9005b68808c236d10009608004a90800751004575029e080012508005cb027589021208087c500139c81120800c5b6b1600839c0802f4b0179e880020802351046f3c800401f6d400306e94e40060d7a60c001808000d308001391e91ed0012080038f116b3880180dc9c80086085f52500020c800a08004ff0163088014214a50000c080481301745880300801b05037678809696378400a205e678003c91519000842e946800e2,
  0x80a7ed000420803e084cee50003ac808208000e908001a506b3a1006c0800359080069d007ae901460800f47001b2c81f20800443007bc882da064ddc002077623400b2080bfd50079808002067a3c00187c3da4004c080045d003a74800e08010bb0671f880ac560040003c0513d8003e08012530259dc810e080329900107080340800f9501d89880c6080006d764874807e0a8b40000209f70a10000148052434958003889d24800e8ac627800de080121f37d8d480f62b45b004e8d0d5a000309ccf80005208a02970000848056080a6ab004ab080041138c8004a08010c90044cc80a008020e7000cfc800c080003d080006507c525013e08018e50063c0809008f2ab9000060807a08002a5274c3480181c9ad4001e0808e25006640805a080293f001844800c080543b008264803c080017f05c1348030026a1c000c02402c00480d993400129aaa1000660b2844001c291bac003c,
  0x809deb0016d481a40825b7700026484ac17eafc0010080006108001af54a5250008080d8fb002584804c0801d7b04ac4c80360800acf184248801a082aa3d000c2c80040800f4d0037a48032058c58000c0a39d0000c0d643800060816ba10002fc80185de35c00121c1ee8001808bffe700006880302170a8008ad2cf94004e089e780004080006102d330802a08002510fc0fc801e04f2000008080c1e7001990805808000657047c0806e083dbd1000104803a0597f000ae0807621003aa483ae08015f7001f9882a60800a8b51474c81f2152598019e022c440008080429103c284800c020ec400220514e0002c0801f9d0381b880105d2538001a31000c002428c9cc001c080556f002ff48002080004708000c54a96b1000c3fcb98000604fcfc000a23e2d800920dcdec0024080c4d3000a648018a1a974001808005776e9edc8018037984002e,
  0x838f51000364800408053f5022fbc8026a97108000a080a0f300288c808403e0dc009608008cb138ff0800c097758003c08008ef021f60820608db42b00001c81e60801e25026d28806a080f42b000c54800608001eb019668805a5150040036038b980044082bbc700020080100feca00038080048b01e610801e08077e1003dc4801c0487bc000c080245f000c2480060816e9b000168800c0808249000840801e04808400f2b66da0001e84a2ac00e208000893110a0803002e740000c0801f85004e48800e08045550004dc802865180400360801e01005d3080600810df500021080061961940062080013308003b30235c102aa08000c7193b24801e080d90004a7afcbc0030080189d0195948028084962d00026480b6081708d00218082f405043800e8984cd8000608339470002dc8002081b0d7001658801605e53c001405a82c00580e0e5c00120802db508adb0805a,
  0xdb0180032080a2a900070c80120800f43003ca080460800e1d004fec802621fcb80034080a40f000960800e3200d4001c080914f000dec801e1fa73001100500b0000aad897400186e880c002a01b2880054080be93003bd08026080172300a1ec802403eb04001608000ad080011902b111005a080009d1f5e6481d67b4b700018080094f2533a0802202b2cc009808009e30026d48058080327b00305483f24a6228003408001070800565020c11004a0bbe4402a629afb000063d0ba40018080da0b000b0c800a080de97000180803e03ffbc000a080f0e900495080f690b76c001819e954008a080002f05ed408014080be250004588012080075714a67c80726148d0001e0912cb500001c801c0800049110bbc801202cbc8001837ba3800c608017b30009e480c0080018d08a2c482ae0334a001fe0801763003d04802804419c001e08004c106e0288026,
  0x8029830051008012080121d0176c4802c086d955000094802208000d30c2640802a0498cc00542acef4001e0800d0f01789880cc08003fd00a6b080200800bcb00b2708046913b2400eaa57b9000542d9f48006e08d31c00ae080085d2fcbd0829208adc890000b4808608006f110f6c0802e047d9c00260e4968008e1d6f640012080a7570010988042080078b020dfc80122cc790001a57082c000c080076101f34c803c0c748402fa0800d2d006cc8816e08021af000c3482160305f000100866403000210802a0a7cc4000c36b21400260801e8f001388801808010c1018898800a08015cd02724c801808002650230348006080014b017e38809602649c006e0800a7f04ee50801c14fb980024080021d178d70805a028cec00786414cc00ba080156708cfe8804e6b62bc00080fddcc001e08029f3082910803048787000f6080044300f404868e,
  0x1f6054001e080009d080055d02c27900060801b4107e0ac800a080056500c7f880380491f80004080ea7d000810801ebe7d840014082a403000aac802803bfac00c21dac88006c080114500cb20805e0d0c5c011408000e509f45c80444433a4076c0865b6d0000248006430470000e08045d900f7c480900a501c000a080227f02550080240802b7b0051a8801e0801b370b8bfc80020801a930095d880040d1730008c02ddd8001004b8e80014c077900016080010d44c57480bc08002a1027cf4800c080fc73000c74803c08067850064f4803c08658d500019c80fcd3b604005e33acb0008c0213c80046080179f007fa4800c01b33c0036080354105d888807408007cd19726083ba1940cc008882baa4005a0833485000168812e080413f00c11c80f63b6620005412413800e40800329007030804608003a900d1c4800808046810107bc811208052730041708078,
  0x7966c8000601e2640092080e6570004d880340800529890250809c0806065005b38801e0866001000024804203f7680060080033d8682d8806c0800f29011ca083bc080007106d568842c080005916ea70801c08001df07e1f8804416679000360b8b48300000480120800b1102b340801c0820497001458806004a02800ae08011051c92b4803609d980003c0de5280026080b14100017c80466e5410000e080a4e1003eb4801c60cd14007801e24c0006080065b0029a080601628a000440a766e3000008801c0800e59018ba0805a5d5f340072080083f0027a881200800ef90f4fc8801a6c124400280801f39011c1c80060800b1b116aa8805608037d50044fc803a5b3908058408000a701eb90819c43c428010e08495c100039c8044248a7400040dc05c00260800b29006ca0801237948400400469a40024080004707ad3c804e0829c450001388038135d480012,
  0x201a38005a6b64cc00080aecd4000602da88009008086210006088016070ac4017c080132d00327482880806caf000634804c080025700dca480fc06ec94009062e764008c04ce7400047a729400fe231b680286af3af400140801051000f4c8016080594b0024188084080010108001df0249c10060051480000c6a97580026131134000402553c00560a058c70000088040080cd630001988008080071f0287f8800408775000680889cf30001008042080cf3b007f5481449d1ec4010008016e10011ac82d80bc6fc013e0876b80028080e4cd000708805c0800edb2701c0806008026ef001a00804c080754d000768802413f560002a080783d0081848038080111500bb3c800608032f900995080100803e05001d10801e080059f0204cc806c057e1c00140807b1901396c80460809557000b88801802cc8800848e6770005008000e5041fb08004,
  0x13329000260818ee90001948046084ff2700004880120708b4006e0801aad001298800a0800167080025701368d02e802589c01fa608ec0013e0805713001904815008392d500028c801c6575dc006208002a11dc4c8803c261a1000220800509002ebc8042151ff8008a08006830182dc80900f95f4001e08002ef00e86880e6080323500090480be08001bb06f0f0803802a0400018080629f000ad080121b2dbc00040800a2102921480ae065f28000c0b7570008a57351c00720802653012168807e080690b00cdbc801a02e1c800220afd64000e5910b8004c092a26500003081280489800436032c7c00380bcd2fd000004803603741800589a5c18006e0808a5b00cdb48004080ea11001854801208002399f7c80802408155fb0001f88036081ed8d000264801411c55400b2080003d0bff4080200ad800000a19334400200800773042ebc800a,
  0x80045d003e4482620800c2507f4b88002027ab40058aa2404004408040df009cc480247a603c0024121c7c0108106144000a02bf38001e081040b002d9c801e020610001a7c478c000a30000053659b880081271d801f622d6ac00a821d68c00f60800b890055b0806c0759a800a80800c77002c8880200800d13033d18811808001cf02c478801408263d7000fb08042080092504015c803c08037ab070f84800c8ec204002208017e111cfb88036064b3c01080801e0b00179480b40710f4027820b00400122a2d4000420800ed10019ac804004442400b60800a979e5c708040080954b003ff080028f422400ea0800443008c4880b408002f508005170080310004bf7678001403ab200082080047f02cd9c81a00dab1c00ae0801a6b035540811409c573f000008806a9a7874008408003d7015e3480440800e4b00152c800a020ee00018,
  0x80380b00332480ae08005c900ba78808608fa8fb00005c80d80807f13000704806008006fd1dc8e4800408001cf0af59c8038294694009a08000e9080010d0532b1003c080833500055881a061ca7803f60826bc7000fd48004080041b05c25c806208003730274c081a4083923b0000c880d0250f6800740807577000b30801005c0d0004e12c02400180800d3d01032c80560801ef700a10880040801e89003c30801e08024cd012b7c806e080c02f00015880341cfa10001266084c0012346458003c0800abd2a32d0809601ce6c00500800175080024b00aab5000c23f08400120804ea103243880180800c6d2d7ee880580800a990048188024080064d0035a080140803a0300672880400771a80002054c9403e808042970004148012080067986e2c0803011ac600008080195b00f4f0802a0801d710ac9cc800408002d7c53304801876aba4002c020eb400300b84d4001c0801ab901335c803e6076d802ee,
  0x2c6f0005e080187102c67c809608005b316ebb88126080031d27df7482d2080004f080084103fa49026408002e70ff6108262095d240008080175d0117c48054080035b03722c80540801085003f14800404dd54001a168e9000180803d2d019060801602106c000899e56400a602e5a8001e0801a2100168c803622af7000780809f7d0003008026080ae6b0002bc80480803ea1000ebc80661533b80004d68270004a08029bf00541c80e4080567500b2fc80ca032160001201b2c400300f8ea4016a080049d0044988018bf00f8003c08000df017fe080100802ed300dd40800c026f280084080215b0011a0808644bd14012c0810283000d1c85b603e670000c0466c800260800dab00646480220800e872934188044036be0004608025bd018384803e08002931b8d68803047fd6800060800a93070d5c801608007db35b3808054077388009c08000530668a08036,
  0xb75f74000c080819b0004b4809008104ad00037c800a080001d08002b3150c7900060214ec00a40808bfd000e14803c1118d400660c076000402d44a00126c716340006a58928003c08088fd0003f0805a08005d503b82c800808000e350e954803c080163d00205c80060a7df8004208065390007b4803018a5ac0012080b7ef00014080040800133016db8808a080043f206d6c8152087c8000d00800e715516a085a2080317f04ff9c815c0546940036080389900081880100800be9050a188066080131900a44c800815cd4c004201a938001202960c0066069338003a080022303fd8c805a08007b57268a0801208008bd02f88c805c080089b002804802a0bb090004e080fa13001b648028030e64002a526770001e4a166c00620801ad71b33d080420801181002f24805278e718007808000595ae808802a43454400b038d98c000a080013d037e308020,
  0x81489f000760806c08001e7045268801c01dc100048080010d02df00801202ae34009608013df002b50818008000530f86d08150084fe8b0001b0806e08013c308a9f4807c08221d100045c801e080ec6f00600080240770280038056f9800a60836b390000b480d20800463064de8803c080003b100004f17d721002c2779580058270bb802360841b0100014c807c06c75c022208162c5000f30803808004a31afd4080060be21c001e08001c9015388800cca92e0003a02333400140805c51003c8c804820de84049c058c5c002a08003cb00f46880080800107051ad8803c080154100c86080ac12fdc80018080023b01e3a8800e588434009c22e5cc000408222df0008f4801208072b300985881fe021d2c0168081406f000e4c800c080c655005f4c807438dcd4003408059030061448032080025f075f8080300a91200054345b18003408003fb016830801408005291634988012,
  0x3c75dc00280807f1901313480180cdeb40074860504001608005770f2df0800e08002693ed214802208a49c9000030803e082a41f000154801608006c59e0ce8802a05376c004e08012c11642c8800608000b303eba4802c080594b00052c80460814a350027488006026c340006c58710003808016f70ba5e0809406ff780048080b0bf00034881400821f3b0004d88160080c3d300757882ba0a78b4014e365f5802541204d00022080035b0bb254801e077a900006092e8c003e0804c7f01929880ca01ea44001208005ab00da10800604efcc006e080410b04a5b8800604e2fc001e08001850cc6408072023be40004020214005cb4fc5c0030036af4005808001eb01881c805402bddc0026080166d000ba8810c080015d151800812e15c33402c4080002b06ca8480960858c6300005081f808096350013008010080060d00f5a0800c01e5b80014,
  0x8004074cdc40803ca99548000cbc3bb0008032a7d001180804f0700078080f21d03b4000a02a5b8038008000e908001cf0c93e9004201f3fc00ea0800d137902b080702b8810002a5de3ac00120809715001608802608016e501b82480c45a2484009008011d70bfcc4801e01cf080068d7483800760800293bf304c80020878e0f000128809c08010f3001850802a15efb4005e2c6a6001324ea7640194080c6b900045482d008018a70018bc80be145bd80068083ad110001e88280086ea170000a8811a080782b00021c806e7f19f8000c081d479001000801219300c000c080273505df9480102cb77c00240800ae512ac5c8024a54b3c0030080a30900045c800212e710003c0800377016198801801bf68004008066950009788060724788000e08037f304c6ac805e080049354f570800c129d9806f208028c1007c6c81740803e57003d0c8054,
  0xb9da0007201e82c01b001b08c018001db7c000a079698009c0801ce10035d0801a0802fed0064dc801e080012508002cf0803e1001c0800a81bfe8d8800671264400243bd68400301b0a14004a080efe9001ee080c00800cc70014e080d6312474003c0801bc500d254803608420070002708024bb2d380060213408004208195850001a4800257d10000460800af1004644804e08029870014288030080293f001f98800208033eb004de4801c0f9b04007808006d300426c801e080016705cf1080ce080055100ac34818408003ad00c264827c080013d00f62481c4081f0a3000d84801602d24000a21ae05c001a08009a942d628806c026fb000ba081b37f000dcc834c01a97c001401e574001e0800061080042709a001002a04d47c001802aadc002e457860001408023c50049e88028080009703eaa8803e05fc14001008172f10001ec803620f1600030,
  0x69474006e0801f01053318802a08085510023fc804607a1a8001a0800a391122148006026fd80040080038b23d8e880ba0a173c001a080c0f100299080a8361de0007e080129700874c81ea08004cf1a0f7080e40803aa90070c880080476a8002808000df051888808c044cf0001208005a703266c802a0801567001298800c08063c5000a40804c05c1d800480800ae5bb5738817408005570131d0802008009ef06173080180813c790001c0800626b5f400b2890130001a0800851073cb4868223b39800c604fe9c008c40585c004247a6b000780800097019400802a01aedc000c0807d1d0002b4801c0a3d04002c076bdc00040a0efc0066080032b0f5af081080809f6d000ae080080806cf5000d308028080017f88bb40801a0c2b3ab000004800c08001750800265068025001c0801271010d6480480800e2f38a93c8032080009503fcc8807208030df073db482b00800a61733eb48272,
  0x29c40006c81e86800c25b9f94002208002a50cb3a0809608001a342942c80180802bf902a65480c601ef7801f806b5680678080031d0fe268801870432800560d631c002a0816009000278800c08095b7001d5080040811abf000108803e0800fef18ff4c802a35d7d8003a08045ef02ae0480320800b5d017de080a0c07ce000020800e3b06ada4802a045158000a0800b15016df4804a0803cd1026720802e080eb5b002c04800e184538005475a700000a08015bb000ccc8030080074f00ab54800c1bc56400080801d870053d48012599a40004809d030002801c7a000a402010800121599bc007e08140f30000f8802e08007ed0036e48042bf6238002004d848003c412ae001960808851009774846a09a64d3000020802a0801517002594802a080022301917880280800137029118805608520e70000ac800608006a32f8490801c08000fb080051700e5990012,
  0x67108003a08003b311964c81340800509452554804e08000fb0182c0802a080016f52cc548028081f99f00012c800e75050000a611036400505745f400a006aa04000208145bd000d9080b4bfb8f800102257c8009c08008cb00bdf0806008006bb0847b08026025a5c002208010870015c0816808026ef0007b0815e080154315844483fc0800071080092b0218d50222080243d0030b8801e08006a102456c802208005f3006fd8801a0522ac009a0443100048080052f0800599005881008c080279d00b0a8804e10ada4001208000e30c4798803a0803d7502ddec8042080003d077850800e03e75c002e0800c91008a188006926bd4004aa3d75800ae3251fc00349eff3400785dd6bc00265250b8004c01d40000120804d0f004c5c8008021944003a081ad170006a8800208055b100943480580800e21394044800608003d7033858803c080b93b0002a0800e08003470f4c648022,
  0x452d0000c0808a1900049880424720d40020080a723000d0480a00599dc000608042e3016ba8802c08756550000708028046800001408007f7941e88801e080686301294c8016080006b082830803609bfc3700000c807208001cd12bbe080382207f00084081513300039880ca0800ab577019c800c049254003207563800b2080037108006ad007d05000c0800d87099c54806054b514017003144405fa0802a97000d28801e54d32400600ab7c4003a081539b001b788050080145902b1a8802a0807dbd0013fc8004216fe4007e08002d7275be080380a0370000a08024050597cc802c08004b1003f7c805e2a8d18000e08001df105124803499f5dc0012116be0001e04c85400420804531016fe0808401c278000c080518900120080e40800025216678801418bf50001c08013693acff8800c08005b307c7408054458fb804f2b9411400e0a1ebd4001e,
  0xce77800e40800943179a30801e08003d701cf5c802c08f9a4000a080217315091880140890c4d000040801008009ad7d4f60803e08002a12b513c8084080ca0100014c807803a384002e066210000c01a1d800120b868c0048c6ed0c072c08319c0024080010f02c70c806824cf1c00160ba018000e03346c0006080094f066bc080183b35f00010503bb0003e080f2a700028c802e132438009808083ed000ed880545ceac000b40800d2105e2988100083410500034880360802fdb0014c480385807b40058132f2400202a056c001209df88000408006470df4a0800c08330c10000d8805a08001a5080029504b5050056086801700002881fe068c540004080e791002754863e0a46f29000008801c08000c508001b712ce11005a01b15c0008080a1110042ec80220801993007c9880629ff9ac007608002230085088048080167500340880082be3b80004,
  0x224d0805100800aa95bfe6882820800be90f0244801c081f7ad00060c8054080621d02733c800601e88800d208036e90067bc809686ba88001e0800dd5001794802c08008dd03000480842bed1c000408000fb06c03c80200803611019474803a1fa550001808e1a0003c0800acf28c36880bc5f98d000781039c00016080008b080013703bb2d000c0806efb00075c8032058898001201a354005808009071c6f748014080405d0360c480040287c4003c081357f00024c803601d0d0001476b068004208338e9000134800a081c933000090862010087000160994ea500000c8422261640001c0800af312bbc880120805c870118bc802a08042cb00195080625ce6f40096020720002808006a1147f90803e082a94d0002e4800442fe94001210abc80042080067f25f0a4801a0800139012a9080180800151080025f03fc4100480801b73039e90801e6cdbbc007008004ff5051c4801e,
  0x7948f0000a8e8cb40006080049307e750806008004690e2d108018084a9210000608042136e24006206e6c80004062c10007e08027e30022bc8020080052f3f50d4808e0801e8f00b2f880da830a7c012607e59801fc0805a3b000a80801a0e04640016080281b0e64608054080296900c6a883020802e57000d5481da08012371bc14080160800119012ad4808c081273f0000dc809a0225a80044080406d0010c080160dcddc0006044958002a08055d90211bc806205339000464c46f40030735b1c002a0690f00032094a65f000014813e08137fb00101081c6080051b0052d480c6080064104e228800e05ed240088250a1c00129122e800ae080010d02ffac80120800df30082c880a827b9580068098f6800100d13b8000e03fecc001c0804aef000f3c801404f3e40078081bd510005b4805a1756d800640823e570003c0805c,
  0x163f44000608018d7044af0803c0800e87013a28802a08025d9006d748068098a8c000408027af000b34806802cddc03ee18ba60010e10626c00560801543054f6880100802a890038b8802a18e7840008ab2f84003cb1ce840048043cf40024080112d210104802aa5d75000120812f4f00074c80361092e0002a7bfe0c003a08059e30010c880b012a748006a067eb4000ebfa7780048314818005203531c0008080100f00251c83103d8e640012080024b050400800c082f2130000a8803016dec80026082061d000e7480340807bef010404800824e794008a08079a300a7f08070020c10016a08039bf002e6c8082023ec8003008003a1a9b16880c2064a2401e60b02e80186080233300394480a20808dd300299880100808c8f0094f8801aaadf4400b8080062b0099e4803695776800200826e01000c3882ac,
  0x40f4400ce047ae800a6080903b001104802413430400c8021f3400405a8904008c080001708001b12fecf501c6081660001808008290eaf30802601b4cc001608000e307afb88012082522f0001a4803e33df48005a0e471c0064084817b0000548020027f64025808040b1000a84802421d7d400a0087863500012c8032080267b007d0081f2080011b028214816857b18c0028081399f002d6c80061bad1000d20e9c7c001a08007bb009ad8805e95e6a40024654294005a08004551568a0817a01fd64016a71ee680148080089b3951a8806e081c7cf000134800617dda00058032010001408006416caa6880100803a6d03c0a880180804771010b188044100001d264ad08040027d5000422337b40008276cc40082332b68002c080011907f90080ee083e3cf0000b4821e04a518004801c1f800280430c800c6,
  0x83b1fb000270806808000470b7380803a0801993012d2c80660800233116c40805c681bc8004e096e4b100002c815a03196800ea0800fa700c39c807e080328d015258806801af38002408000b50242f08004887b6800020825c2d000904803a08013f90034b08024558eb8000208002a536734c801805695c00104d95a4002a0800185681c60800201ad14000a0800359021018800e08004c7007dfc810e08093b30090d0800c081b4190004d880cc0536200006094264021c081c49300114482f223f058006808005b30f2a8883ae1d4fac00660217c0000601e0f400240821c6d0000ec804e75c130004e09c4fbd000014809a080db31002400801206377400061a4f300090344bb000120800ceb003e1c80080261140010281c640018d018d40054080078b00384c802402616c015e080032900c380810e0809f370068e4846c271e9c0084,
  0x8028ed03b1c08056083990700007c804208001192bc690822e03508c010e0db578035e080179f01ebf4804e3f84c000146e21a80004909db000c632cbd4001208005e70055e08032087abf300016c81380500b40018080018d034f548036a91ad0006a08015f7000f248212243848003008001a3018788801c0781e00030080092509fc00802adaa96c004e0800acf001c5080200801db30598d0801e08000ad0331e4801c080082907776c80601a718c0314387394014a08093010001a080100808911000fc081e20575e4002a0800c31016f1880c0026338004208008150021ac805233660000060c570c005644b7c8000628281400580a506c0006080157d1e4c8080065737bc002040f964001c0800259040e0c80aa0810da50005c880b8080296f003498859c08000c52a62008022080a28b0010d480180817e39000b1c801a080e43b001df88004,
  0x801915011e6c807808000c7093b4481620804e95000920837c080009d3267d88056080051100995c8012363fe8002206e7cc00fc0634ec0212c8ed9801a804d26800200885ecd0000c8807668948400020805d4f0002f880b4080e48f002710801c3442c8002008003cb5206e88048178d9800120802c770af514801c01b27c001a08520e5000068801c08000a3080017b0b06410008080001f080004f2aafd1001608000d308001b10ad27500320800ce50598608028080006d08000e5030c31000232857c005808014cb00192c80620a43a8000c08fca7300004082bc02d0d8021008001cf03d8d8801412d90000a26dff3400a87e5c8401902d42cc003e0a0fbb700001081f60810f5b00027c803808013af063e0c801206a490001e1ec95c0010080015100e5a4801a0800d130017c080160800abd001764804e080060d0499088054080244100207080cc030eb8000e01f984001e024b200010,
  0x88a238023001dc08001608a68c700009c802c080049d003a64808e0814ce7000348803c080006591d7f08054328578001805488800360fb4e4006e06989001ec034808001c2267a0004808000e9010fb080440802987004778804e080044907bc8c80ac0800e3b00333c80aa08005d5228b0080de080025771ff2c8006080183b01cfe8802815cd68001e0801aa713ab8c80120800e8f00b148803c25ec3000e6080082303ef24852c264504012c0800b6f00a02c80200d3d5c0006566a08007c026fd0000607416c002001ed54003c080867500e8ac80640822df9000f9c808a080136909b1908002770cb4001021153c00020800acf010f18802805449800443266f000240800c950fd288806c08065a10003d080282c3c40002a0800859002eec813208abfb90000788078075dc8000c171a8000301959600008082eeef0000d0801e,
  0x334c2c0210105da4020a2ac750023408000610276a8800e043a0c000a08008bd004c08803e23c5540012398c380024080082941b0308028080dd350015c0802a0800d4f02cc04804e080f60d0007508020080098502d190803a08003fb02372480380ad234005407f22c0072080045506a420814808281870004b0800e0804b770096748006c1b178007208006d300df3c803c1acdac00ae08000673dc2708016080543702b05c802a08040b1019530804208001a300f324828408047fb02179c822808013370127f48012040070002e089c2bf0000fc803c080bfb9002a24800208001df217118802816d4d800300801e4d000b58805008016bd00a828810e0800b1100c58c80409674dc000608053450059a0803201dbcc00603eb32403e2080491f008238801e37386c00140cd06c000408896470000fc806c0cc09c0018095d6a300000c800851cf04008a08000e97176e080ac,
  0x800053080007f040a590096080010d080034707401d0038080051b346834807c342714006e080087101e71880ac03dc200072080006502472c802408001f3010be4803298f53000184012600010a53c0003f21a16d4001229e80800660baff4000c08007d302758c803a0800e870355208002061a9c001c05571c00120800059072cc0804224eb44002431eb4c001206e0100038080286701792081cc08023ef016398819409b360028e8498d4000a705ff00098083e5ff0001c0801c080251900a368801a6a03cc018008001b100b1c480529aa610007e08004ff00452480025f581000280818613001aa080ce1c52ec007e16be680010080026b0a57f8801203ea3c006e08026150088e880240806d310027a08006080fd510001cc801c071d3c00600803dc1022d7c8056021890000a024edc009e080076d0044e08028d9d43001e6,
  0x8001391e431481520805bf30003c8800a0d581c065c08025010020bc800a03c7f8002625b34400660805bf10008c0800a0802ec30565a480302d8664000c080004908000951ffc5d001e08022310d144880120adff40006080220f0007c880ba080280308a0fc8062074ab000160c44640012080134500f6c080380803b2100e69080100808f71004a1080320241e400220802593001008803c080059f08007cd0039910006082379b000c6c8084080658f003114801e08001fd019d40803008001a500d3e0802c0800c61117d28805802e8a801566d7fac0030080042d2c46fc804493a0e40030080205f10114c8246080632f00566880847fbad0006c08008e93be138801c7d7fc0007807a6d0001ea08384003608041bf00235880140a958000ac088b1090000d883d40800a312e7a80805e083dfdf0003b480181405ec000812b68c001ca589c4004a04eb98006a02d72c001e,
  0x1d914000402e14c001808016931a271c8006081c35b00019880ba4580040074080009d080029501aaa500220802f290858d88044080023308004c1016421008408006a3002998801c0801085000ea080240800cf1028ba8809808000c1072f38805a080727100cea480ae9753b8000a0219fc0042080010d0dfd40802c080eb310007b8804e145b9400ca080162511e3c880180800025080083307d779002a06221400684f86040060080a421006cac80304ca65402860aa778026a04691400440801de100242c826e0800ab5158e808150080079f02316080d407edd8003c08059ff008fc0809a01ba140032083651d00005880067cadbc002a180001f0b4ae880240846d590000808028b697f0000c080002f080018506934900aa08007cd01ab94802a0f2ab0001e0800dc7173f24806a27d9200056080010f5c2d54801007aa6c002c0ad77c017a08356e9000068816826ea1800282043480066,
  0xdb11f4000808005cb062c84802e023e980038080aa5d0001b8811208035a1006f9c8038174cec06f4036eac000801d0e40018184d74000c1a7d9400540855eb900016c8036351fd0007808003b901762080063ea95c001e08002e303222880288e44d8002a038e1400627d4e500054080139d000e98800c080a3b700e030801c08006df25a2c8809c08001cf01bf00802008018b9035d40800a083aad50000b480720e5668004236072c0026080f3670007e880400808131001ae880263133b4000a19d68800123803dc001e05299802460800b9912a1c480780800a81045d44807a08b925b000088807e080782b014b948064080042700638484a0083316100020c80788a806c002a30c10000420803b11005474802a0a0d78100000880100805903001fc880780b97d80042080040f0207cc804e0284b800026fc67c0076149e08003e,
  0x818ae10011a0804224138c005c080337900ca3c8030080078b00a1cc8034086034005008132b500025c802a080159b078608802e01e30c003c091ffc500003c800808008cb6764a4802a0810aff001c70802208008330030cc80260581e00012045d1c00580801499008e74802a8159e800aa0800d87138bfc800c086f540094031a4c010805340c02ac08015cd01f07480c263ff6803c00b0638008808022f709c37880660802e2d000a14805008007c9003b24801e0801d1b00ba40803a08024bb0016ec803c080091d002b14803e08008bf0244788004080033701719080e0886af00016080d549005a3c802618d5280072080031d009a648010082c35f0000fc800c080049d286af4803e0b8f000078077410004806f58000d20800d4f013e64802837b114002408008e1060dec802a080009508000e9018b7100841aeab800f60800af30195b480860855b000040800ef9001038802a,
  0x82be65000094801e069c50004e0803c0d00076c8040063edc010a5d66a0001c0801d9902dc78803c08020690ca65080560c0d9c00d6080206302380880f61784f4004208000613bc298800e03b824003608000a708003970246a1002a080011501fa2c8084080044300b4a480420800377004fc080a008001c1247e00825a03500c01e4086a6c90000e480bc7eccbc005a1b64b80024af3c700072081202b00297480c608179db0000a0805e301c4400080807d53001c9c8082587130000608237970004bc803608012cd03df988012085986d00003c80020801271031e50800c1269c8005e1d01cc006008400030000e4801a0800a3d5277b88054080ce0b0037c081a8080015dc2d1b080ea0800985004fd484ac9aed9401780800c25257184801a0800257009e208076082bba70007ec805434cdf400380804327007f648006080139f003d3080d606bcf4000e08006790068c8801208606910000648022,
  0x8009a3002e3c802808011590bfc4c801e08002a50522a88024b9c160001432d51800c647ffd4006c0801b4f15db14800a964740002608490130000bc80243cf6d40006087bb270000a080180206b0006008005090122f08018080397d000680840e04288403540800a491076cc803a0803607009828804e0804b6d034ecc800c08003cb3275ac8026151e68005808037d500e0b881d60802f830058dc815036e95c0036bb442000100800f7f01044080080801499013310801c08004ff011c88802a0802a8301ed74803e0a76380004081290700462080660801d3900f30c80181df37c0018086f1ff00002480ba0c7500001808bfa2b00003080780800971084060806e081d04d0000f4808461141c00460800dcd67a610808c0331580090830b4800fa080071303570c80720557a00240338ca000cc08011d70502c881680801979038ef8802408244f7000bd080c608006fb00c4bc808c,
  0x947b000280800dc70b8140800202b3c4003c9b557c00f60326180004080a49b0006f0801808024c5010920800c0807f6300331880f2081551500287c822e08004a90042b8801c08193e1000150801e080521f002e8c800c08002d70060cc808a0ba048005405f580000ca7e788001202784c00500802fa5017f44801c0800a7f008cdc801808014e703c68480380808e1f002fbc802208018b90035b880081114b8002408029030005b0800a080699700447c805009eac401ce8cdb6000fc080fcb50004a8803401b4800060463d40000e0800dcd001084803a08001c107ea508048080038f0094e08042081331f000ec4803608196d3000510805408009ef00ae48801a0801ec5016414800a0800bfb00174080300802275001b60800c06a54800ea0a5ffc03ae8f2758000808039a100a22880ca080463d001b6c80f0032fdc000208000e9015d90806408018c100433880804524c8008a,
  0x70df4000e06c880007c08005a701c968809808502db0000b8839c080a7d7005620800c08002d7006248801e082139d0001cc804e08079cf00061080ca1f737c01ac37cedc0004080788b001074800603df5000424ee1540012080403f00f1088038770d98001008000ad028068802608003d707732c80520803217005298806e058c9c000a13d4a8022e027c8404e802d34c005a10bcc8008208031430022d48038080144d00d69480040f1cec000605aab00036069ef4002c4323d40084025384009c08002ef0062fc800a05e7b80008021f8800360375c40066080646700035080040961c800180801b550e1198805c080092babb1e0801008000170a7940804a0800d2d001594802808096ef004c14800e080b6590004c080360801f9d06441480100800a638de75480560803c530004b8805a0eb8040348081948f00010c82ec0806fbf006c3c806e,
  0x17129c009caf35a4008a0882577000020804e08008c360214c82a0080341904a08c8094080267b0039e4800c3820a4001a2e55f000ba08006110342d4804014819401740800223542b448120080606b01d19c807e08008cb5662f8804402a970006608050470003ec800a08013f3002010802c08ae480022080480b000c9c80600aaa6c0006d6a148003c080ef9f000150803890088000c6080118d018794805e694068007880f50800440800a67012ac081c2080115f004b8c83720801615004aa882d004ff4800fa18f474000208514e50000408046080657100045c80060800025061b48808a080254f05cc948054a2090c0078414744005c1b257c005eb72328000607f194002611669000160982d4002c0802b990a5a54800c68818400ac4bfa44000208030290a62b8820869274800920804d65000adc80dc5c45040018,
  0xa1d1780028080082700241880aa0944131000014800a01c3e0003e0c58f4007003fa8c001e6fdba80090080066506163880322c5e1c007c083579700017480620c53c80040091c24300001880e604229c00e408037f30050e480de0356f8007208027c100496c851a08aba0000619f8fc0044090360900001c8054080540d005a74801210dec0000a080f2230015548012080375d00f678802408039e503dec0801a4b9e5c001e7258d0001c04e8e800ba080858700048c811c25a2fc000608000c103596080761d2a34001e28030800da0803c0100aa14802a0800bb9019bb081fe08004cd00ad9c804608001375a15d880a2080269f000c2481d0083ec530002b4814208026c9000b40805c266338000a0800061780b64800c0810e8f003c248008080125f0297bc809c02b6dc0022080289f0030308012080030109540c803c2d576c01da4b0180004a,
  0x5d9094002a080067f01df8080120800e4b19d4bc80520800425011b38809c169c8000020a82b4001c08048e500054c821e3a3568001608010c10519e480322080e80096080467f0016dc805240ce48021c70383003620800de74a522c80de084b1510001308010085fe63000030801e0e2c2c002008084910001f4803ca7f1ac000a080107b07c03880200809f6d001768800a3e5aac002008004b104d674806c080ba550006bc80e80803a030016ec800817efcc004e01a720000c08130690000f8801c08001e70478b080184d1420001808005a70e7330803867a2c000243b6708001e15640401ba080011501de688042080103d005c0480d20800259b1d3e0857e08002e3018f7c803a080469d00039080780800ef910b840c00205f06c027407b33c001408004e13549ac800608001bb01f0a0804808008cb0045108004080067f01e888802c0a213d7000010800a08004070839948002,
  0x8d45c00200eec64000439c0cc004e03dc5000420807e7300042c806808019511dab84801e08022ed0662e0800a0800a9700f5c4802608002bd0800443010cc1004e080102b001b4c808e0840465000168802008079d9001508805a08032290008ec801e080020b080030102a569001e080074b0232fc80127e57e8008408011ab000dd0803c0800ceb201f8880660ae73c005a1a4878009c08002cfb930c0801c56f8c800500800b111f3108800408061c9003f60801ebc0544012e08007f706fbd8837808040db00051881f209543400de0800841067ee8805249de7400a4d7bc3c006a0803e33010728801808071e1000288803c03f150002a080001d08000ad5de4cd001208d9de7000018801ecfc96c00a43f869c004609d104f00001880440800517010f40800a08004eba3085480f022778400021e01d8004808003c703c8f880040641100086080038b272a4c80520809e23001c80800e084211b00007c8048,
  0x1ec7cc005208000b5080079d015409000617f7b4000e04e550000a58a49c001408112b100012480400812fe9000b34805c080da9f001ff4801c08007ed1fed8c806008023f9004b9c802c080657d00043c8024096a4c0036080a729008ac88072032554004808038e300dd9c80040803119066ad48092082652700012881a20800bf501c044804208031a9002d30817408010af02ce9883787d7df802d60805e49007e0c806c08014bd0b694c8048080159b006fb48018076d1c00563bfc78001c99189000120811ecd001c5c800803c1640010063324002c080f4af001f848066080f107000b188004228c30002c03eba8002a0857d9d00017c801e459ea800480899f8000c08001f7080040700b6e10012082513f0002cc80dc11f8a401501d3c340056080263f00170880181f45880066080377f020684804001c37402341e5124053c04cb7c0040081965500048c8024,
  0xb8251000026b946400fa1a6418003e0196e400ac08006df006ccc8086577eb800483329f8005a0860a9100006480820800455008070800e08023ef00296c801808010af005c5c807c1ccddc005608007db0062608078080745d0007f081a40802afb0010a880e80805675003138800c11f400001208021490b84ac808acc6a0801e20800355031a24829e0ab978005c20b15000d202db8400644a583c01e81ef014002801a9640078080072701e6cc803e08000e3336688801001ebe8001a02e67c00220809085009a80803c0377b8000e01ae1c001208001eb0150b8803008198e9000608804602b6d4000e7ce8c000643700f8001424cc10004e1c1ac400540801c1901012c808844ecec023a0804f3f0142f887767f1a34000c080013901a41c805808074dd0003fc80020801c55000970800a08000f11602fc8050,
  0x2a964001208024dd01c250803408039bf004db880120964ec004ec17478001e5261dc01aa080384b003588813e08003f5013df4821208027ef011098801e12ce5c000c0800265a0e26c801c0805f95018b1c808a4f9f980014044ed001260e753c001e0802da100dd38816e0807e41015e3c810808030bf00313c81c60800e17013d1080020584bc00400805d650089f480120802beb011868802a081c0fd000cb48018112e2400f60801fe100367880800a2195f000008816652821c010212520800360800665005e2c8038080105100293c8004463b0c003208026cb035500801e1e4ef400a009b28c900000c82d22a8ce00012080136900347c8006081028f000e50804c218538036c080ea1900474080b60801807002dac80060804eaf0098488034080063d0767a080323540940058081659500015c8006681240003212cdf40088047874004430185c000a,
  0x80056593127080160800c9d055ddc808a08604d5000030805611798c0022082a7f3000120803009984000540db9d8003c080f46300066080260827b29000074801c080f0d90034448012067ed80056080205f008a6481027365e8021a0800f4f374de4809e080b6e3007bb8806609cb46f0000148022080e351007728802c1265f00022caf4dc03c80801b650014b48246061750000a0828d050007d4809c0800c256e127c8042080004905b8c0807421dce8003a0808ab5000d2c801a0bc4b0000a080b80f00174c800e08000651d5700801062022000260817c750001fc80820800685003f30802a080018508002cf01b0b5001a0200f800040ab300001e0b70e4006e080031300d618800a04cb8400060802a4f00a668800c084309f0001b080780243c000601fda00002a0805cdd00030c8206080009d028060811ea25484003611e548000c75e9a000b4129eb80002,
  0x803419040fbc8012c2ea5800120800e870048e4806c02202c00e00800599004f948028080158303ec34804e08004eb081240827807ef5000340801a11003738800e0801fb5007a1480180ca69c001c0c1aac0014081057f0001f480641cce9c003602aac8002c0809a61001ab082b8af73c0039c02bfa8009c019a300004080036d0800599008ce9000c080021d013470801808000711155008006080035f58a19c806e08007d30397d8802a2a827c005a4b5ef000460800edb0369548012081173100096080320622b400d05e443c00a40319cc0082080169700aad0804e5e55c40014080010d8b2af480160f7b60009c08003a100e8c88006087b51d0000248006075d5000b60842ceb00004c80342a2994029008084410012ac8142080067f135a9882a80f8f7800520f53dc003287e800003608001f314f96c807809ebac00ca0800047031dd08020,
  0x806fd3008d688028080fbb700043880c60b6664002a0809fb3000528800e06c4f4006a080016f0739388032daee7c00360803bb7006b388006080071f03014c80780806e1700026c805807635c001a19b7b8001c080364f0080a08042080051b08006230052ed005004c21400d671db7001280800ceb0e1100811e0fa91403b004014401f870c814004c08012bf081bf4800c630bdc001e0800d0100610880a808010e701fc6880a4024010006607b434004608013670010988008064ee8002e080009705439c8084080683f009c5480200a29d40010080050940d8a4802c080019908004eb00fe15001c030e9400128b8870001408009a30336e8804c0873b0b000030801e8dcd5c01280802ab9008ad480460800061080064d02f9b90014080004f03f25081da08002ab01f17482ec08494bd000204800208cd925000080801c080035500a6388048080095f0035b880120800f950109ec805005278c0034,
  0x801d230017b0802808049e701b54080063bba9400080800e2737a23480b20806ddb001a40802c644f18004608042550092c480565b6a30000a0800a3116dc1c8018080198100a13480082aa7a400102e8b1c001415db2c000c08009e397e4c480120804ccd000508806004a158014a0823f5d00007c821c981b5c009008837b9000044834808565a300020c81da0804a810003f880c60454ac001e0803ffd0190a080460803341001914804e062ce800722516ac005051a2a400280267cc00a2080035b10c6208018435510000c029bf80012080017b01f5e48048083ddc5000654801830ecdc00740b0d7400b80801a350cccb4805402399400208aeddc004099222c0024c4433400f0051edc004807eeac006008000b5021b1c801e08009490144c0805601a3cc003a0683a000060ed7a400360812b3f000a988080,
  0x801bc50eccfc8036035d50004e0804d8302e9c4801e08002dd18090880b208000ef411cfc806e08041cb00b01880340807f3d0065d080840277c800f8081f98b000f38804608062ad016824801e0dc950005079b6b001b61e81ec00482c611405f808000c1029964805a0800a7b048d50800e0801147003bbc80c604019800840802291005ea080248c8fe8000408124070029d08032058ec4000a0899c8b0000488012080e9d7003f6c803c080040f060924803808000a70228ac801054d9bc00560805ae50050008076082d64300032480d8080260f0076ec801208006230125408038199df000c44e6e5800b033254800a008003130462a882ac0f76b00038711ce0004037c7a000380873f6100005080660809c3500029c80be080b821003ee88078083b7fd00004884ce3ce7240012080178d025d28805008012730a9ad8802a082f537000374800c39c6ac00902f563c001e,
  0x80050b0ec9b4805e0c68e8000e03741400288868cc0006035d60001e978c6c000608003cb0afa2880020fd8640012086dc4900005080286a806001d002edc003340683e800da2831fc00b20cc240002a08007c900eba4804429f75c00340504b4001eaf944000080800a6114d6b080181fc90000420800277005e4c803cc3547403960801f4b0008a8807008743800620803fd300386c800a4c07a000180867fb70000308060080008b0686d0803608012b5002e5c804836375c001a01db00001e021994001e08031ed002288804e25949c0070080546b00eb8c805c08005b314363c8034080281b000ad484320802b69004d28802016d6180030080addb0009b8803408001af4c0680802c033268000605dc64001208000b501e3388010422118001205907c000c0805a1700edb480ae080016f080025f02ed410002,
  0x80040707fc18814808042cb000e2880560800c0b0016dc8054082c8e700016c806408083e70003b4804408013f900d174800a0800a9f008ca0804ebbf524003e08a3b1d000028800a0801fe701df4c80c003d5b4001e0802173002748800803de28003008033f10095c88042080018d7c9b8c8036080144d006808807008010b105d8b880cc0800bcb008ee08044033fc800ca095dcc02b20803517002220801a080047f18a81c80c60fc0e000060fe284004e080028d1457c8802e08010910615fc806e0802c57017f0080040ae82800240824995000930803c0801f67000be8801a084e2d50003a482701e7c54022c08256190003e48014080a04f00d0b4805a080555b001670809408002330078a8803c08000fb045f3080080807f430152c0801e08071690008fc800403d8e4007e08049df000f00800201af24031caa31fc018208000ad0647c0800a08016cf009d14800808003970109e480883f494400205422ac003c,
  0x80035b0d5d68804e0b169c000c082b6930000b48020019d44003c3316e400301a8e5c0136080990d00ec4080360cf534010404ba5401960810c33001c2080d2080403f00a17c81401ab1d4010c0836e3f00036c80f606505800120800a1f41028c808c59f42c000c08f5d0500005c80e208000470556e08200080139f002f20801008003fb029ac0800204d0bc001c0808ba900edcc803208211930007a0802203423c001a116828003c0801e4d0013908358080003b080003d0a5a81009e080cfa900022c802e08000970a2f48809c03f99000323ad1dc0144080283d00937c802803903c00f0145d04003e47f068006c080137b02f240802207c2840050041a040010080152b028674802a08dd867000078803208029f300105480a04d790c00aa0801a8705695082820802c17002d448010563db40084081324100012c80720802f09004c2080b4080085da2b65882a8,
  0x3570000aa0802afb089ddc86a6080e40100132080380800095080025f02ae51007c0be0980038045c8800ca0d79c400082bff240010092660d00000c80240801ecb00cd14800c0829f5d000d8c801a080336b008f9080240b7898000a080833f0054fc804408a88c001e9ac390004c086ac1900004880321c0594001e08165c7001598800c080016f0701c0803c0800b2d01d1c880760801e6d10d96480780807fc900e73c800c0800c41330b1c80620b7eb0005e94cf2c0012080c54100843080d2080b39b00030c800c0800b5d63d5fc802a05676000300ab840005c086d96f00003881fc08054550152d086360800373011bec80204fe364002e080038b4da0a880260870be900009480160803623068b508030080c623006750800e080d48300829480243459ac0018080d5c10001648042081058500180880427adb0c006a0c1d400086080163900119c804202df50007801d9c00064,
  0x8002cf078f508046080079f0021fc806208196f700170080be8da614003c115914002a080006d0888d88096080050ba01bbc80369d6c200068082ea150002f0802a0801ad7034d3c803094e7fc0004080011902d4d48066080395b02ad38802c057310006008000e30278b0809a08007cd002334801a47dcf8002408011d11bee00802a0d51f4002e08001cd0d5db0807226f79c004208ab19f00004880360820eb500060c805a0805a7700067880ec0802b1303655082aa04aa9c043ab874080066080b11d00146c80be080139d01d8e0804a6df804002e057a5000ae08002dd01418480badc3260003c08025f9004ea8803201d1d400460804e190005e88044080011b080013308c351003c0800623018f988034082ffd1000090800e153914002a033c20000408003fd0296888012080564d011ed480320800e9b028fd08028080009d4c7d00808a0800097024414802c0802077003ba4803c0586dc020e,
  0xeef6800f00e1a08002008130d90002a8803620439400240810d1b000adc8004797dfc00620801c810bf4f880120800ac1037c94802808018f500704480d4080d2fb001e5c80064244c000884842f001160800833003a6484a4083862f00053c8202080006b69baa8802402517000088d28a00028080083f00ab30802c0801bd1001f488034175650003c08098c9001458804232795400026fb110003044f890003a079e9c0018080018508004e10276e500600bf31c002c080016708002330627f5001e08003c700a0a880280800e8f0062b88048080022300bb98802c0802f75008b40802808061e1000270800c0803d030334c880b4080006108001d3182c7100d20404ac006e0800b9907bf70808e06d14c0146080020b18e8a8806a077bbc010811c334000e02a6f8006c080155f1260b0800a080026b20196c806e0d3180001e08426b5000064802a2c9a100120080217d018fb084b0,
  0x800a619d3ef08038181ea000ae092b9c00ae081246d00189880940801cb70825008224080546b002d68847810ed6800609c166800de08002f55aea24808608ce89d000040800adb64a4003201ac6800040801a8909c8408020080005908001a5053481000a0a73dc001402ee6400960800dbd002968804e080ede300010c802408050d5001154802224d890000e080ac630047bc80a803f1240022062dc000aa7ef2cc0072083c3f5000308816299a4b400127ce0200034080074f6a3f08803008005d501a47880480821aff000288804e3a9e54003608001cd014340802408bac7700007884c21c1694010805484c01c8a722fc003e5fd4a8000c2b2ec0000a08d69c0026100002b08000471d97a100544b7768001208002ab039e3c800a0cc780008a08263d7000474803606c30000560d34b400480808a850031dc801c08007f7012f0c8102,
  0x1eac00504080210d007f8880840800061080037305929100160800059080024b065bd5008c0801c45001a24800a08021c7016668801206ccb4003601f93800140800e8f011f608028080075703e7908096080004fb279f480062806680032684d54002a033520004603e3040044080605f001f7c80167077600002080036d03d0e4807c07805400183087cc00a8065694005009f67ad000014801cb5f9ec002008005510664cc802808006fd002184801e080003b0b1300806208037d501f15482f208015b50cd4e88318080238301918881c8636ca8008c0801ddb021e808046080129713941c80200813927000164807618b5c8003e08007cd007cf4801e0800b2949abd0800c2337b80010081202b002148808c08000710399408016032e2c004408ce4c005e09a1d000062f7e34003208060370028a08018026a10001c08006530082688026081da9d000e9c8040057f3c00ae,
  0x2e78800de65792400120801693000fd8804e01d22c004a0800685014d288004080010d0126f0801a0849c6f000034801802da04001608000b3080051b01d101003e12d02400a20800959007b408006080049d0169f4804e08019a310848880840801471020e90807208009fd001c1c801e081e92f0003508072cef294000a08006dfc99588807a0802db306fe148012080006b0fb9e0805e0e8d1c05425f4b200160080166d11b02080020e73ac00340302340056b5e208003486e260001208003b304b294806e080163913bbe0801e08003cb048f9480700801e2b0a3a1c811401f2cc002008003b9031ccc803407026c0006cf2d4800320800683054df480040e50d4007e08000a308002ef048d81002c0800c5b04958880423a54c40046032808000208743b900008c8036b90458006002997800041f0f2000c83b7f70004209626c00546508ac02b2,
  0x6fc788000444cc70000c08022e500838880060807d45001194800c080e4cd0001bc8042030b700006081387f000b3480085bdbfc00a008006651220348006095c5ef0000188002020abc0046080e453000e88801203678c001a080443f02d2c0800a04899c00720286f8002ad9cbb4005408001cf0532d4801a08004279113d8802208099af0009b480080801e07078b6c803c031d3c002a443d28001c0801b8305304080c6080092b0326f48414092d3c01760386e000600801f0d0009e0809a080244d000864800c0801d63003bc4804a133480001c080024102f1d8801a7574ec0006197ab8010c080493d0009f08030080386f000e10800c0800a63ba8fb8803c08008dd3cc000810e0266ac007a091f75900001080123d7dd4003a0809cc100e538804a2b766c00420821fa9000140810e08004099758ec80669bd03801f008035e70032e8818c1268a0015c,
  0x80a8b50006908096351b64003e112988008808058d50003d8800608799f7000024804e08006f7002190806e08480d900046c802a52ce80006c0892fb1000088802a080058f01595c80be08001cd8266c880ce0a8d7c004802b03c003a6010f8001e084c2401c2067cc8068a0800f4f0174cc802406302400080865fc0010080110b005274801a08009a909a49880220996fed00000c808a086b2c30000608024080d94f000eb8803201c0b4000408031f700b3648042080028d1187e8801408000970c430080160689ac000e02af380006024964001e08025f9001810806c080128f002758800a0802e2500d17c8038080c989001604806016f3dc002a08005a7007a0080a885ee90002a08007c319d074800a02b5a800443675400028080439304d0d0804a825874016edb740000d614460c010a0813b6b0001408408027350009601a62c02d6,
  0x8039cd004460805a081959d000724806cb7299c001208019fd00a75080ca7aae040012080163d09223880560e94f40004080031d00c38480182ea724000201e430011e1fdcf400d4182a4c01fc045eac0066080010700e59880ec0808bdb000df080160801c8d03c3fc802a08001cd0532b08038080011b00dd20802acb355400220807e2f00844880fe5e623401540801993001ee482fa0800b15001ef080720800eef00144c80140802875000e0c8042166a2000460802287001cd48026029be8002a080205f0049fc801e08a95e30000c8801e11bafc0018083599b0000a48018080191b00d27c80822618b8002408032630015308012081b90500140480200429940076080036d00dec080120e667c007a081c7e30007d881e608020e30c545c806008039eb0026bc845405919c0170196e64000a0803d33003c00806801fff0000406cb280002547414000a,
  0x80035547a2888066080050331d16c801a0800515017db8803401f4700030080042703b3d080f008003f500e790825a11e82c026208002e70c8ec8800c080169f0bc7c0804e08001e700f024801e2f4a98008c0312d000840ab878000606b47c00b80800e590a937480e039a70c00be5af270012208022e5001d2c80720b7c98007608000291307f480361711b0000810000490bd080800608075a100ffc4800c7a5d8c0058080c11900276c800c0809aeb001734804803f60c00b401fa1c00264cfc70010842dfc0015413de98002c080015d08001f30211c100240800fe9007df883ba0a6d540046080386500136880200800065067b8880401793b800a89c313800080800a85003a488028080281f01b64880360d017c001e373e600036080003d1f323c804208003710a725080ba0802c770084e480c80800c776b560c823289d4f8000608009fd07bc9c800e,
  0x1c49c05a417c13c004279e8400032174b4400481fec1c00ca098da800246ada30001e08021b3005f7c801474e70c002a080120d0552088040066fd8000e05b2bc00065b8af0001808aef25000020808e080a02100d2b480020d0b4000940801337007968802c2002400040441840000208000b30172dc80580800b1102138480500263fc002a147ff8008e08020ab0019ec809804e8ec02b00801aab21df5c80423510480182080746b0007dc801c4098e4001a08011d700c9f880361e9fac002a03c86800300805a95000db880241368b0003424f6a800120b1204000c08004c104043480c6080001f50e4a0810a0804aed000b0c803601f52000820a12e6d00000c801a0805b4b000f888058080ded700163880d81cbdc801c4080238300a64080722edffc0018193ef400900800a990316cc800a,
  0x8011f50076b0801e08000b302dcb4808a1db6e0033e0806ccb0134848040080098f008844809608025190979688038d0095800368dc9a4001cd4694c009c0800dcd0023ac80420800bfb004488801a080130d173914803a08280b70006c0803610589400800d3edc003603cf68006004e1880072030b8400460800e7500a4b88044081610b000130802808cad09000060800208006b900d514800607841000340dc9f8006c081411f0002d08008b7a58000100dcf20047a06f39c022e0800779a7271080a203375c01ce190b30014c5a94a8005e08098bf0084248050080051756bf84802a3cdf48000c080085f2a46108030050f50000c1000071020a28803408325db00009080ae080025f01d76c800eaf2c2800420bb4c6b000004802a080c461002da0807008184c90000c0802a0803a1f00057c8012036dc8004418000075bdec0809a0805c870254dc82c0,
  0x8005150ed2e880c226927c03c409c99c0218023e64018a06ff48002a082ec2d00015c801a0800c5f03cdc0804608009f5004e84802608024c5005f3880ac0801a6b023cd080206ddab0003409bef800fe069484004c0331a4002cb393e400100804f81000c248006080006b038c70800c08030c7005e98806208000d302b55c8034080008b1b73748020107c2400065fdd40002a02377c001e0801d870225508016080568f00c054805a3524d0003808011e70056e08022080273700081c82d041505c00b0b33d1400f0081c0550001f4823408009c70019ac8216081bbb7000d2880480802dc7000c0880280801f010026e88030080d5fb001de880180808eaf011ad8801208025430d03a4808a0850ca500030080b4036ac80068081ea45000f68801608041150164ac804a08016d900428880406d94280056092069100001c801e08005b3007f60821605b45401c208002e704d9f080a0,
  0x9a7e5c024c08001b10095dc81d45ea7540018082a1e700006c806207fd38000a08000a308004eb0368050062031240001c080338300793880320802fd100390480040815ea7001c8c80020f5db8000a228384005a71bc50028e08000d3042624801a08077d5000680801e0803b7b05cf9c80180809a4b00136480420825e490002f0806c05cf380042adccec000c0800b8d290234800a0d46e8000e046e14008201db98000e08116a500039480169e01600282b3bc8c021e487d2000d00802717018cc081701f0d60008e04083c0098080032b62269c80300872efb00002c8012af1d10000403a33800e6879d5400366a3bd00022080164f00696c80d20801afb175a28800227841c009cd75474001c080030104035c800c804abc007269bef80068081bb9f0012b88018080038f2912f8801e0800709009f2c8016d42110003c,
  0xd880d0006808004c13c4ea0801008016bd002b808030bd336000240806b05011a78813233fa440252080017f0104108182420ae4017217b18800080802ba5012158801e02078c0174070d6c030a024420002616bf5c002a080230b002900802408007b500a4a8801608003010800425014c950002080044f005eb880060800713166e74805e0800ce547cf40800c0800dd3001458801222f29c0092080037700f22080044f19e8006008071d10081a882dc08003fd3476a080085ea930002208993fd00006c803802cb0c00a208000590ce4c8800a0850a4700003c80686dd9d40036080891b00180880540972759000020801c671ad8009e400eec002801b6cc003601b4b001c40800f4300375881de08017b90ee44c81ac0805ffb004a74805a3697a0001e0809a9d00baa4802244f3a0002c08016130070d880900804751018ef8803a183684002a0800823016c20802a,
  0x8005fb01093c802808063eb00029480021534b8002e0802a2f00b40c800608112eb004b908026139fc400580802e6f000c6c80cca597d4011408004632ee12c8552031ad0003e7ed744002e211b7800980cf2f8001c06a590003208006fd6c96d4800a08001670b3cb88044046310000a08022090009e4801803c36c005002170c00a2080091d0b64f88150081da0d0002a8804e08008a501ee3c800a0540a8002c14dbe0000a1bd23c005c0c5989300000480040801163009834808c46de64002208aa94d000090802408004cf00472881e208016a901f2ac83ca02229000da0809d5b001c54809c2f996c003a080011b080033d03e071001e0881cd3000084801a088d0830000408054239be80024080566b000c508070080078d0fc2108020080286702cf50802e08005170534b4802408018710041f4807e0800c410375f0800c08107e7001d2880140800095080010d0834b10034528408003c,
  0x80300d001dc480860870f930001d883b4080022d01175082460340040042236a40000408003470105d880684b3ba80028080035f5ba62880540802203013d10805065adf000342e72f800a80800e09004bd8806c080049300ce40808a08274c006e0961611000010801e0fad44000a080040f111000800c081a7af000708800808007550139d880180a2108f00000880ee0d44cc0026828580011271b8840006080032b00b970805608051c102e26480180802f0b003194808e0b6d7800080800815001c7880461a613c00240801c131d7b34800e77ad78002814b4b80092091a7cd00004c801008018c7003a5c80c80dd93c00e88c651400c002b55400bc0ffe8c00a8b0462c015408010bb24221480ea0cefa001b278f07c013006b48400d40800907002794800a22d52000ec01af18000c080944b00751080060806073009a04800c,
  0x8072a300b85c843447e42400ea7e8108001010c098002c0807d09009230802e12b4840012441db0003c080148d379c0880060803c850007d48036080010704cce08024080067f0030d8804a2fa9ac001e0ea5c80064080004f080006d0bdc0101229616dc000c081e29b00008c809a0800065080017f1fab510038080046998080080ae020eb4000408000ad44f1fc800e02ba8000121504b4003408002cf02d86480780804d05035bd4824003fabc047a19a070011408000b501dbc880620800c6d013f7c80900807f310058cc80065bd6a8002272bb5c005c080052701614480540804b1f02c05c802a0806191000c808058b276d0009603303c00140800a1f00920c80042414dc0014809ad4004608421570000c0800c034c68009e082303b0000c480b40800049080033b03e48d400608025cd003bc8801e0daf24009049ce14004c0a1d8bb00000c810a209ff00196,
  0x3b93000820801fbb14a96c804e0eb8f0000801d1a000d0872c40006e0800943003f1c80180808a5b0004e4802a02722000040800097080009d11ab8900601ebf58000e0dcb34004807ec5c013e0800a9302f5f0807089337000c801b58000a80800c610977508004d28358001e0800443039234801289fe6800120800427260a6c801ace231000a013cd70010401e7b8006008016bd160dc8837c080010f0100b08030080049d008610801e08013bb1d51dc801e08003b30045d8801e0802a0103dc5c8192081c2830000a880ec08068450045e080ac0800053964e48801e084f41d000384804408003054cf294806408006fb010164803608045e3042150804e0802231033edc80260c4438000c302ff00054080fd6d0006888072091146f00004c818c01dd740082080178d109158803c08003290f95d0800808020ff03b8a080c40806c290011e8800e08024670026b480660708700136,
  0x2ba0fc003c318ddc0004081413d0000cc8050080044300572c80e40806e330007048088118914000e5af6280006020fa400820800ce3008cb880d408012530039d082ac080dc0d001c78830c0801ec515aa0080400800f1709cd808002080047f0795a480187a431c00100800593021f0c800c080246b012d7480060801e4f003e8880960800269012a44803e06a720005e08009ad003e348012029280006e08025ab003394808808053810019ec8092045230021a49499400489fb75400060800be9091aa08030080002f080010f0ee4410006080017f94698c8080080999500096480280801aad002d24801a080d0ff00821080400a85d00062061bd400fc080ed4100131c80060807f61002308804008022bd000c4880c8027478001e4b17cc0136080163d058410815c03cd980192080005346ebf480200800d8732eb04802e08ee18003c5436c000d20899aa300003c805c068f8c03ea,
  0x7622000840850531000388801e08013370012ec810c024f6c027208054b30096e082be081908b0002bc8300080138102285c8024080177b00145c805806a56c0020080464300297480124879a8004c13395000480faaa000680dbd700022026e14002a0800ce50047b8805a8c346c005408011a54548fc801203c1f80024050a30000cce07480014081b0250018b080280800c0b008520802002dca00024080011904e1b880220a37f0500000c80960de79800200800f670d25d880463c06e404fe0372600168086e26d00003080981773e000400801d3f082f208006080319f00276c800e0801723134528801608003e50e35bc8072080143301cab8805014d2d8006a5dbf4c000e0335a800182208280070080068501b46880e408001915f4c00805415f318008a0bbd64002c0866c8500004c80300d3a6c003408010210062f48074,
  0x69e5b001b008013670123f080067b93e400560801f01000ad8812a0a7a84d00000c820608024fb00e94880d2080029500c1ac80909ea61c000405e32c001e08005510045308024098f280030080aa150006a880381727d8002a080250701a194800a0801ac9029310800c0800101080023905cd19000608022f710f164806e33cad00042081141f0011d4808808132cd001e3c800e2c5fc00190080042720232080320800c61015b2486cc080289f0181f4801808003f506d96c8040080869900465c804e08079b1000348802a01b41400840800ffb02df84802687665000462a2bd40012059880004acd330c0024094132b000014800a080033d283890800c203598007e08337c002c0888b0b0000c4803c0802c9f00068c80300c7b1400582000007d4daec805a0800a1f548cb8805c08002870b3830803608018df03554c8024082583100035c811208000c73c8d488056191dc40066,
]

theorem S0 : RSFrame.seg 52065135000000 52065135997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410410410514514514510114504014415515415554505555104504154514154505145540514115104444514551450415150554414145514114514554515514051514514514515515554504515515514554155514514155504515155415514514554555414114504104554515545514114515514554541515411555555155555554154514554505555554115515515154554155545115555554114555544555514555555554555554555554555555555555555555555554555555515555555555555555155555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555555555555555555555555555555555555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065134991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065135000000 52065136000000 52065135997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410410410514514514510114504014415515415554505555104504154514154505145540514115104444514551450415150554414145514114514554515514051514514514515515554504515515514554155514514155504515155415514514554555414114504104554515545514114515514554541515411555555155555554154514554505555554115515515154554155545115555554114555544555514555555554555554555554555555555555555555555554555555515555555555555555155555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555555555555555555555555555555555555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065135 * 1000000 ≤ n → n < 52065136 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065135000000 52065134991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065135 <= b) (hhi : b < 52065136) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065135 52065136 RSData.cov b hb hlo hhi
