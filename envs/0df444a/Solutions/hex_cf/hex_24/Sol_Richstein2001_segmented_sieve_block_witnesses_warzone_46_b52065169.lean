-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065169
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:34.417134+00:00
-- url     : https://prove2.me/submissions/cffee6d1-038d-47b5-a266-a8bc8392bcf2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065169. Every even n in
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
  0x4342c0046080048103202880440802e9d00070080d2080028d010744807c02c094008cc007b4001202645801b068c9f8019808015832a794882dc08012370125e0801c08022b7000f7880ea081bbf9000c84806208003c7024010803a265ee400cc08004a302c91c800608020a10118c880264c37140178395c64001208547ff000228800c080018d2701808012133fec001a0807939000358800a0883495000024800c0801ff3000744800e2efa2000ae0a187c001073200c0078080247f02c34c802c6b5d2c000402cc6400024d773000043ee4580024083f9c50000c0807808cd363000030800608004c1048594804408739400282ec98c001e08004fd148e9080542c73a8010e080146f00a92c8044081c6d500035c807698ebd8002401e9300006355ee400209f18bc00289a4a6c00081ce10c0058108e04162e,
  0x8000fb080060701b28900980800f59044cf8802874fe680014083cdf1000040800c105ed8001208099950042bc805808000c70a026c80505128cc003c6d69c400220800053080016726d6790012080298300705c805c7f1a14003a0808957006f48809e01b88c01c0874a6400140209840036082190b0001a88010068ec8002c08000c1109ba0801e0800335080044f0072450060080100f004b948034073dac00c008003a9008ba4802a17e6c8073e0801d3f00147c801a060998003c080090521128080183b6fb0001e080b1310004dc80040801af300ac5c801e0819d17000090806c06e2080048080003d0b9d1880480800745077c28810a08567d1000064801808c6e4000a0803865002e808068250c30000c080022d08003f5014d99002a08003d1cd291c803408028f7001c748054080062b136e5480140830a9900045480160646e0003e08092d500fc7c801c05e4ac00020470a8007e086954000c,
  0x4425c000608000c515dfb080080802ec304202080520801d5d0015cc802a0803ba5003078805c1fb9b000b40814f3b00021880f04f8398007e01c69c012002f80c011a080041b08005cb006069052629e65c001a080178d00a8c8800a0800d130c414c806e085fe6900006880400806e77000c488060080259f000a08801e0800aa921a824801411549c0006037168002857b598005a080036d0deabc800c1520f4004408f4c15000064800a07ab20006619a4e4006002bddc004a1b128000303b222000700dcec000123f9e7c00bc080332b000fbc8004080222b011c64803e0b1b60000a1435a400240cc81c00440801d7501f3648016080109d00dc508284d21078003a080058f017a548020606cac0024092f347000014801229463802fe6bb47c01dc9eee0401a20800233077df080742f8d38000408071c900b100800c,
  0x1300d40012298a88002c0803c97029c50807c080016f08001df126889016a08021730008d480160801f850aab3880200812ca10001788046d0fecc00180806d2700069c80745e192c00220883c710000308060080022d00eaf0803c0821adb00094880300e29f8005c08000d30191608006080d21f000c44800a080588d0003c0807a080f881000d1c801008049e102a804802408003590ee2fc804409a15c0016081ca69000330810222f6d40032087ed9d000178808441fec0004608f6340072046b3000382bbca0010808020ff00079082fa5deb84031805be3400ba080085300360880040970b0004e2703e400300835cf30006b4803208625490001d0800401ab9800a248cc240042100001f08000d3138a81000e0800455030cf48040080332f0158dc803608051f70003788024080080f00363080ba8a10d40012080003508004cf0c289900ec080059f073340807c0bb9c8005008161830000e88016,
  0x4a1fc001a082ff4d0002c080042a004800920560740030c825d4003408006cd01e93c82cc0854bc00180ffcdc00240804f670023b48036068990005a0800dc906a894803c2f711c002e0809bcb000f78802c0800c5b2344f080040820e55000198802a0800025273abc80023b51b000060eb70c0016019848001403589001120818b2700014480d840f86c0062080184d05efe880c0080155f00a52881a808ecc8004e080112d19fecc80204c472c001c0800283010ecc80208c66cc005a0872f61000040802804b03000247760280014080007130f700805408063c5001da8805a0804e2b01193c808808005d100bacc804811f16c003c080022d00e6c480f808000a7016cc481023c050805640804f63013e1080721f5dcc0058080151f055e9c806c0801eef000b1c801a08018eb10855080280b346000121a076c003c339e1c003c,
  0x6183a4000a0812c710001c880420a433d300000c801a259d30005a208dcc004e025f0000160803cf1015fe4801e2fe758015c08048a1000de080800ef42000540800529012a28801c080003b080042d070e01001e4151ac002053c36c001c1dd09c000605e14000900800115016b608024080e003000ee880060811d11000b4c801231b28800080801fff013c18807008029ed0260588060080262905dfa880920804223000cac82940d6cb400940805f11000444804402f6fc003c06197c008208003fd070f80810408077030067e881a4080047f0aa7d080460428c400aa40a83000406329d00006435a44009608008c31216c8803c0800ed50088e0804e3e4bc4000e08044bf02b5b880480800ce30022e8802e080019128080c80fc0800fad00114c8020082bbc00300336a40226259788023a080015d08aabc80ba22c110000e08011ab0866cc8010,
  0xee3f800420800bdd0212f4805c08005511e4a2481863f403000c608003f10201f48144b4af5400340800f5b0109ec804e03b0e80006080a805002f7c8066080036d9f29a08012080089b072ce480063e74b0005a080066500a67480420801525057918806201bcd4008825c554000e0800bcf946f1880100800053080006b0a58890008080455300099880ba93e7a4009a08280d30004508002080ede5006214867c0ff8940032084873100007080547179c8000a01d3c4002a0811ba900384081040805399000de880ee0800d2b0027e4805c0800779006d9c80d61593d8004a2ce4a40022080008b1495e080140800f4d005af880340625b0009e080013700d3ac80162a49f800323c656c013e080143b0037b8802e3109ec002a24fc48001210b48c005622a528007c0803d43016b30810408005812fec5884c008000a711833880260e848400a00800ec3369c9c8050,
  0xe1508001802337800481dc1f800c00801d8714f03880640800527058350811a0805f5700b4cc80261b2ff0001e06edc4003a0800097029040802a287c7c001416c9b4004208007ed6c9140807e0ffa0c0012081a28100232080120806265000424802a08700db000058802e0806cc70111548018081101d005124802008006f700744480d8080098f21ccbc800a5121d80012059db40024080061f018ffc80680804ad500ce0c828208011594dba488160080103f010cf8826008568800a0080085d0063d8813e89c5d401a40804a8f0006e48038082a8390006748004099946900000c805c08004eb0d9a4480544cbaac00b8082dfa3000054800e01d810001c1cda18001e01babc000e09a1e00010080008b0ee5c08062081b27d000fec8022037f9800380830515000058805a035134002e0802f2906bf2880925a574404ec0a364c0016b7a590003c,
  0x110834002a1a9380003c081f0370007d8804c0818c890002d0805001d29000160802ff9007b24808c0844df10001948052080162502b93880c60800fd101eaa480300802cef0005dc804e06b160003804e190000a08a7ec00602c3364000e0800b4722f90080300802c39025d6080840804c8d0009c8806a08db0a700003c8020167b540012080364d01856080300cd400004603f774003c0801ec5002de4878e08000952af4608070080184d0129008062080130702325480285d411c0122b4900800061fa2cc002e5576400018340f5000023454cc0004081bfd90001148038080010108001cd023975003471379c003e3d9990004608023d50cc7d4802652b418009608015172b427c800608008830085a0802808015cd015750801a4dc2940042080035f6b1958804009895d1000018800e05479c00a60332d000e408023b100082882dc080152b041f70835c,
  0x809ce30013a4804803447c00020d08b00012070184000a02c8f8001406b5d000826d5eac00540a812c003269ee40003a08003553e669480020800a63008848802e08011f501cc14806e080136701bcb0804e0800d87087874803408001ebdb702c815c08004bd08008e10037bd00141307bc00060800815002ce0801c157c98001e2e770c007e080094f00639084da0803f5f0049d482ca039ca8003c4968900026090eee900001c80c603e788000c0800239080025703218100100818af90025e0802a0388ec005005b43c004605a1e000720812f8f001944804a0800e590010a880060be37c001898ed8c00180800751003dc4802e09e760003c09e6e57000018800608000d308001d3029245004a080118d00f8c8807e11a19c003008005f3080067f003f7500480801bf7004a0c80ba04107806520393540038208ebc00242e267400760ff7e00086,
  0x2993240016664518006c799bc0003c0800815017bf8803654e1cc00440800dc723152c816c5562e400261ebf50000c3bf52800180801ec705bf88807c0800071023f70817a22491c02a0080a0390023f4800808003c703730c801210148800041ea380000c9a49280024080283102c2e080260808fe100f59c85560805045000fd8804e07a2440008081564d00044c805a08d11c700002880c00802d4304ff78800c09359d10000108006be756c003a1d95b000360acc2c005010000df031e8c802a08000c708001b7025ed10010080023306a590808606c62c002e039378003e08000470d81f4806628d080005a11978c001852252c001e080009708792080a0080f8dd000120808446534800e411ccd0000ea468f400a80e077c00720800abd00760081b4080076d00cdc8805c0810aa5000ee083fc080085d01fa4881c20806fb500a88c8010,
  0x10948c001e08005e7324e788006055ed4001894c09c00282db1540002080166d12414880040337e000240802db5029a1880366752f400e60804531000560805ac17054013e1038b002f44b41a8001688ded4001208001a34de69880f00927ed9000018804a69653c01960800f594264c8822a0b4c2c005a08fe0b300001080ba2044540088080276d03d08c801203e778002a0805777029c6480300803c0102840480b6019e98000a081b2e900009c805608000c702f0f8801c02a9f0001808006f70056a080620800713028c6c805e0b5920008c080017f13533880f04c8968002808019b10846a880420801855001af4802a3b4cc000fc08005fb0722288272086d5f70001cc805213f44001160800493007774810e08004d500aca8803c08000256cb60082461b932c003a080085f004b00803c081656b000438801203c5f4003208000df01c400801e,
  0x43a4c000808001fd04d83c80120816cc700014880700834f430000788096204c8400800381dc04da08001990d6cb8816c08087c700240080068271fc0020ba86e40034080663b001104800e06e53000107bfa50002608040430120dc802a49e5f0011837d7c000f002e3200018081957900045080d40802ff903540880220800e7d0224dc804206234000020800cb9025b1c801054d82400600996ed300002480869937d00006080035b004cfc80060800107131ca8801c0800db7001080801808001f703c6f0805001ee9000100250b0009842c160000c0232d8005a06a5bc002a01fac000400802dc70b8bc08018080b17f000450845c080050308005db003df9030e0801aab01921c805251cf18008c088cf330001008052080008b01fcec802c5c9c4400525bd2e000680d49b00004080028300d2188066101e2c002c2605f40018,
  0x80001f7cac70818c0800e590023e8801435d3d0002208006df016e24803608005953a7b2080129f4d7c004eb011e0005008018f505cb408010080f787000120805a28a61c0024080086900bbbc8084022f2c00240800a930042e480869839c8018403e1c00188080019900f35080fa08007e107a9dc809c08154fd0001ec805c0805c4b00a99c804e0803b4500193080160a6644006e0801d35045f8880ee0800edb00465c802c0804b7700208480d208154510000d0800c08043bd00b64880900810bd70002d8803c0801f0f0cade0800c08e9b800580ab1c8009608013af024b4c81a010cd74005a2a228800100801df500bce8808a080019108001bb05487d00860801d41014d68801602e2b40024a4982c008ab11bf000029b03fc00ee0800e2704d070801438c4c8000c074bd0002220a3fc003c26c574001e02a168000e0da3e4003c0810a7b000a0c807c,
  0x800a7b00265880740818c9b000c7080460fcd5c0002035b600018080125f004670802e41823c000c0429e401a6024850033409341f700001881ee056c4400a60802eb7015d20801201e63c000648b3d0000e080513500121c804c080100f049ddc80020800455024f68803a6d5a5c002a08008bf05d750802a08020b100603c80080d30f400820804a8102b09880620801ac9003194800608013190388b8802210421400cc3160d4015ed1c1a000100802d49053280800e0806079008114801208000df0dffc08072080189d03e61484c2558f5802220c0594f000004814a0801f9700260080102530e0001404a648000408141ad0016b08002080062b13676c80520801145001368801410ca6000520ed564001a08030a30066f8804602e5cc00367dee9000420804bdd001a7c803070410c000e0801327029410801008009d90df350800604f9bc00ea,
  0x2d94f4013c05d89400ce86fe7000340895375000048802608003599b440c802a0a3047f0000088192080e1d10008cc82d00805c090059bc805abc82500012086ac8d0001348058080110b096fb4802a1e937800087d9e480028081ace100025880ae7f40ac022a1772d800040803a310149708002343b640004047424000cbeeb6400140800527843eec803a75d4d0003208d8cc002e080017b00b49080ae0800b1b40eb1c81320800f250c741081325681dc00361dba400026080166900115c802e0b8ff8003e627d84002853ebfc002a080123722f93885a80802a1d087a7880300bfbb800040d7ac000200836ccd000080807e1a66fc0012080058f0383e0807208ef04100002c803a01f608010209b217900000c80a27ed740006208000ef17b634802a081bb95000578818a080149f00141c80c65a6858001a0528c4005e,
  0x8046df0053c4805008015290aac9c800408027e301ef6c801202938800143dfc7000a20c662c00460391800014080103d0067b88042337724000c916d9c00220800b3f08fdd8820caf0360014e08dd46700002480f208097870033a082884d4fd00048301640021cd8db080076080080f4269b4802608062ff00127080460a40c400021d2fc0009609a500700001c80c409c89400420831a75000828802608026dd001d84801c0ebcbc000c080084100390c80300e289c0032041ac8000a080021d176934813a686f6000420801a4d016d1480d205007800460800133033cfc80c601a8200222080326b06927c808a08002c507084881205a34080120080a603000288802ca5c77000a2080090706a394803a115068004e08000df020634801e0800e7d07dfa080200800dab008060806603dbac000a080b65f00b1008146af0b0400a8,
  0xb9ffa4005e05293800961f03d400060c94b000140bddd8003a7a20a40014080022308002ab04d10500102aa7040048080f4af00030c802c25047400400f339c00481bc4d4007a13e1c0002a0800acf015ba4800a080c307000378807e0801105001c5c8104080561501214c800a080c20300a1408084096b58000c63ada0004208579190000b4804a08630c700003880d0080f99d0003788024080149901002080a4080d8290001a8801004c63800380ed988005e08007c3001c8c805a08016eb00e0b880424612bc0008486a6c0016080013739bbc88006080035f177474809e0800355009a70800caf4d580036a7c7dc008208445a90000a8838a0faadc024e080028701790881fc4c16a00192b3f574001408009230b3894802a6b5880003a75ac74000c0803ba7000684801a0c57400052cab69c004407a7440028,
  0x80cb6300541880482245980008091588002a05161c001c0802a650a8ccc803c08004cd9298ec802a080bd190010e0800e0800bf50526b4805e08000fb0c6f78803608001cd016704813408011d11b6c8c804003c69c009004b18c00ba080c1ff0046e081e6746724003e382588004e3607cc00840be09c002a0807f4b0036e0801c0803d3702c47880201a5b68004c08164c30002d0803c0800065048378802c291e0000361d867c01e606a4a800eed3688401b608007cf8bb7808020080cec90061c08042029d04000c097ff4000c082a4d9000634801208006a1174508801808035650037a880100800ed1012408803e0801609008bf480462a0750005009aaa9700001080160804f7502d324801e0bfcb8009c04e57000e60813dc9001d9c85864e2358002608011470564d480480803b9b00d72c81fe0802f75026860804e0800c83001f6c80b43d9cb4000c,
  0x804bad00696880fa291bf400e408021130170ac801e0802f41000ff081740ab678007e080051510332c807e4ab47000260807d750056e48012ab6940002205c3040042080092f00b928800e080473500088c801e080137b0282a080723f982c00061791d001b60a703c008e0809b930008288044080571f000da0817825083003f202ca3400f60617e000120805b970041bc800a7272a80014081415500068080a60800f4d11cdfc800208006d9015ef080460805eaf01db14800208000950cfe2080060803217026b84801608003b9019938801e08398cb0003fc801807a28c007e91b900009008001eb06d0e080329c761c00f4098303100000c80e626588802160dd14c001006c98400360800ed5003db08098080025f0086e0807e07b6ec00c608018d116079882d40803c35001a108008083797b0000a082460236ec00300805ebb00b98c80dc3800003a0fbf4c012,
  0x26b65002ee0800355005154803e0817371001d0880a61ac79c002c2405d4002421b4bc0006d8722000068e47ac005461b634001c12f4ec006c0820140032080095500471880540800035080006b4f70510006158e0c00946b6f1c046e08003370078c0806608e31eb00002480a436424c003c080092f001c9480a04d5c2c016817af2400500801069002ffc805e76f4e8004444cb400030160a20000c08003cb40a7b8801e0803373034904801205a9b8000408000df720d2080500800185080041b015bc1000c08002e703de58806c08032750584b08028282c00000208027a705f264801e0519400036dba9f4002e0b4b580018080059303ca98801a6d815400e4270794008e40923000062012dc003e080f1fd000bc880ba0b945c00a2160df0047e8c46b400200802f5700c89c808a080139f078820800c,
  0x80220300600c8008023dac00220800107aa5e78805427e940001808024f7014f10801a081cfe5000364807024165c003e080134f03c400817e081dcf3000e048012080108757ae60801a05905c005a03d628003408018a70013b0803001b930002a080010d01b4a4803008005570046ec81c4080068343ae5480cc080118d28966c81d208006b93e19a88260080002f380d2882040803fcd0156b0801c06aff800061172dc005c0800239715f0c80944ba224003208004a900a2b8805a0800d210a826c805208005cf1201b0800808617b1000100803608016b5000d4c80c608012790284d88034080018dbcdde080120822477000ce4801e0801f7510644080780801ae308967080620800e2f00430c80421e6b380010080003d08cd48810208024d9000da48006080036d0335e8804208000713e72f480a808021410008f483b6245fa8000c080008912c28080400468000054058d280038085828009408001910426c080a8,
  0x80548f000488800413b750007207c38c000e0806fd3014f308016082f66500036c80300804e85007a7c806c180000567eabcc012056da8001a080056507776480fa48d2c0021208023ad000fbc813c08006ad0e26bc803c050c9400aa0803ed702fa0880cc0c8a4000be0800301060c6c80260801f01001d98802a1a5d840190081b1c300081c80440c8c88300000480460804aef00039081e00800f07001710807e9a25c400860b45f800c608cee3f000014808a0804fd9001a788034080008b3678608048081d50d000510803e0832e9100010c807602902800d20202a4003c08334390000fc807e08005b3040b90800209da3a900001480e4080134302bfb4808208451610002408068080128f0093b0816008f98e700003080aa080d2a7001a9c815c07b83c05dc0800d8d0145f4800ad9d3b800261c7f14001208007370028d8800c080112d00253080220824e7b0000cc8014082becd00022c8028080efb3003ce4806c,
  0x85cf40058080e6810001bc800203c90800720285a400520800241007ad080443e2048003408012df1660208008080013308002b30826710064080074f05dd38800e0392140042042bc8002e260ba4024e255550007c092549b000048800e0812ea700037481ea080080508341882d20800a970a372c80e20801e8905bfe08072080025f01f70481141de94400780800a93003084800208000978d30e0800a0802e7901d3f4805010baac000c08028c100115480181c504c005e180e280026080d2830049fc80540802c57000cf4802877a0cc00260849a0b000458804c02dc00012e1734dc003c0801f4b00134c818a01ba3801ac080201b01274081727e8214017c038dac009c08029e3003274804208061ff008f68812604f78c010808001f3027b8480420801c2700117880340800a853bb32080480c4e9000245f19d8005a72d344001e080092b0049088110,
  0x5e3c8000ea159540006080f89f0012508006080205101979c808804c98c001815f30c00d20802719058e0081bc080bfa1001cc8840a0800259021a5480280f9d5c008008018d100e36c800c034b44006408009f570e7748032080401b0021e0801c1dfcb8001e083a4890001a482fa08031d50076f8800c080962f001aa0800608018670295a480d2407c70000e3533a4001e3fabc800040fe9d000200800455004d30800c0800b470c4fe8800c6aeee00042080963d00044c80126d826800a20805deb002fe4801801b55c002e05af7803360954b4030008014330014dc806e0838c9f000320800c08013810046a8802808014710099a8803208004b1276afc80661160a80018085106b000058803411a7b000800800565004270800c08067c10002a8808e026d8400300800d030748ec800201d398007808055e700b0d8804e0e53e400a041312400e0,
  0x80c2ff000b108030080004308000b30a83910014081b42b000668804808008bd003c8880be266c3400c60801981000ff080200817aa3000290801224f644003a08002813dc60885400806a8d000a0880a8109a280068080004908000f104b80900241431b0007216aaac0010052c74000e0800d0f006b508090065ed0003c0829f710006e8800608427db000164804e0801ad51086108012080014b0800223061095003c0808f23002864803a0800029080004721a861005c0800449250be8805a080371b01a234808a0812adb000b2080100802a6d001800806251052400b20800d8b001248800c0b0dc00020083f8000466c6a14010201d4f00078080031d6a3200821e08013930018d481960800095080011902e249002c0c7cc0002807d970005a080cca7000bc48096027570008c059d3800360814b850006ac831608041090418e080200803e2f00bfe0801c08011394bda58800219913c004620131800aa0cd85c0076,
  0xab1a800120801d2300091c80840815ae1000b2c805e081def30003308030080067909ec10802a042e7c002c0800761337aec803c2ab864000608000bf080010f040b8100102347e0000c26b3c80032080096b13189480c608001250efe48803608003a1018aac8006285aa0000a08005570195b4803e08030cb000a90803c083534d0000f88070080010707234880620804c8d00b954800c04e55400420819871001798804606282c008c080e13100184c80a80363dc005a089a10002a085df35000104800a080052907ae6880143b79a0024c0802e1f02588882468c314c000c080602f000c8c8016080288100559880a82ba80800420803fcd015834804266d020003c080018d024f48803c081d6f30001b0805a08018c101241480420e53f800260803ba700efb4800a02c4a8004a05dddc0052081be8f0007e080e40816c67000c4880a808000e341d5e881ce61aff40008062e940016,
  0x80283f03159c80140801159048ea48012082ad8500047080962a29ec00162b86a801b8080550d0012e880cc174230039c01bdb801f008008693503588012106254007e4437d800241ed530000e387e8400160800bb9025a588068060a78005a48d8140010080097704bb7c806e7f2a88001608001b100b1b48002110de8002235222400145e38f40016080023901d6a0800e3e8904002404746401a21789980056388fac004e6be850002a080353b00379c800a0c56580036080031302dabc80380800f5907989480a80803067036d8480521c8828019e365b2c029a080006d0ab1388420080846500b928806208001af01f27480040801aad01e81c803808005bf01ac548006080025701a300803c0ccb3800060805d0b0002e480ae1a3fe0003003a640002a08084a9011fcc805e080078d5715908024033cd80038,
  0x3896ac00505e3a2c000a02a09001daa87a0403200819643000874807608015f703309080080818f55000260802a095a3af00001480160807051000ae0804408023f900f7a880940224d0007208000b501cdac803e0800761007f10800a0800dd30019bc8032080dfab0013288042080025f08004a3005d5d00180800515c51404806008017ff18194c80660800e5700f728806c2c2900017a3bea6c009039da2c00940847d6b0003848054048c6c00060800d3d00357080360814927000b1c80120809c5f000480804e0332ac00fe08033cb001628804204c504009a08001eb04833084560861e07000234803c0800bf50233948014080302303b294804c080020b02565c80860dd240001008005ad30dc20802a31c22400120800bb700499880aa0a4114003c08b596f000014800a470838005a0800a3906fc0c802c03a2ac0012255fb800640802903021c9080440d829800ee080013d0a48ec8048,
  0x29b2c80046360abc000e0c916000300801d9f0145008054372b78000408007730027f080180236a00042049224000208002ab0800463019ac9001663db2400b41eacd40078080125301d85c840433a1bc001e08001fd049610801c089598004aba5ec4001c08005c921d02c803c1694dc01760806745000cc8802e08005150bb4f4812e0a30d0000608030d1046b4c804c53b49400120803dc1006bb8803202cc8c006625f588001c029580002a8777dc001e01ed500012080031d1152e4806208006470058e881b6022ad4007e057e600004a951f8001ab3473400a6080001d0e9a48802c052ac0004c080048b004e4880d4080022d05158080be080006104f19482d008016a90033b480661dd8580030080038b50d468800207d9e4000a468ea000381ba030000a08797fb00003c804a3092680022,
  0x8218a70003d8801208005170117548056080228502fd88800a08000a706d92c8038080045d00f43c80a008036bb05a144801a04e8e000cc2f061801ea100001f08000530d6eb5004a1146200018082f3d50002908204084dadd0001a884ec614d5000161d49e4004e0f9ca8004a0832b5d000274801208001855ed7b080460497dc00120545a00038051b5000460800eb704731c80420821ea50001e080960c024c0026b9a6f8002408d8b95000020800a05a204002c6b9dd40042080025f007070800a21c72c0072019e780048080003d06d4e8808a1a394c002a08002a513ec00803608016d900a3ec801274ac90005a08020ef00321c807a056368028e080556f001d0c8178079e6c052e0803c5b026520804408002a50c03f8800a11c61c000608000bf08000df494a19003c08008f5001d4080742000005386af880040805e4500045080380a2ee000180811c030004d08054,
  0x60f50400480801f1b013ecc8024080467f00057c802003370c004604db98005008003138cf528802a083207100005c80161c89a800601a1378004408050ed0010a0803638963c003a08008ad249b40801e0811bdf000fb4801806369c001e08009ad035328806008000df16ec48801e0808189005a3c80140f3b740018080026503b8b480048e7dcc005a22dd48001a6b5154007207b790007808005b3006b00803431b43802c60800871a2c6dc823e05f2b000bc4c25a8000a082513f0010bc80143d0714017e2344e000c8080030108195080f4080085d0020e8802a122eec000c0806c2b01289480320800119021cb88012687d9c0004045834003608066eb00090080f00800edb001b60801401d9a80040341898007e08fb31d000024809809734c00180800db7072ba480124645a80046da8bfc000848844c009a,
  0x3772ec00786fcf84004a080040f085988800408001615c9280800cd5b8f8002a550674002a0804ed100354080b40800293006408809c086c5bd0001e081b058b3c001a0c1c1800360ab8440000a39159c00d208018c10009788044081735f001b8080c624df34007208013df0011f080d008000fb120930800208110f5000284804290d4a8001e19930400042be024000c05be540090037ee40014080009d080010f01711500240800cbb2cec24804e093494700002080940871fd1000078805c0800773475a80802e3ca20c0014082603300019c802217c0e8003806c1e800a608004a97d2fa4800608374e30000f0800c03b1180006080084100672c8014063604006a08001b705cbb0804208feef100003c803208003ad00abb8801808003d7028798802295bf44005c08035710237bc81482055fc005608004a3023d8087bc0b2438001808a9b80016,
  0x81d25d0000dc807003252c024040092c02120802b6d002b58812408000ef1383f0804420301800603a6738001e080d51300028481b4080fa5b0003fc80c2052f600064080014b080077300c229003216f1a4004602f38800080803ff101d8d8800c08010fd0a7c00801e08002cf080058100f8ed003a080010f5196f0801202385c002ca121bc004c08002934649ac800804722400f408503bd0001d48050080cc0d007b7c8048b5bb1400100803fad00ce7c801442c28c0016080026bb0556080500816a41000e00807013836006500800281009380801c0842e8000e08004d510d13480de08012d1000ef080d20cf34c000608019ab0017c080460867d5100003c8068080101f27fbcc809408008f9001c7480120800a63158538805008044db015e788034cd4e500020080835d00a3108006080de9d000cbc804e088d119000058802a0801e4f0030d480126bfef0000a080875b001134803208595b10000b88016,
  0x39540000e1cd58400101e7e3c0032a9e76000488d293000ac345d9802b208001bb08002bd04d035050a020f40000833ec30001c870738000e3d297400160803e33008f10801e080267b01d544800e0886c9b0001488010080010111d918800815d2c8006008008a50091d880220f75cc00500800371ae22b4801008002f902e1f4806642a2480050080033b009c68801203aed4010808256ff00029c81ce0a77980024080006730e8a080120560b4000a120078001eb6cb74007e0800b6500cab0808c6a3be800c634470402d60800e3533452081501ea600003608682d30000348150080898100a054803a480480005a08024d70264b4802608000970800653021e8100280800e95001b30801226196c007802831400cc08169df0008c48006029f8800202dbc98001e0800335004e5c80280809faf0001a4803c0800577481d7c808c,
  0xc2c113000004804c0805707002244806e0800265042cf88004082463d00012080080808c81006b30803c08012290020a880181155c8003001a188006a0803c1100492c8006456eb80090080001710c0c8803c080d37b004590809c0800a392fba5881528ec75c01e608000470402988036081589f00038c80161c8390002404ce780002080508301b4b4802e508308001a1f57b4015008001b70db0c481f80802bbd04271c836601b458005a25bd940064070914000e08174f7000c408004080e969000a98801e17580c003008004fd00486c804ea79a00003c0258a8005408004a31c0e6080f025650000480afcb0007e282d14005a0808fb70111c08054080065302011880500b218e3000008800a0870c43000174804e0806fbf013db880142b7f200016385344000808019450da9b4800a1ee430008408001cf029e9881080800a7b174b58802c082477b0006a08010,
  0x11d250000408019a3007818801801b018009c08033cb013440805c0805471002198802a0811221004c9c80b4080385701669c80e802cab40012032ce80066081cac30003cc805008023d50b254c807871293c000a3f688800cc08001190ef730825e13b54c015008420bf00029483e0c251fc004e04a128000a08027b30f13ec800809c3a4d00001c800a11cee00078080115f2fb8f0801808000ef08003ad0135c1008008002ab03c8c08004129858005008e946d000068804e080016106552480d810f60c000c0802ae30006048036b71b680004a443c00038081c901000530806c08022db009158803c08023a701c780803a08001014e7794800e0800269252ef0806a081794b00012c803c0813d8d002544808a11c91000ba0800af3002f6483020e31b803b208760df00012c815c3a719c0048080095f008994800c02d36c0002061c9000cc0800e210012c880180801b7f0070d88096,
  0x3910b4001202c8d0001e092464004008005c900876c801a08005171077a080340802e07005e08808a4a0cf4005c080016f02faec8064082f94b00078c802a697770001e080244d014b8c80aa15c140005a0bb52f500000480f608020330006e080d00800a1315f30082ea2fef640592698778005a08039dd0250bc80263ab1a8008802cb68003c12ca80001208006bb0055ec802a080041953dd68800e0800355005204801808068ff002944800a046a580044504e20002a083743f0000c48048d81714001008002ab057ef4803e095e05100002080060b1e8c001e08d0880018084d60900003880ba080204d0536a4808e0b0bf80078080009702d5288162524e74053c08023e300334c812610ea600004020dd80078080e575000a68806208000d304624480840821d67000af480c481b2ec006858dadc0016080928d0002e8800e0299a40006,
  0x866a810000248060293e14000608103db000d98803609dc76d00000c8054d407540006092d18002408000590379b0803247d844004e08028030d8710801877a5e0001e79e374008a080006108000891c45d1004e0809d3100c2bc809c611a8c0240080092300529480fa03973803cc0809751003270803808100c1000a4081cc04d92801261c4de4004407aabc000408a8ba70000cc80300801307060dd4802404d43c005608013d500569880300807fc30023d8800602ff9c0016080083300f1e0801e13941c00265b3298002ea62c6c00fe08006477ab000802a176434000a080259f0273a882a24e77b4001808015170618c480348915ac002a3f8a4805e408072c70012208048028430007808162230002e080101d340000480487b0000c03046800420618cc0074088131d00001c801e03d1500028087ae00116,
  0x88223d000108807802f358003008029d5000e58805c0800287009df080aebbd37400a20800b0304d3f082440800d7900dcc880540800f9501cec08092903364000c8e7854000a080144d0018308042080014b0f0024804808029c3003da480b40198fc02a808017c9016ea480ee080458f001218803c251550001e095f68900000c800e08f5a8002e05775c00ae087cc000061cbda4012e080fe4d000d488016080125f00e3f4801a080023b029be880100a2498008608155f500047c80640806f7d00ab8480c2024500002e08016af00522c802cb016a400340807d7700045c8050020c14002408467ef000064802a0805a9d0144f880fc022b70005808007450e0400840e05c1fc00085a0c5c033a0801f1b05022080da2bf154001201ff1800640800529b645408050297b6000461f3d940032048710000408070ed00184880180807e2f000948805a,
  0x8063410117608014080018d032d98801c0802d71013c80801e01ce3c001eb414b800060800ce300a92c801208010e7081d98800208009ef7eb62480409cdd7c000615e6280014083c371000560800608100b500017c805408006f70b05b48004080109305c9dc800c3212ac008a1523580020049fe80076080049d0067a4802a086e5c9000078801e0802f2900189c801e01a7c000260800b29731eac80400a9a0a100000c80200802b4b009d3c80c408049ab001a0481ca20874801a8080232f0159a880e6080fd6f00077c84ec6bd0c4000a0800089058b90802a5a4f8c005a031158004202394c0014080183509428c800a152a48005004b578008208003738b6a64800e080092f0262e8802408038e3001cc0801e31b8d4000408000b52e07dc80082656940030030994005e080026b040f5080a8080017f21b280803e080027700c604802208023dd0b9f4080ce08079f3003ab48046,
  0x80091d3728dc81680800133149b8c81ec3bacfc00060804609005250800e08001150b49bc806c1226cc0162021ec8007c08032f902250081daaca0340014081b917001c4c80121ccf0000161e26f40002080074b0225508018080191b00ff20803c0804c0d002f98800a0491dc000e08100a50002788060080063d1ec098805213b5640080081af9b00016c809a0804289014d6081fa0801091003e14841e10eab000380aa740006a08d51c007e02ffd0006c080013d038958807a7dc1d4009a036a50001ad88eac0064080003b0cbd548036080e14300253880fe04811c000608003d7d418808028080011b60d710803203d634001e08f1d00042080020b080024103bca50034080009d0b484c805a0816127001050803e0805a5b000344801066600c000c03fe34005a08032ad00469881f4983f6006a2111b740046163410001e35136c005a,
  0x8016970029d480409d055400328bb178002868bc3800c80bce4801068c9a9c009808008dd018d84803c098b7d900001c80ac047124000e0801843000fb0800a08000b508007130208bd000c0800151110d3c803e14ce480192087ef070000c4803a08de33d00003080247685e80296239bdc00465b1490001e080010f06b2ec800807451c00c05f594c00046c57cc04520c438800345fb53001145fbb4800360801bd11832ac8026245270001208ea04d00001c801e080019100bb108028080002f0800035a2c2a1009814acd0008e080010d08006f101b8ad00982479b4001e0885fdb00003880189aba58007208000e508001eb01256d00065fe4080006031a5c0058030954007e080788b0057f08048080017b5334008012080b7d3000954806608015d701dd30801e08052a5031e0c80620e1a70005208007610e89a480200800071080013321a72500d208001bb08005bf00c5190292,
  0x8a3b800180aa0feb00000880828ef8840014c43f04006008005ada1b18480c602dd900126065f74000a80685000200807e430042d0800a019ac400c608000e9375b1081148363b800c00800af3008b38811c1e7010005857d860008a08023950044ac804e7e819000140a5286b00000881f60de8dc00f020de4c01b006095400020815c23000238801e0b40d400640800281048edc8074080890b0074a4801201f0a8000608ed32b00004c80360800fb50100d08006023414004e0809bf90002d8801c7026f000140bf6f8001c3425d0007a080947b000cbc8052aa9e0801e67a0b2c034a08003a97c9138805208573e900009c828a08014cb019b20801e02bbbc000c0800ac1194e5480280808153001fd480560805ddd00d250800408590270002e8803808beb49000028803408001eb08002b3008911002008017f50123b0804c028938000e,
  0x6e9ac4001608006d30059a0823c0805aa300a1c880822a3eac003c081256500057c8014080496d01dc5c801e32ebe8012c04dc3000400828bcd00009080d208000f102918480360721200092084915f00046c8024aa1584009c08103630000dc80280801e1703f624805013e28c00e80ead5c02720cad18018a08467a70001ec816e080254f0040f88036063bf4000c08a384002608055c90026f8802433b3b0002a089130900008c8004080305503e43c801a080219500e24080b804095000cc080614b00b80881a407bd5001b06fb49000084a5c0000360b5114008a02f080005a080a1110012ac800c1ec2d4000c3194b400249d82e40004080038f398c7c80302c16b40026080028d00d52080340802c87013ab8800c0406e000e489371802060800b6502e1bc817a01fbb800180800301152e78807e081558300028c802a,
  0xca61d8000c36f7000094cabe58000808a38cd000038801008016f9005388801a0800c2f01e97480660800acf0092d882860505bc006e0252400010080008904bde0805a08312eb00018c805a08012710599888008a6e098008e08068ef002124807408032ed000bcc8016080588d00abd88024055530003208903b300001c80280800a85002c948390080ac1b0032dc809682dbb000720a23fc003c1ca90400c627910800ce0fc2840096203800002a080f0bf0006a4805a543878002a92a5b4000c080058f04c91c800602af80003608002096c9ab4809632ded8002e19565401ec080012502145c8014080e7fb00010c805a080142f057f98800c08129310004c080040e245800a4dc1b70000c08014330284a8801c08143270002a080260954df9000014800a0815e350003c080143c2dc8001e083edd100008c847e08052930005a08080a6f7e0002a,
  0x15834000725ae2d4004ab03098004c08004c102acf0801408036d1000b0880700801499156fa8804e08e38c700002480721154e8008a1f70ac01580800a63024cdc806c0802ff900130c80781c8184003a08001011ba2d882d2081fac002408002b300bbcc80b82c49fc002008050e3002c3c8012a2912800643a06200030b5f2c0003e08000470c077c804c08016b5004d7c80a48b3c3c006008656c3000094801018a6bc003202fd20009acb205c000c03f71401bc080028d201a8c80126d0278000c083e1050000608008b2de3000e4519988002826e5a8003008000ef01f6c8844c0801003006080828c092dd8002a05187c0006080349d05d2888056080443b0006ac8090080325d005d2c80220db16800260800f4d003f5c80220801a6b0067f8801408cbc000280804ffd0021f0802c0c7ca800541bcc10006c,
  0x694418009408001fd4a7420800c56c448001e08001cd05c43c80181a0c04000e3287c0006c0801c2d03554880e40bdaa0002a1eb3740030264fa40064086df2700002480ce08000e306ed688096070d54030a0832f8018e02218c0016066780005a080c5fb00309c800606b640005401c5d8004e080017b03a2b480840828d5100018c80da08003cb2ed24080460802d3b00b07c800293595000648c1a08005a0805eb70002c4801233d0b00008550e800052080521f018e34804e12dec000020e810c004802ff0c008e27e8b001d00811f8d0000d080160825cf70000b48014080222107e734806c0527d4005a09be39300001080160801e71015a2c805005f5dc0040080283f0013a48038082033500015480188e5b6c00220a266000ae27183c008a08000172746b081b205276c01f802ee1c002e,
  0x801de102b23480283390e40066b7ab90003c08016ed01ad78807e086524b0000b480da01ca0800401d1498005c0b1b90000408021b30051488024080014b05a7e08036080224b064464807208003c72ddb90803208003fb02a884806a08000c751d728805c08005090038e080180801b7f000bb0813655124400080802a6b0bc07480e40800a3d05281481c0080e12500027c84740360b400720805a5b0025e0801a04549c00900800b9911cbf4803c3d1084000a080a31f00ba00800809a150000c7a739800160801b9100582c807408ea0df000014817e0bc8c8008a080062b2a1584803208050fb0046f0802208fcc4001e08011a118cc9080540822f9d0000a88038d05308002806403800380800b5d01b3c8801c0801091011340801407506800522575ec000805047c002a03a39000a2080c7f90009a4805a069068015602cb84029ea97b500014,
  0x84d02800040442e0002c3069f8003c02baf00042080a82b0018bc803008006493d7644806a08b8453000018816208007510027848038083639b00020c801e080039700c36880240895cad0000208036034cfc0048080b7c100044c801ebdf308005e02166c003c080055702e14c800eb299280142086b8d90001a480e6769e68019c08046d5039870837a5b1cd4011808178430008c48032c50b18002a0d772c002808001bb016344802c0801ba7007bec805407414c026ec3658800060803c1f01feb4801202e938001a9d81dc005408004190056bc8066080796900d930800c02d4a80010028e78002a01d2a40050026cb400227f794000680800a1f11e0d08078084f2170000808034080089f554538803c0800cc701e1e0800e06fe2c005e08006850660488024080b6090010808056082e88f000064823e08009fd013ea8808c086e4bb000040844a,
  0x5cc310004409d81bf00000880300805e85002ff8800ad00b9c00d2080074b03903080f00800595557c10806c08f4cdf00004880aa4a314c005a08013871930108040080009708001cd208fb106500813c7b00059082dc08792b90000c880664bbb7c00280d6af4000608002cf0458708006080018d05b6ec80b00816dc5000424801e0802dc5079b5880041a98e00024050208000c0e85c0000c080db91000dc880120801393067a6480020800b03129680805808000e308000e511c2b1000208003fd01fafc803c081cf0f00022c8004308f94004a1734e8002e08029e90883bc8036080124700135081500415b000e008ff52900001080461744ec0002110900000a16b42c008c0808eaf0004f4806a0805633000f008468080195b0047d0802a4dbd7c002c09ab44001202cb600034029778001a08002e7415d0c80a809acac00100c731401800808140090080022324ff848026,
  0xaa4d8003c0a3c5000c208007c311e8ac8028083f76700009c801a0b8358001c0802f6f0154b0802a037c4400121b766800aa08037d50010e4807c01f5b4003c0800abd369594800808032a700049c819c14b29c030807516c001620be3000486382200038166150004c080358d0012a880fe0a70cc00a6081ba190001b0803c08055e7003df8801208001cf101e8c806e4e744800300a92b8003c080281b0046008004340e48005689abd4019014d5ac003605de40018245ea5c003608121b70037308046b50efc00bc08004a900308c826208029830021a8801e0807219009da4800c12432c00440803637007484812008018c7000adc814208001751f1b38805c080036d01453080d007119000200801fff00469080bad092c40012028978006408143cb0029d0802a311b2c002601aa500006080be6f00013c800a,
  0x801efd0025f08078080227500f560801264786c000c35a9d40028080166d06d5fc80086912040034389094004a805d080042030b5c012a08db100182080261500da6c80f408008db0046ec8020037234005e080c07d0002e8801a109694001808ae97300001c801e08002cf010948801608005d5004ca480505db77c009008030d100991482560d617001dc83bb580006081ad3100023c804608000ad0c414080060f21fc00322bcc30001e080008b08000e501ce1d003a15ed60004208021490092648024081c3610000b48008295ffc000608004a913f05880060816add0001cc809a026da8009c081afcf001a40800e8bcfc401a80800aab0052a480fc080055700fb7c8230080137b03055c80ae18efe00046104544027eba8558001e032e5400b20803659020b98806e64936c002a4df4c800340800e35015660802608007eb01a9448076,
  0x313c400163281880026030e14002803a0ec00180fef640038082a99b00007c80180853c570001fc801c8bd79c002003690400120801ec107850080280bfc70004813b7e0000c080e653000228808c0ba710003001f190009c0800551016b68803c08034c9001760800a080006b0800097571add0066080ff2b001e008030080029300dda0807817a330006808008290022a0804e23ba54000a11c79000a40869acf0000e88088029bf800900810a11002a7883e408008153e8d70802632035400640800a1f08c87480207669fc000453340c008c08020b900428c813008006790050f48252a434d80066080056569150c800812566c00060805c7d00691080600488b0004208004cf49e10c80904dfc8c002e0821c4f0000f080500807f1300b9f0800c080dc3f0001a8800c0812e77001600801008026b300ee2080140714f800340216300020,
  0x807aed018408807a080068503299c800a0800f7f0040b0801e0801c0900846c80484f6f2c003006b364005404a54401ac2dfb3c002a081bf23000c70802e0800d1f01683c80ae1c7e680056aac74c0018229604000a08026590027a880240801c3d001c2080080800c2f004a90807c0802527015df8802a072414000608001e7c02268801e034fbc000e080a5dd0015a0802207d34c005c0e176c00ca08012712599b081e6030a8c028e70a178036e02812c00840800d8d002f0c803a08039ef00b8b080200800a6300daf0806a0804fd90364ec807e08002dd00b88080b04cbee0002a080224b0597ac806008006b9077c84802e17457000140989d8001802f1f8001608019b1072c54803208001c109d5f88018d5fb9800a62bd7fc001e08000d314055080720800ddb732f848230080055703535c81300a9d0404ac081c4bf0000a4821a0809ded0038a08056,
  0x927fd5000018801a08022870061048172115b6000d22c98ec00080802f6f000fa48052044658000803be180016080007f080011b44c0f500120802acd000fd8800808004550886a8802a26e8ec0006019f8800460800b99003fcc8002356d080076080060d08a5c4802c07ed3c00461883b80020080831b00308880b806c8580084100010d075120803e080a9bb00179c808808024c5002a54803c0805a77000504805c0802e5b000974802a0d663000fc080f0770059c881c60303e403260804c0100544080e4080314509f38881ba084d0a70002ac805a05c5b0000e082cce300058480045392d40012082bb610004388020217d08001218c284008a1f0850001e080cb9f000194801e5eca78005208003a10aa9c4801e110058008411df3000d40cad98012615a2a401fe080142f290fc0802e08030ef00081c80300804ab100089480de046ab80018,
  0x5f71b8002e08017d50012848054082d5a700084c8086080269f00339880ac08027b9002d00802a0fcc0c0026080029307d320804801efb0004c08001a5080028d0387d9007a0802e3300c4cc81260204f802160802e9d0025c48546080094d00764080540821071000278801617ebb4002408065a5013704803c74886c0054080024b0bb344801a059470001c61eac8000609d380900000c8006080003b04d580801408021d7133418801c080004f02d2a08042cc1e3c0036080085100e7f0812e1206ec006615c53800340217e0002622f00400280a083c0030080040f07af94800e082d48b000458801c080184900441080064cb96c00200806943002314801c03ce04001a02cb18010c0800b11424980806606ce4c00860802b270018b880289acc380048081205f001068802a0851dc023a08016a900840084b8080874700299080f4702f480014080a87d0059808004,
  0x81662b000a688018082e9670000a8803e0bafd4006003b6140166080089b073f20829608013910b692c8004080025f15501c801808083a70006b4801e048fc0006008005bf08008e9003301004a0800a1300253c80241f82bc00fa08009a900f09080b4080bb43001278802614f77c02f4080038b30264480ba0921e5b000020802e08003fd01467c80205ff18c0010080026505091c800602d8880056080092b4ba21c80040511ec001e0367980042197e2c0012081e3ad0009c0800c080082308fef8802608b303500001c800a5667780126093ed7300000c80bc04cf5403d6d48458010a02b424000a0cda7000720800137080014b020fc5006e0fcd9000101215f0007a0800dc901034c801c08010c9021744807208005cb0063c0800208013af02dcc480100790a400981afb84016008027350007148092070328001e080016f01e104803a53e7b8002a080250707abd4800e,
  0x29150403c00800f7f00140480200fcf44002a0dbe90001e080095500833c805a0809e5100ad0080760611340026023738000408000610e88c08024624b58005a0fdd4c00689356b4006c271f6400d001b47400480804aed034224808602d56000c4031d58003008003b9193c68801a6fc184006008dda11000014800a08000a323faf08054d7aa980014080e5570053e080060de1ac000a08004b10cc6008030080045d0170a080e006f3e00070082527700090080b40b9268001e08575c50002dc809e0816a2300026080120801505016274804608722f30000f08120096b100074bda4f8003649657c0024082476700083c801e03b1f800c40b22f0005c08003b30626f881fc0800265028aa0808c01baa8001608148fd000aec803e08a8ebf000020817a08004c7129f2c802a0817e33002308800408006f703f1508020080040f038450801c,
  0x4e64c8001e4ff9440066062160000c12aa88000c0803ba700d4708012081d785000354801a426fb800180800b6f0031a8801c08000b302e59080c06f375000240c2a180048080118302a378806e0800c8313b8d4801e0710c000a00801a6904920080200800265050fc0801c1113180002081736b00028c85620800f672f97c08048080015b02caf080080d75a0001604353c00262570d800040803e230007e0807235bcbc001a16f1a8002e30cec4017408012cd006abc824e0801d530078888048588b78002408020ef00695080760800815248cdc801e08000c5080013d04d1d9003608001eb014ae4800208001330800175020609009a080017f08002dd046cd5000208003e507a30080286461d0002a1a4534002adb0f78000e080042708008e1004055004c02919c008008137a1001a0c808401c72c00240fe6b400f45c38140114080023b01226480260829180352,
  0x800c6d002518803008013df13da588046080158305fb2c814c3f13dc00840807aa1003974804208001a30139e8802808029ab020aa8802c1497700042080dbeb0007e4806cb9414c019c12672c034a08045ef015818800a0639e400120800067b4da708080080747b00319080545003d80028080012505df78805609a8d4000431e1d400b00801df901348c809a18b790001e080059503fdbc8024080038b0187bc8032080a32b0074788034237a80008cc450b8002a03d09c005808042d3000a14808c0970cc00400380ac007201b318003648a77c0062080091d009718802208028490030b4804e0803d190254588014067f90036608027b90070cc81500c776c05b88aeaf4004604f9c8005a06a05c003c080024b00bcf48008080215f075ea4802203d5a800060301ec000e0800eb7007ea0802408000b5220ad8801c082b7c5000060803c,
  0x801345302388801a0800b5d0264bc80160c14b800242320500050080152b001b50801608006b9003e1c802a0a12500074080329f009fe8800a0800c7717baf4804a2a8420004c024558005012e4f800c00885f6f000028822008041ef0003d883e40802ecd001fe08216086d0f90000548014b8e604009a1a22a80020a737f8003a160e8400140801db300226c804639bcd00032b5c16c002a0800af30014788058080485b0006788002080083f191fa4803403db5400420225180006087880f000024805008b4fa300002c806006f5a4001201aac80042080828100b2dc804292ae00003c081e980090312d48000408017ff00a26084e8080e48f001d50804608029bf01ec8481d40811bc3004854802a081cb430005b88008059cf8000608006bb65e8a48016080003b0800083164041004808000a30181b080086488e0001e0811ca5001414806408148310001a4807a,
  0x8016bd00fe0c802e28df8800ea080062f14b41c8018085b33100006c803240ea10005808006ad005820805409b4d11000018802608054a9000d54801c08000a704833c818e0246c801780e7618029c3865900168080443b0006a080c408001b701ba6880181c9848000809a3a80016080010f3440ac8006089e35d00006080f608004819a44248012080065b01a1f0800657c87c001e081357f00079880cc0603f00008080044f0271a0802a86d9ec00340803d37001614806808098b9000a24802808026b3084f3c801a080490d0110f08046080040902ab6480140801fe7149fe48072080293f000c98800a0c09fc000e08056b100b728800a08006fd00f6e480d408dcff700001c8198085e1402da08001c1043758829a08001afa08b0480f20806d3f0037f0809008e1900148599d60001e05651400a808000bf56205c8014708f8c003408001393c243c8002083887b00004080240802a9d00fc588040,
  0x8010a50249fc803c0805fb300048c80380800fd304780c83481ccb640022080a3090013f880200800bcb01f388800a080031d24615c804e080024b01225880720b22e400440991b9300001480a27fcec8010208041bf0074cc800a6551d000123112d400421e71580038d6ad0800160801db701ad84803c1d484c003008188cf00099c800208001c11658b08330072cd000049021d8001230384c003c08004a902e0a48012bdfeb80054080021d066c00808011cb000012930d0c00460826e3700033080248ba0b80014227f2000040394c8000e19659405ee2f09e000de080100f009d0c80be08099950001c88002087d9c001e0801cf9001558801e09b764001c081fb5f000714808a0801efd0023a0800c080085f006468808408012d11119c081080cb4f0000c08000710d3ab8800c080dcb7000a80801e7c023c002408037f30116048014,
  0x8027e301125080120b0d240032080480100ed0880220802861006d14801a0801c810e4430800405b1280044114440001c5b4118007821aae8004e0562bc00a208001d301e8e8811c08002f9007c0080d80800aa92d4c90800a58389c0012080a0330014b880481cc848008408000112efc8080020802b130005d48028963e4c00420802f45017fe882240806673008c2081f805377002b80d960000a03a55400018080327b08745080480b5800003ca17528002607429400100800649014ebc807e030f6000300ee740002a6edd8c008c080251300c78480220805df1014f70801801a8e0005c09bdc800cc0800e094563d080b808051c100d0e0800808001eb02387080040cfd38008ad67d0c00064cd77800a440ada0001202c59c00720803055000628800a080098f0052d48024080a535001b6c801e08003b9003c00804e,
  0x387c8008e5637cc00a2080084103bec880200710f800060800bcf0408448094082d7330000e48006080cc190002b880c602940c00b0080081521547c819208002c508007e1005ed9017e07ab8c021207421800640805803000a208008bbe95000284a40c000080800067080045d06d031002867bc60010485ecc8016c0b9e8002360802ecd00154c80060bdb4800300f11780010080076100481880a24a3544003c08d519f00003c802c080351700e14480220deff000140800c25017eb880100800653874f988114080004308000e509bdc1401e02484c008608031090964588118085f6802f40800119080520802663eeac000c061bac000a080f89f000348800c080602f000510808408008dd0033488038081d4130004d880180aa79800960865eb100004c80cc01db8400f6208c78001208009ad03c59c83a816c78c002e2e23480050080035b07da88801c,
  0x801c990303c080c03c0b40003c08029e30093a880440922ca700004080640800199379188801e098f93b000024806608005d1211650802614faec00160800191080028d084739001e1177a4006606a17000500802e39000950801212c08c002a0cdc88014a2afe0c000a05b050003e4d7454014e58e5e80252dbbea4024008006f70df9ec81281371640046080184d000a98800808002bd437f48805808032f90019c880185672b8000e116d1400a6193740004e821e2c00202688f400241e3854002a082978001e080b4f7000d1c801c04086c00268d26980042081ac0f0007b48022080014b055440802c1b251802580800fb5016d6882aa080125f28fc74801808006c50118bc800e089cf79000098805808000530630d880d208000efc5ff1c830e08047fb00ca88804e22031c0022081afc500022880560800b2d028064800a080493d0007f88008,
  0xbfc4d0003c256a48000c08001d302b1c08048128f5000280807225000360804208004199dfe54813e08000a701686080660801ebb000ec486a8255f540042080007f2385c080180805e3100153080080800bf513340080c4080033b02b4b8804a080037100b8f480280802333001e9c802008008290268ac80540803eb90006dc80fc025bac0018a2e53c003a080246700387080140b0d28000c0804de1033550800604fc040012080080f0627e080100801b3b00d080802c02a92800180496e8003c08009d90389808042081016b002b6c802a0800337969538801e08edb400641a5c5c000806def400240a5194004203ac78002a043a2c006404f6740008033cac000c080b9dd0003bc803021df7c001e0249c80030080aba7005788807e0814c2300109c80309920a40066080da59000b2083a809b9b001da270dcc00ea0dbe680064,
  0x8013ed026fa0822405b97800520802149030dd4813867f8e4000608008f5120e5880022b02ac003479266c00080801e950770bc800612db5000100801a350ecf7080380801db3001ae08040028c2000500803c5b0005c0803c066f98003c08006f10023b0809c0802975099db8800402d81000121fd4e4010a2d85580190068e0802ea08003ad22b0f4804608054eb00298880d8d7746803ce68b8f400960312a0004646e4ec00381a4c94000a1734f0002c39ae38002204398c003eb57ea80034081181b00231080260803749015874801c080072701623c80020802c0f003278805a082017100150480040800d8b01e20480121378680122020ce4000601c8580004080020b1e6ab080127c9aac002008012df00db04801c343bcc002c08002510989bc80580800329080041b00af2d0056082338f0010c08118080008b0c66308020,
  0x3e14bc00200800fef001eac8070663abc006003339c0012082ac9d0001808090080006102cbe080d4080a6c1000b08840e01f3f4022e0801cf30a3340819e0cbe7c0028400000365b60480421167f0001808097cd0009008024081cf01000f78802a08020110035f48008bc3e6400720f31d0001008003738cae10802a08001a5080039700c715000c0801a2d009e7c803c0800445441954800e01bcd00040179130000c08040a90004f8803c08003470063c0800e08ea8c00fc0813409000a64802a8927c8001c0800a6f07f260808a6b9c940006080019908001df017b81001a26933c0040080a5d3000f2480181de17c000c0235140030080085f076e8480960800d874e9438805c0802b550215c0805eabf65400fe0800aed22adc881360803be30006e4805057743c000408007ed01785c800608001c100c9a88018080060d0501d880a8021408005c043af002e0190fb00108,
  0xb02a4008402d2c400502f81fc032a08096d10092a88114316d20013e85a60c000a023490006803da0000840819513001438802208121250041048020080668b0002e480ca08024af00b6a08060078de0009c0800da310fb78805608000619ab884800a31c608003e036b2c001c080020900e8bc80906ae18c00260801a170018f880a6149214001e12f780002a0378840134080358f0266e4800a81d6b000900800eb1008310802612d43c026a06517005ac037ca800ac0800e8732acc0801208001b1080026b012d2d00a8082b840002082cc2f000398800a0b6f94007808000b5080023b0152ad000e0802da10116c8800a1a442c00060800283009948800c67911000660802531000a2c8030080033b004a6480060508c8001408019fd177c50803609de5c000a080074f01bbd08006084ccc00aabd4af0000c08951b5000028800a,
  0x80071f015158806408045ef02cc408012080079d01be64807e08047ed0220e080cc080008b080009d01cb49070a0848c7300017c8034a99e54004208053fb004b48804808006a3061698800e100f4c001c08003057ebff480145efbd4001cb2e7ec001408002ab0c8cbc80308e812400283e6c94002c081dc5f0005e4800a0800509171780807a107dac001e231f7000580458a0004808000470655b0801421e9c8002e36af74002008010250019fc80603fe73402e6080015b011940800c08001a5022bd881e8080052f04229880720800f9509202480d80948a401620800e59006f80809a080092303e994809c0806949001ecc801e0804e19000888801e0809631002f7c804e0800ae507ef00804e0a85ac011a0800c6d058d1080080aae60003c08f13bd000028801e1afdec000c080538f025a148052052410000801bce000580800c7722f0b0806808039bf00e360829e080c72d000b4c8030,
  0x5703c018603c3a8002c081e31d0000e08006065dac0004080fe1d00132c80aa3763a8000c4b956000400800e751f2720801a080051107cbdc80120826a23000838814e2621c4023a08007610022c8802a19aea40014080cc610031848022080025708003770067390002b692ac00540ffd240004080adff007764803e082e8af0000c880580800277015dc8800c0800013080002b2a300100540810321001de8800808006bb019508803c5ee71000126b4784000c08011a100a4cc801e08001eb027ef8802a08003a900783480361db268002a0809c110008fc80a808002870800907005a1d060a080094f689fa0800608000c50546b4800e3ec558004208008e123e3e4809a071a0000a40316b80024d3f7b00042080aea700ab0480120800af36f2078802e0d9284001a08004630d70c880820281f40144615414002608004e10079a0804608252f70000fc800201cb5000180800abd082a20800c,
  0x800305164cec80063b8a2000a60bf5bc00962b690801dc080151704e89082340251780058080033b1a53c88152060784012a080044f028260802c080815f0001e88148080316d070008804e0806557000804800e041800000c921d5800c40844fdd0001e08054080002f0c02e8806208179f50006ec809c027c4400ac0800199022a4c802a080062f0f399080124a1834006208001c908005d10180e90028059a78001e0a8a14002a055cf80030a4c41800aa096d03500001c810008035bd059ebc8308152764001c08001390707f4804822d5440020083bf53000044806c08009eb5c26b480840800419044d3480b2ab1ff802240824f070000b080460804729015e048054080775d0049bc80261a4410002208002f905c3f48038037c94001801c834001808f620300002c805e315c600084080772d001098801208065930140c4801e0800e3b003108803008013bb02401884aa,
  0xaae7c004c9abf54000608068bd0119e8801e0801d7b1673c4803c613ee4003608750f100013880b42251e000360800427020694800808008f951e3fc801c080102b007f2c800c1c9134001e0800617006798800c139a400030099a2000020815cd700106c8010080026b1e714c803603abf0000601cb840048027a7400320800ae5001c70801c987fa80072080080f04ba5c80085a885403ac132a2c023408e597300006c801a0a77b0007201f244001c458de40002bedb30004237ba54001c4d08a4003c08001850094ec800608081430003308018080013d044760803208010c1120acc804608000c12623b081561e5c9402c6378ea800280800c0b67036880440282e00010075780003c037ab8000e0803067087af480f60809271001f00801008000ef04aa60802a08017b9065a84803008000a708000c506e60500120828de10002e8800e,
  0x801db30d487c801608016f70155e880d808062d50080e880500809b51002d28804e080cef500011c805a080040f008468800c08004ff440020801c081607f000498803e138b84004043797c000e080872b0132b0802a0800a9f05e4d4801208007bb5ba488808801c96800aa673d6c001001f374004e080958f0027a880200897219000028803a080048135fe2c8050c9f81400b4bacd6403cad5fca803260801a3f0302848010080059f1e1af4810e08005e7013560811a082d0cb000a5c809607d04000060f90b4000608098bf0021d8800ed5925c005a14405800280440880020080028138e20880529eb464004408030c70009748040080078b01641c8014be9ae400120a285b300001080ba021f8c002a08001cd00c5a88004080040f024c008140080011b055d8083c6080061101cf84817a083407f000100802402de18010208471b9000074805a025c0000601eb74001da,
  0x80023bab406880080bc318001e10f75c001e080003508000a783e6910046165c9c006e0f9178003a080037300629480504d99e4018a0800a6100b8e0825a020dec001008005815d384c801e080539f003ed0805c080d925001a78803a0806a7b01c5fc80540803e8100042c807405927c024423993402c008112b7002384801e027610000a0800e3b02d42c8026139bd0001c087d33300016880121d49fc0066080d081000258800c040410001a12b7d400280802e5708ebe48002080010f067048801e080107b041d348040097e04b00000c8080081895b0001c4806408004ebaf740c806208003352919e0801e0803bb7000adc80160800869056c2880060e39ac002014c24c00ac033eac00800800c07004a2480c601a9080048538d38002808104b300106884b0070f0801ec08004a9004b9080bc0496d80034206310002a08005fb8a3f3c8044080349d00079c8078,
  0xdc0ec001408ccbe700004c806408029a1001974800e0800b8d0148f080180758c00082b73e94002097582c00040801fd3025cbc802a897420000e0800ceb7f8bd480ae29ddd8003c0834c99000590803c050a6801061a700c00267a5ae0007801d8f0002eb02d34027005970c04a60fff580090080892d000688805208439850000fc80620801b230939a0801c1b2f88001e0800d0f0178a4805c080006107684c807e0800199011d9880040800c070d8cf080260826c8100026c8016122628005a2f7a2c00084b643c005e0800283108ac880064339ec0020080279500230c80120246f80012080080f65760480063d9e58000a08062e900bed4804a0800151080f90838838c2e000dab90b04000c080036d5a7bbc803c09153400461589d0001209ecdc00180a680c007e101940001246b6240072,
  0x8058d30045d8801406fb8000123592340022b9d858003e080332503e78c802802f67c001403bc9c013c6be914002608020e30027e082d40840ae30002e88038b88ad8005e081405d000c548032080c37f002fc881d458a4800022081387f0003e480860806265003a10805a0800a3d0016848088061d7c00740806df700026c80720803bd1007ae0803648ff340040080b8bd004cd4805a080015d08006f7014701005a0801633010b248002db5f18003608017cb001f248018082e00f00010c802e08ca92100003080181f46a00024081cdf30001f8800e55627c004608024d7011cd0806c08008f9009b2880324a752c0468080079d0021bc804c22b9cc05100802f05032424800227a5580034080170f1701008038087ead300005080180e4ce0007c0c043800180287b80002082410f000094803a0591c00050080040900e0e0801c08001f3d409b8802a080bacb001164800c,
  0x801f0100083481c439cdfc005a08017c9001b988070080035908003c701108900c80933b80012082414300109480fc0838a1900010c8064110ebc00bc0836c9100028c801c0199740032080ac630005f0808a0800a85471c8c80280800ed500162c8074080051b1ff27c80ea0340f000280800e351a0640807454fb9801263598e4001001d514001208021f5003c48804e04aa9c002a080cdd9000468804e080c0ef003264826a080351d00979881bc0802c3900303081460800d0f015bb4808e0515b800a402068000289d539000620805afb0005fc80060b05a0008e16236c002c083440f00007481aabeb9c800a22b169c00ca0609c0009208032770006f481240811d650007ec80620800853644fb0800cc8657801a287549c002a080008b0cdf208024038c2800b421bf70009208016c30ce59c801e115510001002be30031e2bd8d40066,
  0x8000470b534c80be0800c25712488801e08011833018e480180c4f4400060877f4b0000f0800c037bd8000c2a7f20000801eb30001608009591c605c800608a121f000078806e0801b25007bd480de0800095080062301d0c100b2080ca8d0011948110604d9c024015fa6c0042b075c8039608037f7023a4c80644faf640030080089f001b6c808c0800823008e6c8022080013303df08803c080008b0765f0809c080018500f9d8800c0ebec0005a08001c901dd9c800608000676dc50080f20803e1d010ff4806c539b9c003c1e6e54002e947f700038516d00005831dcd001620812b7b00024c800608013371be580803c080e18300448880180800a1f017478815c08010913f156080080803605067a50802402ab080054aed9a00016d8fdec00620806d0f000310809c080665b0004b8818c1c1f60004036b9a000e40812bbd000588813e069ec40134080016f08005110112dd0070,
  0x80074f006144800e08006bb0502a08150080438d01a2c080940800b1b00460880ae08100b5001b84801208041cb002508801208044f900bebc8020263e64002a0800e4b0097a080e4080065b012638818009da78004c0800347004380808a08008290464f4807e0990f000aec2d90c033e06b618000a0866901000024810a1b2db000240800c4105f8e881ce0801f1b000a6c812008001336c0afc809aafba38000e0497a4001032c694006e080186717540080109dd820006624ede40056084aec3000308810007a9e8009c1b0f3000500d70f00034024a3800bc08002cf1391b08096180000d2ce96c80ca5d15f0001a0806f610033d486720c4b980034b330d000680802db300e260801208bfae300002c80300800de7458774802220be78000e08001c104075c80340826ad30001a4806c1306ec0018080139d0022448006080065b004a408020afe100001e,
  0x8c48a3000028800a20699400da0801d710240d08006080a561006524806408001b1a9e4a48006080004908000c7c45db1402ac942cc0030080229d003444810e2cd6c0007805e0b0001e08002e76af914801e0816bfb000348804a0a636c006c0800bc30cd20480280801181002cac800206f3f800060d8ff400120197c800180198b800240233f0009c0801fbb00212881081563f8005e08000d301af9480740800713003f8c8034080148d006f548012080002f080017f2c6c290098061b98001e14b07c002a3476980058106698006203d72400be6ee78800380801741000f68802e080152501278c80b612c2b0013c3119e8007408002691788d0825221e84c045c08004a300a3cc808a08007f7573bc0800a1942d4000208040f70142e8804c08372110002d080180800a930310e0803808006110ed3508004082523b0009a8801e94fa0400549fbc7c0084,
  0x801a2d005e10800c080056500399880a0080028102d9a8815e170bac00cacdca88004208000a325fe5480120800dd52f5680805a08006ad01b3cc80320b34dcb000008800495c7600030023a00001204ff14003808076850004cc8022a9e378003240144400424a0bc0000a0801e4d142dc480560800607008480812c08000c108004eb01371903b8263c58005010f0d80088080077347b8d88066081d66b00030c803019a694002a832548000c49f9500056cead5400240ec65c004ea09ee000fa04673400da111ae80004080138b000b7080060800af30076d480620801039002a208004041e0800f608002bd99a35c805a0805e49002478809816b9f8008a01cbac001805f00c00a0059f640002080083f003e0080420801f91025cc4806c47f8cc00fa71a7b004be08051df00ab9480520801c19011f10802605142400c6,
  0x81970f00017c801803d294005a0800c6d04a1b8801c331fb0001401e3b8000c07a0b000040801b471d8de8802a080221b01b9548062a62a900048d80d600040120f6000b00800b11015400805208016f900108c80380800abd022694807204757800c45b3f8000420a859400560d471001b00822c8500007080d00f04b0030e36ae4c021c0800dcd1465248094720894002a080001708000432fc2810030086a27d0001e08026080244d08e354802a08006ad007a80806408037f1027858803603b0ac008c143554001c0810da70000fc801e081cc250015c08042409fec0002080062f10aab880226afca400240824425000b7c80500800a31223b3481666672c0000628e24c006c08026d50cca2c804e08021e5115440809e1131c4000a082ffe7000150803c027f4800d411c65000161231140006080259d0dc5d880680805a85005ea8833c,
  0x61db1000180802af1000b2080964054dc001605002802300803341002ff8848a0802a250878dc80420800b151ece10801430faa8002a06697c000c6cb824003c0801faf0492a4801c080a40f00434480021e1cd80010313818000c080010705c6708078205da0002c0800b1b19e3c88010034b48009827bf48002e08035d5046f5c802a2fadc80044081d40001e08017c90f47d48036047998015008000ef080011501acf9000a0296ac0090080927d000f6c8002023ec0001879bdd00052080313900c8dc802a094248007e0800d872c6754800e02ac80048408000c503ae488032033e7400403165fc003e93a948001208014590012a4800a9d3da003da080377f003a1c811e0801127000f908032080086903fd1c800a03682800140823c6b0006b0805e171ce4000202a17000769c67bc0006080943f0028988056,
  0x85c009000090802a2ea9c40080499f040048be3f3c004c08011630c1fd4801e062a4800e60805c7700026c802808ec71f00003c800c08014bd0555e480960802ea500127880240826437000270800c0314e800480916b1b000048800c0800a6100801081e8116c80017408011a500108880225beef4002aac5300003ca1515800087ca69800280422b8000e0c0814900000480840803d9d00838c811e080008b08000e914f989000831e7e8004c0359a001a0080efad0003208274080015b08003d702fce900060be3ec003208017f300f908813c0800017080035f157a71002c5b11b8002245ae5400180629040062080006b02e180808208070ff00657c80683a58bc01b48c3dcc00c806f5cc005208006110745508012080bbdb0031ec8036964f8000ae06bc1c003208004cd2d5fc0800a72f7d4004a08064ab002218805208018c1000e948012080438b005c708020,
  0x800665b263c88014080022d1108408088080357100a83080b408000e3028f98802c0823d0d0003b08004080118d009eb880840343e00038080373f004510805a08001e700c04480780802527034a6c80768333a000500800b89001dc0800c080587b0003e8801c086102d000090800608006794a65a48032ab328000f421d9380018022d2800fc08146290003f0804a023eac014408009350035cc828208009e3800a1080280b3700009c033a68001e0864fc009608025b101fc20801e10d754004426d50c004608805000c803128000d80800a8500487082ca6c619401080b52f4000a39d788002a080521f0033b4800e08474800160806e93000b7c80180800ad9016104801e07da90001a0b872c00161599f0009608025f70e613c80060335e80024067ef0001a2908c4000c1884ac008208001392140e082d80800f6b0043d08160,
  0x9695ac0054143c940134ad6b64000408013c315405c800ea23b80002208016090bbc5c803caa0fac003c2b8d44002001c05401986d9904002431783c00340811f0500030c825a080026500b52881e60a3d3c01c848f55c012602f930010e20262400226358b0000608001a390b8a4801e0801763001c38801e10a49c0024151a7c004e080a745000378802408064c10027c0800e39aa5400a8080010d080095f0100550022080658f00297080541562b8000659493c0024080013306516c8048081a1cd00017480440826c1b0002e48016088ea6f000030800608007db00bb2c80ae7f2a08003e08036350028f486300804ded0005a4803607d56000281c5e10001e69c9fc00c0080d9ff00216c801a9edfe000e80801fbb0bbfb08030407e5000140800151047ba880340c04200024080201d005868805401f2900024,
  0x80dccf0002e480b4991de400c63191c001aa071abc072c08000610e5844805a10000179273e080049827e8001208005b30060248012053f7000080800773063a008022080f96d00393c802408005db0266ac803c478aac002008a984d000064807c179c34001a08006c50408d0801808116db0009e08010080080504d1c080ea0d97dc0056080026900b2c080ac08000df08cad8801208168df000384803c080009d04a40c801e0801a211cd1308020380f3000100801ac9066150800c08000830459488020080041b062f08801c082f7ef0001e0802a2b7b7400381518a400160801bd1005550800c08418090000d880800801f0d0be3e88658080029502eb788272080187100a67c80301fa1a400ba7e593000a0160050002c0834a6b000188801808009430049d8803c0802573090ad0800a080038f0a05cc8024049fbc007e08025cd0248588006080051102619c80020803bd70065c8801c08015c5003cf0804e,
  0x805bb10002e88080080aa71009db8818c0801c27000a3081ba08000ef04ffec822e2235c0004279c1ac0012644058007808006a367c2d880aa080958900095c80d0081589f0013ec802608a39130000388006080003508000bf1b5bf5005a0801f39117c28800408567a1000060807a07dd34000cad39d40064080042d3b601c800208000a3080010f0326f901324590d40058080a4d5006bc4801813a94c008008030fd097504815c0806f1701763c82500462e40062080214f00975880be2358cc007402da4c001002277c002a0800a7b003510817c0db7d8021a088005100003c803c0800cfb00189c800207da58001608005950097d4801454dfb4004008001cf0514ec80720800b7b00a11080780800757005340801208002591222bc803e0b2fa0002a08008ef040f1c802e0821a670000f08026081e407000764806006b4340058080aa5700c9fc800c08103cd000864801e0801ebb0115e08008640cf0004e,
  0xc82e400660801697000a10800c20aed800220801583003924814c033eb402ec08001b103120c81f893bed401aa08014bd005e208038205330001079f1d0007a080336b02a734802a0b5d08004c0806c31011df0802c0800f67009d888030081ede1000388804c07d5e000560801777000d4c8006029608003c080098912c5f080b80807385008d00804e080011b0290dc807a08000f1014810800a6a48a4000e0807c73004340801e0563b4001608004a9d63a588194080136d17725081c0080026b00ff9080da080438b0369d480280801c4b0ec16c82c608000470c12a081721901040116080179f067870807208090070061b480302f141c004e0b84f0009a570e1c005a08016cf23149880140823f0b0001a0801c0a2eb800660418bc00060800aab5fcd30800e08025e108c5ac800c080033b005d2c801c14c6f400c00804a4100123c80a8081027d00125480ce20ee580088,
  0x639f0c000e0805a950006b0804e42cd94000a0416a000620a76fc000c0807a65001f64800a080867d000330801e0903840008045fc4006c02fdd4000c8fa46c01ea080006b0668a08020570020050209bb56d00000c80e40b5c8c000c0907483000054800e08000590b3de080600800623008e6080360800c910a970c808e080008919d68882c408009fd003c30801408cfa800360bdb7c7000004800a0800b3f056ef88008026368000c080094d1c7b008006171e2400420937700004bba92800180807b8b008e68803c2e3bc00128081cc510000d0819608005ad02481c8014058f6c007203188800660800e4b0d000c81e405828400800801ec500e3d481ea6824d000480800959032c4080420801a3f0083f4800c0801a8902fcac801e08010b105ab888044854120003013958000469ccec4001a635540002e12ad040014,
  0x8001cd00b8a480201eeb3c000a08078a1003930802a080007108000bf169a65013e080033b013380800c080258d0b53f88134080008b0800107064a01000caa94280016809dcc003608031210027f0806e08012af00c43c800c08020c3001324803409d2e3500000c803c081b6af0016a48002228608009ab761ec01082ce3ec014015862400100478d401a4034ee400d21b99d8032c15ef50001808a4bab000020802e0832e7f0004ec800e0812a370036e8801c02bb9000200805083000670801e0cb51d9000004802404db0c000408003c7c0789c80242822c4003e0816b1d0003a0800a028aac00125a1d88000e05722c00180800bf50c27d480040800287038514807e21e4a8025807396804d0080046301362880480810a4b0001e8800a08621ef000054801e082dee900013880320800fa13627f4800a098bb0003c08000bf112968803c0dadc0006c0800469591708801e,
  0x2ff7ec0022080007f9cb01080080fc68000061ec43c00100861b770001448054021bac0110080085f01fc3480160e39a00060191be000c001bc600140080017b1f50e0802a0f868c0006080164f0037c080040801247022e7880060f3f540060058a4c001e080005907a610803009da70001e138ce4000610ae9800360415a4000c1d9784004e036cd800a80800b65154668802a062dfc00aa0800cc705f89080ca51f68400ec186dfc00de1b4aa800a00809241000918804e02c664002c09a10c001008006b905f3ac800204973002a008016f705bed082a64ea484004e08000b319c9b880044c4ac000e00825ad100110080109ee92000440805aa9002e48803a0800133020094800e08143e10000e8801008002879c9708806ea49b24001608008a531cb6080304275c0004816ad300006,
  0xba3b78000a0d37ac01ca9e317001740801591008ae8804808010f1090f988048164b88000a08007c39a1acc8042080230b00159080f208011d126a90483000944bc00580801c091d679c80185f0844003e08006d30034708046080027715e46c801e08032170098b880060571d400ae0802203009000804204d01c0002080091d0066e880880765d801040933c810000208036080285b00064c800a0808e630002a0804208002810b256c80380744f40096201640007c0280980054da7de0004e0998f400a81c053c0086080017b080025100cfb900a608001073ea48c80aa0f58b8006008144670000f881363a844400329d04d8001808005a755833880040800469204240805a080035f0193a480c0080d2b3000354806e0633b0002e0818f11000bf48018223f2c0044080043fa18904801048a1dc047008004cf04a55481bc081978300097c80cc08148d3000fbc815c,
  0x212e402940877da900003481da08b6b31000040800c0ec6a8000a1042bc0020063c94004e080033b005258801e019a14007803316c001608002a50ba8a080060826dc10008f4802a080008908001b712c00100120464640048080302901386c804e0800503061110804217f76c003c0805f1100165c806c3e32d40050c581d4006608f9403000010805e0a275c00840c29340048080063d0037a480240840f190000548060080033d030e04803608001c9080068300db1900180801bd70104e880260802af1008b9c804021585c0038080031d11024c803a31fb480048aeb6b8008408003b92fd7b082d808006f7d33880811202d624008049579400dc2caf5400481b03e4000608004cd2412d880c018ebf8004408010871c070080280ed3f000120943e3100000c805c07f6ac00a808065f300712c8004127944001a0817c6500012880100232680038,
  0x714bcc0094be7c1c0038080f5b10003bc80ae08030a9001cd8808202fdfc026a6a95f0000e080091d04744c81f2080160901cf10810c0b8c68000213db540042088e55f000110804c0806b93000408803839f698008a08003970127c4800aa8432000323887d4002803086400061a4a2000501004c000600800a8b0032008052510c6c00da45f7b8003402a240052e3dc43400026ca5200030080013945968080180800be9098650801c0801e89000ca88230080eec1000398809009c9ccd000008803a0801d4b0008c4805c7ddd6c0024080d8670003d48058081f139000c9c80fc0800337c8a03c800c0d2e94002a074490004208000d307d1cc80480801de1000ad48020080dac9007d54801e0801ce10029808018080006d08000c50811110054c43b38002408002950282a0802a08002a11314c480041bb2740042080006b080022304f3810026280a5c054c,
  0x800fad08f1c080268e2ca401fc08014211e8e748192080187100afc8805c080b165002ae0806c080259f000d48804631e2dc00ae0800565007c20800e01d77400668d3f38005203240c007e0802aeb000588805c0829b5b0000a080a8126050003c08003df03b848801007747800bc080093500ddc0800a20e0ec0038080055100f2748016c697b0003c0800679006108805c080314b00986080ee08045f5025b0c81e0080763d0034bc8096080015100d098806e0803ed70057bc8076080e243002d9084500801c4b0c6c30800c111d0800800821c2b0003b88066080d60f000c7c8006083cd2d000140808208005cf0863948048080147100c44480027d71b800ae0721e400246e5d240054082c8c9000304804208000ef0564f88036052f9c002a0802cb3006478803a08011c32d3f248042082819900006080300857bf90000c08042081e0890001d4801e08001df061c8080de080011b03b04c82700800d8109399c8014,
  0x13729400180817aeb00021480c608063c5000b1881086ca798006408001150337b080560811351000104800a0489900018084790900018080a82fac30002408028bd0041b8802c080016708002e700b69100d208008bd110114806a080d7d1006ee88048080489700c55880da080074b0021dc805476f45c00820809b590094f88026080a3e7008674800ab9a7f800681c319800782653e800760a596cd00000c8102080049d006d3880322e95dc0016080004708002930810790440083c9730004d8800a029ff40012080c80300027080380900200046b899d40008080025f010d6c83ea13471000a81effe0006a03669c000e0856deb0002b0809408008dd0a8d688032080148d097b94800a0800cf106f63080c8100001f08000b32e6a810022080317300249c80181be22c0002080051700c41880180403e800220800e71014ae4807a080066509d760819e08055270129748190080002b08003b31b3aa5006c2280cc0096,
  0x8007511ccd70802a0804d8103d4f48020155354004c05efec00a2080275f0009c08020080457f01490080100800be9095a60802a298dac0026377bc0001eb4196400540800853046bec80180807c8b002c0c806608001990524e08192080b7f500451c81e68842100130458910008c104ff8020408dc80b000070824008008dd006850802e36135c004e08000a3080014b027e890048080044f055668803c03d5900030080006b08adb0802c0803edb0060e8807008004810089288030080df99000e58815608041b70009fc800e080622701b250800c1e3fe800760804f870028ec80020801247012b3880180a0f5800120409dc00340802e03000a2c805a022f080024081205b000690811014dc7000161e21e400180f78fc018808043f900107c80540807c8100046c81020805053001c1880101ffc68009c080033d012d20804207290c0032174e18010c08000650a12e0842e,
  0x8015b500343080580802e790028808002036a9c003420616c00e608015d7020578804208008ad02bc7c80c0081428b000104804e0800e7d00131880a2081a6e700143c80640801f0d0144248018035bd40038080092b009e5c8064080009708001a502bfd50044036e240006024a6000245470b800487ff52800ba08001d3008974802a0801d5300140080180bc510001808003291bb6e08016cfe7fc000e762418006408004e10147f080140888f8002e080080f01e21c80cc033d8c00260841f570003c8823a08002870177d4803410ecfc001a7ba4a801ea0390e400f2051520002a08002b300923c80640278c400504c4d8c001c0800c25089c64806604002000cc0804ccd00d788834821d45800f6022d04000e0445d00006b10554003a0800d8101c0b0803ca44498002620a1ac0054689a8c0030bf6bc4003a,
  0x80314502f8788012a09e7c002808009f70219cc80020800abd0173908016096f6c0002062740003a08004bd44e50c8146131840005208005150124bc800e08018550b0b00803c08010b1010df8800622a3e40052028db800080800d3d0094e8803a7f7d0c00e0273cbc06d2b17370000406ac080030d933980032080793f000424806c035bb400dc0801f9701830c80020800eb76257f0801c08001610b2de8800605d954003c2d636c004e0803167001cc88006b73e04001403670c01620801b3b0023c080a20801ebb005b1c80600f080c0016080156701827080060801505007f5c8002080006d08002591d4201000402e818001a080d4e700058c800a199a1000140800b9b3f57c8805a0c641c0040080b4bf00554480a80805281019b3c80320819ab1000fe0804602601c00f6080023301fcc881da0a0a05500000c83960805789003228804a0306940042,
  0xcf1380024081f109000a508020d61470003c0804b77023428803a080047f0408e4800c39ad4c002a08002c5010db8807e080000b08005571c8cfd006c0800aab00768c803208002f51f3e40805e0b4d140048080b0470054cc801809845cb00000c8032222da000240804d41005f98801e099fbc00b80372240054097083300000c832a086a0eb000030836c05983801e0080025108002e30297790002d94d4c001208001c9244a90805a0c02cc001008000b301ed2c8050080683f0149b4800403d614001a080539f030100804030828000320808e150017bc8006123250006c0828c7f000ae8802402d0d0005408034910006f8801e08014bd006fec8012126448007208272c500011c80880802665027aec8018080dc61000aec83300b598c00502abd04013608e33170000788152d92a1c0034082afaf000a8c800e08254f50002b080180803455003d008118081154300351080ba0800fef12cd7481fa,
  0x4e43b0002a080bc45000e648042248088000ca1b3e00008080089b0397108022080002512afa4803c698784006c05778c006c0802ae30046148032080133734f1c08012673c7c003402fae4004808001b1082f2c8008080065b012d7c8022080008302c0708038507da00016080189d0aaf7c80780e882401140800233007284816e08000ad07d4c08026080029300dd5c803c1677ac016075d16401c8080043f0964ec80300819df90022bc8278050b5400fa0808cdd0082c8808c0803a15000cd0801e0801d41004f9c8018c56bf4000a76c6500036082ea510000e4800e02a4780066080049d007a2c800a0800407004ae88074157700002a048d9c002a01e878001c08016250846608014086738000a080036d00942c807e080289700f55880f2084c93d00006481b004885405dc1e68b400120806811000898801c08024fb00b250802a0245040072,
  0x8059ff000a4480266129b0000c0800a75002368801208018e50052cc80120505f0001c12ece8001a101dc400180800e3b3e9a44802a082b2710000a080400801afb000c6080120807e4100060c8030080374f0780b4804a0ad32ef000008804e08026b3005e6483fc4201fc00a808287b300067c80640825c130001a4800c0f9da4006204a380000c55f73800300a1d880396053aec00ac08010fd09d65c8048054144002a04abe0001e01b12c005005cc8c00dc0537540018080013d07caf480182e272c0008099c8c002208002650082f8803c08f0b5f000060804a1391840006080d559003dc08012263074001c8abf4c00120800d0f0048c0800e0814f570002a480c01682b400960805213004c4880460a890c100000c80440f731c060611dd78028801adb8001202fd8c005408007d30028ac80466d3f500030,
  0x807e470104848132718d90001008079cf00a35081fa3829e4044208040b1001ba8803e0800727084514805a080a729000fe880ac0802fb3000e70803c080029301edc8800e0801ec500092c8060b888e400720896d8002203ab840020082925500021480040800b470040d4800e9b2090000a08000ef013f44817a0801d3501a0b880d4038ce000580800fa1001ef0803008000c7080060d02f9710090080024b13869080f2069be403d85f386c004c08002a10056c48132080003d0c7560800cb54ec800140805a77002ce08024c6e57800d808016e512a7688006889fb4001e0801c2b0008208012082719f000074800a08000e3396fa88078092264d00004880140800185080028302c8f1001005565000b408008a57103e881020aa304700000c814c0807087001084867014007c00c60800199080057701e001001e0803379003624801e08002ef7085288002084c18100012480a60f30d80032080240500c7f4802a26f9800022,
  0x800fa1047614800c0a0154003a95fe08000c080007f034350804808002b3561fc0800c24436800123b9634001208011fb491e20800c677fe8004208019db083c64800e4a29480016b5c7340092479758000408046f9006870800808027b901ffc08070bc5ce0001208003d10f333c804207123800060800b93108ce480080806c590003dc801208011c3001298807008281c3000888815201fedc00fc425e1c020e36a3e000cc080026516129882be8111ac02d81a2984004603eb50002408004272647c8801a81b284009008013670ddd94800c0803e570019b480280800833001dc480140abff400be53b3f8002a080051b08005fb0055bd00c6083d4710003488026108ddc00180eb04c00120880b8001e0802ce9000d0c801608079070012008024126f18000208003d10043948016074268002a0446640012080094d0067b0806e,
  0x831ee50001388006080ace7001524803e6f5900003008b4e000cc09e8a4f000008801603e07c001e0800f310ad2e08044049828008e03273c000e08008dd0ba760804c0974a4f00001880360800f0d00150c8006c2c9100012164ab40062080024134127881a262469c010417a2cc033a08661f100004880720825579000d748284081d3db00021480820a44a800240841549000270803c0ab0780002080130716662480369c97b8004214e54c001c0814c4500339c800208012b302889880700800d1f001ed8805a08024bb01070480242c9e5c000e08010e7002c3080060806a370017e4802e568ae800240801d5d0032a0801e080a7fb004254804408065110236848036030590002e0903ae1000024800c0804c4b040e0c800c08000e9080018509bbd5008c080346d0039d4801208000fb010018820a091ac3b000044815008001cd0519bc86be052278007e0810061002f94802c08022f7018a648018,
  0x88353c000608016e503ce1080840801709016518801a0ab9a4003402090400540ff5f40024080577d0070448014090f7400180ac6cc001c0804327007ee48042139758003601b75c003e0803f670005c08130080095f55fb6080321046b402f808602c900005483901fcdf40032080b33f0012e8801e080058f7c775c803a08001158fe548802008005cf0df6d8800c08004eb0e54808028080009501d9d08048080279b08262080240800ceb061e18806892f258003a08385c0098024154003a021330007a12ef2c0030b0f224004e0819021001180800a0cfc9c00120d8d9800540802cdb049fe080560dc51c001e080020b00aaa88078080082701d578801e019edc005e2768d001100fac7006a008002818164b080084e38e0002a03ea9400f40802e9d085cbc8006080108703f4f8801e3388bc00020e71180028,
  0x80023908acc48036080772d00023880100810fa3001278801a3b7ca400580805fbd009504808c081cb23001b8c800a0800059080052902b0c9002a08029e90022a4801a080041b05aeb08018044680005808005990595508006080017b1470b480e608002c50e53b8803616546c02f82363dc030008a8eed0000b481200801fbb00114c803814a56c0004080043f072e04805c080218500ed94816c22c59c003008002650289bc80064fe528006e08afec000c207e0c002a5e75a0006653a28400a86783d4002a0813333001e1080360805a1300bf848036142b58002a080121f0013fc801e08e9387000038807e03c1f4000a038a180062083daa700043480040223a4001a080683b004688800608142870016c480461c9f2000080800ae7085df0822e08922403660900e250000288040080403f00310880060800e5700d32c800214eac8003a12a9bc013408021350225ac8010,
  0x80167500d6c88018080098f06d908805c08016bd08a170801c0d33f8000849c0780070081306d000408806008089cf0051a8802a0806b0f00038480fe01c7f8020e080df0100722481f808001f7130a648038c91e2c003c97d9d4007008072ef004d7c801a086f929000070838e02fcdc000695f56800140800e713b6300807808024c50308f0818c08004ff03edc8803469c750005a0808cab00b10c803201de28000a0f83940050a8760c008a08000a302aa30803a080038b00572480069f94b0001a041a6401d805451c033e08006d90b16d0803c23ca9800522d7e0c0006080085f3757f880660806a69012b9480200801a8700f454801007c7040036094a2c50000308038080343700082080b4240fb800f0080014b6194c8811208958c0132080d9a9005190814411542800623aaf44000c47fc74005a0e8568004004cf380032,
  0x8015411ebfc4800208020770008208082087c6c00440daa940084080071300625c8598084d75500018c805c08edbc009608010210993f881260a4f8c0010080033501beac802c0800cfb00214c80ca08001b700d3e08066064584001205217000141d6a2800660805e9f00b30c801016d07c002a08003553558188020187e9800e408000ef8ab2408034085a8cb000138800c0800167015840801808014710e1570802c08117ad0048c8801c080002508002cf0bec8100200d9340004c0805e31002e38804854af3800b4a7b890015608027e3001e2480600435cc0344080380b0004ac82620802fc3005fe881b2402d8400043d6ca4005c683adc0006026f48006c0802f7d009a30800a080106907635c800e08037f3003c4080280800af30657908002be28ec000a083d34f0004c880aa0da20c0042023780004e0801885000b8480160b04780086c479cc009a,
  0x6b3dfc002c095134001c0806571000bdc8006080037715e2e080140804e9503a918804208001b10117f4804e0a69880042080bfad000374800408008dd00336c8014810544004608024850051788012080010f06219c804a08000e3019ba0801c080527300247880240ea1e0002a128a54002a2800003a41ea8c030080007104cd8880960816c6700297c800827e56400c429e1c400307b6ffc003c7ede6c004e08004090a82a0808c1ccf28000402c7c002ee01f13404d40802ab901280480aa046438004e08027ef06b2f48040080010f0273cc804e0800b8906a3b0805a80f82c000c0801cf30013a480560699080090020e78005a08032e9002264802a0800db70010f08018080c29f0003a0802808001cd0097508020080143301fdb08018087bbb9000020803008067850004c0801c0800f5b51f88880120806a2b001524805c05788c0012034b3800ea0210640088,
  0x812e2700056080880def30000e1b63ac001e7e1a78008208009e32f519480800ca8fe5000004804622e3a8005c8d3710003008107e70001f0809402bae800440817e15000a6080641cef1800d2080033d0dd6c485a60823c57000d68807e0803ec9010dc4800e0801aad008d10800638aacc00d603007800500800137096748800401ad3000060813b0b000f24801a43c3d0001e0c7dbc00a80213bc000408001eb058ac4803208004250061e8801005fcb8000e04de3400160800097034410801e080074540beac8060053c64002a08000e362ee00800c081ab4b000198802c08001070800209027d71001008001b703b730802c8372a80036086aba100003480ba0219b80060281bb8072c1fdce0018608021dd0316b4804004839c006871b57c00160800a391aecf880300b7918000c63d9e0002a7a744400660800943092a008042,
  0x1a65e000123ce22c004808017b3004554801a080002b080006105bd99002e0801c3d000ad480800c5045500000481ce04a5c0042c0c9f380006137354002e03eb80001a0828e0d000c948028080025706c5ac8002080f341000188800a08008e9004bfc802aabd4d0000e29405c000a08003f53028e080180800ad917edd08024aa85d800180801349074cb8805a6092c4004e08759fb000168805a080170900102c80120893fa1000090805c080f679000488805e085879900009c80180a8038500000c800c2b857c00f008041ab00137480f8080b04b000fbc802261bb4005c00812f13002d4080580590d0000808012b509ad8080be0800e8701da9c801eba9528002a0815edb0000fc800c08001cf624b648012080013d0134588008ad2b680016080307900654c802a4dac7800420800287060b1c80e401cfec00fe0830df10003a080280378f0005609a4cc000a02c1900038,
  0xa1c5b4051c8f6b0c000a7825c800302fbf9800540803991007d4080440e4698000a03522c0006089ae9700004880c20804c99002a04801c08003f500b70c805c0800ed10314e4801001c13400181002b4001ebe8eb800328c50f40046025d88001208001a308001e700ee5d00261149e80054080363702ad308016082709b0000fc801203c54000a208038d50009b4806801a51c001008004fd18dbcc800e17ee70005e0c56640024080170f0234fc803e08007bb00e83080945a7d880020080619d001928801c0806cfd00b3d0806008002d70b6eb08008080010f08002a1086f01006c08004e1008db8825c080826100051081c80800da30f41a0800808003350167f0807c080cb530012788006080138b016f74804a085a2ff000038800c08067bd008c6080cc0ae450d00000880fc6b2c9002a6080e48f00028c802808701f900018c8020051734005454ca3c003a08c7ff3000018803c,
  0x9f4344006e0801f0f009548801807abb8004ca1fd9000320725bc001c08005cf1fba14802a15ec40000e05a7cc000c0910e7500001480043c17640036080079d01ee288042095db6700000c800e08007550800823002499001695dc24005c15c78400061feec8000c99c5f0002a080169f01a54c803a080060700bfb8800c08080ab000ab0803808012bf0150a0807e08015b504294c8270327374014408f42c500005c83c608000b307009080f60800be90318c4803c080031d080035b013695014a035428001c080a279000180802a0808ba9007f1480301378d400420343980032080030106f9c4803408136f100029480180800f5b0012248024080001f50baf4c06cb7858c00060800e591201e080120207840014080ad5d0005a4801e31fa08001e080534700061480603816a4000408021410066fc808a080008908000b312b881000c080565d00b5c8801e51faec00c0080fc650002ac808c,
  0x807525010c2880061bd2bc000a17ec38000208001a3314114802e09c1011000018805c082eea10000508046303dec000e0815f290001a8804e095bf400066fb560001608000470e05ec806e89faf8006c08007cd095300804c08024a1001c0880ce08f191b000014804008006490a3254803c0800c5f4a0244808008358fd000094801211701000be080015d00f47480260829c450002c882500802c5900ade8804a0801fd300155c813e0800883018c2881560800ae71c847c80360d852000109aa400006008010bb006cc08102080009d4aba348084060d7400aa0806cf500082080645e42c8002a01f10400148247ec001c022d1c007808000e9048a448032080018501a630801808008cb1ee320805408007d307860880480804f6300e8a88036662c240004b88144003838db8400280800c5b5eba44804e0217f8015008004e11baf988750058f980144080217d002190801e,
  0x8004074cc8a8806608118cf003264800c46f02c007e0800ef91931e8804209ebe5100000c802c03b8fc0022034db8000808001b707631880ae080158f00110c805a0805435000d78812610001df008ce4c0060809f2300bb908432080018d080044900a0ad00fc40793c02fa0813dbf0001a0803c0800e590019e880b216b78c004e350148000c077010003c08004d50061f88036d7a1740012080457701f2d8801e08006df01113c80062e27800048080026b76c41080180a944000c80e4ad000580805f1100fa80805608014e7218e4c803c045d04001808033730006ec8024064904000a084a323000030802a04e1740002081d8610000888010333dc802943f0c90062408133cd00016880120800cb3013c448014060404000c05de44003609e0e93000008801e08234e30000c4801208010b1006998817208014d50065ac80420801183001470800e08107290002cc800cd5b734005a,
  0x8008270be17c803c08030d700e7cc8008476c0c00060803871001f70804c2f32f8009e07615c00220825d890001c88032080da710008ec801c23ac6c002608001c9024c10801008038e1007d10804208001a3572d6c800244244800460b919c004e7f29c0003002c8e00032080089f003a04801808025b10018ac801608004ff175e6080baa02abc00026e3e18005a52b52c005a080d4950002c0813208008834da5cc82b6092fa6300003085d203482c0094913fd4000267b5e00058080002b0ba450804468bfe80006080305b003a3c802810a5140024079af4000c080661d009954803e0881b3500017080241f2778001c08056ad000390803c080243d0b7378802a080417b002904803608004eb005238805606d7a400340853555000144801208018e50227408012080003b0dc2cc80d4051be40112ac18b0000e0806a8d01db04802a0800cf1035de0801c,
  0x4f24c001008012d1002c7c80360801297014bb08078080040f01fbc0826a080025f2858ac83860228e0002a08028c10b708c800608009a352648080ae080e9e700112480100801d89051c84803208011630021208046080037702e37480ae1ca328000e0800455012694804c1cff8c00680bd4e400040197dc002a0807781000498822e242364003e029300002208004c10197ac8050080a76f009a0c802208006170c97c8800856943800c015086800fa32441402940800e2f010d94804e0298b0000808dab910000808042080019100fe14802208d1cb9000018805ca59100003462023800d43108700012085309f00037c8052b28dc8002c092a51d000010800a0809221008c94803616ed500050080100f0adb9081fe0812c130028348052078e7000cc0c59e800146444b00010080071f01a5b080562000007ce38e4805a04c310039a08016d3000d44833c,
  0x8000ad08000c72e926d006c01e0e4018c1625ac0054d1c5ec04560816a9f0024d8819e3d44e4017c123184000a9837f0004e08000df080035f06426d00020804739020ef0800c813fb8000a08021950010148038091a3c001e08000fb00fc588018080204d0187a8807208799f7000134803408000612cc1e48008080dd6f0007ac800649c700002428a1b8001e77d6d400dc03db6c002c080dff300023c802431831400be05764800a2080002f2ee714813e085d75100016880ae082d59300008484500f4adc020a0800b6f005028803608008bd2d94a48080307de4000608004a986c320802a16b8a4001e0cd91000228846c400240801bbf00828c80086fe90c005abb7f8000540a295800780bc3a8006a08010210aee94803eb8dff8001608003b303c84c825a080365900050880b808003a9095b98803208042f1000824803c08013bb000d3c8018,
  0x1078bc01dc080d18100127c804c087d1a300002480082a4ab4002a0731380042142814002a080004708000ad0454410034080112d006c788062100001d2914e4800a08000fb61f3808026080201b0351ec80e4079f6400100c68ac001e08007c30090908006034a1c004409208c00162742f0001808003a93583e080c808673f30000b0818608001c96f29748018080062313e17c865a08118b50000e0803608020a100d924801008107650000fc80260abef800a2089f8f900002c801c0e1594005a0905193000018800608003f15789dc8042423d980054250fe0003c0806e75002988804208005cf01fac480920b9140000a080c137009894801408013ff06520c8082109500001e01cc8c001e08072950016f88090080e17f003ca8801454be40000496fc78003e0801ab10f786480040804bdd00036c811c080624b004f84801008000ef59df5480180802cb30019a48020081966f0003348028,
  0x75d4a001143757c8000607f1ac005c083bc0b000214825e082d81d0000888214080022d018150800c08037c90120788002080087101450480284b38c4001a0199100070080015b0529b0811002821004568d4394000a100006d06777080384000002d4c0d8c06ca23e78001e01ff940040080fc970018cc803e08009ef036c70800a081a9c900044480060a389000a2080009508002f9040be500120fd18800300801381000d6880780800a6f0200b880d4080023b059dd0805e01de8c003c08051b90033fc80420802a8b04e7c8801208008e9002ed480360800c111c3c68802408004815129a0803e0800dab00a744812c080074b1d8864809a0802e79005e9880120800e3b00b6c4803808001df1bce3c802a08013270598d0805808003e5003cc08050089de0007c080051101555880240800b57001920809008023c911b8c0804e0800fb30152ac8336031428001e0db39c020408011050199d4804a08001510401e0800a,
  0x8023ad08e72c800a0339d8009c14a4200026080421f000a1c800a84a5c00012082fd5b000294808046a27c006008008e9002e1c8030080908b0068fc803a042b580078085286b000078803c080045d0c48608012180000bda32ec85462e2e10008caea028008e482484006e08008e11a4e60808a08002e3025cb4802a0801c45005fc8802a08001eb02ba44804c0a1c4c003c08002d70abb34800c2507c4001402600c009097f15c00a8097a0c001e0801091006038801609c17400560800241007df0801602eb84003803c02c001611cda800441d1700002408006c502a51882ecb7966001aa08012bf00b4fc802c3ad594004c2a818400680801d231c569480160c7860003c08c094d000048803601f50c002a07168800200807897016868801e09869c003c92e414003008023ef000b2c800a0800ed1004b008030,
  0x97214700000c80480800b57019e9c805a080281f00ce408594080033d007548801e4f25c400361bb2b0003c033cd80042047ab400921f85500010049890000e080d40500037c8006080017b080042500d2c9001e080385f00da5c80300bd2f35000004801816054c006007e06400400af2fc004e080009708000e30268e1009617c6f4008c08076b70001f4805808000f134f71c803804fa54002e2d5be000145c5418003c080d83700118080540a826800a032d828006e04d3e401d4080c2030002ec81fe080abaf00afd885b208001cf03c62c801e0804d6b005578800488b2700012227844003008004c103d11c802021c1840010080016700d31480902e8d8c003c09f41ad00000c803c08018e504032c80380739ac0010082310d00075c80060800f4d3c88e08050026d400052081a8ff00134480660325b0004e080109d16331480a819c74c00bc,
  0x746dc00ce15e59000220802acd04029c802428284c022a080457d000610818c042a8800c616298c01aa06a2080042cfaff400284e174c000608286b7000168800c08056ff0013e080327744340088048dec003c080a0b500d80c80845185ec001e080051734edb0803e080159b122f6c8016040ea80104042580007c0801e49004ea8804808006f10215e8828a080045d07c2a483f0087248d00005c8126045208002808006d3bcf7d8804eaa53d400021fbc08002408002cf0e9380811e26562c000804418c008208003f517e7708006080546b0023f4801a1c03f0001e039adc001c02067c006c0801ad7007404800e080c07f000b78803a080094900285c805a961f20007a12646c00100800dd5032064801e08004eb00af508036080326f0082d4801e081423700268880b0c1626800ae131cfc004e086eaa90000708286,
  0xae498002a0800a5718ecc4801e08212cf001098800caeef40024806dcd00234080022d3b47a885520800f7f00962c801e0b5aa2d000008807c10f470001e150f0c0018080017f00d65c8044081d059000154803a024a380006093d29d0000248018080077300414c800e80f710004c08004cd080051b002ec900069f65ac005608002092957208018080443b00989080060804787038dec80340837ad10005c4801208118c70036d880a2aceaec002a080016102a90080140801fff030d88800431e0f000180801697004fe0801a41ce0c0004082f5630005f4806c021534001208028490027788072080701f003dbc80140806b23000b8c802e0811d25003000809c0800af303e208800808006fb6826e8801e0820ec3000b44800a0808d5f0032e8803c7ec630001e079164004208288c10008d0800c08d20ef00007880c00804735002208802a080006d080008b094c4500d8035304002a0820b970000c0808035b240003a,
  0x2187c0054bea4fc0114bda344005a128b8001f808002e7006030837a0800265009304801008000c50a0e9c8012080536302dd68801a080008903cea4806c0802e37000d1c8034098fc4000608007f7004a8880140800301043fd0806c846c58000604ecbc001201eb48010008624550000a88056081428100011c801208737bd0000f880120814111000424800a08001394c9320805c0808ef700042880121e3ee402be080ce2100053885462fdff40030082e61f000154801c08040eb02aa5c800c8fef44004e082db050005d0804808007bb115260808408000bf08000c1125d7900600801a17006348800e1a70f4002404afa4001e01c3580060132808001c08207e9000180804e0801951098634802608123370006c8800434e1b000bc080100f00ab6880220822f9f0002048012081058f0002108026080095900c5e4801c0805189008fdc80420804a5d005bc8800e448db40046be1a00000c,
  0x1ce8ac00560805aef017cf0801e043ea4000a0b568000261d1c34000a0a07a0009606edb40048845f1c0072080007f04098080da08021dd000cc480100800f4739aefc801e15a410006e57ebfc00660800ceb119c488046080d32100030c8012049ed8006e08004b100e7dc80840809395000b2c802a11852000dc24c79800fc07155000380800b5d0161c0800c5aeb58008808071ad00fa08803c04086000380808f2d0015d08046d0ea74004408280010001fc8396080c2d5001e508340080788500e6d0802608018e5000f8c801e080134517d60880040c8d6000080800e3b002cf0800608002d707ebcc800a080041902b650802c0245c8006a087804007a089d42d000050806c031148009c0803cc701930081da083b30f00065c8010040b0c0006080003b077e2080183593d0001808143950000c0801808005bf17187080b408001c1080071300d2190012,
  0x807027003c108078064ac00010628c20010408013070101f8805808079cd0039d880560274b400069032b000167cc314000608018070269e8800205d9bc00160fe2c800060803c5b033c9c80141a833c004c0801345011a3c804208005f301b468803e086be5100011c804c0805d0b01ec3c80b063148c01180800139d424948428080109d2afa048018080073719426c80ac01bd2c00122d9e28003e083fea7000164832e08010f102268080180800db7027750806e080348b02d2b480100801aa711bf8c801e01dc88001a08001614b0af4800a0800c830212d080260800d8b7ed87c803008d6bc001208002c518dc008034080285b01dcb8800e3a74dc00a608004d5008430803c0ec0b8008c183760004808000710800517045fd1021409868800900800223051df88020082ef3d00020880122355340072080a5e3000f808372080004f0eabfc815a077178003007bd980006,
  0x80132d0327a881da08021490e079c82401d10b4003e06eff8004e0817cc00160d11900042080273500066c803c08005275249f480f20817fd1001090800a080032b0243248050087f1400cc08001e708c95c802201f9e001aa080116901995c806e080694301109080b40814c1d0001d880120f3c2c003c1540fc0012521f48004e0603a4005a0810e8b0000f88160040a8801040862b9d00005080780bb94001ae080440901359c80203e629c015408045f5000da480420801069001ed8800e080685d00119c802a086343700003880b242195c002a087cb610000908050412b10008803cd20002a0809d2700c80480260800b890271008022080835700068480380800b29136ec4808408003ad02167c80c409874bd00000c81b20804453017c488076080f40d003f848302269dc80072080069d003b5c809c4a077c01ae080010d04f4708048087120000809ddf00090,
  0xd008001dc2e4048006013071800460802881001734806e033fe0003c268ce8000a081f66d00119480480800955005cac802a08006ad0cefd080060983640018080003b08fc7cc09c0802ddf0071ac80d20897efb000078820a080900d0099cc8008179b84004601c81800020b6f9c0042080468b0012a08006087528700002c80287b1d0400601800017475284800c02d534003208001510e31c881200856605000118801e0385f400521c8df80128120aa80054277c10001c678b5800900803a130005b880a408312b90001f0863008097b10010d0801e2441b4000603899800601e30f8007e2acd940034057a2c0008080007164dcb48018080136900442c8004080058f01c5cc80484e357c000c087bdc0012080f931003930800c290e3800f60825d6500006c80420801b3b005448805a0805345004df4801408045ad00121480e2,
  0x32da20014c0e168800a0dc1c28018609529c900000c8264834a2c01a40800eef00fcfc801e080097711c550802c18c448003694b8cc00660800373bc7b608060228da000846ed3e800420802467010b7c804208c830004604f3d400620802d610011c08082080142f005a54800c080064190bc048026682c7800285e1bf800b43e15a00296080266f00112c8018044e7c002e0800d0160ad28801a08013ed0612ec80f008001b700e86c81423d4d90003cc608280062080102b011a94801c08080ff00da64803e08025190218e080300800029080020b099281000a01c5e4023008071630035a481aa0806cfd008578806408001d30123f0801a08174070003ac80be080005391f140801430b588001c0509a000380800b3f01b010800a0800a6700d2548038080006b033194800406f2640006081eeff000168811c020de0005e6d8f3c01580800aa90d07bc815a,
  0x511b08010c08000650db180814008006ad05c9008030ceafe000c608004a3b88e6c803c22e15400fc0568c400d202b7000028047c7000542ccaa800369bb8b4001e130aa0003c08026050036a8802a01dfc4004ea04fb80032084ecdd000034802a191a40021c08001bb32741880220808dd900ed84806e0801a21000e9880400800b1b00bc88800e07244c00280804c7f006b7c805a0e3808018c0967b0020a5015f40020080a64b003544800c08e27c004c08002a5138bac803608004cd00e6408024080521b038478820c0800761009860809458a29800300800a490198488020081e4c1000158804e450ca4005a140b1800d608006d900669c80320ef33800540806f650002b080ae03248c020848ac2c000208009e3003fe0802e3fd554002c071c4400580811c770000cc803208091f900b7588016085428f0002048006,
  0xac3e7c02f88b06d400f23c293800040a0b30001a08002570106b4803a08191110000a8801aab38540028080d42f0002dc802c0800709172a84804808004a9046f348046980f700012cec7cc008c84d6dc00be2e4f88002008004070a4ba880280803c110015a8802c28c3900018234e00003c0674d80060062428002e080786d00153c80780800eb7002994802c1b1874072a55125001be0802a2f014bdc8006080006b02a5c88036452ffc001608000f1020c108066080013708001c9074d5500060802c090017b8804a08022090019cc802e080010d00d698809808013bb02b7c8801240f2c4001808006d9650ee4801633085800da0e34d4002808010250057248012038a9000020482b400420800f670015388034080059f008ca0800e019afc0004080283100266480d809701400a4080ab110005fc81d8081d2030003fc82420801a3501ff10809c,
  0x3d0840088a406340054037ca40024081834d0007a480308ff634000c080055113ec0c80060832bb70001e0800e081badb0001ac80060800133025378803a79d88c009c08031c301551c801e080010d04b9f080c22dccbc00240440bc00940db9cc004e080001708000890af501026c08002930bfc488624078f200012080028300f064803a0223c8005408012c100e220800801bdf00034201f18008c425e30006a068004000608002c50e7d50801e3af68c001a45cf4000be085d6c70000b4803e026ed8002e148554000e02665000300800f531bb390804608050a100030c803e08006bb006cf8800a080074b13deec804208003290954f0803295fe3c002a08026ef0051b880220938ea10000248012080003b0aa8b0803e27541c0004080065501f8cc802c08116ab004b1c8016080327b0836b8800e0824e6500011c80a2080002508000352bf139010c082494f00075081b2,
  0x803aa904e02c828e0800b570397a08048081929b0017b08010cb7e10000c093d08001202b4940014044b4c001e8c43d0000a080a2b3000b0480ea080183b01eee88078080016f029b688036080094301dc4c804a0f10a804c602c96400260864bcb0002608010080008b176a0080140fca28003408000e502733080a40800a97001d4880040476a000061b8904001a2d1220001c08003714fc188805a08006d90024e4815ea1ae4801c20a39cc001601c278002c0a0cf000640800f4f01ae38806e080577d000e8c80c42eca340020080010f0b05348046080121f016f9880243d2ff0003c08bff15000018803655f074008c080069d00289480d2080089b005b70804608014b705295c807a082068d00115082e230c484008408066c500ef54805a0585d0013e080016f0800259013685000a08500bf00024080200800a850161808076115854000608138230021a88032,
  0x308390004c080160f009ac881aa09a6a400f60800a8b0027d8800e0c08be100000480120832599000188802e7a75ac000201b058004e080321700595c807e198e600012080a475008a04806c031a9c003c0801475023a8c805a16c2b800e89724c802d8160be8032e0803a87001b84800608000e30d5cf0800208015bb003d94804608012b500a2c0804208017a523012480020800095d4c4e88012177db400180821b5f0013ac8064084f66f00005480120800c25165af8804e17a6b40002508c78003008006a10b4928802a0800be1032dd480360801c4f000958801e7bd66400ea080044f00657880100802681002b68806c3edf30003e48770c021008016d30019c483d0081dfed00023480362434c8005a080134900d9ec80120800e1d0015908008080016706476080460a449c006608000b3048a08802c025bb000241c03b8000a0285b40134080105101a9748078,
  0x1390e4004e01b26002a6081539100069482643092ec0094c3458400180803745000b34803c0807895000d74800c02a7d4003013542c004e03e5f800020800ec01e601e748005408016331a387080940cf648000c0800925080fd0801a65315c001e081048d004180801608006410174e48018080222106656480120cfc00001e082965f000084803cc4875c0026080035908930080d0082e82b00006080720b9bec00e406633c001e08009551ee8f880140836eb70005f080a00800d8d030570804408047a5000428802830bec800327490bc002407ec94014806932400740812cd90003448042080048101f690810e50593c0024191d74023e0800a49212310851c02188800121ce24c000208003f5097730801e09061db00003480107728540024080008b08001b1134fdd001202f8f800420801183002e44802c06b074001e,
  0x40ebac003c08000670256a4806eb9480000065a4f8400300876d7d000034801e08000f1746c78815608dbacf00004c805e06c99000f612c18c02880800377022adc806608000a3019a8880260801f0d15fcc48084634fb400240800425006874802a083a0b5000188804608021590008dc800602aba0005002bd00000c927f98003a0e0dcc00200800aab0f503c80761ee3e8003e0803c1100eaec800c081a17700011c8222129c5003d08224b00012080009501b90c80660739200090035c4000745d0da800180295d8001645a344003e0289000084080284900299880289265c8002c13249000660d91d400460224e8020c8ea060009a2e9f44000e02f410001c0ef8f8000caf1ac000140800d3d00bed8803a08004434f08e4800c01bf0c00f20801cb5007e28813c0800aed2f4bd0807a,
  0x89bf30006a08027770328bc80927b74f801d201bfe4003e1a0c1805a602271400f608154b7000b0080060602fc005a080006b13f4c080280808ec70013b080680f87e0001c0821623000978803c14c37000061108ec00480800557439cd480300800c5f00402c803c0800dff00f714800608003f501ad9080060800a21002e2c808608000a72ea9a8807808bc480022749f340068ae87dc003004216c0052080080f001d70801208001af05e1dc80a4080510b001e94800a27ea30004e080830b00195c802a019f200006080175d054bdc80021a84b00010080013904b75080420800b9b00479481aa0df36801580800d0300213881480478f801ac0800745028dc080ca0803ab700096c8264080011900cbc480140813b2900037480300800eed0033748006273230000a08002cf3dc74c800e0de860006008013372f10e0801008000a724474080140649480022,
  0x80023b148be48062023bb800ee08009a9020a24808c08003a10d711483d84b8cfc027401a4b4000868b00400460800049156f0080240800593003f78801408004a3004570800606980c001e08004bd026f988004414b40002c0802ce100c60880542a334000a00cba000062080115f009f7480223d5a98003008007613757688074081f2a90001d08118080a8d70004808132085b54003045ae3c002416efe400360801d1b000a98804e0800841bfae64801808086a50002dc844c080006d04846c800408012b3001134803e0803d430047e080780dbdd0001c04bee8003208003c703deac807ed62698006a68d15c00308507ac004a208d30003a08002e300bd248008429194003c0802b990027d480361ebf48010003cf18005012d34800b42fd5600004049398001208058c100111c80900221f4003007d3940032,
  0x147d6c000c01fd9c00763c7c68002c1ceb5000fc07c4f8031c041be0008c081520b000de8814208068870192b4808c080094304671480d008011a5040e84805008004d50388c4801e08000972151b0807808006cd0156808018033a10001c08001010c544880120800e350c92ac800e2a2438001c08004cd048360802a6b5d7c004ebb5ff00044081ade30002f880b808002ab35ce0880420618b4000e349e980046080228500cc0c821c08007cd018e1c81bc08022390dda0c8536511d9000280805789004da0802a081b865000c9c8044c4f51c0030032bf4005208000ef012e408002080862f002dc4800a080e8510004c8801ac4f43c000c0801543241fb48006080020b027110807c080eb31001f98804808008e1154ab8800603d89c00fe3ab7c00004084ed210000d8800e080543b012b14803a080008b056ec8801e06e1cc0008097a4400a6b240100012,
  0x800c776e553c817a08000bf1173f080b008008f9075310802208008e9038afc80507a2294010008003a9005acc802c081af690007ac80780d37cc0090080229f0008748030081a1c50012d4800408013f30064748086080177b2269f0801821a1e0006c02bd68002208089ff000f9c807206246000f008048e500a5c080a428a518001cbc8a40004402f408000402e2f000480827e99000060803c0808909002b38823a0808e25000cfc845c1532f401a44028c4004808000a708001070503f50038020c3c0054080644f000b0c80480800a130569d4801208002f51d3168802a080195103753480420800ffb3b498080a2087e56900005c8012080016f08004b10154290054080413b016570807c085cfab000048810e080052701b0b4800c671574000c08046e500af748048080107b002eec8026080156b00e81080060803367028984801e077c38000a0808bdb0014ac801808016550c4944800805ec0400520cd1700272,
  0x800d1311ac0c81ce0800b890036c0800e048284007c080259300135c802608000f108002bd01b3a1000a0803acd010914803008006790f76a4800e0a1c9eb00001080480ad24000280802beb0005708056080023306cdcc801c0845ff70002f480140800665017b7c802e0808ce9009348800e080685700525480340267b4002a0800d55013e30805c080116300a6e880365ecc7c00840800cc7002954806401aa540590080176300aaa4814e0b1d80000c080001f072b28801408085d500a3c08018026410007608042970003cc8092080061101c10081540a0e48004808026b30439688018080013d0108788038055ca8007615e3c400de0800593011580801455d4080048281858000628d08c00180808285008b3c806c90ad4400e83e0c94002608005d198d028807c080095f0019e08044020b18004c0e5c800138080b381005370808c4f8b980120084e925000188800408000b308001750369f102a6,
  0x7cffc0004093ea3100000c80020800ffd03f9b88072434984007e957818009a0801c1300ea0c811401bccc002c593ac4007e08391ff0005488046080aced00081c805608004ff047590800c773db800162d327c0030080022306f5ac80080800eb900242c80460806791001ef0801484762800a003d6f8000208012af0017a4803a080004709411080f0084abdb0000f080d208058ff01b594844408001cf00f2dc804408038c501a48c819c82809c00e6032738001e08000c10d3b048030080059f1c58a4800461881c005608a20f5000028809a264e94001a0800cfb00442080189e5490001c0805e75001938801402eff000280818985000240801211f9f40044021e2400540bc3247000004801040a994018c080c3a700213c813443225c00340807ca300039c80ec081683b000104804ed0ddd0000a0800a85001a64804ad025d801ba3fa65c033c,
  0x801d41003f60807a0801b2302c81c803a2de8c8000204c9dc0054084510900007c801807a5cc00045580cc00980806e81000524800608004c7055ac8801219cf6400820801fbb000930807201a604005c0a8e2c00124929d000880800c950064e083981d1ef0001608000f1012c3c81b20800f290198a0801808082f9008050804612decc002a0842100018080150b000ea0806c080006b08000b5030eb900ba06080400c2082ad490002f0807808015f70012e080fc08017c90015f880100ab3d8003e0692a40006080392500160080280833aff00033081920800dd3014b2c81761464200072021e5c0018080472f0364c480521c7ad80068aa3e48002a50a10400460817e57000438801808034e1003288801808003df04b468807ac780bc03ae081cf4b00017880640a374000300800d6901bc60802c08018d900701880400800f4d0a0158815601dc0400bc,
  0x801efd157bc4805e1540800054086132700022880060800e210021e480060800d1300294080b66f635c00760277680062812a1c000c0801e0b001acc80300ae9dc004008005270064bc80840806fcb009c0c81f801b83402180800d2d00756482da1c61d00198a6b7e0001408128a5000308801c0800397adebc0801408011ef001f18801e07a65c005a080dac90005c8803c0800a811a7070801e4d419400522a0570001241427c00a416b40c003c080035b06c15480300802f8106fd84804e0ffcd0000c197d080010a5109800480850215000078800c080042703e6d080d808be27f0000608038081185100017080be080009708005d102c5bd0312176d30019e0cbed401f208002512cbdd08002a1972c00060800bfb01d1a0803608032350009a4805a0800035080010f14530100580807e6700d05080200500b000240801feb027998805e08007ed003f5481980370ec007e,
  0xb14e0002a080118d00237c80080a9d440034337b84006008011ef037a348020034c4c0018a59a8400820845b5d00006080e00809947002320801804463000ac080031313db08835c02e120001015cfc00032080047fcdf21c803c11838400ae08009255c54d8807e080065b0f457482a01189e401ce03d930000a08da2d9000024801e08002c50fdce08038b37c70001203c04c00160801ae30010e080720807fcf003abc80121699f80024051d50000ca60518002a33524400140807b19002d4c80163879900006080036d01bd148012080139101c320804a71a9040636031a20002a08008bd00bd7c8040080ab0d000cb4802438f334001808017950dcb248054080116f113acc803c08000b308002dd0290650026216308013e080285d00372480caac5198000c080125f147c00800c080026900607880060801675000c6c800eb1d5400042,
  0x8004935b1ee080120801f9d000a44800e0805ba300af60805208cb3c3000054804208000f10117d880120800dc7215f64800e080930b006d288012206ffc003615e8a8007206e06c000c0343b4009a08046d5000df880b4080019145ab9082c60cb5549000004802208004bd296ac0854208b35070000348018057a4c00340800c6d78db24801208052970126008006334f5c0086035248000c084cdcb0003708072081d7a10014e4802e08037c9015f90800c080004705dee8c09c08a03130000c0804808014bd30f570802608061790017ec806a2edc100030050c1000380819bfb000440800c08000717db798801e080d4b1001d74801c08995dd00002480600801e8f039f9c80560b1d78000a080024b1d174480c866fc74013e3fe90801f8081c6310016e8812408020ff019710833c1505580038089721300006880ca0b4d5c008a048960002c6ac3d80024102440000c080050b0e7ba88064,
  0x53c7c0014080b33f005cb48048080011508001910ad41d000c0dc844002e1b2898000c0800095080013903be21002c08018d70062c88004080001f11ca0080060805713001434817a0800fef01fb008066080ad65006c2480540801475002bec801a5b66280022acd4fc000c27db840030082967700011480ea08022850ed6188044080003b8c03c08028081d06b0000f0800c09eda800562d3704001e0a6b2290000108036492734001c1487dc002641fc0000040800167048ac880a21db044000603d8d80002080e4eb005fd48034c6cbdc0030073d1c00a27adc18001408001612517b081ea080082910032c80368f01f00236070c04008208006650473408072080d5670012cc8182033b6801300ed13801e2113bf4009401b6540084080025901d13c8012153360002c08cb26d000088802430cc40000c0802d07004538803c2c3cb00028,
  0x36108001406bde00028041970000201b7c4007c6822e4006c05b1f4007408018e50008e482ee08001bb080040f0082190048223cd80670057e28000c08003b914d750802008014b116c9d0807054c4b0000857320000124278f4000a080020b0252d8800e0800b2900f7c4809401fe0c0030a098e4000c08004c106150c8014080556f00604c8012046b4000340800e2100f5e88020080110b0599a880582ae058002a0802b6f06003c80120380700014083c469000088805a036314003a112ce0000e0f929c000608002bd026c7880167ab46400021354a8003c7756900030020f500082271074008008010e70ede54804608208a30001e08144080018d0cee388086080279501586c80068691400150080755f000aa080a8053db00222027a9403d80800a31001834805e0722a000300802fb30021c0804e,
  0x8000c70800581021ab10014087238000a5babec000e0801d990012f88048080062b1059c8801e080029500d96c801e0801b7f13dad0803608009a94e2c2c800a0800481003e10807e0844a400020dd4b0000608000b504c6248006093b18001e080c0b300013480721d2fa800540c991001600839d0001a080105100193c803c080883d0023b480361fe968000a039a5c0044423b84004608030fb037e90800c0800d69004d888006230ba4002a08982af00004880422be234006e297988002208004278ac62481ac081228d0015f48546047d10000c09dbb8000c08000ef00ffe08010080000b080003b348001006208013670416d480ca276d98003c08415c90000f080269fc1f400ae08ee027000058806608010af05b9e48010080004745252c80a808002570d047c801e08006df00b010803c01afe8002a0800b2306651c802a080006d080013d63519100303e84100072080554f017b448072,
  0x8018430608e8803c0814765000150800629d1740014080116f002a2c8064080457d00e21480fe6a90a801140800241026b70826208017771ab2fc80180802653034a7c804208072cd002388802c136ae00070021240002c0800d8d014ff8800a08003d700f2f48036804018002a0800bcb0b7c6c85720800acf0d22508022080044900350480261181e0000c0801183000ef8801e0474ec00600b82e01000004804609960000543c8a1800260802ec1003dcc801e080016101a45080c0b34a10000c0803127000aa8801c0814281001b00801408068990010a88052082296f000d74803808001f71e8764800a0415500012023d3c00c008001df00783c8068082f47100020c80d6080bb9100027080180800e5700eb20807e080bd19000264804a36d01000460802a8b0024fc804245fb40014408959d7000108804204aab40662332ad0001e08010a50cd804803a5dd2c000120a73f40006,
  0xc46dc05ec022bb400120802fab014778806804c438000a0800a130017948026080266900066880160806ae70008048006473ee0001a0800be103868c800aa59318004408006f7041c5080a6082692f000954810e08a3b5f000018803201d3cc00c008009c722969c800a20000055f487080360376d400140804553000a7c800a08044bd0269e880bc083f3af0000b08016d942ec000e30c638002e16d904005608001254e0980801e0800445013ed4808e902d18006608005cb0028ec80b0080189d16222c8384214f9402a601ad98002e0a16040006080014b00fb40800c070068007a0801e1702c6d480a8080a5d9000674800c0800c2506a01c803a0800e27001998805a203ed40044be0fdc00222545c8004202fd3c004e080475d00049880067460ac0012,
]

theorem S0 : RSFrame.seg 52065169000000 52065169997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000455041051515154455400451410550455555151445455454551555515415551555555551555555555551555555555555555555555550515551555555155554555555555555555555551555555551551555555555511555555555515555555555555455555555554555555555555554555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065168991808 0x0 D0 7688 = true := by decide +kernel

theorem F : RSFrame.finOK 52065169000000 52065170000000 52065169997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000455041051515154455400451410550455555151445455454551555515415551555555551555555555551555555555555555555555550515551555555155554555555555555555555551555555551551555555555511555555555515555555555555455555555554555555555555554555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065169 * 1000000 ≤ n → n < 52065170 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065169000000 52065168991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065169 <= b) (hhi : b < 52065170) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065169 52065170 RSData.cov b hb hlo hhi
