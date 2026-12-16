-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065079
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:20:32.67049+00:00
-- url     : https://prove2.me/submissions/a49a9ac5-cae6-4093-831f-745b26095b7d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065079. Every even n in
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
  0x26361c0068080661d001994803c29d6c400e208ddb0000c023a48001a3f19f400160801183001158800c06d8c0003008009070d3c20801e5d2e74001e080040770519880680d34d80022080002f055a4c80060e320800d2279bf4001e08001eb03f2e880d208036370298bc80120804dfb010ce08008080c9cb000b90807c0b54b801f4080201b152ad08508083f943000060800808001610203f0800411df480012080910300bab4800c66cdd400320861c8b0000e88004080a9b100c06080060800b2d0047c4804408169ff0022048046047dc000ba43530c0032080146b013c78800c08002ef3496d0804e201f7c011e0367980030216d6800780b9b98003208019ed11fce48006131098002e08023a7081c0c8038080002f0bcd7c801e0270b0001803668000100801279002760808c9478e8001e0802c770b082480fc080bf93000574954e,
  0x7fa5a00058080011980d4508012080064700decc802c0811b0d00011c801027111c005a0801093062a60813a0800fa30199fc82080a4c3b500000c803039cbdc004a077188003c8c55b0003a08003730fb19c802003f34c000436578400500801ec7042604801805893c002a08c35006165490e40030c4d5740002d105400024725318002e02f91c0036080074f62475080840800a7b042e288062b8385c010608018d910eca880440801567000d908022080055122a10c803e01e3d0001c0830aa90002e880781d30280008905858003605f1dc003003e884004809a42c004e0cc0a0002e1c80b4002423697c00ec160cc40046af94e8018e080637700ca648330c98384003cd0b46c000a08000950338d08012801d2c010408010fd043c7c82e209c220003608195ef001654804c,
  0xeab100056269cb400281878e4006e01c478004e080243d003c94824c080010d2f8eec85080806caf00087c800608010e7007c6880069478d400623994a800100f77e800680818f370004b88048020788002808004e101600880020800e090fc86c80640c525c005052103c001008003e500e01c80020800a634581e88040080074b08b4588068080076d14e388802e03e9dc00240806c3100f47480aa082df8f00005080d6084ae0d0000e48008080ceb7000b44811e05998800200202d8008e0302f400440807aa5001234801e080478901ede8801c08705eb000180800c0801fd300d9088012080015b1a478c80d408017c91c1dbc802a182de801de082d3401400809ff5001edc847207d7d8001401ac00000c0816ecd000fc88004080a3010095a080a40802c81001e588040161e9800300226c8003237ccc400541150ac00a60800a75d88a608020,
  0x826d110005c0817e08000e91214348224080222b00133c80360800f4d03e5f0804808030d705408080cc5e0e38001e087d9950000f48052056a18001204893c0066080017f01330880181d2e180006080010108004cd016ced000e0814f81001fc08018081d30b0001f080ba08d065d00007c8078081cb3b000a9c81b608000c74216408006087c80700013c802208080d7015030801e951624001e08010794c9908805a02d60c001402d4f4001e02a7a00084335ae80634082f85d00039080fc0800a6701ae38804458e4d0006a087aab30000248074080344500502c8010080b54b0010a480180816bdf000174802401ab44003608001070f6870800608005db498324800e0f96880022080d40f00105c806621b808000808000fb0171e8802a0800a5704f2048012080010f2e163080340806e7b0009d8800e244bbc00300d0cc40186080db3b00218080343ab378003644ed7c000c08001bb0174e48012,
  0x17370c00aa080020b019b4080360808bd500e8c4801e0801625022af8807c0610e000380807f3d0008b080600800409006590808e08265eb00014480200804e91002884809009cdb400280801b7f0807cc8042080015b029820801e08014cb041fc480240800815001c5c8014075b0c00de01f6e800420d3cdc000a955fe0000e08044d700377c8024080023b08005f3008f9d0006080f23b00323080040a7bc800140b4f800028080018dc6a23080381069c001bc06be8801729ed5dc00560805903000cc8816c08002c501116081401cb46000e8080002908001a3063e71002c026b1800c602fe6401060804ce701b720803c01c2d8009008000c5076ab881760a78ac00a0334efc002608003b915e870800a5cbee4003202424800041339b000747cffd80052080052705ecbc800233aa8000060800151035bc480e808000a701823481e6187c68008c,
  0x7c92c009e079108001e080051110c0fc817e0570c0008c10e908033a093455100000c82d208001fd08003290266b10046080004f07fddc806808010910c40b48036080a6d5000278801808005ab04c7788042080e3570019e4802e080061113b5e8808a0801b6b089ebc801a02fd70000408004fd1c9338807a1c8dfc00108017a4003ea2e278000c08000d30a6dc080940850a1f000108801208000ad01818c808a0843d45000120810403977800c0080374501ee38801808176f5000808802e5228940036080038bd33da0803008016f90e4900801202d3fc001e0802ee70023a0800209558400101af46c001e081b005000240808462cd48002a02319c004208010a5000de0800c28fed800ea08023330a95fc808024ddfc003408016751ad48c829a080d12d00016882fa08031db0028bc8002081689d0000e080420808c9f00049c8012080210d00209880060801a110026a480060805cc30003208046,
  0x80008303dc648138080110506ccac830c0d9dfc04c81edef4002a080008307b0208046037cbc008a0800d85005340802c842408001008002a502c5c8802a11a3b4006e081399100110880181ab118003a080586d009edc8060580a94000c036eac00360800a7b2e55d0801e031794000608006657b60d880541d85c000182cd090000ca3c1b800541863f0002408000c108002330750a9002008011a7012e38801c0743100066080019129622c80c6080051b03bf88804408bb3df00007080660801d71021ee48028080783500198c80a4291d94008a0800c9d00b73883dc08000ad21228080bcac166800720800fd3066acc81f008098f900036c82540801d2304a2b4802808014990089348006080178d042cc0800e025e8c000402fe4400060811395003b70801e081544f0006e48012080041b536d90803867f54000be0ba80400140807ebb013f048006763df000ee,
  0x64f44015c02fae40374050ecc005e03003000320a5004006a080036d06a308801408019db009e3080a60305ac01ac039c3401780818d1f000144804acba0c800100800443028458802408008f5129120801408150a30002a8800c0801bd10916a08042080c83f0001ac8084080127900b0cc8028080059303186c800c03a88400da080007108007c302e0b90004082c2df00009080500fc2f00076080122b0bd534849a0800bfb003250800c0802c5700d498801c080023902ce20807802337000c2080b2630001e4800608006bb00622080d6080395b0598ec813a080071f0493008060449ec00022080f605002a9c802a0823125000078808c0828af3000550812a083a4f900039c803606c030001a080056501c0b4802e080006502ba408018080312100213080f0028830000c0803ea10039a88018080654b002778802480052000142e6f5800180928b8001208083dd00173c806a081df8100015080c2,
  0xbb30403b408140090001cc806608013af000e0080a008006cd002640803c06604800300800e1d4c9a28800e0803b5f0003dc808808049d301343480300800cb3047454807e08003df0403208026080061108006d30037ad0006080a10f0005d8804008004cf0105d8803035f4a800140800139044c008048080de590007708136082512100053480500800abd4fc18c817a080141b0034d080221cba2c0056066f800028080049300dc5080320800515012304801c080d19500540c806808002e30c2c3c803ab0a270004e089dfc056023b9ac0072080134317ec7080dc0800a310aafb8800c4464c0000c089e08000201c6e4004cc8e0ec003c0a2e7c0002080163d0843d08076080028700fce480e608005b30973d8805acbc4ec0186080100f0098088076467fc4000e0803a6700fdf0800a080887b000da4801a028c88005a08017b3004ae4807c08028c10023f48050cac9dc01ea08005cb01f218801e,
  0x819a6f001098807e4518cc0144167e2c00062ca438006e080830b00881c80181810e40006080092f09c940808e01d394000e11eee8003a0800f4d0c5de48038189d9400660925180052080194900ce1c80a20803bd705fc70814608048190067848190080109d1ec42c80a408116fb0003bc80125a12580010081589f00010880240828f0006e20788400240808a6d00184c80360813e01000260805a6423ec02b6080079f0042c0800603fcfc00324525f0005808000a704026080d2080011506eae480980801df900259c81800800f3105b2c480061174400004499458006e109d6c003c08003370052ac80342f9e8c003608017770e7cf0808c08203450000f8821680be74014a080008b0617c8800a0274740060080017b05781c802608000a308000c701e0390076080085d0fd6ec800c03411c00260255f80046080028d1ffb6c802a080009557fe28819a,
  0x82022b0007dc801e085ac830000708034048eb800488561e8009c08004190cdbc08006081c6df00093c8030080023902e77c84ce0ae348021c32e0800038080b40b007130800618628c002e230e38006208005511165dc80360805615009748802a08003e5065f74801008000bf080033d06bf9500660b63580006025adc000e08018a700f1308010080044f082b30800e02cf84004e0808995001f1880cc080690d002e60807c080052901552881aa09341bb00000c800808002a5018e248012080769f019d2080585b6d1000240806f830011b8802603559c001e9acfa00012039904008208002b31a3808803c08000c508002d701b3010102241ac4002008003ad038374801208007f70509c880540800905001a5080d2085658d0001ac834008c3f0d000024800e0a1492b000010803408004d56aace880360801393002b4480120803ebd009648808015ac48000a04214401c407618400a82085640232,
  0x8047c3000958800a08002570b847c801a08000fb080017f041501000a0784740026091d775000020809c0520d80484080019900ae60804e5ec344007402109402f432e18c005208007f7014f10800c08000a708002f5020da900360802abb07df4c8086080142f1539408042720bec005e379c800030034620003e08869c300005c807608006c502ed888048023b38003244f6d4001e02d9f8005808000df080025f10beb9003e08237f700007c808825619401a0ac1bb403c686f38001200800abd00f7c0812c193a1800340800b47013380800219e2ec001008016330920ac80900801ead010d34800c1009740080019a9c00160946f800060646a4000c13eb94006c080011b080038b0387fd003c083323f0000b4803620eb1800720d4cdc000c0807e730023dc80900801f9d001bfc8018080a5350035f48002d289f8002808001cf007f088020080224f00fdd88006,
  0x80155f02960880161a03dc00140801343000f44801c080003d08001850b12c5001881e6040056035de00030080239500cc4080421ddb6c003c080259d027d2480125e05e0004c080128f0032b88018084cd89000048807e081affb000144805608001c1080030502801100460805f11005454805058ed54005e080e1cb002b6880f20818595000c1c8250080464300194481b608006bb0320288140080038b017c78800a02bd7c002c0394e4006008dfea100006480161102800038580b5000060828ca50000f4801c329d84001e142a10003808022a3003e208018058270012c08000b55056e8c1360853fbd000114804208000df126f188006082a2350003b48024080003b1169948068068a5c01a228584001aa080006d0800167022cbd00d80801bef012fe480087585940136080047f00b940810208002f902376c800804f48c0016080010108004c101ba81006c09c1555000018804a8c167c004208027af0210508024,
  0x8004cdd5f0a8803c08023c5006060804e5fc43c008c080283f00fd4c803a01dbc8000e080952d000d04804c08180a3000fb4806e08000bf08001cf0304a9000c8c8c3000580800a930e772080080843093000310806008061790045508006080195102563480b802b4640012083d90003252fffc000ab668c800147c2f50003408002ef2e9158800e058d1400700800eed22545c81760804d0f00100086760ababc0144548b1400440848b5300008c800a13803000540800d81007998801408018d10a38a080400254a0005a08000df08003f506e70d002aa49598002c5e8a40000641bbbc00161550e8002a0802821038b748050d6d6e400643ab15c004401dfd4001248eae00036ced9f400dc0803631000d148024636f3c002608004d520da8880461eb51400fe0800335073ea0852008077f90085e0811608a2c5300002c81a20464100014,
  0x8002f900547081a208033eb01ebc4803208b9580012154474000a07f35000780800d5526c28080020807577001a84806c08084f100026c803c01f96400160270000026249e740012080302900197080c401bf180026c43fdc0076080a0f1000a50805a2ca7a4000c081534d000c3c806283b940026a2e5c1c00367286000268af39b001c216ed8c02e80833b690001bc8006101370000eaf8f74004801fb2c002e3c4f3800a4080ae13003b808054080457d001618802a611b4c007c080024b00869480245645dc00181debe40008080011b241a9c801e300e980064056a0000a809d17000540800883017808800e080264b0b29dc80701e8cdc0026080075501c240802ed4f06400440c2e04004e080023905d5c08168947870022e1a9d14011a0800823003b608352048e040072,
  0x80fc9500165080b62edc24000a08050710178508024080010f08001252053c9000e0f8ca401b4080266f000a8c80080804e53001084825c3a4fc4002a081bd9d000be880f60800059080027707e57d000808022670c5524804875e2ac0054afba240022080017b08003550215d1002a081075d002a6c802a026da8000c070830000e05d284005a08000df02fb6080400802ab9000660802608005cb065324802a902bc0035a307514001e080049d0cb57080c6080071f0409b4801008019990013a480600663b4000c22e114004403a8f40012095e6000527578e4005401c5b400302c06f400de0abd6802a208095e90027ac80a09c9d1400740801b31004b948010080025701ad9c80b408019a300fb04803e74a5a80012d192640004080047f006c9c80304157f40008da12a4001c0800301008f64803c2c295c016e03342001da03c23400ce,
  0x8035a1000c1c807608002f932eef080e6321eec0042080016700a760804c1b8118009e083e4dd0002a480960803ea1002a20804c03c0d80036080173304c6d48024080154308f6f480140804c0f00a97c82ee0800a210017b0829a0b4334008e0800049080046904e7810026083c7db00042480663d96a80082080010120ad5c800601bc78002c1fa00000d8080221b0028108022043374002a644b9800720801d3502f2a4800e46aa58001c39fa80001802c0d00026083f7f100034c803a01f3b000120805a0d0004bc80c20800c73022a1881c2080734002871306400060816b9b000108800624656400541ce654002a05cd00001202cacc0020080f35b0021d48016064a70008408014b1026f58805a4406f4000826764c013208012b3001240809c64edd80364084e7a90000c080200811b13000800801238a5b4002a0877d7d000038801c,
  0x8002ef006660814c08035d50130d880ac0800bcb1451708060024b10040a01b19c019c1d5c7400fe264d88007808000c511f7c8807c90b4c0006608006f13cac74802c65c4040060b3552c001214ad580006080664d00192480221a89080042080f38f001e0c801408009d90c4f64801005d36c002423d804000c0820b3d0013bc801408280150000ac80c008029a70063a480900801e2b00079c8022080f2a70012908030080ea89000c30803c2037a8003e11dde4019013b09c0030029964001e08001b720c2e08036080d84d000144809c7c6cbc0278080059303fcec81c0080199300d9bc804808003fb06fe34804408065ad015cac801e1d067800160802635000e648060080679100b79c800208001af08003e500c6e9001e075bfc00120b708190000088028044988000c1001c2b00348080ae0b9cac000e15b758000c0875c6d000050807802080000d2,
  0xdb31f4001e080083f20a4e8803c08008c3178960806408138a700085881c808000b308000c525063901bc123990000208008db080094f001cdd0012080b449003118808a0a3e44001e09779800b802e878009208092a1001144800402a1a4001a02b4080012080021d012d6c805e58f128001a080132d070dbc802a080137b0301608018063af0006c0809e33003ab8806008001c115210880ac0800f2501ab8081800800c25896b80803208005cb24921482b808003fb05909c80040809bf900e994802408004fd00918c8020080060d0188d480283e6184000c08008210049ec803606397800aa0bfb8f10000048078911074010e0803335022138808e08038710058d484f81cb03c001208003770cdb18800c044d600002090163b00001c806c0aff7c00163bbe78001a18000114ca7ac8004080010d01a4e480080a46240084080c37f00819480a6069078002668ca14001e08002770274f08028,
  0x823af10002d880180800cb901212880240e0db00030319fd0004e08031c3001d24806c2240440060cb1334001c0801f0d00bd0c800808d98a7000064805a0952400030adcf60005408033cb000868801c53ca0002ca499a64000e11d8b000240800355011db880220800151080016f0f9c25002a08014cb000ff08014080018508577880182e4b88000a0816997000204807ea91d48019a19e0ec02d40b334c006c025f8c000c080029500e874803c0878ee900005480720824cc1000ae080662be2c4008c0807b3500521c801808016f7024d7c800a0811471001c68800e0803023000a6c80284e18cc000201bff8000c2ed7d000060df5c4007e08003a1040198820e0803dcf0005dc80a802310c0264080018d271f8c80200800b1b002384800a08005d100b2e08032080015b05c7bc80100992db500000c800208001a51621788022754e6c00620803659002630801e,
  0x2e256c005425d2c40058080169300549c806e0458a801920800d870033bc833073995400480781cc005408042290054dc807e841fc0004e43012c000a37563000180800067080014b7efd210012080026504fefc80620831c0d0001a88018a667c80058d1e9f80018080003b080013724fd69002408000d30113a0801e13a8bc001e01e16800840800fa1005520801e08005ad03203480300806ebf0042cc8080050bac0066088c3e1000028807604ac6400200800b6f018f4c83e808518c500003c80cc04227c03f6081e6fd00013880360501e4000208028d90dba28801215c6a400280800d6900564c80261d17a8003a19f6ec00202e3d44000c080037701f81c801c08000b3697e54800e50f49800061a5504002a0f41080006344e84001008039bf01317c80127bbb68005cd40f00000408029f300055885d608004190046bc8002,
  0xca070008208044ad01632c80020800115030958802208005cf021ce4805001dd740058d5cf9c002608170ff0005c8808a477e2c011e08011a10d33988012024ef40020080143b0427f48006145e880016083d4990001d480b455e24c008a08060ad000d20804a080002f09186483600ac99c009a24a7b80038197ed800282ffbf800021585c400660aa03b300000880940800aa9002ee0823c080040700729880a84149e80030099fb8002e081716100018c806ec5b300018a080017b02b2e4802a1e44e8000c08012733a84808006ce7c0c002008000a30de10c801e08088850006b8801e0800f0d1e655480160803661003a50802a081a8cf000da48074169f540036082795f0008f8801c08000df016650803c080709100dc08801e0800119080062b013b2504768a97f0001008009fd97275080261ad6ec000601fb38000a200784001e0801421005a48800e,
  0x802753008258829808003d7003d98808008000add6d5a880040a35900012080055703da1c802a0f71b800321199ec002e0b25480050080017f140668800a0800be160c69c804e0cc708005008008bf1ed6e88126080d65d000b44805a8d1a98026e101ba40056080c509002bc0800c0800b2900d1488016081392d00017480365673f0005cc21898001c082fe0005c7f893800b4080055d0b72008532026fac00080328f40016265020002a45b9f400380808a190008b480be08516b30002a08038326b90001e1d27e400102802e4002a08000c503d800806e080cc9b000304804eb020e80022bc47140060081f493000b7c80188143d40006230208006239568c0018084629b000194822844ce6400ae080b9830017a880d808a2ffb000068804065e7880066b0b83c003607d7c0018608107fb003f2482a2,
  0x8002d7006034801801b3ec002a08002a500aa50800c082e1390000988064080007f154dd080064b1c8c000e09f31ab000008809c080214100071080181711c000660c0d0e100000480040c62c4003e91cf3000a253b4440030d4f38c00dc64c8b40072078d5000605c20b001ce080115940bbac822e08004c1065dd880f008ba45d00007880140518b0003a0869cb90000cc8098082de71000334800c080187d0113548042020d10004c13e738001a3fc1f4008a080011502b810825ea40fb4001c084b0c700018c8026080040702021080189c03e0002e1ca0ac0014080121d09559c80586cda64001e08586c100003080b407d6880002085886700026c804e0801c8b002998810e226874003408002cf37a06480a20b2aa0003008000f1152ac0803208003b3a0e95c80040c9bf4001e08012b533abd8807e20349c00e0080074f00764c81da,
  0x8000ad080045d01854d004a08001cd025b808042080cc4100049c803a080002f05e4b8803c08002b302e53080320800de501d56480400804135018c2480080809a0f00094c8046080016700f2d080b404945800c808c011f00002884180807c31007d58802a279624006608245b90001c8801a0800fb300284c807e0820365001268800a4bd92c003c079b840008086a6330001ac80420a8c58000a0811d3b000c0c801a88e970001c080016108006df010f0900305b5a68008441337003a40801223001438801238dd64004e06e848001608003050f156c803009b0dc006208519800a27c3cc40004080017f036dd4800e084ef050000b0800a08ad5c000608009a90039f0800617eb0c00180800469009e9481fe1d1df803960800101617bbc801a109a98000640bbe4001c2394e40032080022d1c6390801c080038b2081b8803edc0abc0012080011903a2c8805408001c9036ef0801e,
  0x11dfdc003002903c001e080229d0012a080040802c39008da880120800e1d0ce34c803c0802287048f6c805ab942b8007a265a14001c08113b7004ca481b8080b7350006a481ba0800565002b0881be346e8c002a340cd8001835c548001208882c003408feb630000548012080013d0239b88014080292307696080160800bfb00af2c80320801543000c5080100800061026f70810e02f4cc004408010fd045ee4800c08199610002bc80f48c7fb40006080003b74874082421d48fc002e080bfcf00042080da027d54002866896400c60800049080006d0590110018d513e00062080a3ff003a94812a412d2801bc08007eb0143d080500805855001ed0803608089b300ac5480cc08131e70005ec804e0802fab051d1080d034e150000e09eddc003a080065b28bae080120892a400380810a8f000a24807608000a308000f112ed610050080018d014f8083fc135368000608003cb080050b003e150034,
  0x807cf7000900807856e4d00108080317303e40083260806bff01148c81b4080568900030c80620800061593a28800a08044d700924c801a080035f1811c0801234cd24000608002f9014530800a5db01c0006081290700201080560800ad9055c1c8034080133709c4448014077a1c00ee05cb9802160282fc0290080215f00b644808e083a745000510806cb8af8800440573700052080083f0d488c8008080c4c9006cbc80547ec1cc007e080213502c0c8800a0800a570b62bc807e080014b01645881fa0228bc004608010035601a88008080a649001c58801e088436b00002c8046080075507f8308014080150b23a6f8801e0220f400ae0808f590002f0805808006ad34152080c2080003b08001331b7d85000a083744b0002b8803c1db350005003d9300058080002b0dfc808042080004f08520c8048054aec006210ab88007c08011830024f083eabfb7ac001e080082919206080860806703002e0c800c,
  0x22a88019a05326402b602818801620800329011ed4804810a0f4022a1d61d00262083d8ef00036c800601d6a00002871dbc004608071950057f08002a2dc34001e08032f9001af080065edf6c0022081b011000cc08008060dd0003c0213c8000a080c941004a64801208001fd009d80807a081412f00030480429d1fd800423ff43401320801d7d01ee6080b8080050b00789080320251a4050825d3c4005a08005810a65a8831299eb2c00326bf000003c0803fcd006898802e1f907400380803f6500b7d4808a08042910186b880283944b8000c080019978b040804a080403102fa64801008016b5012a5c805a08859150000788044082194100047080ea25fe1c000a080051700a9988026a4926400723dd798010c18252002ba080050900b0a480180a3f3c001272e018002e54645c0078268ddc0006,
  0x26606000821209e40018082e579000084800608005092fca608014094b2fb0000288018080ec29001d68804008000d303ab18803c7db050003605804401160801b7f012cc880368dd4ec004c080a83b0015cc806c560184005408002dd1bd68c8030080013901244480300800095080050b03a4c5006803eca400163767b8040a08000890537d4804c87d7f40096107be0008601b8d4002e08003470870d8801879bd380020080315d000fc880900895e6f000038802808016f7007128802c08003d101da4082d00800f2504276081300804969001740804e08024cb0d230c803c080ae9b003cb4801408008513ac03c800a080015d1796708026080af9f0023ec8006080069d9ff6e88112082c69f00009c801403f1640034080001f0a38cc803c89538c0018047b74002c080bf8d0001b4800c0aef740022080170f00e1a88030491aa800980800fb3002998804004a3b8005c1b88c00064,
  0x801f39029af0802a9904bc006e08009f7028be082320699540326080107b0051b0817e2fe464004419b08c000c01df7400722417f000100803a51000690805a08f6d5d00003c803008001d3080024b02be3d003c393c540024080606b000e64801808007e10270cc80e00450340096080181d002de0800c0e7e38007e449d1400122289980016080006d475a0480a80945b4d00002482cc0800971066ff4836a0801a2113d10080ec08010fd49caf880220804fa501793480140807dfb00056c805e246000008a080066500bd9c802c08daab90000448136084858001e080161b00f96c804e0800b6506dcb0807e080349d0028a48018056de400382abbac007c7e1704001a095eb8000408000530472808014081d7bf0001488012080098501bf94800a08000ef08002e702ac6100320802c3900ad0c805803b8ec012e0800b47301f1084bc0aecf8d00000880b40ae37001740884980024,
  0x8010c10053fc800429dbf4007408004ff04a9fc808e0afbc0002409f155b000018802008030c7000a78803c080082902a1c08030613720000a1f98e400ec5fdb0c000a20fa60005008157c7000ac0802802a510006008006b900393080080801271057920801e08002e70221d4801065760c0042080020b3492c0801808b8f81000030803619929c00500803373032b3c802e080136709b1a88062080153700c01481600800b5100f7d480060214f80098161ff8017a0802f7d0029a4824c080275f0007cc808e08000891efb4081020801b23008a5480967cd37002180802f050070a080f60804e3502dc94801e059c18000a0658740030080064d00386480420803a030143408024080b76d0026e880b625b52400160532e0008a095fadf00000c804808004a30d1874802c06b9d4008e08000b56c5fe8803e19e69400460812faf0000c080ba083454001401c064000a,
  0x80006502f8988002029f5400b808021af00608481f808004b100afd4802a0801297015720802c080078b1b359880060803c8900a99c8022cc6a98000e59fa5c00060816fc90014308022080060d4529c4803c0800955003f248038280f24002839e1540072080013d033e1080b61484e4000c08e3f4005208006bb002208809e0800115013f9480a024216c00120801387000d98816a0801b831509f4842c37a6cc026a12be18002408002832253a0801e34f154001c099effd00000c80660c73e000ec08468fb0001b8802a7ae33c0070080ac5b00018c802431617c001e0d40d0002a08034a50006e4800c0816b1700011480320860a1b000100802e08004eb010644801e01d8f800660803a6704cf8c80200812a4f00133c800a080157f00292880447894400034119628005406cab0001e0675cc00020808bdb003250814206de6c041a080974300256882f6,
  0x810da50020dc802608003a11e2e18802202046c014a080025f0f3c9085cc7640d800162cde7c003e08014cb1e46d0802e6e46fc000e08005a7062858800cb293400006088b40b00006480cc05d824004208106390002088004080061f537630807e08089ff006aa4801e0804d2f0106f880960808f1d001284804acf6e68002408035e7007d50809008006cd075ef080100a4f100008080045d77e88080061ead8c009a3a91400060287b800018244e90003c0801105000f188056080012504144480f608000e508c14081ce34f4fc02b20825dbd000c4083ac09c2137000018801e0818bf300069c8056b69f00000c080008315e25880160803fcd001674804e6dc0e0000c0ad50800440255800040080319f00630080060800061080045504976500180810349005a9c80121501e000b60800b9900155c800aba58e0007e8b4b7400120800449004e00801a08016e10364c4809a,
  0x800c77030f9c8042037e48002408155d50011d080180a6440002c080121f1ca79880720800a670028e4800c08093f7001f94804e086b4830001d080b4081cec7000158813e35852c000c08003c7ad740c8010689dfc000ed4dae80012028654004e08007cf00c158803402481000140cfd78001603cf84006602d150001a237454000c080010f025124805208021c11505a0801a024fa4014adc0ac80034961a1000aa78985c01c20924380364080011908001f70388b1003e06f14c00ba03f0e000de024c5c0004040b6c0012743388003008055850091c8802a0884cfd00002480320800727002f20807014a9c00014082800d0004e8804684369c0054080016f0ee26c801a08001cd085330810008039e503f93082063b362c005e592938000808006c5005c08800a0800dfd7328648014080878f007c9c80285afa8c000c,
  0x80010f0122388088198108000e0fe2ac001008343bd00008480980800b7b01ae64805408af95500001c804c08ba4c000e094c4eb0000108058080cbb90001808020025f40002203488400e00cb7d4003407d8ec00a84eedcc001a6fe470009c08050e300a328802851c1c8000e301094000608010c90032e0803c0802a2f00ef088040080268f0156d880ce8a5f9c01de0819f00120667dd0047c3473380018081f4dd00149880300800aed52208880162d3e04009608038d5000db0802408044a5012eb88086158a8c002405053400e2080018505bf508038080042501f720800a080004708000c1865c2d005009fc50d00001480180d655c0004721c2c000c0421bc002ca194d4006adb19b00084085d65900010880240b83e00042080020b012dec81d408027af0acb6c80320f7e7002e00800443063f908048080002f08001bb3dfe0102e2,
  0x80083f8fff7080180801d95003000801261f2e4002008c763f00007c80766a65900092ce582c00400947b3b00000c80602fc61c00540800f31005f4c80780800dff007fd480fc08003130055ec83f6286170001e74c4cc02040801a21011a24805008017bf000ea4804608000f10c582080500abac0001e045e9c00a0ce3b4400420828c0000808150610005b08126643b7c001e026e18006c08001cf362b30801e0827abd000a64801208001a5080025101cdb1001633b88c00361b53880050080824501253880400800593080071f0054a9010a080954b005ca48004080bd61000264803608007e1002c70804408005b314f07880300800a8b106348800c0802033000cd080223f45540126080032b010560801801d0700102080142100945c8002d260e8079e2bc3f400060727a0000408000674528f880140805b01010cf0803021c370000408006fb17f38880240802e37003840805c,
  0x8d80fc003c0802507001d54803c08009a9007d548502253cb000ae08286d50006b4801a08006f705c38080dc080006b080007104d8f9000e080b6290020b4800a188f2800028d0ff4021606ad1800040800cfb02a3608014201bc800240801c8b0175f0804e5dc5fc00b4952f4c003a0806d39000258807808003b90066a8801208026ef0ba4d4801e08005c91be5088006139e24002c08296330005fc80160dc0c800360800cb5170c1c807e080014b1373108012102ccc000e0800d850680f080d2080037773ef7c80b40803b7100e834810e0802921001118804c17ad500006080384700e1548024084317b00003c86f8080025701a47481e608004cd4b92e08036bafd3c0018080166f121924801667c1b8001215725400980800e7d00832c80040805d0b00a41c802408005771c3e3c8012074c100048080001f09ab008014026ae800300208b80064082ca25000570800e1c98a400b2,
  0x3fc1c02b0047514000212a21000600860131000050803008068710009708048080001d14c080802208030950523a4802417cd84002a08007d3498660801a18a95400406fc954001e080004707e15080120817b5d0005dc8018080005902df54800e0800025080007f19a441001e080d4630030bc80600804c1500bc3c801c62fd6c00420801b6500bcb8802a08003b309f27c801804008c001a4cccf0007008004691c41908062039bfc05f808005fb0800851003655030e09d120000a080d2890001a4802c08003cb75de14801801ace4002e080094f019e48800808019ab000db8802a1142cc005808011a5001014802008ee1ef000034804e07d198001636b934004204fa8800b619611400ac0b5a1c000608004eb007698801e08079ff000b7c800c080154309f324800c0808f690001ec803c3b18dc00141715540012022348004c0800397078cf08036048bdc0140,
  0x80006104d7d880306248e8000e080002f057d6c804808028490757dc8012706b98003a140514000208005270c10d0800608007f7006de4802208002ab08003f50180010048080bff300a530803c080042d07afb8803c08002a103d080800e080020900b3448054096a72300001c800a0800dc70e6da880204b1ef8003606706c03580bfba4047c08430550000c48096086e36f0000688030766268003a06e4e40006081f18001830bf58005c0801795004a60816008007510141608008069550001e084a1070004248016082daa30000d8800608011832d7af480663950d0002c08023d50010488030080631d0015c8809c5cc12000cc08453b50002c88028150b88004e0804b5900acbc8048080904300897c8026080057711d500801e0802627009ca48064080004708002ab2cb35d00260800e17003a9085740804f850275e880600805a0d0074b8803601a7b4004484e4c4002e0805a7f003708802a08d5040068,
  0x80136704bff08054080162500187880680fdb2800840ac2b0000a0804a81006c0c8018080657d0019bc8024af41b40002042c40005a05768c003006bd8c001201e878007c08e95001402f58d00198080b8d50037a0826e68445c00843102b4002c1e3b5c002a25729003000804a39000950800a082b17b00033c801406b494002e08033a1036228807e080060703d11c80023ce7f80042081c7b7001a2480041c287c001e11b830001a1fd38c00220814ccf0002e880ce080030501adac8004083790d00036c80b0082a72b000194800c07b9bc000a08000970342d880480807d09000b2880924f9dfc003408035d50040ec80660f6de000f8021a7004000802ccf0019b0809c0801fe700e628800e08019450266e4806c0806da500e84c804206994000e808006f73c6db080180f7a40008a0801733000a2c833208002f50260488028,
  0x80006108000d303bfc5002a01afd00048080114700ffc080360811a1f0015fc81f808010850b7bac801e080021d03787880b608002f54e70548088086595900003c80208be97c001e08399650000b08024080010f0800251010ef90010080144d09aab8805602aa1c0028080d2a30004ec80b402565c00aa0800529073cd0803a01ddcc0066c40950000e0203a4004e0ae8c80142b4929402ea08000830233c083c41013e8004e081c1750010448002905ac80072098ebb100001c805e847e1800aa08026c3001994801208000ad080010f015b810072080a7bf000af4800a080490d040ae880182d781800180801475043278800c0806c35001a70800e022a84008e0802e6f0018d8806808055d90064a8809028715801cc0805873011f70803e090415b000014804608000ef013308823c14a47000a008053950009908020080aba7005ef0804c632568009e06149c02bc08011592231dc809c0801025284064807e,
  0x596d2400120800737004308808ca92c700208100008b0ae06082ba43a62c001013cf8c000e0fed5000b48fbc7800100adf58001a300c6400660fd378002e080002b0580148036c2c520000c08bbf4f0000a8803001b7f8006e0804fa5000e5c8088021c6c003808018eb01e6d480120cc39800600ea54800460c8634023a081c5790002888164052d60020208006231125fc806615da100014042a180004bad6200080080085d3d78608066087a4050001948018082b64f000074804008011c33d4b5c8092c2384000b8083c5d100045080bc6f452802160a17bc002408000e908001370e65b5000a08011a506c750800e382e8c00582bdae4005acf19b00116026b2400ac083b0ef00024c811408001f3032afcc0a2083a95b0005a0808008003e50800515004be101e0080025745386080ea0a0b440076a98120001e,
  0x28244007008017bf001e9c80020211a80006080049d0161fc801608004cf031260800806e05000780c1de0001e0803925005b7c800a50f7300044080e6bd00021880220800089110dfc806608000df08bab88006af8804005c0800f7f001a8c828808016e1001504801808002ef00c0ac806c709bec00de01d7a000580801d990731d0805c0800fa31982d880a8081810d0001a88498020c7800f608002650915ac802205b7580036245c1c0020080044901f73c809a08013ed01c428800c0467d000300800c2f015510800cca5eb8000cb50080001a0a59f400160804c7f0009608032080445300b1bc80520807a2d008118800c0800463010200803c6c49f8003605e08c004808289db0004ec805408001cd0150fc809e247658017a08006790127b480460805c3900e0888210081a5a5000498800202ec0c005208046130470a08006c5e164000e080078d0022b88046,
  0x8000a3020fd48010029784007808009d90095c4804e081cb7300049880d40800ce3006a408096080337f08708c80d60b2ab802a80e5108046e102d24009c0807d9f0004f4806a0800c8355839080120800ddb047904805a08e2b83000018800c0818e87001a4080360519e400300978cc0032081ddd3000ef0805859e7a0002008e669300002080160cce4c00060802e79022308800c067b9000323fa1b4003a0825bd30003488020043fb800fc08002230947c0807e08101a5002b0c800a080002f08002410689710054084f4e70000a880622a83cc004c097d70300000c803608080e1001ec0801e02a4d40012080ed8b0010e080140800edb0510b8805e082a1090007d4805404c08c000208003474ad850806425ec48000c080044f4becd0804808000ad02406080900801b31040bc083725c66c401f808031670106ec80b00a7fe4006c08008cb006b9c805e0800d03161b688042061b54005c,
  0x8008dd005da881820803c7100071c831e08027c100081880c02f6458000408025f9003870801408001cf1a201880040800685008040809008006fb4481a0801e5f8224000c162a4400e608005d101f580806c02def800340447c000720d095c002a783048006c07665000320834dbd000094807e76e43000280826711000180802c0806ef300d288804025ced8006208005770089e4805208001c904ddc08048080187d002af0804e09462c000c080344500c444807861ce5400080800a63215ccc800a0800fd106a6c88020393a18046e0800b8921b0a482d006e3a4014408cb13700001c80ac08022f7017934801849fa64001808000c1016a4c8008063664005e080025f052320807408001f7014168800a08001bb0800581009895003c08040f700fbf48062080067f0fdb0880100879780062080524300082c800a0830b21000570806008423410003f080187e1e0000081f31f000ae,
  0x444120004e0800bf50035dc800208021e500208080300800e09048e20800c077c680058023a48005610000bf0d89ec80540e8c640048080023b00d444806c54652c0108d0dfd400ee08299090000f0800c53afd80030080006b0433c8800c08014a1001ce08030080949f005640805001d920000c15168800ee08001af010b6c816a0c31e800c60800b5763635c81e0128fa4003a046c380038125578002eafb57c00d40805b0f015b2c809c19318401ea3bbf38009008010c10016c8823c08027a7077780802e04365c005a0469b0002a08169e100015c807e0800137790020800202029c0028279bc4003608007c912a0e080300d56000146535a8c0042080ca9f0062908028462060005a180bac013a240b980126089659500002c8030300a3400f40809b8d0001ec802c08016450050fc802a0821e0b0003988040,
  0x80017f3853cc8208080ab190006248018080204d0ccbac80600800713a030a4803e725ba00084080065502acc8801c0809d9f0001e081d445136801b001c18800120f327c0056080079f015b3880c408049ab000b40817404e4c800600a993800ba1663d4001a08002b301fdb0800c0815869000278800c9469400042d384340018057de4001802384c003608174e50001f080640eb99802d8080005303c0c881900800043080011b046de9001808005f3036e58803805e8080018080b2a9000a58812606a49c000405307c005c0803afd003ddc81f00ebd3400260803c43008e10801e08001cd017974807c2d83ac007e080045d013f208002a66c4c006c0938fc000a080014b016410804a0803b530006bc801608001c908001f3008131006808001d308002a50267e1000a080027702f52c8060046ddc02160be62002ca0800eb13038ac806e08004c7055930800a080016f00cbc4813e,
  0x800e350013008042028574005e08003f108004270051c10036082e25900024c80600800bfb026664813aa30760008a0de1ac00360800d1f09b7a0803a0f1bfc0012080bd8f009858802a080077917733c814a08022310007e0807a0800bf5429bbc803a081eb800e408000ad2177d0801207effc01b20be508000c0a0f8f10000108042c7ccac003408014e7000e7c8002071ba00004080a4570003d8802c08007e100470080700802e010130e08122080570102fbc482fe081640f001fe0801e06066c017c18f75400b8083a00d0000e480620800f675a6988801c0800139080044f02454100360903b4004aadf2c0000611688400220846f0002008001070800191014051000a080065b0800679004615002608000ad56bdb080160811b370006cc80ae080001d0f496882ea2832dc00360bd5080018080027700ad38805a043b1c001e0831fa30000888018080011b01cce8800aaa6c1c00480803469000864811c,
  0x8003df0773d0801e1b2a9c00022430500096080baa3000184809408003d71a98d480544ce42c01800801f0f06689483742b203400422b3328003c70e23000220800cb9004ecc80080800e3b258b54802808030a3000a14802a9da2f800440800af11de390800a08001390279848020c7859c03b209b1229000018801808314270004988122be00fc00a803acdc000a0800d695d11a0800e080038b1060cc80be085ae8f0001f88012192a7400b4027d2c00080800ab58104ac8012090ca83000038805e755a540012080184906c7c88044072d60004608002bd03d854810a0f8e4002440808c6f0001c880cc0800ed100282080860800d3d749914801c8331b400141d9c8c00940800f290311f4813808017770c3ec480a40bc4685000004805a0807741017da0802408de89300002880300800a3d01cbf880a2083d3bd0001f480360807fb5001e88801c080431f00669081dc0802a1d03fd48812c,
  0x800b6f019eb8809c080095906a3f080f608001d311024c809a0b12d00044027568001c1ac070003608003df41658c806e64e5c804980800a6f06f38880520426fc002a08002e3292bc0804e11f48400620801609004f60804610395c000e5e12e800d61322dc00320804c610003888088080fe9b0001f8801a060f2c0058080038b003e6480020801f3908ad90802801c3e0000c0801d39000f1880ba2575bc0320080ab89000fc4802236ba3000060831ced0000cc800c0800ceb08ceec80020800095094108800c0800371259a30807c08817490000a8801e08008dbca287c8020081c28f00161c80ae0bf44000a0080c83900060084b008257530002a081140d5048003e0801ec500da54802890591c0044082538d00067c801603f91800440800061072bf0801808043ed0016c080300b3fe0005a030454002408082fd00be4c80961f2568001e08d94e300002c8016,
  0x800283074b6c80b2bf5aa0000e099604002e058fc8000e08170ef0007ac80349e92d400600d9f440096044a4800e443ccb000180818517000900807483928800060809b6f00c5d4800408000ad12fc2480201cf4bc00961385f8001208262450003a48082080028722eb70801a92e37c0082025a2800c2277244012c97ee8c004c08001df055d64801208020630098a0809e0907bc7000014803c08011f50b55f480fc04947400a822d774049e0824791000f388016080146b0f252c800601e4b0000e6dee54002e08b4c47000078800c08034ff01c920801e035c7c00661f99c8013e04c77c00c849acec000a080f3590003a8804e626484001eb8f1a0000c4ad348003008012af04972880144800002b419dcc048080127309b57080100806d270059d08072022c5c000608005c90034e080381412300054,
  0x80065504e960801a08007c9005e8480100806c670012b4801208000df013ea8801e080132d000d44808408000e51254cc804e0807b3b00d2d880bc080006d08006b9042771000c28317800a00800f29013818801e0802351004e9c80620b2b38000c463ba000580800fe91094108036358bfc0054b96de400f60877a2300003080d808001b105d48083fe0800ceb155ec48148b4dfd400ae99acf8001208004cd236d5480261a80d8005e08004fd008ed480ecc5623c013e4433a80024125b300004080008901a3b880020800373b7c8d480580800097559764803c080024b00a50c8084080074500a3d4804a080044302f500803003dde000280800035080015d7dc4f1000208b8b2f00007c806c0801d4b00128c800c315a64003a05fc88000c0802c81000c9080560802e01016c24801c08000490a566c801e025d10003608017c900bd8483720802afb00daa0842e0b48bc001010000171d5fec80440cdb1b7000004800c,
  0x3c1e80048080099b1a51a8800a2b023c004a088513f00002080780802263007b508030080391d01b4d0800a1cd3dc007a0b404330000088006141c3400be080d3b100258080140823419000488806608de54001c080023bcc1cbc81586dd5cc02d016a1bc00be08006173130c883aa0802bf901d1d4804c4a1b94005a080064d17b63880860800be9035ccc80580821db70010a4802c080cc91002f54802e080010101cae880de13fe6c002608001cf018dd080301c8a10001608052eb00db2480320800dd5003e80803008006d315a52080400e2ce000080800c7750a9b0801c08049df0045188014083464b000670801e0803ae1000ed4807c080e8790020dc8044080555b0032b4803a080014b08003d102a901005c7a1bd800820c5094003c08441770000b483920253b8028e03c9ac00de08596b300005080d05597100056077e240006042568003495f73000743e58880004,
  0x80ddf50009a8800608009550188f480600800f47001dac804a8a43b8000401bb1000f8083b9a1000460808e0800ad90d5b04803c080a6c9000174800643e3c00068080497300059080a6677e44002c2b4534006a063dc80036999da400620800061027e48801602181c00060bfeb0000208001850174bc802ab75948002a08085cd00b7c48040021234003220360000220800a7b006abc804208026f506f4f88284073670001e0295c4006a0800989011a60802c08001c111e0e88088865158043e080082301e84c809608010c10040508276080012540ff8c80265c4ea8001c086697d0001e0802c080107b0037b8803c9f7430003a65d3b4000829feb40016080148d17112080960803e0f02b47c801ac28b400018080017f00df1080a208072770024c4805a080610f0009b880100801639019938803e0800949002504809c228554007e0e1f080018,
  0x44b0000284ff89000080e23a000341d8518001a0804de1001cfc80b84be43c0060080dea7006dec800e0800fd3001a78800a0815d310010748008080067f17fd64800c0801e07001cf480100538a400260800c91008810802a07171401a8080017bc70eb4834208001c10c448882ae08029230007b4807c1c51bc001808000bf08002ab01806d007431715c00824f7da800c03271980026711d8400525a2f58005a59e41c003c080021d704cac80960830cfb0000f080144c67d8001802aa78000646fdfc001c065ab4001e3f3618012e071da400220dab08004a1139fc0054084ecbb00031c803007498c00a2080060d0799e883e80808995001e188026021f34032403db64001c054dec001a0d4188006025f2e800829da4e40006080042727df088008081002d0015e88046080010d026f648072,
  0x803463000ee88024080040f0061e0804208009773db4ec803818b6cc000c080010d034324804c019ca4002a080049d9c7ea8803608000a7200d9c803208060230009c881b61ea7fc001c01edd401762e787800ea1070bc003c0dfaec001608000a3729930801e08028d9000ce480181ea23c001a08002650f569080180800871001f00804e0807f5b008cd482d60a7e7bb000008802808022db00dd2883d80d0938001e080074f00a4ac805a08012bf0130988008080009d06c0988022081b92b0004bc805a0802ba3000cc080ec0804bf10308188004080215f003f6080240c514800660800f7f051abc804208018770240d880660812f2b00012c800c0bfc6400020818a91000ce0804e27080c0012080025104286080662f905c00520800fa30045308032080160901dcbc80100873cf70001a4807208000c108001370786d9003c0809d5500021080781b19e0001a173e3c0030091053700004c816c02ada4007a,
  0x8000c12d4d40803c080023984d3f8807e085a3ef0000b4801809d5b400ae08334000900802f7d005d60800608028db000a7480380fccdc002409c43c002a08095cf0023d8806c0c44f001085ad5e00022084999f0000cc80680800529006044806c5a64dc0094080305900051c80740872fc01022502a0020a0c68b4032a0233f8037e0341bc000408003e5465bac80240804dfb002a54801e079dd0000c080008b08001370e85a9003c0800b890488a0801808016db1a787080300a28d000440800a85001568803a232adc000c08047870004748078081574500119480080809e33007d2c805ac4d3480084080015d7afbc0801808112cf000d90801e0828fc100028c8004080146f0055ec803e08002c5028eb0809a081259f000bac807801db44003c08016e5186504800608004d5080063d0046c9004886f0b8004e405eac000c08001cd0ff264841a080263b000db0810e084c5a10000548096,
  0x2808f4001c0e78c40030080457f04b8dc83c603f37800120800d3f25c8cc8002081c687000bb0800a08001eb08002bd0682d50038058ffc00049e301c005008011830325cc804e08008211dc678802a09b6ec002408006475d014c80b27d27e800320aabb4001e6162380004080003b1e918080388da570005a057a3c00e208bda31000018802c4742c000de08016c3002f6c82e204b5c0009c05ec88001008000b30800101064759000c0828c07000c908032080a41d00023c801e082fc6b000130805a0800d1f00301c8034080064104f6d4801a0802f4b0119e0801208001a303446c802808035bf01d634805a08007db0193f8806809d424700000880640800049080004f07c86100aa507e3c00580800c9506732c803c03d5cc062401a84400020802c870026d88024335090001208008dd005f448004300e3400320800f25071800804c0801d8706820880500813adb00026880540805e2b0126e08070,
  0x4182000321eac1c001c080034704470c801a28bad0009a30a284013a080007f8e61f882d011ba18000a0bfed400604823ac000e084315f00027880100800aed001488800ea34144004c0b754c001808001c1008394802a0800241078c00805a0800b93005f1c80240825c91000b7c80122c5260001804b8d000a808000830e1960802605a14c000450b8540038172b1401323387e80234466150003c078628000a051f0c007e080cdf7003888800805e5e8001243f904001c080038ba5104480d2080048100424880020801cf900097480042efb3c0024080035f008ebc8030037d940006080089f007938803c080a9c1002100804408035e700e73880105d9768055e30a29c00960800347019ad0804409346e3000028802a02aa0c001e0800a7b0468f8801e081b67d00052c80420bcb5800ac05c9400002,
  0x347f4004a080a0c90007f08024020a280046080074b81518481320801073001008801e0805b25021fb48152080f69b001078822e03e83c0154086172d00003c800c080413b01f35c800c051aec0056029d38002874fbf8003e081bbd7001d148012769c8800120275e40018080144002e0829c23000dc8800e07468c005808149d5002a6c806c080094d047d6c8110080008909c5a480161053a8006097a3e800360805b6701d88c80f80246440094080398b00174c8258082735b000684802c14ccb4003a0800823035a488036027264020c0843fdb000344812c01b8a400ac0820e1b00137480780800755322cec80e026540c0058064a1c00020f1c30001808097f700766080100207c0003608d099f00006c80240802a130021e480420802f450008e88050080156502f4b880ae4392f402b80800fa11b128c819c08004a307304480f89af2a4000a,
  0x259d1c0030776934003252fb58001668285404b655221000120800bc3001adc807a080089b01b8c880040800305141030801a0800167080016f06055500340821fa90005ac805606a7d800060fdb5c0024080029301999c801203ebf0006a080063d13e2ac80360457500048080096b1980c080862e907c00288bdeec006008009ad014e74803602a88800541480b00042758bd400a808852a300006c80d8080792b00e00480f0220cd401be899f50003a080026b00df44801a886bc8002a08213a30002e480dc08000830240cc803c080189d1d298c823a08000ef08000fb1f0d1101c2aacc4c0102077ec800a20d73ac006e0801c1900935880400804f6d004d28801a08001a5009de4801e0815e03001dd8803003bc38003c237fa0002408003f1037138804e08044c900b15c802a881ca8006c0c8ad0007608006d901be0480a402f5c4016c,
  0xc7e12c020a080007f0c4b6080125303c40006080137b020310804808566d10001e0803c5d8298003c08108c70000f080b66b3b1c02a611c3a80022bb15ec000608b2c0900007880aa7bfdf400300b7fd7b0000048108066c2c01380800f6b047264804c08020fb0221dc801e0800a31088fe0806608005ab010a34803036f27c002c0592840022080f8800de4f0efc0032d6aa38005a080fa9900079480e4028c4c01000865a8f00006c82d00205ec0012036b880006038f4c011a0811389001d88800c08000d304ce608044daa1d8005e31efe40120080195b01d0f4801a5ba488003c45ef30004203899c0058057e1c00b008003131cb064827a0815ea70011b88012077394003e09458800127236ac002a0800db700bd7080a614a5f4005c08011a746c27481747d3554009c161adc0010,
  0x8910c000c01e174004824090c000e10000257272f88042d2c5a40004b833bc00180d710c003801d51c002a081d60b00011880280886f800140801b410065e080283e229000120802d43027ef4805c0841b4b00008c801c082c8ed00005480380804d8303cc0480d008002dd00690c8012712cf8003c36d7100020261f7000940809cf10007f880da36445c007c29571c02ea080007f0801088370085fbb10001388002081e7430002bc80820800443214f8080a408009a9016768800a08003b322029c8042047220005a0818397001a7c802005a2cc000a06fb88000c08002399a0c80802408001b7014118803e4ccc8400120801381011b48801208001b13b2cdc80065bcf5800103060d8002008012af0018088060109858012c0d02d001b00801d1b1c58908040080299b0652b080061249a4003e082588b00047880960815bef00185c8154,
  0x18d0900022080016f08001751e4e3d001e01cd10003608008e9001aac8062080058f0053c080340816565000408800c0804f75002c40800801f7f0004c029e38003c08c9a0002a0800fd31131cc8018080138122a94c80383bb8ac019008001256d275c85be12561000727ecef40008080146b00a934802a08043af00042880300442d800a8080013d020c3880c0850718001c080189b0014a08050080b569000640803a08005570175148068080a24d00055480060800b031163f080040804bb5000468807e0802807009ce4800208012290126888040080531500c9a880122c86ec00600803401010d64801e080a2790003a8801a0801e1715ddec80a00fe0f400500c671770000048004080094300960c809809effcb0000148078080038f08003a100ed1d01e0081719d0004c484bc39f874006c080b1f50001f48282080077911d7d8804207a5b4000a080085d0289208054073d5800300800209015d38801818a9080006,
  0x646074001e0844ba5000048800801b4e8000a080042700a5cc806c075fe4000c0cbe8c007a27c730006a170dcc001e08000fb080019104ae2100320801a87000c94804806cdfc01320d32280004067c80007a0800ac1473e9c803a081b2c5000ee881dc08000891599e080520800d6900c9cc80140809b35001e648040aaf5a40134081f0d50007c481a4032c8c002e08018d1161388805c08006df004f1082140800617062a7880ec193990006a581b740008266464002808d7f03000024802a08000a708002650a23490008469e08001c0804717022380801e080253102457c804e08001cf74f808802a0491c4003027f6fc003eba290800ae080027796856480ee1634400134080043f0049e884246913b0000e0800dfd01cf6c801808073df000224801e0801b4f00c24883409c448800b608006fd0b061480160807271015330808c08004450092d8801e0806a87000e548096,
  0x9787b40012081bc5f0005a883be080006d02342480aa08011150906c88054080792500ec608006045a9c000a080002908000e34aa60100721ab50c01dc08011fb081434802a08009ad5b9fd0800a09d463700000c800809a4fc005e036bd0002c108158001ed5e3d4007c0895813000024812008020ab010374800e1b19e800760308c40024080007f0386dc800e080457700218880be080006108002e305a7ed00380e5bec000408109b70004a4800808003fb007e2c80dc1227e40618084791b00003c807a170d58002e0801e4f00129c803201c73800d81ef058004008000b3331e48803e1df3e4005a0800101080017f05fb190028080013d07c21880121e9fe40060080003d08004cd0f6fb500361d1978008c0803fe9019ac08072080d2b3001fdc8028033e940026082d07f000140803c09d828002a6b967400ca0829e27000ba08284bfb088028e0816a5900155c804e082082500032082b6,
  0x802e8500090080260801df5003e6c805e0800043092c88802c0801a2f0ff620805e0800a3d023de4801a0800377069dd0800c0806917000de8809008004a901121880180806aa300696880ac08005b302b11081e004263000cc0800481007f6880307f3ff800081f3cb80030080031d1b41c8802a09b0b400940994ff900000c801a1315a8004e5881ac0010080fa0d000e7c8054080871f0005f4807a080009d08000e94d264101c059f3400182053bfc009c0c44f6d0000048058080031d0d8b34807a2a1d6000d8080122b00127083460ae00c007a08072fd0063108022080392900183c800808008410dce2c8052713868003c08004c10063c0800602268c00260802d3b00a3a88028243828001e08005e7080064100582d000e0801499042740800aafce240032080722f0004a8802808001fd01df28804804e3a800080801d9900956880d00801079004e48800802b6580046080f23300086480420248e8006e,
  0xd38cfc0036080ca750059d080f008006a10ab2d080fe080b4350005248046380000351f8e8801e0801e17000dbc8002154aa80006080166f006964800403fa2c004214edd0002c09fe78002e24a5cc002a0800f431c2b58804e05b98c03c8107b34023208002930a4ad880446209f000100835ab5000150805608026690538f4809a0800f6b12849080320803577006854801c023a8400240800b0322722c800c305fac002608008711e8ee88064080064d0a020080920cbbf5d000004808a1059b800c647e42401661ea77000021c717c0018082be890000ec801c1c84d4000208010bb00770080222d1854000602f79000ba0b8a4c010e0808771010c20814c0803401002a9880c4080023b00630080de060b1c003008040df001bb4803626a61802cc0c0860002e0b9a9c0068023c0c028608005bf0070c881a0080269f00ca588034,
  0x20d4c00423aee680082080a4d5000e4c8008315ea4005e080026b0094f880060800841489abc805a080016f0188b8801408025f90286f0801e080062b04318c80a20818be3000230802a275adc0058080d34300012c800c02d75c00560800517008168802894696800a20602ac00628f17f0008e08000e9080014b02475d0054026724001a08012cd025be88058afe1f80074080ebdf001120816e08000ef021a0c8342080032910fe808004090813900004880360808cdd00126c80aa080377f00dcd88016050a6c0006080332b0043808018084795d0001508060031dd0003c0801ff30052f880320218a402ee4b11a8000a32a9240002468f4000347443d8000808001af0637a8801c080093529f4f0803603ec7c00e60841c1d00008880040845b810003f0805489a01800d4080031d580b80822e23cca4004c5260bc00180811b21000144804e052bc00072,
  0x89bf510000288052034af4003048c2f4005c0804c2d009eec802e08004e100cde08014082ebb5000a5880040440100012daf55c000205ee3800c40805e69002b80800c0833953000168802a0e916c0008080186715f37480161d671800b4080144d0025b0802408004eb4e93d88060153be8001408b07f5000040802e0b6544003c041d84013a08006830032088196076d04028850aa2c00c20803eef004dc881f657ae24004e2045d0000845146000189afc70002e032dfc001408032cf000ba4801608008690cffc0801a093acc001843ce2c00ba08028c10042e8800c037a500030080ecc9001f70800a080014b0e21048060080006502f25c803c0800cc70e4fcc806806df6c00dc0836e650001148084080003b10638c8032080037145e6b080a20899d401860e0fe00532080c9df0042fc8002028eb8000a080061f00a344808c,
  0x8c08390000a080280801d87000870806c08a67dd0000d8801408002e347dbb0802808017ff00abc0800c080002f0800515051d3900f202cd0400ca155a3000180804261001b00800c9c8da80002080399b017e3482d010000e91690c4817a3d94b0050e69c9e40050081260d00032c800443c20c00180800a2102706c80b64580b00090080121d0020f08022081d387000d8c800615a380001808b74c700003080021d56e400a008050470019d480060816235000f00800c13fb480012080036d00747c8030080298f00872480141e10e400281fab14000617f3a00008bf03f00066203734001e71f51800281332a8000e0813feb000efc8042080062b1b2af8803c04ade00022080226700c36c81a008073c900fd1c811408069bb00184c81ce0758f8001609e97c0344080103f01078480fa03ec1000c859b1e000480808639001870804c0628980020,
  0x8016b50049c0801855aad00006080006503037c805208803bf000060804808000350b5230801a0802047004a2480b89fa3d4005408006cd064e84803c0803a2b01be1c80aa08219803ea091c20700001480e4a2de1c014a08024c5003148807067fea8001208001b74fd34c800e080f773002728804c082303b000450800e04bbec002a080955d001ca0801832c29000a21f2f340066080004708001390640610052046314006e9264a0017a572194000a305478001208002590123cc803c06e064005408001eb080030501284d003608002bd04e8e8800c5785500048020f40000c08005db0121c88012258f0c00660802f4d003258803208049730030dc82200800fd301bd5c818208027550013f082bc1c69080030080021d059238807408323d7000850803447c0e8000e08003f52d8ecc80b808008e1165dec800c2b320c00023d30c000249c260800042a58b00008,
  0x8006fb0b33f480200a1a0cd00001481260f4048031e08021e9019e5c8268080013741abc482cc4832cc003c080062f00815c800a082f55b00028880325a964c006abada10000c0800d131a2ed8800c6d5a80001403e2e800542dbe30001608000df080040701c8550020026e3c00a08ceadc00244eb9c4000c02054400480811f59000984808004ab64001c080b3a5001fec802c08639c003408059e30023c48068055f7c003c81bf84002e08003f1885408809208ca1400160800593547ff881b608008c300380483720d61b8046801e618002a0801d3500ccb480027a61d0005e080e983002154802c2809b400666be870004208000710f8d7c80300215b40024029aec000412c51c004a08075bb012ad88012080011914e0c4804e0807a9300bca8800608009f5cfb62c800407b45c0042056910001808110930001808020,
  0x815f0b000428800c08038cf006b60802208006074dd714804205b57800c60801c2d00081c809608cfdc100006080020808f990113bc80280602dc000e7444900036080069d00c43c801208000f1033220803624445c00cc5fa0d40034080008302ad8c801e08001390126d88068080364d014558815a09200400a407645c0028080224f00e55c81140801b4100111c810e08016cf02adc8850c08000e528c3c080100801c8d09cba08006080135d00753c803208afd810000b08046080152b013adc8006c037f80014080048b0038908040080612d01a790809e0805395003e5c80780f5d8c000a6600f0002a0c7b840078080330700342c801a08029f3004358807208037ab03728c8060021d7c0004081314d0003e480085892f4003a100001f7e2ef88032080067903c5b48058702ad4001e16abf8000c08002cf030de08050080052724b080808209b33400140800bcb001f04800c1094bc004c,
  0x62da802120807ef7015034809c024b6c03ea0801517000b08802408008154de8e080520801693011f948018047634007e080013308001b705aa510062047e84000c080214f04fccc808e080457f01bc48800608014750e9d848024080024bd7df2480183fa1040086085e8830001788024080035900a0c0809c0801c55011608807209a5f4000408069a3000f848024078714000603ee980018080051b0053b882e819c99802d826b718044a4d707c00240800115031ebc8010c0b82c00320802c9300a528805203e394001e080068310c5d8800c0801e49001140801208014cb0096cc8002080e629002ca8801e080041b00cc648022c815e800480804d2900034880120442bc001855a9940020080091d0060ac804c08036e901557c800e2b36c000180801b3b00f2b080040807aed001ea880020a9f84001008001afd3467c802a14d9f000560802ba9003134802e02d7380008,
  0x802b4b00094481f20b3ba8020408000a70404f0800692981c000a08cf259000030800808008a5069e00800a082b24900009c804e08014b709f3308018080159100d4a0802c1a9738002e0800da30464dc807866288c003659caf0000e7d58bc001c0800cf102b05c801e0800445d85b808048036d50009c0309d8007208018c700e6f480081075ac003c14099c00a80800aab2518fc859a080228501118880580800f6b025f08800c080011508001af0d6e01009208f850900002c8072080e81b00060880160816eaf00231c80121202b800420802a9d00a9a4806608016130025f880180e902800300800e0900a518800c034ef0001e3fa1ac000e190d780022080004726c64c802a0bc1c000060807f430124448002030ef00082080020bcd827c80420846ff30003788054bad980016a0809dc300566c801e1000107021050801808343b70003408016c9c624009e080059f060e488100,
  0x43a7c001340805c2900933880280c3678001408002cf073120802408011470018f8819e05741c01740295640010070bfc00120931a43000030803275cb740066091000009a0931bc005a09c078003008083d50003a88060080030549b138803c25668000ea08005b300aee481be38d95001da0809749003e8c81d21431480042080752500890480320b52d0001c0805675012978800c080201d012ba08018cc2df0001401bda800487df0c8005e0633840152082ed9b000248815c08012df0042e080a8080150b019630801004d37000180d9e00004a0809ac700713c803408074b900e7fc800608002394102f880bc080cfd1002480804602cdcc005608008ef0018b880b20bc40c001e08d99fd000018803e0805e31000344815a29b1e8001e598bfc0008081e2f500187c844806b46c0030153174009e3d6d000072,
  0x138744005c080226300e434802a080c4f100618880660800139080019100bd1d005808012bf00a29c80246a22f4000c080002910000ad0950c5001e080d96f002fd08084c54ac8007a0800af1002f2480100cc204002601e8f801087a35180034080061100d830816208016f71417bc81ce080069d14cc10825208017cb2621c4808c0800a6f299734808ad9d66000c408b6abb0000a881b006de48006e0245cc0012080c8dd00018880481af06800341b9f00003008033cb004920805008000df08000e9015e0100547a3cd8004201d6b4002a081af8f000580803a0803ba70013ec80020808af50077a88042048004000a04df70006808013bb010420809c2e6c7800060805f9901972481f00800071aa6c348008080034708004fd009185005e611550006e88457c007e081c4dd0002d8803c08273f50005208028089037f000030802a080020b05247c804a075f8800ba08223150002e481840807d8f000aa480f6,
  0x29a80001c088e7f500010880320800e2f01823c806c0802fc301ce9480d0080160700219c82c60801625032ea082b208001b700e0e480880803541062d3c808c081a02300047c80280da00400800807385014fe480520800595086ee0803c08af06300001880181a69e8001e0800d79299e8c800e080e40b0009a0804c08b9f510000188084b5374000200802a970080808058080003505ea10800808003e563a94080340800cb3020508804e080029501c10480240271a400060b911800320800b29006f7c802a08246dd000110803c02af280016080033b00aecc80140808771011374805407ce7c007c0e78dc0038080109d00127c8004354dd4005c0800869001c64810808008e1002374855e339298027608016a903dc4c800c08004bd01fe7c80764d1018001e080061f00587480440800fd9040a9c80be23bab800120e970c001406fe740034080089b003c3c8048a76ba40038087173b0000448028,
  0x2d00000aecc4d3400f0080006d0800101a84f150204087860b00003c8080080151700a73c802a451d98005406e24000826e384400e0042fd401360800107171f9081e299a3f4007008003a134f2548020133c6c000a15eaa8002408000d3080020b0a6d1100e4080365900fdc8802008000130c465880182b3318000a080010f4e7074801a08002410f5ff0801613ae2c001e0f1b48004208012cd008c4c800e086188b000058811e0803275006abc81d60ce9e003f408000bf08000f1044b3900360f6174004a08177350000b8807e088f1190000748042080368003c08003370208008054081c6c70002c880280804c7f006708809c080028d4ff830800c0bdc780006080e61d00114c800608014cb128e2080080251f0007043ddf001260b802c0110080040f03929c801212a0a0000c0804efb003c288072080166f03ce84807c0800053080043f02ebcd0006c4c0e00044080040700ee88800c,
  0x84922f00015c80f69d1778000808d86c50000388004033c0000082961700040466cb0001a0800a7b1aea3c801e61b700028227b9e400300800c0700305c8030277f4c00400804bb300c63c80201ebb04002e0800067300de0800e080556700505480ae080018500bd08800a0807aa50083c4809608002e701936881f4080b4c1002980816e59e6cc001c01ed2c0026559f6000040802653000888802608001b70f845c813e08000b5020b7082581e686000160803029008814800208053f30097d0800408010c90fca68800c08004c10098d0801e08003772affe4800e40c1d80010080e27900070880120800c91001854805c0314fc0034027edc00c00804e350010ec8078080443b00132c80323b794000a008006bb05f5808006080055103c1a48018083542500036c80181c36ec00724a661000b00800b1b1941708006325f7c001008000e3017cdc804e082dc290008888084,
  0x5a7c2c00360804d590033c0803608006df01df648012080259d02cd3080b40803707019c0880a2080031d06bbec80120801f9901b12080c00800371044a608030141180001220591400607a62bc017a0803fad000a98813204e23400ba080013701deb0803808018b90b6c60804008004ff2d64e0801a0803cdf00b46481720806c8f00c28882c40800a3128af40804a08c2cd700004c801e08001f3008350805a0befcf900000480d2080eb81002f6880305a2e18001c7a2980001a080008344e57c8064080351d013fbc804e080051101228880200802ec300ac2880060800cb5262fb4801c39c96c000e080004304d52880d00d8798000e080048b01493c8006080001d0800679084081001204bd4c00668818f000361905d400c40807169000744821606d350002c354688002430bc30001e08000f1020d7c800a08003c709e580801208093f7005a24804408013493a7bcc80280b313c006608302db00091884da,
  0x80042d005ad8800c0805fe3005eb0800c0828a8005c9b6660000a080664d004044801208017ff0051d882b808093010040c8821e08044fb0236cc8112080017508003050118f9027e259f1c00c608028df005ff080124f82b4001008490130002348024080075700657c8030082395f000f54800e080314b000fe880280800a8101f578803c5f0880000c0800251080041b00b0590008080a291000278801608021a10710f4802c0800125080018505a0c5005208000494a9f708050111c50009a0a5c93100000c80860812d0d003370802a08004eb0049ac800c1613fc002810b3cc0050080018d2e1e3c806c041dac03f02f46140004045684001e08005e76f7ff881020814ebb00021c800e08011270076a8807803ef48015c1b6a30020a416ffc005e082e64f000120800e0803413006dcc80d206bc20004e5850d4008e080044547daf8804402e2200048081a083001c90802a0807243000a4c8018081161700041c8010,
  0x10199400181df5bc0050080085100df9c80cc08023bf03155c800c0800fd10030648082080032b043b6080ea08026c300b2bc832602aa0000280800dd5019350804209fdbc000e08001510e18f0804c1a92f8000853d9b80084080051b3066a081180800683024bd08186089c3cd00003c81c20815a0f0001e080540841167000108802641e7bc008e238770004408021fb09c9b880167c892400860445f00006036fac002408010a514daac800c08077b90007ac80601ed49c00100805eaf00eeec80785dc1ec00aa048c40001008000a34dfb20802ada961c03000806a7b012534809e080fe7b003d1080600802735012e5081300800bb7008e508054080425302b00880563693c402400819dc900021480120c1f58009c080675b004ac08138080002f080011b07283100720802e370008e48024080187f096fdc80220811f330006608036094397700000c802a23f820005008002d705b400801c,
  0x80a4ef007a1c80320f66d0001c089bae5000018804a0800283010bd48448080df33001efc81820800acf0f9590800a92076c00260801b2f006cd0805808005fb0601808012080016f009b34803c08003d118fb34800608056d5011568800e080022dacf55c8138995cb400ea349e5801680801e71004978800a3078e400c208b88f70000708138080230b001220801608123df000cfc801a02a5c0005e080031300663c800c01f25400180800397094f2c804a0804b07010a48801c08000df0101d080ae04a28c0026a2a9580034229860009c020418006e0818c2b00017c811a09221802aa080037143329c8054530c340074541414004c03294c00cc08336a90000e480f60800fbb00df98802021c548002819f0980026080008b08001251be2fd0012080049d06c988807c081a3530001208044416f68012a0800abd0027b48108a1448c001a080092b59ae00801808005d100a2b08016,
  0x17cc0c00b4080dd5f00400c809c04917402d00801b3700107c814e09ebd910000188008080413b00105881d408000a7068330814408002a500a6d8801008009f7125e088012080c3bf0018fc8084080467900bbbc800e956ec0007203d88c0016082857f0000f08030152cd0000c0802c8700ecb8802a026e8c0006100007f10b498802a0800c9d00c95480da080061195bb5080841bb5e800580b0f58005a0428f40072080080f0c240080380391f000520802ce90012fc814a0e2e78000c0801a2300e3408408080125f00ed90805488d5f80002080128f016b348040080763d0002c480bc1719a4000c054d3c0018080a3a9000434801634e6a80048094407f00001880060800971358bcc8006077c700026c13d54013208dac000ae089206b000044804808075a100196c821c08000890800161043c0501800393bc00b4081d82700016480100800c410c8d6c804e1546380012,
  0x80000d08005db30da7d0026080b1d3001898802a07a3b4000a0800f47001c2081b608068b10008c4811a08005ad07c74082ca5d4fa4001a08000d3036a8880c034d06800120806673001fcc80a20645700076080cd4900012c807a093541f00001080e808000d30581a0801201da0c0006080468b00b1f08032ce135c0048084040300006480120803eff0004488090821878015c08001f7024040803020f960002a46344400640800167079f2c800c75b69400140805d19000cac8058024324034a08002513673c08118056cd000240800281199f98826416ad0000fc08323150003a8813e0895d1d00003c800c0897de10000548020087ddc0040444e6400140366a400060804771017c808006c9f784008a08077b300e2a0807c0864beb0000d8801e6d3e6c003c0806d93001dac801496b2540006080044f00cc80801018c2a00038149650001c0803ad5008e9881fa,
  0x8e69840058080010d081774801425ee44003c0b8bd7100000480100801c270475bc803208180410003a0803c057f98000a03f1bc000c083c79f0003fc809608007c300be508084081eb5f001368804227563400200802b1300c01c801608013873a1898800614031c006621de00007218cad4002408005276c0c3c80f80355f4013808015c508c80c802a0800fe90011e0806a08115550009848014c2edd400340804d8300288c8086a1de5000540804dfb012118800401e3000012082b969000294801808000490359648018080030500753c803851f88c0004193dc40162080013d27fe40806e081bd510003448328080b6090003fc820a08000b52b3200806e2db03c0030080ce8f0001548036cb7368005e0800d850b36c4809c6a653c00f008002950e3f4c81d0067c94004c084564900009c80320e20880018d9f0b800160804261004e8480180806929002b2c8024,
  0x800665abb31080320883deb00001c80b208019b10c9b58805c07763000c0080032b0189508010080ffef003cf080c0145fb000300c4b30001402dd48005a080023b199664800a08002e3011b208036080069d00c804800e04da3800827a3d9c03720821535000690848c080202d002ec8805068b97800060800101aaa67c800c0d27b400663af6a8004e082292d000e8c803c08006f103706c800c080678500028c80360800eef011870800408a1d85000048800808c9767000028807008135610034c8805c08001751577c080240f4ee8007208030e50779ec8018d3a0bc000c7cb3ac001638322000080820b4f00055080521897440074219d4c0034637464000e0800061080022d044c81000a081600900033c806c192fcc006614c718007e08020ed0dd8ec805408006ad00780c80300426b4003c0802a250014c4805050fe34020408065fb01eb148408080a62500521c8090,
  0x2ae3000d2020b5400a60811de50001e0802a08013430d233c80560803b7b01d620800602149c006c0badfc002a0816439000ce8800402a7200002226ba4006c040a8c00365fd428001c0801105002760801208026530020c4801801ca64001e08008a517f730804408002c50067e8802a08000ef0548a480280800cfb110acc80024026e0003008016d91cdc0080520803d19000f84800e0801591005a408088080009d01dc708042080024144a714801e080061100fe10808c080162500426882d0080033d78020884a40802173003310802808002b30ef0a08042080012503885c80301918a40032b7638800880800bf5002a78811408039bf000ae0803c08004430e7648800603e184002a73cf9800320800e9513bbd48058080092b02eb6c801e81d00800320e296400040815a5b000204808008022f701c51c8010080191504373480604fd5740006080d67b000960800208f74e70000348046,
  0x13b5f4004e7b8df001ca01ddbc04780675e4000808be63d00001c800a1dbff8001e0809017010aac8002080a53b00272880427c144c002a1866700010c8b410007e0235ec000e08117d1000248805a080704f009cc4800601f2b800be107d0c0030d8b8ec00140232dc004805a2ec003a0b09100062080417b00314c8036080037380df20807c28f6980078608aa8014c080467f000820821c080028316c4988082950844006c08006b9007efc808408001af19b23480a41475d4001e533000015a15f66c00aa0803ebd00066881de080040f01de2c807208095570018a8803c2b60e000128568e4003e465ac000060832a6d00070c8040080adc300027c8038080045d10774480ae080b30300bc18801008004451f2b58804201be1c000865c684000a64266000620800e4b40b9c480482bb974067e,
  0x620d200130080002b080019105754102368b78dc03e4080103d09a204814a081aa9b0006b880280805d47000ac88054281880000836afd0000a080003b05d744806c08001fd00f56480a408099290003048082036be800c69b1894003e08512b30000b080100f249000200e53f00016080062300a8248032080d6bd0020c08040046bc00054062448003c080605f000360800808008cb019a5080840805db9000788803c23c630001c2bab38001e08032e905ff6480541427ac008008066c500250c821a08000d302544080a8080a765007b9081b203a864044808030010073d480de0800851002940804a4942b400100800b2d57ffe480180800c2500f7148014208c34002408412c900008c805e0499b0000eb6f4c400960819b97000098805227dddc005c08007bb0142cc8052080085d556908800820e1d800282550d8001e080c5db0016ec80b0080177b00549482e0,
  0x80281b013a88803608024d900087c8026098630002a0801a7b05b0c4808284892800420800bb9005a3c818e0802113027bf8816808292b700012882a4085af7f00006080240806367002aa88020080c3cb007a18800c08003010098008024080341b02bfe880ca28548c001e08001f71915988024027a20000c080050b0034f880860800b030026cc80dc01a064004408010910078c480483609a40058019fa401ac0265fc00840800ddb02a67c802808007370028a48060080935500044480960804b590112e0809c080233500b7788006080005986f48480084a2f9c004c08156950005048042080035502d8708002072be40010080a649002154802c1bb09c008804e3fc000e0801105039ec880e4080023308002bd01b08100ee0859a9d000114800c085fe3700003c80368b18e000546a2bb80036d9b65400120800955032b68800e082b9390001248024032c6c002a29ce70000608000c5018a048042,
  0x107268003208001af0f766c801208002590305308070075b10018e113f5402680800f43005004806608bb1990000788134080019900fc108100438510009c67eeb8017c2768c00108090dc89000010801e080a09d00032c809014e67c000a08001bb033840809c0803fbf00064880183f6c78002a0826f530000b4802c08006ad0023fc80460658e00038b6d5f0000c080258100e7e8803a080006b084c9c804aa9fa500088080003d0fff00800c03c0d800b68c35e400946fb75402ea030080022c080564b0007c8809208001b1080033d00b8c50076080062f01ad78802a080016101f0a4805a087a5000e40800f950c14e88144080e0270045c081e823a410003008070e5000c10800cd6814800160809d55001e0c803ec0c9b0007808016db019ca0801e08027a7045db4801e02b0a800640800089040620807e8fb52400020a1120000c0801f7b0021f88010,
  0x8000f189814081b008003354daa2083300802813001800837e1a1ce400140a4d7c00a83fa37c001208660470002488016080049d003e1c80320830ce50000c880120800be10016b480187d9ef4001e6b2388006408e98000980f3fd00030080546b000710806a0800ec30086dc803e0384a000300eddc000220866d0d0000248038080187f077f8c800c0809df100a834800440461c0008080074508e07c801c7c9aac001e080f115000528808c080022d155810803c0805ba300bc9880a814ed98021408020c300ee20838601f7cc03a01abbfc004a0897579000100802810a250001e269cdc004408003f50160fc80060800f4f019b20800a0af23c005c22630c0030082e52f00041c80226f1050002a0800bcb0236dc800e029000002e08008ef09ec7c801809c4ec0002080004f0d38108030dbf25000280803b9b0503408014081192f0008688010,
  0x800dc7009458863a025c14003608005ab33be38800c01eba0001208004090a23cc8014d2a414001c09fccc005411076c004ad6436000900800fb3005080804c0802ea30014e8801a3eb394004608015833169c88014080094907ae0080240800ae50024b8802208003d134f80c801e08fe3b100001880ec08001a30442a080403bf0a00026080125f000d3c80120ef150000a0806427005d8480260802921000d10801e0810d3f00304480b80a9014008abe2d5002ee080b25b0039e483ec031c9c003c267d94001209850000460869ddb000204806208012fd000eb08012add974000a08029e300466880020810e770001f4801e0810ec1001298800a08008bd002364804e0800b89023598802c09f530001203f7b4001c03027c00b60a6658003a5642040024123f9c0008763bac002808155f500084c8012080058f02c628805c08372c50001108058,
  0x803605004cc8811008149db0000c8805440e56001d208002cf0183e482de0801319001600801c080258d006348809808002814890e8802808011d70cb1788056080ae710030ac80587ab374007808009e302a5ac8186715dd0012e418e44000c0813cc9000194802a02ec18006c08009050ccaf0803c08596770001488070080032900b688803259e5dc0010274944002c07621c00360804e3d026e1080100802737029970803014187001e0080236b01c590851608000df022cec8018080152908f184801408100f1000ddc801e0800c5f6353f0801008065fb007ef0806e0801c13000f3480360a6d2ad000008804008010af001d5880062a4d04001a100011936d478804c080184d003ed0802c08031db003008807e08175330002e480720800337076e988046080026547919c800607b2a0003c082939f00007880a20308dc00b00803c1f003734805a0c1f10002aaebd340012080006708000a70baa29406016c7f801e0,
  0x80df01003f18827e6fda9c001828a95400103f8d24001e1000265204720802608000a3018bd480c0080044500805c80f0094ffc00a2289370001c0f0ca8006818617800100ed468006c0705f000cc081143500013880c008003599275888044530ff0000c0a6ea830000088018093fc8001608018eb0f9114804833dc74001e050d30002a098a26b00000c805608b0efd000050805808003df048ea08014232718020808029230023b880ea08001fd01245c823006095c01680846e7d0000bc8034100001d08000bf24801d008a080127900d128803208163d900014c80de0be35800423f396400460991380054080253d009750800808007cf0032c0806601deb4001c678b7c00300800607bef104801403410c0130080049300b6048078080128f0093cc803217d100007e02fd14001e080064d50fcf88040080120d014298803008000c70800125022f090060,
  0x80535d003a34800408062410002f48152280bf80024129550002e5f60c40006080606b000e888078080038f073de8804802ae28006208005cb004ed4804608002ab4cc278808612d27c00107df76c0030034f2c001a30fc98009c080a6b5002a8081840800c6d09f6d8818608001f7080020b05817d00e00800b1b002aa481f20815d2b00066881f2080164511855c807c080848300035480a8941394002a080240b000be8801a080c499003ddc800a0800305b94c0080325f185c0004080576101a9c4807e0800d8b0686b880060804c150017dc806201fa4801f2082278f00017c80360a64bbd00000880b20876240078023cf400420804f6d001560802a080307d0074f48012050718003608234190000e4801e08004e100318080ce080326b0019e480e243ff2001ac0805fe3013a98801c023cd00048080047f41ca0080060800dbd002b44808cbf003c0016080886700cb70802a0800f47008acc823a,
  0x8000530577c48058080aa5d00759c800608005b3004e3080180825105000060801a087f7c002e0801369026f70801ea312a4002a0800b7b05ac00803208b8a403b413b53c000a451320004a0cc1fc002e08007cf33b0d08018080018501fb00804e4fb27c0012290f400018080016789cc10819a080c1e1005c7480721a0c08006602a0bc0082080002b23917880120c1a64007808004cf1386b4806807258c00ee081c3df00052880a4040960001008003f504a100800e08c30d100004c805808016af004fd4802408aa4ef000054800c0369fc001e922188001801bb880026180c4c004c4762bc005a046e30006e080338300162480dc08001a308002d704cc75036202651803ca0802c5900786c801a01e050002a08001fd014594801e0201a000285397f000a803228000081c43b000046fe178002414a360003e,
  0x800de50058d081deb2922401ee080616f0012888042080028703b09c803c0801549025954800405e644003c0814263001fd480a8028aac003e065290001808021d700448080100801f01002d6080728e0f740020093a3db000014808e081429f000de080560846f3f00013480e2047430016e0921e5500003c8126092e30300001880089b5648003008cf191000028810808229450006388024080283f019dc0801208039af0006ac8070100002f0d07648134421b7c0340370e240018953acc00120801aad04ab80801202b50c001e26dea0006808148df0000b0800a080193101707c801203d968003803ce9800fc107570001808000951f5280800a0800cc7001a3480c836e26c000ad6744800140801acf213620801e08005114ec6dc800602393800040800df3140010808008007d37d74d0803404ad18011609d82c02400801cf910b2cc825e0803541005a8080ba,
  0xc9d80003808001151baa30804e0596fc0040080006b08000d3306f85002a2791e000143daf980046080036d0688d4805460e7fc004208003550512408024080003b0b5ab8802a0803f3d0004d4807802016c001e080085f019d88802407d97000380197c000061ce5e401060805c33000378807a0800bfb00a90c806406afd4001e08003d7095d9080b01975d0013e0800a812a372485e222ca30000457caf800360b17a400022b3f5800223e0ff4003e1b76780004c42bd0006c2479680042278dcc0014080052f0064ac80220f028800060c41ac002c03817c007008abf401fa0800d3f004010803008016af016970805a841c0400167732b000e4167e0800200800883041e88802208156010000cc8014080e72f006fbc802408017e900260c80528e58d00134080b6b30003e88070a5fc78026c,
  0x8031c3001df080066cdcf400d802bb64000a0f3000010808002094e3e708020495bb0001c02f9e8002abae244000e021358007208023450519c482aa0800edb03291081e0038c700008067d000280130e0001c8080df99000150801a02795c003c080010f0365ec801e0801df9030ea8807208b1ec0090080548f003d348006d314e8006c08010fd003b208016080b9ef0005ac801229f910000803a34000283914d000082244a0001685050c007a08366c10001c0800a0834efd000234801e08005d14504b0802a080006708008e902baf5001235b638006e081e835000284806c0800dd5004b8c8090080040f05d1cc802823f1fc00560eaad800906b8b28005408010e70f05e086fa1d50d40116080ea850004c0801c08f1d8000e084f2c50000ec802e080008b564ff080980277a0004808134c30004d080060801733003aac8022,
  0x800581036914860674b7f801bc080180700214080900634a00060080156702a6a0800414c0e800061f3a94000c0813f19001a7c801208001a500e310802a01c32c003c01f98c000c080bb4f000324800c0955bc000e8c61c800480800577a370788004019fe0000610000b349af34803609ea180024080e963002b20801e08168c10013ec807a0802ec30045d0801c08002650064c880a402bdb0002e080753d000294801208003fd11f910800c0801445000ca8800c080092f1323c0802a094e5400e408018c100243c80302c2a04003c02d294004408001df0800277042ced00280800b290090e4809804018c004832eaa4073c080310905aa44808a0801a2d08b7e8801e08003e5626afc801e081095b000990800c08006cd0069d88026080357d00101c80a208002e3084ec880060800e8705adfc8028076ee400020b5d68006a08016b514a4a480660804c67000ca88026212eac0036,
  0x266460003605c49c000e164ea800121800007529324c0760801f390148388096228f84012e080141b166fc08004080048b003a68800616dd0c009e91c93000e8080010f080014b0dce61000c30ad58004894beb800260810d930006748028092904001a08000890640a88532080406100093c80cc081706300077480440862f4001831f3b4002408002e700bb1c8120034dcc00367e8c80010c08000bf01e258800e01f96c001806c1040018123e0c000c0804cf100433480941f76f400200805afd00fb5c8054043474000a08001df6f02d08072080028d0690fc8066080012503b40080b452531800b44682d00018303f00002408ef5610000188096080055d0080f4801a080069d01e3e8801c08016d903c66080321479440052080020b065fb8805408046d5006c90800608005d500693c8066c918d80026040024003407dd9c0050,
  0x80b687000144801a17299003105007f0005c08001af008d6880640800b1112a890800e18350c003608004d50e0b5880160801b4f07a4548044080013339c974800466f7a40020cada4c002e08016e5019d70806219f664007c02606400060802beb024fd88042080164f0e541c808a0800191032bb082a008001b1011130825e0843813000384800804c86400420629e0001c08053fb009c48801408000b505a100801e0800fbb0ee40c809624cd88004c080009d03d500802c08b11910000b8801008005db0223388054080166d2ee2a080241c66980020080025101d2b8804e0806631000634800c357cbc00b205cc4000200c530000c6080c1730003dc809a5a6e40001e08379f30000548128080e915000ff4807208004a90350b0846808007b515c200818006f500004608077050073ec8024080025704662c802a08005a76d24088020019e28002e2c6334008c6b3d340022,
  0x8023dd002ce8809c08000590800119152bb100aa10417c008202d258002c08000490ef48081d40812d5500054882aa021c6c009c0808c3b0003fc806608041e702e380802a08a57c006c0891ea90000e480241d21ac00cc0800de50075b480260c5378002a0800821120c1c812c053eb4026205c6880074296ef0004008002a508006cd006ff1001e0800cc77fbaa48074080244100232c800a0a56a80006080062306272480360272a0001a023e0400040800ce501248c803cd63be4003c84b274002c0243d4004e0833aeb00028080f008010f300406080a81032500118080479900d860805c080048b0118788082080091d00738c804e080130d0033788042081977700078c810a0823d37000230842c080492b0007e8802833e448000c0801079446b508002081ad31000c1480245ab99c009c0803ebf00046c803a0800209012e888038087277b00018880220800a9f3191ac804208005c9012540801e,
  0x80018d16326c803606004800420800869320b2c805a08004bd01cc5080440b08b804440800b23007a8080ae08020ab0cae34824414bbb4001e08000f10dda60800e5844c400642151b4005c19c7740004b5095c005408076db00024c80180376140038080118d0c56b480161cbd0800080800d3f010b28c060026468016c080440b000420803e029504009a0806b570007b0801808020b91418408036163a7c00b02260940028080035500f60c8042325ce000ec0800265052be8805808045f5008e6880740805c6f003f1082100807b2b003170826a08041150007e48162080a6f1000fe88058080059900a908801e08182c50000e4800808b040100001480120ac434d000008805e223f14002a162d68012208014b1007f7c801231f1e000a80849c6f0000508070080087100621080300800b6f2271308012bfc49c00b443f8cc001acb29f00112470f4c0042,
  0x806965011eec804e03fa98002614463404260801c4b005d7080347b8958002a0844f290000fc8036080364d044da880c80800cb5001958800a03c144001e080094f71a588800c08000f108001f701a8b1000c0800ceb70c248800809128f100002880460806283006fcc800c1eed2400080801073001e64801c0ebd7c0096785670000627804c00380805b49008674803a0800a85008b20804279152c000608001bb080043f009151003c2d0ca800360805471001bb48042083adc5000348803e0802f830010b48070318edc00420803e2f0036d881b20802a5500187c81540d24bc01700803a6d0297bc80ba08024f7000658812c080465d009bb08024023038004c3428d00020081c4150011508066080060d6b887c804c22fac4004e02bb90001e080035b00d464809c08004930bab4c8018080227303f984803c08006df00282c801a08062ff0013a080283d20f0006c0800f950872b8807a09cb0c0088,
  0x801229007368801e080017f00c384804a4b5f3800527591440096080007f08004550543a9003ecec0bc00280810a8f0008dc8050415d7400a8080121d0213a48478080159b08124c800808008f50b9774801e0821fbf0008b0809c1cbaa800060800101015484804c371ff4000c2e484400420808c470011288122082ae05000094811ec9a578017052e5a8003424ed30001e080eee10000fc809299ddb000780ce2c0005204c3d4001208015d7001f68803c0801e95009600804411e918000c08001d34304e080a81f11100028080024b08002a10078c1005a0801ec10058a483bc0d7b3c005416a2ac0006080022d923c20800408018b909b71880681f93a804ce08007eb031dec804e08052ab0005f0804ec8532400160800e872be558802a08016250c642c802a08032f90025e0800608002d74720d480320afff00094080dde90005e88048080d09f00070880200816999002278800a,
  0x801cb5150cd8800c6bee90001e08035ef00c6cc80ec0800ef9008624803c1378c40046080738d001d88800c0802fb3005700801401ed1800480aeec8012a67442400a80801a3500855c812e08223c30003c8836c0801f01000e30802e98add4014a22668000c810561000100800a3100ab908002a577e4003008002ab01d9848018709ffc0172080055d04cdb8803002251800267a60d40046a8a020008a08025e10009b480d80801e491a379c800eaafec0000c0802c1703c488802a31c9c401000819085000144804a951bc0011e6ae0fc0054080006d5db88c801208012fd072fd88054081d84b001a10805009784b700001082b20818b4006a08002dd1a083882060815529000134802e0800b5701c0b08014068a68002e080051b00bff4808c080007f02650c80660a681bd0000088120080098f004768819c06edf00030057b700018d8ba60003c,
  0x80299b0035f4805008019cf0032a4807604db3800500806f790006f88078080062b2600a8800a080739f00807c8044087968b00017c802a0800ce30575488034080016197b63082ac0800a1f002d18803e05260c000c0800a5757fa048052080041b0c65a0807208099af00156c803c02f3f4014608002570196d880120801e9500c95c806c083a8530001f4803a08000ad0188e88318080002b08002c5082849006e080048b082924802a080059506165880a083d8b801a061d36800280965cd7000018800208001d3008f8480282afc9c00140daf0c00183cb59c002e080024b0b42d080140e2d3800640809581001860803e0805fc5007264815008002c51f75f481f80800751005cec805a4c3220006a01adb4002a082a479000438805c083a969000440806a0a7a24001408027350da684807e095738027473bd20006208000bf0f125c804652611000360800cbb27bcdc8198086b75f00018c804411ac4c0052,
  0x394b4001cc64c2c00240801b4112129c801a0800295588f58810210001850245b48418080028d01082480c825c8bc00407f56b40044d49dac003a0813c1b000168805c1f1d70001608011ef06e25c802c08032ad000ea48004054b340038100001f6d71dc800a08023d5006d808042024d440030290e74000208058b5004f588018080d96f0001a880160876cc0012082d8710000a88090021dc800800f04d801541bd7d0044601cce4004009364410000248006080df5b000648801e048a8c000e0800d01034e20800a0802e370005f4801e080092f028890801a081ad23001444800a0801bef03f708804e0801421001164808c0801c8d1bc9dc814208004e10052b081467e32cc00480a2d0c0016046188000e094a24008808004c707f8cc806c081090d0040148012713220002a08011390029348042080035bb74d8880540811135001b6080140a614800ca,
  0x4b99400760805cbf00dc5080440800655137df8800c01a090000c0800e4b1a9c1880460802f7d06b664805679724001000865d410000c08008080d98b007d908048096308100002080281f44f000e023f810004808002ab00b18080520802e7f0006e480c801ea8400c0082e9c10009f4808208003590195d880082353a802743bfb5001e208021350105d4803c0802d43008e3c810002f2d4033e01da080004080014b107c70804205f22c00180801feb00ab6c80120800e570093a8804412c11000041de518007a080019900e8b4803c0a0684009a0303d800029ea5fc001808015b5005374803a05ef200066083e1a10003cc803205fc90002e080013708001cd06aa05000c0800241073254800808701f900015480c6029aa000246158d800ae0800cbb5a009480400ce66400f28bea780270258cb8005208006470052bc800c2028540020,
  0x1d71400067c7f18000c08011a502ea208010080b8b70009c0803e080020b1981c480280b1bac002022565c008e4edb48001abc01ec003001a344004c0800151016cbc80140801271002c6c801c04c9d400385924bc0196080004f0800065053f110038591a00005e10781400420800955003fc0800203195400121165e800122b2be4002a08008dd1caf208076080258100798c804a0800761026620806a90a4c4005c175da4002230c7b0026a080a2c50002648020080594006a0826f21000528844008081890090e8803408019cf005a00802c8858c8004e08025bd02d0bc8064080152b20dc248002185a4000125189a400a608046010005d0801e085643d0001ec801808034ff038d548098080489703904c80420800607ab6cb080e808008bd2dd560800cb631d800b4080229d0802208030977d00000c4542a80008082e873000418801e,
  0x16df9c007e0f92f000308cdd100114086b23100021880420805ddd01f85c8010023604000c55dd2400620800c11003bd880660d7c2400c408906401c20800c8300135080d8080048b05d1208260235b2003b43ec2b800360806295001594801008000b3056cac802c08011c3015efc801808033ad00070c80ac08037450759cc802a37a14800020800653c02b54804206d7900004080038b016c0880240646e0004a0804e3d0016dc80d00f584400122071c8000c080031d0107d080380800f170040c0808498f73800122329c40096080024108a2a880401265e800f26c8bdc001e03d6880022080023903318c829a064b3000d84435e003ba3a809c00ae12ce70010e43cd34003c08ac699000054806e0804f7501ac6080540801b730301a8803008aa1a1000028800c019ac0002a06425c00b23719580002,
  0x1eb5500042080425b00954c8012080a1c5005b088072bc32a40006019db8001a080098f00381480100800971005fdc805a199fb00078080015108001b10b6d0103fc080085902596883ea1f689c00020806c730105b0803c0c8c6800100813ddb00025880c80801bc5000d48800a08000f1025cec80360802b9706c2e880320e201c00540801073002644800663481000182cc440002402b14800300959180042083305f0002a4809a08002871019a0800c0800059083c888026080b0870068a4806402a7d400de080010f688c08802c028220006a0f417c00960418e001d692dc1c019008495cb000264818208016a9005050801c07f098000e0855669000164802466be8400461d3f8801b0152688027e0801a69036f04802808034af00522c8038081666d000ae48030454aa40016080fd99000300800e0807f4300aebc80160801607002f58800c0808c6f009ea0801a,
  0x805fa1000a10806008025d90068b08012080025f00e6d4800405c874001a0800fd10096b080b808000c5164b20804e08001b7602cdc806e080835100660880de080386f00361c842a080287501b8b88156d9f47c00d40806e7b0002ec801c04527c0066bce500007a292db4004208010af19e3f88052052df402101a9ab400260849d6b00017880060806217020b648004a2f9e4001808007610093b48098080385700586c801c0243fc002045493c00060808d5b006680801c0a5c78002407e00000fe082244b000274861c08001751ce66c801a0800301080044f00fb7900180802c770032d880061423e40036080063d01d4508030080048b00c53080580800edb00c660802401ac88009208b9dcb000014804e0801f99003b48806408001a308001fd0ce97100f2d0c9c4004608005c901c7a0803003a8c0001403f0f8000608003d15001d4805406ac24004203bf20002204974c0006,
  0x8010c90a45fc8012080107901ad88801e0802c8109ce8c80ac08008f9009f6c806211350000c602401c001608003c7011508867a0800083080010102b1a5000a42b64000020801f85127ce4802a49148800240800c954b1820801e889e94000443122c00200280cc000420d1140042063a50002612692c01ae08047cb0315a8800c080f1070024f08030061110015e086c36500005c80526ea270006008031c70086108030080cc19002010803808021f5000680805a0800779d95f5c802477b58c00784d1a3400b40800a672fc45c80726381c8019808017e900ba9881b4047af0021608093a700810c800c08065b901ebac803807b28c0046040470014c229ec800c4084d705000030802008158410023f0800a08000c708000d301ad9d0084080210d002d54802a080137b005ee082ae0800239c6a6c4800a08025130e05b0806206dff400062c3f600028080016f00ad108050,
  0x2905a8004c0803383089610809008002390b1e1080c085fef0007e1e9dbc004e080a213000df8806803dc580010080003d079b1880b41891e0008407f1e800088d62c8001001b078005408002dd0bea40802003e080018403cbe8000e04fa5400d263614800280801d23011a78801e080116335211c8038080244d0c742c800a1c639800501777d800240800c83002140808208087f7001d94801e08011c5048480806c759e58000c0807a9b000930806c0802bfd014088802a08012311574f48086080016f01f89883c408005810196b0809c080351d00118880d8080128f02ea58803808006fd002d28810e14af6400480c2dc97000004808e0806ee9000c9081aa0804fdb01110c80cc080793f00162c80148649ac004608006a10021f080140800b5700ef988010080052903bcb8802681f2840022080036d00d788806c1159e0006e0810da500094c8046033798003e,
  0x801619005630800a0ca0ec00e4080033700b42483c2081ccd5000bb0801008012970028508008080062b005ae080900801cf90167c0800a080083f05db64807a1b74d8007c0802441000fc0806e080f60b00043c80660df3b80004060c9000148dfd280072806e3c006416826400c00824be100056480724338d800e00800371007b288394c565b0010203dbcc00320801591000fe8801c080125f066d508062025a2c000c080ae8b005c44801e0b7e080018080011b01cb68800a0467dc001e08001c100a608801e047de40044080004f08002bd1c19ed001e08053f3013138802802ac780110032f0803604f63780004453000003008004551b8460801e3c21fc0014080eec10012d4800a08001751270c8800e080155f058bdc8010042b9400080806571000c4c8006085f4070000d08022080263b0019d48074aab2ec0204080009708000a301b27502701c10e4017a,
  0x88b5eb00005c80de0b0d880004099f300876080335f0025bc800c080090552cc4480200417d400540232c4001864cb1c002aaa65a0002e06ce9400360800a21001ed880120813feb001b54809c2600c40014278dac00040802f4b00113480980800fd1013f7c80100800377548c4c804e04ab20000601f4940060080060d6474cc802c032174002425cfc400300a3ff400820804561000b10806e1fa534001e383b180084080088348a2b080660800c6d05de8c81a4086845f0000bc8198080013d080015b05e72d021c01a3ec035e0884899000048801a080085f001ccc800a080264b000bd08048080003528d8e0801868ac30001a080052911b2648070093776500002480780acbadd00000c808a080127d003d6880260800a7504201c80280800f29007f7480420800dbd0cbd788008080015b21d8e880700e3c28002c0807217005210801020d51000360679a4001a,
  0x141d10016c1c7b38020608016d32a274c808408003353926cc80c40ef4fc0080b3461c00fa080062f0064388188062318000a0802593000d5c80080803ec900127c808e08000a708003e5050d49002a1968fc00327d07a000640800419187c38800608029d7003144800225fe68002801cdb8003220f06c0082080163300c3f0804a080060d00a2ac811457e66c01240221ac003c080028d011424802a04c5c0005007e460000410af2800726ccf6c000cd1a2ac002c0800bf5009a9482680805d67013824812c0802db3001a4c8054080c8e3000174802c0800133080013700cf7d005a58b638002a5a8464004608001e70259388042081d7f7001734800808756eb00004c803c080753d001394803c08028db0024d480060adcbd700000880120822c8500040c802e080029309df98811a03cec400307b0c0c00020800d8b0d9ee080280dc7d0002061a290007e,
  0x8063d9000254801603e49000300816d29000630801e080011508002ab03a25500420800035080025f367411003c0966a0b000018806c0530400012707484002a0d2be8000c08541610000308018353580002a080093501bf6c803c08000b3018f9c80441c786c002e41b6b00018080277f00cf60804208376010002ac80aa2fcd2800103220f8006e087ab400400f384c0006080481d0030c0811a080222b0dbb3480bc0eacf40210320144012662dc8801ec08010210b1ef08006081152d001d9c8004080018508004ff01731d0006080a81d0011d0802608008a523976480101ad6e4008a0825a2f000cf0802a12b9dc001808005fb0fb46c80060800b03009c60803008001b11e264081f423a45801b00801d870fb0a880960805e4900b30c80040800065080006b0e00f5000c048c9c00c8ba0d9c0070020f7c00060800c414dac30801e08018c711139c805a0800397009b40800cd0bdf8008c,
  0x114d98000808002f90970188052080ae7100390c820a080a1fb000450803c0802c17014958805a082ab2d0004a4800e0a059800223925440050221a340042bc59a000420800a8501ec3480040800fb32dd0ec801e38e2180020082cba3000b6880de0800a3d0059cc82822622e802a61a5c6c006408032290574bc801a08037610592f08024021f08017a0875e5300004c804c01e8f4013a08003a9004b38804608000c70800175032de5004e6d3260002a08031db01d10c80600a1d11500000c808608002ab0083c0803008000c701996080be080253d052ecc80080806f4d001e2c8028096c0a500000c800c74ed34000c023b14000c080a7b9000324801808142b50004a480960800125080015b0d93e100540410e800120727a4004a02ee80000408008cb003288801808a65c100001880c608011c506c78c8012080014b08004bd00bd7900480b6d78003e080018505ee2c802e0800083080008b1273b10060032df0004a,
  0x83ba280038196b68000c08030fb088cc0800a0800b890377948048080074f0034a48056080042508005f3003af1019e023f5c012a0802bcd0104a0802008059450024a080a640abd40002080047f0048d08004080082102d79880501c42580012036c74004c0804f63020d2480f0080012569be74801a27e558001cc59be00182033c7c00040812973001ddc8014030224004c080006d0398f4803e08107c300039880f408032b708ca908056cddd7c001e1338c80034083b34d0000608120262e6000ae08000c5080050302496d00146f6d24002e0800061124f8080a82699700032454a54002a08003c702feb880041129500056083410f00006484d8080083f95e7dc824c0806553000444802c08096d10092ec800c08000e95bf7bc801286b56800ca0832c4500006c801209075000445f0488001ec25394005408002ab00b34480180801df50574fc8054065b84000a,
  0x1b09c4037c3625a4006208007db0175a08004a9ca5800144700f000f0080152526ab30808a080267b00bfa48076087b4c3000030800e0800fa1205e44802808005d5002afc80d20801aff0bc580803c3a840800240204c00020080025701a1808040044a000026080bfe1003a0480120800329005c30805417330803480800a8b0646888024082af130009108028053340000803e8700022d9d664003c1a648400ba0837c69000180801808004bd42d230804401d038001c08008690094b080060800905002bec800608003ad0c0be8806608646150000cc80240806bbf01a99480b40aae8c0084080008b080051503267d000c09d6d5b00000c809c03a9140042080240500372080260810d53000b84812c112bec01ea080016710582880b6080137b0b1d048064080023b04ded480060a17480062080ba070037cc801e080442300d37880de080433700616c805e0806fcb00a8f081da054e4c03ba,
  0xaade580020080ac5b000db880340800a670017a0806806bef001804829b00082080094901599c8278081888d0025cc8018080c3e900509c802a08005290075088072081c8610008b4800425881c0078083898100024c80147368940042080a2c50004908046087011700002480787913f40018080340f0005348032073100002e25dacc000e08016bd0036f88040087f48001a08087a100a984809a0801159359160806608010a33adf1c810aa5f14002dc2e698801ae081a1f100039c802a0804b130011b8803805e67800040809caf0007208006080164f00b3c4801e1882380008080470f0003588046169c2c00202173fc00761000017191850824e02e90c00060a3e68003a15234c000659fe380024087489d00006081b80803fe9002810800a030414008a4e442800022a951400829e5440008031acc00076042e6400bc,
  0x8b63bd0000788012085e8400c8080a6df002d3480062674180046a10c64001a0800829041438800a809e2c003c2a9054007834335c0078081e6610005dc801408d035b000014800a08034bb0013b0804a0a1c74001c204ef400d20800a6f007a4080c67eaa7c001408078d90045c480fc0348d400580ee8cc018822634c0058080d9ff00443482fa1a5dd0001a0835213000454803c9d7b8400660b73b80336825b14003a0aa2f800080804603010228800408002f9c4bb40800c087cb3500004880140809b770002008024080048b009f3880520802d3b0009cc800209adb000e2080014b04430480180803a2b001e54801e0801639000de080320b3da4001c33da7c005a088a373000030800624cfb400a2081490f000b4080d20808fb700300c800c0a3e28f00000c80060250c8000e53575400c0065bcc00b4cb35940376,
  0x800565004460802a080262702ba84800c08009a900241c80120581b0002a0c176550000048012080202d00be28803c0e93e00084080043f080044500981900fa0818f2f0006fc80e6080144508e2f882261ccaac022409bf8c01c0d1703c004a089410000c0b4e9800360803fbf004bc48034080010746233c802cbd37ac000a0803e6300571880c80869fa100003880100803a670019c8806e02cbdc003a0546480018185f580002081036d000b448028080122b01a1fc807e08012cd004038800ec8b42400ee08002f5030ae0804e080074f09342c80084a326400720822f8b000670802a349ce400880803e41001c5c80f207c8b800fa88ec9c001408461d700034c8744080e639005954800c041f54002e01d3d00008080d3930010a0800454edd80006243a2c002a086028300016880020f76240028080826100314480260fe858005a0281cc0046,
  0x7fa58000c080016f08004c10263a1000206a7cc001c28a4b40002045520000a080363700059480140801d99002bc4807c0800c5b01784480480852c6900030c8032080004f2017288096024e8c00180801b2f09c86c80900804d51037d14801e01e5c0007e0801025002644800624a298007c08118810002408036080010708001d300df75008408018d1005c94806c0818451000bc4801a872740006c0801c81003358800a083cda900009c802608005ab029248800a0fffb4000e083210700015880400803103001398809209dc1c00e2080010f16afd0837407c0a8001008036e3000708802a081177d003c24800215553000245922e8010e04775c00a00ac404018001e72c004a08000fb030ed880060c496c0046080678500bac080a80800b1b010ad0808008005d50fd57080360803b89014a44801c080446f0417cc80bc0850b730000dc8078085057900017c8040080c46f005b1480ba0b2c500008,
  0x801639190628807e2c516c0024113dd4007208019db135b808024080109300d95880840819f510001708012021c640016080022d02dc60802603316c005808002a10c279c80200805b79007904800c110ca4002a08124750028a8801c08395cf000300804eaa79cc00080badcff00000480520800095080056502b2f1031e080025f10cd94839e029a5803521c5a740060080004f05ad5c8032ad2190004e080362300365c804c23b104001a08027190041788016080460103030c8008080572300689c80300800ab50022848006090f3c30000208006386fbc00048078f4000608002ab45dbc08008080015d055ab08036a0cdd4006a062190004a0d6f1c00120800089111188803608043ed02e13c80b8164a6c000613acd0003808011fb0060e0816682c8e4048c083e15300018c82be9f618001be080f9b900017c800c0800d13002e0c802a237268000a08038c900054c8006,
  0x6c515400ae08018a71c4f888014083c0d9000110803c381998000408008831ba6b080960800259080030500b035001a0b6ab000046f07c8006c17e8f000480800827001ce080ba0801c811469c48156080006108001e70837c1001e08008e9004a4c8012080061f7b8520801a6f25cc016e080016102d550837008001010ef1f081e80800199013660806a0800089064e6c80060800f290056408012929c04000c01d6dc0072085d5b7000060800e0800e75002164802a71525000e4080011900f8f8800606bf2c00368738b0009608002a501507480280962ff700000c8006bbb5580062d884ec0096029b880060079cb8004c080009508003350ad0a1001e080489b00087c80061502e8000e0800b1518a64c8046033e7000260800f4d00ab64804808d41c00120802897008ad0801c0518880084ccdf5007e6080955d00077480b4081270d00045c803252cac8000ac87a8c000e,
  0x1da88001c79236000e6082a683000c1480104fe68400260800ab502ed98800c022eb0001c413e38001a080a5fb000f448028081c22500051c8048080ca390005dc803c080580d00d32c804e0803373017f1080960800061041214800e02bb08000c02d8b000400830d004bc082d30b0007f8802a08001070800727015c9d021c74934c00601fb99c000e0803edb0013d08024080078b002ca8803608000b303086c804203ee78004608004b115b964801a08003470059a8802803d84800560805dd70004c48012d97528001008004cf01552880081f4af800841cff6000100a08c000203d4b00004608053ff00147c809e08854650001188234080f44b0056b084ec1b46280036080044502b8ec8064086a6b500002480060cb2980042080006d08003c70338c500080800a490078a480601b12ac004e08058c701d158806005a8d8001e08ac291000074804208035a10128f8800a,
  0x60208c003408bc2c000208070ed002560800c0e2a380012084101d0000a4804c080463d0023ac81a0b9e9f40234080444b00e5b480780801511001444800a02ad20000c080017501b1988084080a7bf000480800c080247d01ae6880720d8a8c007808001610180fc823c08042550097f4809004b6bc00c4020184001808034c900417c801208000490673208030080038b04ac408012083b1a300009c804808134b70014dc802a05c5c800140801cb5009130808e0b4edc0068056b3c00220818e630013e080500801a350016c0802a0806899003c7c808a08003710800679009e69056e0806b230026f480200820f0500040480120801afb007d38801c6ce76000120808d850093fc80060801d230008d0801210f83c006608000b303abc0803c08049690007c8800e959a940022037218008c08001990420b0802a0803b2100120481122ea898007e5d03fc010a0800db700c148807208012b900179c8006,
  0x21f204005603a618004204836401f608051d3002e9880260800eb10046b4800a11f5f8000e0bebab300000480ea03797800be08018e50c5a548006021ff0001e8a1b6c0024080735700eb14808459f52c013ec1c938029c04cb1001d21c8f9c001a06c1d8004608004813ab54c80800b536c00460800089142e0080200824b47000140801c08583e7000198801408000e93a33a0804c0817b99000468801e082f9e900027c80083ef7f400e47300b4001c249e7c006613515000980800b2d1e23808120083d05b000140814ed11b1c008c080ea4d0008ec810c0802ac509f21c807e022ab801d001a27802fa080bab5007a74800a08001332288d0801e2fdc0c000e39ada8008e0e469c0012080c17b0002b880320800a93005e3c800a0803e1d010140801e0a9dac00d40801273008d04800a0808eeb000348805408028ed0364e0804a,
  0x806779001794805608000bf08001a308da010030080064d008060802ec738cc000e029d2800580245b800185361d80044080002b08001012d0ec100f0080274d0009a08010080035b011c4080de0b4924002c080690d004bac801c0800c5b368c7c805c08f404001801d3b4001608005db02346080bc15a7080036080052f19149480d00800aa904338c801e13146001bc080013908003fd012559006804a88800e808000e50423d882ca080008908001b10a382500140804643000c8c8058080010f052eb4800204b41800062f856400362e0fa0001808035e7006610807208011a5011d5c80280802303001a34801a07e7880004078c00002a08009f779d15480a404dd44008808056f3000bc480300801343001d64832601aff801140800da313e68081da08006df0064f4800c081548b00042480728231300022080397900438c802a080009502aaf88036043d940006080041b03084080200800e75003b80802e,
  0x10ac6000dc0800bdd004fc8801a03262c00160800d3f0495188048080033708006d9008bc9006208098e3000b4480100a0419d00000c8072080021d7600b0822e0ec9dc028e0802e070043c8809203c9c4000c08009230122748028080011b013bfc804408059f50004c4801e080135d083ba8805404b40000060801c810015a4801c08002dd01088480540805b4b011a248008080001dd3c214800ca6f40c005207c2a800cc862a70005c04b2a80048a9cdc8009cc90710001e0803235000f74807211d79000a002f31000800801b2f0073f0801c080380b025098800e1c53ac00660801ab100a630800608001a306449c80780806265001bbc8022088d481000030800e300a7c003c08000650a12f4802a083978003408155890008a08056a5b36c005a612d400208080abb90016b0811008b4d67000050831602c8bc008c080016f207c0480520e0058007405eac0000a,
  0x7de40009a088b5710000548066b10540001a0843b1f00006480fc080335f015574831208003cb006cb0807802dd00004c295f08001e0805cf90002dc801a818af8001608018d900333c80020800b6f003448806408000a704f5008024080602f0007088032080035908007c90074cd006c089d30900001c80b808009fd0064d4804e0aa73000c02aa47000c00800bcf041f7083020fe95400360813561000e00801801a210001c0800da30c47e8801e08005650061bc801e080003b04aa6080500802593008480807008620810000608188080398b002e30825e0800a6f0030ac80520800a67261570806e08016750039ec801c09c39c002608401c50000b080600801993016b508010076110000c08002410067c880080868d110001b880940881a0004208000c708001f30d52ad001a5b96b8004608003df004d1c801414ee340016029f58007e08001610800265041e45002001f25c008e1eb370001a080251902fe3c834e,
  0x80006108000bf20925d001203e5e00038ac3970007e08008f9051284800a080015d08006f700ea61001e080062f38223c803609f4581000018803608c1e40086080220307e080805a08009f500aacc805a080dac90012388096086de7900005c811a080048100b55880100800329a69938800e0801d1b194b0c800437fd1c005a0803d7b03894080980e0bf0000a08000c12b4bd48026080132712fa10804808001bb084260800c08039250033088100080127d00919880b408006f1002d60801810000175958f0805608ec6ef00002c80400800e27002214802008002bd09a59480ea0e20f000241b3a480024030ca000c608002f528e0ac817e087888d000078819808004b130e478817408006fb5b4280800208003f101966c804802c0a4000a037a8800440800fd301151080940b326801d608004256ae62c817e080254b00978080d408032150158a8801c0804fdb0022e08042053de40002021c2800460a8e940002081e2570001588024,
  0xd3f80004208000bf08002b3033cb5004e675c60004404701801440807f310013d0801e0800e351765fc8088080102101c7dc809e0829f170000f88066807154008408015cd0039c4806613c9e8000a0800bfb296f64806c6c11c400129805080036080201105ce148090080bed9000d8c8006086f75100018080180e6850007e080095f06b37c803c7adef4004e0800d796cef408026080008b04e9448052080280d020d3080a2516d5c01b21ce92803f408000950800097061441001408043a501f5b8800a0800eef09987c803e108aa800466b442c000c08061cd000324801e080597500955880446cd76000be665f6400066da898001e0593dc002a0eafd8003e0800133020adc80160890a6900006080920800f7f00123480401178dc00ce08016c306a5e0801801fc3000be02fde400a8080017b027ef48098080305b004f6480fa080380503528080a40801b3b001168857a,
  0x8bf35c00480804243005064809e0801565038168800c0800281068e70801208004c700e8b4804c0a317c006208009a9cb21308048080cdf1000e0080d009c120007408063710003f882c801b468002008036ad002d5880780802d89006b78805202ae340242080008b9ac01081020813e6d0034e4800a0807825000618805402aff00018080010132dae0801e3630cc00180d62b400b015b0d4004c0807bfd002a248042080aa5d000168807808000df1a9f28804a080e8010009648022080c635000210801e080159b00a8b4800e17f008001e89af14008406ffec006a0800bf50e2680805a080040fb139248066080028707a40080840801db7170e98801e0938dab00000c804208053db02e8d8801457d2d000360803ffd0040e4813c530dcc023c2574bc022208021dd021530808e08006110d1394808608100e100054880cc0f8410007c080b435005ce8801e1b6ce40066080082700fb708018,
  0x81696c000e080019108004ff01268100043124980066080050b00b76c80141f4fa4009408022750051b480960802429007e3081106ded3000280800599498fc0802608064c9004c1c805808000a32261f480f00818775000d5c81b001a84401320803a2b00b7608162d48c8c00020800409006668808aa771c4013e0e1de8002230660c000e474ef8001049bcd8000608264d70000b48014080089f00b5f48046080103f029bf880080801297006c5880480802ba5001fb8823e080128f00b8bc80060802b4b0695a0823c080060d093ed8800c0817a350000b0807c06de1800203f509800468b34f40044158b24000c0801e0700b73480180801fb500178c80ae0375e000181f57d00016080ac4f001b54806e084502f00005880b818e3280092281204001e22433801480800e2f4fde08803c4aca300014080b5870006f8801c1952d000900390f000ae,
  0x8092d7007c5c8062080591700c5f880300898fbf0000e880d20d850c000a0802a73041bb08024042a080056080025f0800469012bed00520800bfb005f5880301e7f0800120800649046b24808c08292e1000cd4802e0808b0900cba0804e08002510070d480fc1661dc0104080157f007da480060823fd10003e8800a080006d197cc480b608052430010d8800a80a924001e085938001a057dc4013608052ff0005b8802a0800c5f035a84800808039b3000494803c538424004039f83401200e8b8400e00802ba3008614832e120ab00068083dc550002c08012b4a85c000a128ec8000e0801bd7000e6c808a080ca9f00017881024470dc025208136b1000650809016ead0004608455e300014480240804de100285c801478a34c002e89140800c815ec0800580800593c6049880180677b800c608006d9030084801e1b0a8000502847e000040801d9900af08801e,
  0x6104dc00f638d45002d60c473402fa29b3b0023c08002f50190188060078898001e01aa04006619bdd0006a4d5e3c002001c6c4002ac6e03800460803ee7000a5c80028eb398000a080f96d0000fc805a0800e4b001cb0804a15e5fc00402a7b2400061000095119250800e080015d08001f704bb3d001208ac50003c08000b3015338800a08021e90060cc8020050d8c004e0800923002918803a085f93f0000fc87040804b6500ff448022080038f20c3e881ec9fd710000e2009e40010080129700882c803e08000a3120ba88042345f74002408027b3005284800608010a5038180801e146d740084274e74000a09103d1000018803c0803c170214b0802011b4f0002e081bc6100029480c0080022308004250086dd005a1ebfa000249fdc680036080b8d50009b48002081f69700026880ae08030710013348022a668d8001408003b90697a0800a,
  0x19ff000940873a8026c053a100072073ae400ee080290500ab90800892bca00136378e3402ea0f436000780847dad000310806028f5500022bd23dc00e001bbe40048d8e1f40012086d60d0000e8800a08000895587bc800c08418d500003c802c110bb400060800119080031d012a49001c0347d0003e2ad604000a08002a105ffa08014081f98b0009388004760770009c080c3670001688068032b8802a609ff94003a022998001e0800025328ee4809608000710375008014080038f008c788124080534b0023708060617f70023c1375b80096019eec003c026804012a08003cb086b20809c0800035080f88802408002e3037320800808000c70273b0804c09a8d8004e08011ab478fa48056d692d0003608021c1000824800a08007db0664b080020800fad00b3148040081469900033c80028753980012080d88f0078448064,
  0x8002f9aef83080c0080028d02a91081240801807000c18823a0802f6f0371ac800e080628d001bc8803634fcdc002a40647800280800955007158800609decc051e080079f017fc080040807507007ea88006078294001408024cb000b5480467da078000e05b2a40030102bfc000c4d7b74000a031710001e7d96ac00905158bc008408111df00111c82d8b96e94005a91eef8000a037cec009c080006ba32fe480aeb42a60001a1f45c4000608034af004e2080306ff4c000b40269180018cce848003040238800ac08410710003908138080d7bd0009008222080037100f30c803c8bb0b400120197a0002c183908001218b1a400762579580032080730d001a84809c080135700a50480040446ac00560f8f1800288612b8000e0e65c4000a08031730423a8800603bf340056,
  0x6e2e4000a08021c105a52880080809737000bc8802208017f5000da4804ed27698000850d7b800282cc4a8000c080109110ffe0805034dc80003408012fd007ed8806c08000e50594c08014019bb800541258f001668415cc0014080fc370003048300080b04100a1cc8018ada43c00c408007cf057864802c08180ef0021948010063024000854c74c00be040d40004839945000086be52000720805bfd0002cc80ba080bb9d0001a882ee08025cd0007fc817e080b0510002d08018080027702ba40801808015b5000f90805618583c00222504a000180800b3f02ae70800cb4e118007201e4a4000608775ff0000488006080012508006a100e22d00020804a390064d88076080022301b4a480ea06eb9800360800827002e448140054cbc00100236ac001814163c003e3bbfa0002a118e64001c2e70ac002a50b2000008,
  0x8106010003f480280806ca101f4c4806e080e575000358802402a28000ea086fdc300014c80a008004d50117b48044080011b0c425c812a0800427bfcdf080f2033f04000a08035bf07c7b88012080e5670015e4801e0800ec3691668803875e048004c0757b0001e0800ad90a5ce481260801e1707042880420abc8402d004e5ac02bab5e0100048077d80002a08011471b2cfc800a0a7a78003c0260a000380807f5b0095508034c25218007208044590054548030080e1ad000264810e202ab8003208004b100766c80060381e800d610332c002027038c000608004934d5d00803c08002811a0a68800a163a64002615af4800781c742800180a8ec25000008804e0800aab001b94803608000fb0146008042db19c400a019c6d400300848aeb00011485281cf164015008001f308005cf008f65009c0364d4004a0383e00024080003b064028801e,
  0x8009c7004590801a08104a100050c800608f5300022100a64009c08001a30e54dc80143920cc001e0812ce5001f70803c08000c5080017f06ecc9002205d48c002c08109f700056c804808000a70791b480361c5280000c0950e590000288036082c35f00032c82740a1994033c081dfed0001a48044080229f0c550c8010080079d001d34801a0804de102684080220839f1f0000cc802c9e28440028cc591c0144b06c7c02c60800d8d0010c0800c0800737004ef8809a080f8050000fc807448ca84000a0800e7d072108804203492c0014080f8a100015480160800f7f139aa08020080002b155f608072112e7400165a6f9000680802f4b06c58080601000007b96cc0805888f1100014097d48000a02994c001a0800853003ce0804e05889405020800119042600800803ff5000660802e6f00121480f6080c0050004d88052121f44001e3fb5f8001e054ad40014,
  0x80a2f7000c54800c080221b0006cc80180807ca3010c44800e02f690002808004b10038a08048a3abb000aec2ab940006164dd8008a0ae834000e0801b2f000b78802a080228505374c80420800b3f59b960810e119f5400180815bb90001ac809408008ef018a44810a07068800f4085362700009081b60a3a34037a8a2ff0012608005d100e1ac800608067190024688036316b4c0046080008b2486408012080187f0fef3480140786c400be08a5280038291848001e080160700845c805e4bfab00042093905500000c804a08000a335660880de740c540004080080f010e54800c082d48b0000b4801805bddc000e08033410262d080a00801639010c5080d40801de105778884cc1842900048ad19c0004e080095f27fe1c82220800175080024b027ea100060800241048fe480509616e4000a0800a8515dce08026083b9bf0004e480888de75400323a0c600058,
  0x6a21d400140893fc000c0fa5a4004c0851eb300003c805a08097a50005288008080808f002ab88034035250009e0815a690006ec80960800f6703ef18800c08197bd000f5080340806fbf0077e88032080222b001e74819c0814f470007748270026a3c047a9d8c48002605131c00280800aab4956e48062303ce8003c382ca000340800a93d62408802039cab800060800599c6ac3c8090d8ca7c001c080128f002bbc802a0b3e80000608bdf4300003c804a08051f70012a0806c080637d00053880120f67ac003608004a31144e880100801df9003318803c6d66e0001e05f49c001e1eac080062080006d094f9c80d804462c0096035d28001e08007bb022a2c826a0808c5d000788804e1d0e0c077a0829fa10000e8805e08003ad2905bc80360800577663300805003b1e0001e08066f5003614805208001c1020280800606d1dc001402c5c4001c,
  0x8000fb2047308082080031d4bcf9c8152395ba80048a08f2800dc0800d0f00126080060804b8503654c8032080205f00325080d6080bd41000b4c805408003e5008724807e0800d6905b7a080141c6988003c0801505005b0080464d7ec400140813a590000bc80062182c0001c10c1b8005c01ecd000225ec854001201a448000c0800c5f00d0b080060800139024c0c803208431630004608070080748d000a808014036d18001608313d3000054803605d9c0004a07ddbc000a04612800120d497c002a25dee0006228157c007c080001f08000717ceb6502e20805eaf000c608048020cd0000e081a8850000f4801e080b393000b9880822861f401fe08019cf052638820c080c4910030a081000800ce312bee0801408010a5091bc8804003c3d8001a0865af700004c80243fd6cc007e080b0050028008004059bf801be02a13400120801a6b000ad88022,
  0x83501d00006482ee0803cf7004c90800439df9800440780e0002e080cc9b0017dc8042112e000032088d9ef00005c80640804f87009684804e08012d1119c2880145fc810000c0805e2d000328801c08005bf1ef9c080da080031307c02480b46f52ac0016080b4bf000198809693f414000603b040003c05c0b8001e04c9ec0048086d76f00003c8026088070006007a33000540804b59003b4884de23dfe400120802a55005628802a0a917c004288c2f0006c08010f301fea881ce08af840030087d261000024802c9e1b2c003003d57c00b208010af03072080060d5474007208190c1000150800c08a166500007880021070a40076092298000808069710002d8800c187b80000c08039bb004298804e080227300100480640820aa90005dc803e03bf1800068e4abc0048215df4005a080b45b0030e8807826d248057c,
  0x7d9e8001208291010006cc800e0800ab5041c98809606c43400c615bd1002820c2adc003c0801b7f000e3c80400800e590016a4800c08049730047f48044488a7c0022081c001000810801e080986f002304804e080164f0380b8800c563640004e0801fe702f5bc80260347c8004608281c3000444800c08007270042cc802a06a9e0003e6fdd3c00063b94f8000408002091044908006020ae400660800e5d02da08819a08c4a6f00001c800a16821001fa0800c0b0086b48484d1580c02c4a52694006004bd4400200ee174002a67a398005208001af0800241051d8d00066720780018080002b080004726551900561eee0c00180828def0000c4801208395e30002c8801061da18000e0803cf100079c8052054468003213ac5c00ee3c74280056080157f205bbc80d219dab80018040168006a080a5e9005e14809808002cf080048100526d0384,
  0x7b1b98000caa7d00001c0802cdb000888801a08002e3018e54802476b5ec001608053470046e0804408003735e026880048b31d0010e5a3edc013e09004d100001883bc080075501558080828a4fd4000208022bd009128802808014a100430880780801fd30185888300080586d00d248800e128aac00121d184800300801d7d001b28804c1bcc000026080495502ca8c80d20849fcd00007080100eb29000320802f270520dc8048270ed4003c0a046f5000014804002f214004e080276d000a6880aa080b3e30087a480120801271159910800a08012b9095a2480127b78d80014105470001e08062dd0002a4800c042dc401b608486370001f08174080044f0284388022080040f12540c8038080021d08002d7019a3d005e0823e430001088008081b5d7000548812a041ba400206d453c00760866c91000168814c080100f020a7083b2080143b1f695c80180801e4d004b9c8042080186700b5f88018,
  0x82c02700005c872a08066070019f8803c0802683000630814c5c78980040322a28001e08037f700d6d4800e080138b007640801202cd440034237fcc00a83a53cc00328e6700006c08041110005d8803c5684f000720bbcb4006a3455e80006080055d00cec480140800449008c84801008002830accec803c03d3ec001e0801c09007530804a08009250110d48126080694700565083b2050d6c00785408ac0096080067f02ed70805608001d32ceb7480483f0adc0372081af8d0013f0805e0804faf000e1c801e01f728006e1d59f40010080098f00555c80420800107168e88800801f8e80088080881b000648806202002c002e0800a6370cf68800c0802e790014a0802a084db270001ec801a,
]

theorem S0 : RSFrame.seg 52065079000000 52065079998146 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000011451100404451405551100450451505451044455450415451544551450410550010514445410450014511455411511510151454111415514045551414555451455555554555554555555555555551551455515555554555555515555551455515555555551555455515454555455515555455555455555555555555555555455555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065078991808 0x0 D0 7684 = true := by decide +kernel

theorem F : RSFrame.finOK 52065079000000 52065080000000 52065079998146 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000011451100404451405551100450451505451044455450415451544551450410550010514445410450014511455411511510151454111415514045551414555451455555554555554555555555555551551455515555554555555515555551455515555555551555455515454555455515555455555455555555555555555555455555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065079 * 1000000 ≤ n → n < 52065080 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065079000000 52065078991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065079 <= b) (hhi : b < 52065080) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065079 52065080 RSData.cov b hb hlo hhi
