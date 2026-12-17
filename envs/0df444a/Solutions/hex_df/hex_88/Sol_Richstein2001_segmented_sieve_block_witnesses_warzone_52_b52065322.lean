-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065322
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:49.115951+00:00
-- url     : https://prove2.me/submissions/03bcd47b-48fa-4982-945a-f72eff0fdf1d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065322. Every even n in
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
  0x80144d1a791080460805fd500027c8056080006d177188800a47b6ec001a0b45f0000c563bb800580800c832ed8f880302d61c80020c2972800780801ad720f968804608015bb000dd4801e01fef0000c01c758001405cfb00046080422f016ca480126621000026080050900a8f480180811645000d1c807e01c2080070b0efc800e608407b10001f48246101510042c08004a90c64a882088fa138005c01cc30001608017b910afdc80361969380020080080f003cc880280809feb007968802a080c6b90010148050402bb4003a0800cfb018ba0800c080091d01bc18802008003f5005f98800608001a326519c801c8072ac004210bd80003208003f11008ac80042dce34000c080031d0654b480e0c4c7bc00044e83940024081557d000dbc803c08029bf0086dc8014080571300559480360815d8500022080102a00c0007e08002592d119495e6,
  0x8008cb08a63080368e7d0c00363baa0800f20455d40030080b04700614c801602f898001e0801ead0007ec80500863c3d00010c8006080051b05ca80807608002ef0c8d9c8032081c53b0004f080101039b000240800301313b4880a408002a510d6808030080016710e260802408006fd00d2b8806a081198900014480064036980050080038b005d98807c086794f000060818e02fee402bc407424001e0802501002070854e080029300768480580cdfec000c08005fb4f347c806806262c0018246e440034473c040030080019116c50c800c08007272539ec802a02adf800329fca6c00427eab50000626ab2c00763222a80078080146f00364880080930519000028805407dbd0001857f140007c08001e75e18f880e60e95cc0066b30a7000300800829014d1086be09b25c0020055924002a08005fb0110c0801c080045d06f01880bc,
  0x85efb10000b4802608191ad0009208054094d080048135278005a0800a6700c524802ecec868002c093b8000dc0800e75569bc8804a08072d70004ac816e15c878016e19706c0040aec42c0072099a38004a02cb4c02dc080059907460c81bc081c2a10000ac8028aa3154000e33216800f0080152b04dd68804c1ecf900048080062307bde0807a03a92400460815c7d0011a0801e08000b50503c480ba08013ff04d43080420800be93f057c804e0407d000120836e3f00030c8032038108005208159e300117c80ec08028c108a454809611e5a0000403d90800020425d400be18343800b00804d6b01c598800c0801c8d007de080340f0378000e08c7b5b00005c80360801b5500095080761c53cc00544eca5c015c01aae4009808005db075bec84b40800aa90041ac80aa080e8e50001888022021ce4001404f304008e,
  0x5e0678001c057900041a0ad39400cc100003d78a89c8032084acab0002f0802408095e90011c880280913c330000188024095ab1900003080ce18cdc4012a0312000002092dc1300001480540803bc30006948012095230005a2ef57400280800d850199d4800c080b11f000264808a0801933032d00813407005801d808003050123a8801a08197cf000a9480f6080211313857880cc08072670031f080fc0800eb900ea38813e0818c1700073c806481f5dc00c0072f24002a08002a55885a0806608001332dbcc480561000029080004f099459007008008714e0fd8818208024a1001bac800403fa440032082b64b000358801608000fb01260c805008007130f335c80106206c4005408008155fe314800602d078003c60b1c000e4a411c8034208277670001748102298fb0006e4104ec000c01a33c00060489d000be08001df0885b48018080005908003fb02afcd002a5174100042,
  0x5393ac003873fa5c004c03bc040036080101f134538800809ec38001208021b5068254807208009adb5418081200df24001c037c440002c0800db7006398801e032e84002e8798d0005408ecc7b00001880b40432c001d00800f0b030460815a080766300044480120b188800b42701e002a0080130d00a4a0804e08014e7002394801208003f5315f60800e845a4c007c57ae9c003e73a9b0001852c0a0000608002b308004fd007ef5002a0da540001c2bebe80062083c28300019480de0800b997d98a8847e08005c900c4a48012080652100046880140801a35017e408070080266f0e2fe0804a08021b300074c80760323a0003005cd000018060e100042034404002c0286940024d955e4004e080006d08001a5121991000c080132d009a88800c0801a2f007420802a087ed670000f48024080a283004664807212326000cc1aacb80048,
  0x800d13004d6480da08000bf0d894080ca0800a618d56f4845008002c574100c800c03eb5c004a019c600004080b005008b08805c01c2a0000c0800f6700446880460452dc00020854985000038808202bc5c0026080004f08000890326f9002a080820900c9948088168c6c005408cada70000248054389b5c000208004d51e0370805a0801271000f6480be08028db048e40801e080443f0004ec800208032f3007600804208281d5000afc80720803ed701c508803008005ab00368880164339d4007a1ceb1800e40a0cf0005a3c74ec004262bf78007809c08800ea0432a401840804c4b01a43c856608385eb000080801e0816a890001dc802ed4d73800240809041000720803c0801df500c318804e08005ab1bfe1c807ac2168800600801f9900692880222eb414002c3c61c40022080134300991880564d8504001608004a3217aa0803c084b4bb00007880180f3c180036,
  0x8098c30015a88012080003d0508d4807a180001184b53080105900d00098080071f07b5208048031270003c08aa55b00005880280810f7300019880321fa0e4008408010910b738c8120710924015409edeb500000c817008e7607000014801c0ce36401681c911c002c08012bf02596482941042fc004c286d040006c612a80042358b6c000206bd2000164d94fc00062bdbf8000c08002e717ffd08002069a54003c73af2c01000801a3500308480a80800e75003e34802002f9cc0022080003508005270c08410044081273f001268801e080d597003424800c05e76c004204d62000700803ea1001f8080140812fe50001e8800c0a79c0002808004cf02c310801e0327b4044608088a50001a880060367e40012905848004602eaac003c1b146400205a946c003c082a18b0000c48012399f38004e08031f7004c548004,
  0x2923000220273540008080015171b394840608003d111d0f080e62b0dcc02380800115074d5480b60802b13001fb8803008049b501f4988034080087100a6e0800c0851d6d0000a880300815c65000168805c08077e1019e50802808002d700d1a0802a08015cd002b8c805a4ba1e8000e03b84c005201e528000808085a90017a88004314d00005a03ba0c005c189e14001008011d700495c80d208004e100e1f0800804564000240381c8003608096a9002d4480360802e1f09c3e080422b58fc0070081362100012c80080815fa100025c800c4cf5a4002809a1dc000c4429140006168a20003e0814515002bac806602d60800280800cbb002ec88078089d469000048809e080a55b0005b48034080e609000714802601fe2800160800c8901176c8032884768013e088b29100008c80a008d93c03500800c0702102c802a080006b080017f02f199000a0d53540066,
  0x801619001f888046190c5c0060080010d00e33480c8908dd4015408059b301589480a8ad5c5c00141488dc0006057ac0005208000bf0d947c8036213930001e0d7ed4001408389bf00064c802e080043f45501080320801fb503253c807c080413b012cfc829a08001c9087d2082e80599d0001e0800a3d0017f4800e080008b08000b32d52b9002a080004327d9f4801e080163d0bcf4880464c67c4002a041d1800800806d61001c488078225d58007c0805e8b023d60802608334430004e4800c09155c00960b3d7000100801e89004a1080782e5cc0022808015430020708002be0b14002408007510124e48022080503f0019208008500db000ac08cd9690000188008080e8ed0035d8803a0e43cc000208114070011f0807e193cac002eb373a80044093a7000a8080094d029540801629112c01460803091074b78808208179bf001134805c0af76c004e,
  0x93b8e400420d78a0002808002f5092d3081a036431000a60ee1c400e00818e8f0000bc808a13a3900084081e611000c6880188b6f5800d895cff8003008003df003e38809c1c94f0005a01ccac0084080349d00a244801608038dd001cc8804230684c00f00800b6f015f3c81500738cc00c2080f91d000700804c080b04100406880a806f1680092080084110699480220810c3300039080240d90c8004a080072708fcbc80ee059f8803a48b4050001604bb64000e081596b0014088072080326f0019c4802a041110001c08170ef0011e88030080271900aed880300804f91003ac8805402e650004403482800180800d4f016cb882d00e6e58039c08058df00e900802a08001eb0b1a94801609f18000060a988400420801b73001e308036080050911a714809c19281c002608073e5009800804608026c9013af4801e08002b3145d888038,
  0x96ae402ac080046317493482400801a3503510481b6080fc37001a50804624909c0066396a6800740700300058bd41a000e008095b1008960812c045b48006a0800cb904fb6c8002019ff000280806295000d20800c08be2af000018802a08003d100ed9c801a56a400001c37bac8002408001373796808018a73490002a60f84c001204f7e8000608000a30213848090083b2f300039c801e01c350009c1ff9380024080172703165080721e8f7c0054084c09d0000fc8098080028d018c2c809a200000308000675eb401002c0317a800520804a03021f84800e08047890134c8801069fca8006e06b864008408049e1000d7c8010071ea400860800419006b68800629cd4c028002a3cc00d2080064d006e88803608021af07eccc82060811ddd002990805840b4e0026407d4d8001812e1d8004e01ba2c00020849b490000688012,
  0x8000a313193880940805f47000a80815e6fab0402f20806f8f001e6082281a02b0002408014a100412880082bcb0800360801d090a8184800c36632c000401c6140032080408700153880280800871009dc8800208071630002bc803c080658f00dc3c801e0800d2b0e36c08036080432500205c805e05fef80140080151f19d0d8800c05b18000306b7be000664508e400300313b400a208378310000508070326970008418aab80522516f54001855028400c0051d2c003204b5b0001808002833dcf408018080078b001f708048080486d003f8080362f35c4004208005cf00ba7080060800b93164dc4807208087590006a080060800e7500427c801e080118d0088b8806601c76c0178938e2c00181c1334003011088c00260804b6501474081060807ba100a2e4800808007557a7cec801e02b25800221b873c010213d3a00086,
  0x80856f008ef4807e0803cdd005978808e711e34001e08060730194108044080134505a4288016083b9d100003c804e080244300804080180805c750057f08062080f20900143c80220836dc70003d880781160b801be080004908004b105396d00fa0811ff9002e68803c0abdb00134244c480060080963b00a3188090080215f0051c8807c047f10002601a7ac026a08003590140308022033ef40006025c8000a2031074008c18fed4025211f780004c080121f0018d880120800cb5006a8c805c0800af185613c803a880de800de080008b1cdbbc80300800d1f00540c80545a759c009850c1c4004c080006b04fefc8242080175d02f2e8800a1927bc004a08faa0005208003e5054b9481dc0801093016c24800c0d4e4c002e0801583013ef0805629114c00100322bc00ae081428b0001388056080739f0117c4810c0800e090080f4801488a83c00161c2c300014,
  0x800f4f006a44800c0800a7f01fc2c80248b8ef400140800805016274800a0351600036080422300045c800663ca6800c805d59800340d26f000780800acf001d40809eb9b57c00a0080024107407c804e2d3258003e0f01f4016203dfe800d60806c3500c1ec800c2753940030082fc7d00020480fc0815871001d4c82f09498bc00f03e499400fa559f680014affdf000707e825000440800ad92df418801608003ad02b5cc802c0804d0f000364808e0800059080009dafc0f900a26de81c00080c568400340800337006e948062080366101821880dc08008a5177ff0802a121b54000201b638007208aa91d0000c482080811b81004cd482780457540078072b140040b29434006e0dd0080010080c4010036d8813e080110b0a758c80e0080094921f434800a01d65800020249ec001881dc7c000606bcf8008a,
  0xb1dcd8002e08025cd07eb94802608095750067a081f6080004703f714802a080028d1ba8608030720d80004e080ae49007f1481da0814a290001b080de080cf40014041edc006097facc01d808134ef0002f48048056ea400082ae084002a0801529000dd880900809c7f0005088352080008b0f1e248074080003d056a1c8030080e6ab000f9480424c976800100802f57004db880602b531800960800f6708f82c800ca0c68c002060d46c004208105d9000190803408038a700f6d8809e0a814c00820807c6700034881560801f1b00e73c805c085b231000134804c02d564005c08214b50000c4803a0801ca301de20806c363408000e080043f013fe480c401b834007808004ff0034a4803e07aff80054046b500090081014b0002f0840245970400286a7cac000e08007c3502e8082820889171000064804e08025b1047c60807e0800eed006164802e08000a330a4588066,
  0x82a7e100079880021da704005404542400280800ab52dd5e48054062154003e08011e723958880040270c0001461274800360848fbf000124800a0801afb074088803c053b2000243ca608002408004eb4e93f0808c0803b9b000488803408019a30009908096dba29c001e080001d17182880020848b5300005c8198080022d1c795c83a807d50404620465a0001808157c70019d080180800b7b0021808016080010d080035b01da9d0008118fcc001e09464f10000388004c48900004e04473c001227324000480800e9b01c110804808006550103208006080076d9438fc800c080029503fa5c801e0288c000de096ae0d00000c800601c9980024080052f08006a10030f1003c081846f0000a8801e081da6700033c807e08001010195008020027340000a08033670076bc800c18951c000e08006f100210880104f7148008a9c1614000c08008dd011d0c8030080224f00438c8002,
  0x8003b3019470804a39d37c001ed2bce0000a055c8c002a080009508000df021049002a052614003802761c002a15ed20008a08230bf0000d480a2a253c800220801f5100153c80a801c01400c6080008b08004cd05c7d90014080003d0b05408108526c70006c080025f033728857402055001e2080085300440c801608007cd0135008002aa8d9c00a802d0ec00161b3d8000060800acf0083f48032080306700479080c00568d0003c01f718001648a32c00060d566000300801cf902358080240800b11001ff88032080aa59000b0c80100803bcb0030fc80800838bf7000044815008176f300077c80100810aa5000654805a0800c890e31c08008028df0002a5e5ed400e8089bce1000054816a0f63f801e40929d004640803be1003658821a08015172da26c803608094a50048d880060800dc937b75c800805447c002a080d7cb004fd8804608002652478cc8012,
  0x8048f702e16882dc0832b0d00005080c003a990003c034c480024094c395000010802a5b4b7c00160800301006ff0800608012df0386dc8084525e7c003010ce3c000608002e70246908060080380b00b130804408069b5001198808e0800a310050648108080127100150c803c08026d502481c802c01b19400b814e47c000622f77000240f43c80026294bec001601c5f0004e0800f5301247480a20832987000210800608024d700074480080537440054082a9010001b480120800e6b002378804608009e334cfec80084c799c000a07c63800ec8334800102528e8c02680803419009f3c83d411500400101a5e0c00300ff09c005a080401b00141080140831dc90000e880ac080d43b0006308096080337904b3cc8056081ffa50010b880b80800397004c0880300512880062080c96b00035c80300805077003d9c80100805c87007fd4800613ff380054,
  0x11d3a80038080dae9000f38802408008db0029f0807609c08400020807885001ac0802201a33400c0080747b001554802a08009f70724f8803c08001cd009f9080e644dddc0012080010f055dc0801e7bef440054999fac00a6a7517000260801d4b00138480040800d017eb42483840eae7c003e0801d09089f38801c08002c5013200807a0800fbb0690ec80be0818f55000930806026697003a2243d44002c0b8b5c012c08718730000d4803c971f3c0040080283f0029dc804a04e4900006035924002a02a170007808007b5004600801c0a35d800020801d5300add4802a0631900048515960001c0866580002082122f0003a480460800167009d98801236bebc00da08026c30076c0801602f43c00062c27b800fe080203300336480880800c5f5bb3fc80d42b3f0400760a399800027e4c6c021c0405ec01f2,
  0x80035502e228802e4f0704002008000e57a191480b2080089f1a902880bc081309900239080be08019ed07e09c80540b3e44000208005f34b9ae880c49fe70000024c0684001208001610f8f48801614eeb400300802bfd00f9248002163a1800660aa89c01440840ec00520810007003750809608000f142aaf483720800013080008b0dd3410074024c5800fc05096003c008000c162ab608022021e4c00060801e2b003570803c080a32100ab18807a0806f1700029c800c080a4270063dc803a08000ad075798800c080015b0c588080900800a13020e20803808010fd00373080180839e0b0001c080220ffdbc003e08001cd080076d00b30100360e2c9c00f0527fa401321fd7b000a008001b103993080184562a000360800265005e1480320ee4b0019c0803f8b001d28801208c374b000054808a0800c9100cc6083a42e46f800ee08833b700012c81da3602e8001a080854b001c848016,
  0x800b5102bbf8804013a1180092247cfc000a01983000180800101080042703d1a100065285c4007e9ee9c8000e0211f4001e0801a211da8c0802807b03000240826ca100082880720800ae7006e348090080011b00dbfc8026080045528110882b21fde84002a7800e00024bb69b800d208001c1009a348018c870d4000a233c70003c086067f000048801a0807f43000d4c807808002ef01006480100803235000ad480720802af1000ed0801808007615beae080308dd74000ae08010030036b48024080010743b4bc806e19154000127f24c40022080015d14eea881500800053969408805c080b34500028080165567f400381dba6c009651ef9800700800061053fe880f0080003b08001f3175f9901620800b5d939534850408b05c100006c802c080063d19f15c8066080148d000ae8803a02f1cc003807615c003cdb48dc0018080217d12e8048028765c240002,
  0x80332500de808012d11a34004c02a384008c0f128c004208006fd028708801243948400960804d050016788016086ac1900003c80181197cc0090080102102496c800608001012f2890804e08f24400660800d13310c0883fc097e9000681d9260002808004250800851003f91001e08000535dacbc8024080289f000aa4804402c65400b2080038b4ab6e0812e1e5f5c0034080046906e1e4802c085651500002c806a5031f0001a54039400463bd5d0000c0aefa8000801a248003c08007c3001c70800408001df02218880c208010f330858480ac08015370024cc805c10adac003aa91a000032080166902452c8106080027702d8d080440807033003bd8800c09c348100001080340838e6d00037880b07a0c3801fe0a0d1c100001480fa085d25300007880e60547f400640301ec004408001e7080076d00b63d02aca9e19401b0050e6400720807115018b80803c,
  0x1b504001e11332800020800a6700ed1c801203ef50000a2aff2400320800f07691f48806601a284010c52e2040066081e83b0007088174084086d00006081c808001b7a829d0801408062650003f88010084248d000048806c6069f0044c1f9b880084c016d0001804a120001e080151703ed7c800609d7c6d000008804e08002570247f480ee0803fcd04416080f2082554d00092c8096080015b2bb430802a0801f0d034b2c806008109e7000c448052021e280026acb8a40034080da3f003a448008061274000a17cdc0008a0805f090109a4800c2cdb3400780801d41000a148084061c8c0048cc15e4002605a04000520800b9b03e07c817a0800481004518827e26364400520463c800248ad44000060937e6700000c8044085a8e70000f4800c08000c7019a0c8114ce32cc013805d51400e212a668005616fe940006,
  0x8076df004878800c0b2f2000bc08427df0000f880640800d4f175260800608109030008f48080353924005a082d191000160806a0800c738ce02c82041662e400ea0800101080037301e451001408000ef010b68801801a9d800e4081077d001e508070081630000808005ad00a1e0806c08006c5002bb8804c080040702a6f080a8080033b33b46080ba0411fc012e587ff000180d0ea0005e080453101202480140801bc5001dcc805a080025f00932880c463ec400216023c64000e0423f80076080022301647c805408027e30447cc80d208000fb081e408036080067900e37c805a080031d0ca0e0800218356c000a08000590b92f88044081b965000580808405264800841e60500580d93f500068028e20001c08029690396d880083a02c8003602a2a40036083e497000380801e082aacf000574800a0805c51002cd0803e08243d7000d84801819cbf4003601d4380082,
  0x21274800c008143e10002e8805a08208d90002dc80740804d8d003ebc808a0802807008fd8815a25c58400c608001b10579788044080010d021c50805a0352dc009408007130e8fd481260a91b80044080501d00140080220806d250003cc80260800a7f02fe10800c08000591c382880220800a1f03837c80560801a9300a508825603443403480813240048d1097c00140805eb700bf7480100e676c000208001cd4a4fd08006080c7e1000724804c14a95400681d2dbc02f40804dd700331c80060800be900363880460ac7c400ae080d315000300803208003b343fde4804c0801d75075d8c803601ff380018284bf8000e080058f0f2b6c802a023db80058052908006e0800e5900719c803a08064c10016f884be08486ef00014c8096051890002860de00001e08001a30efea4800e0841b3d0000e8802a094d49d000014800a0800347005640800e028324001011b8cc00c6,
  0x802f570015cc80300563dc0024080cea50011ac805408020ef002214800c0f59c4003608006831422788024080011b5ce3b080080947ae100002080484ec5f000180802ec1033e208010080139d10734080180801c55001b90802636f2140012080042d006d60812c08a4d290000c88046080160701e5648012a335d8002c08220f7000440802853d150001e0e6fc4004844069401981db824013209297002be0378fc02ee0896d510000788068080070901383880900815911000448802208002f903e0f480380801025084efc801e085dbc500003880181e6b18004208803990000d4800c3c0334005e02fd30004a080062f00c554800a08730330000a880ba04ee7c001a080018d00ed8080121763ec00180801e89002a4c8024080120d004f9480ae08e699f00006881b606773c00d0529e24001e15f9c0004a08001b700cc5c8010094d64001e080052f2537708054,
  0x3e12c4000e080316100cb38800c080089f126b00803a08005ad0140948002144da800960800251171434801208e1a8007208029bf003cac806aa4f580005c056e7800580811ce3003ee8801e0804e3d000414832602fff0000a03af440008b0900c002a08001990243f8803003057800820800c6101196484bc0af7c4007e01be40001808000a311349080060e78c4000e025cb80004027960005008007cd09d040802a03c2e4000a08001c1080085d008c29402c080086900428080120801c8100257c8048043d5c003008011c34709fc806408006d303fec4800c62031c000e080abbb00025080360de73400160804963007908802690ef2c00580800581023eec8044104cec00960802a2500ef488048080090700336882a60805f3500270480de08006f7078eb080544b9598044a08018ad00109480e4083cd2b00008c80040925fc900000c8018080215f065fc48084,
  0x248b000a20dfd5c00ba820b5802a0027da802dc0954a000340800f6b005b3880180d9f9800480802da90227b88030080010f12f498801a08001670489dc803a0c41100062080bdef0001548064b1510c003c08002e3131c94803c7e00540090537c24003291d0f000a602c22c01760801ab1000e4880240956f00022080130d222774800608062ff00a6e080b408004eb0048a880680f06f800e201e4740080080343700360480162cd91800369813840062553528001c0805beb000ff0805402f688005a0a0b9c0026080075101175880a6080479900711c80ba02e218015c08001c108001c903b4f1028a08f7c2100005c8012320ac8001201bc64002a01e140025c2c6e98016e0800cf71811f4808a08e6680002080015d5bcb74803a08006df00342080060805c290002c4806e0800b9b207328806404c050001e,
  0xd4d81c009e080017500a96081187cad3000a2080052f003bac808c560ef4006050d2ec002a03ebc000820800607008ebc80302db094007a092b707000028800408017b9000ae080e6c612ec02880404ec005808077710003fc805a081b65f0009608002b54b6c000a080071f030b58802408035e70018c0805008013df002e60805408006b900f148824c65996000ac08111b3000108802a080085d001cbc8038080e29d0002e4809402dda401f8080394d02b56c801e080064118b4f0802a01f50c00060818e630004b080080dd600004c7e61080014080aaef0019c0801008009850162608050258c80006408002bd00afc88012097b9c017c080092f982ec481d80c4fa4005408005090af86c802c040abc0018080045500a1e4802ad18dd8003663f4dc001e08adc0007804393000400800223209f7080065c5254005c08007cf10c354801e,
  0x8000ad10c728805a0a0c44000e60018800364c648400a0080035b113754802a61c3f8000208006ad01649c8064d0662c001408005096115548016034218001e080cb9f004b8480128d298800120527c400120800007237000c038080159101c150801e42bf84005e08016cf01e138803e080058f01ce448016094d7000060800257258abc8006080107b0106c88078101388000e0ad4d400547dc73404ae02e7e801c2080011501674c81b608060f5004b4880240800a4901203081620950dc00604ddfe400440ccca87000004800c07b56c002e08006ad024810800203446c002e0264900014080312d00ac18800406b8800032068ee4001208074b700638880121939dc004834b7dc0012084f9d50002e0809a08923930000cc80a29b641800260800e8f08bd0c804c0803ad50009fc80323d7720007e0800cf70499348364,
  0x800359029f6c81360800119021bb88006080cc41000b34802c0800b4726ded480ca0810817000360801a0c121400a80bf5dc00be080477d017a6080544a60580020284b4804ea080402b01fb9c800c3a93bc00140815cc007e080170f008ea8806c26c2f0002e2915340008080082981c634804c24bf7c00f6080684b00042080ec080059302136880307fb98800160eb014001e44340000300801d4b026220802a22ceb40080080b50d001e4480360802cdb038320803a020544008c08024f70165bc80540802b99008cec800a2075e800e00805f6300add880040851b2d00009080240814e9d0005e8805408090370002a080d4080802300de2880401fda480038833918007254776c001e11eaf800520800293005ba4830603127805cc0801f670a1960800c08014210653d880040808fb900c3c080260800d7906056c803004f7cc00b257ecd0000c,
  0x80064904a2e0804e03480c00140800ef9000ff4804208065c50034488004081297d002f1080540815d930000d88014080016f06910080e207ae4402cc08008f507393480120afe8000060804609000cec809036b1dc000c0806109001e9480820d4748001808018d90ad058804827076800e608006a1004eac80d6080dd7d002700804e080680901dd248026080059f00d0e8809a08611bf00005481d40800f6b01941c80960c663000f00cef100120139e30003225879400ae7651f00030ae6f10003408013ff002bf88026417fd400660874cd1000070802208341e9000804808c0800dc90083d4810089dc3c023010576c005808006171b756c8056080035b02336880283cc708005020f7c800e20800c6d054504800e35a6b80016023ba40020088aa5b00003480240800f0d048b8c80400be3a4000804fe5c00363bd2c8012c08002c500f520804e,
  0x36f2c008a0671d800221773e40024080022d01fb6c801e0800e7d4dca6080780800a63b143b080120800653031e9c801e08906470000308066080191500b5a4803208018e5202420805a0800fe9008e6c804608002a1a30f20803c054b28004408004cf007de080104f2e40005a0801c4b0adc04804411ed84007e52dd5800161f4ab40012080021d2e5d08804a0c8d58900000480160802ccf047d18809c08000492781c080aa52286c00c006a27c0034083790900018c80f808001f744990c8052c70e30010a080055d02ee8c8016052b30003e03b824004608ac91500001880241acca0001e39af44006e0803d7900a20880a2ca78fc04d408010bb000db48010093f573000024803208070c30018c8805a69ea14003a082e16b0003f0801e080044507014c804e334fc800e4036390000e39818c002a0bb6a0001008058f1011d0080b40a5e88003c,
  0x819de1000334802808262c00082ca1c4004008032ad0020c480080801b6503e04480307f208c003c205c3400d6084a10b000060810e084ff270000848012223260004409be04700000880b41896700018081f23d0000808084dab5c8007c0800923012180840208007cd001d34809019130402400a3d22f00000c804208045ad01d80880c008004e10049f88008080730d005168800c7573900048095724700002080240800653038428801e01bf9400480801025002a04801e0802a89006b5080241869e80006080187d00335c81000800eb904b4748008147b2c001e08000a70895f080044e2cb80002117694003a3319b00014640658006002b2e80036019a5400460801c33026370802408002e7d16e68801413fee00078455b70023a0a81e404b0c6620c0018048fac001008002dd1137b4801e06e250003c0f6348000e,
  0x796a4059a3fb640000609cb12b00000c80540579e400606c27fc001e1107f000061ccee400082701fc00a2080af57000290805434892800220803d210060b48084080114712a9a480300803f8b00086480200804337001ffc80240800305080041b01372d0012040eb000180801b5900428080483ec1d0001e081d3e70001e4804c080426100d49480320840a6b0002f8803404e03000026c1e1400960802ce30011e0807e080703900024483ea196a30002408007db419318804c080065301c470808c74df0800ae9af03400600805efd000c8c8492081b1630003588010029bf800843ff4500012080003d541f8c802608036b902168080040801087001f9880261338140016128700000608049e10044dc80200987ec002808002c504608c805a02f0d000c0379350000c0806737001458807208c151300002480f21913b001cc4846080032,
  0x8030df00866c8096251a1001e40800e5d02ca48803e01b0f4000608008c3002c60801e8fee2c0046050a78000c0816ed7002b80803808001390201508064080384b0004c8802408001fd07500080140255c8003604810400640800de7031464801849dcdc0030080010d08001df10f64500180801a930a6e54806e081276100096883120d58cc04360801ad702cb08800c08013ed000d2080720800853484c74801e080146b00114080a80801e0b00f8d080021964e4002e080002b080016f111ed1000e53abd4007e082415700020880160800665c45ce4802a0865f8002401d790009eaebc2c002808001fd0252e4807e0bc8c8000e08573e90001dc80100800655121af480081d00e4000a0800089810348807a0800edb5064ac80360800097afdd988060a1384800220965c400244b975c007808135a9000e7c80500a255c004e080ad530008f08034083471b00013880620802ee700205c8268,
  0x80010d08001190d4761005401ea3800122127fc000c040044006008004e1003624802c081b5f90014cc80ea080296f00abb081da09c2140012080002b080010f945ea900b295f3dc007208005cb1240b0802a0814c5f0033b4806ec70a0000220e09c40078079d3400e6512500001e0800b2d0493ac814e080861700bd48802008002510800377015f09002e0800b510016bc804a090ef800580801b4108cdd8808c087023100011083405fca900026080075100ad6c801c0800e3b09e28c80a808001150730d48020080470503544480128948980022b55aec004e03379800ae080031d006a748018080037701ca1c805cb1da3c00540809ef5001d2c803c2e5a6c025c0919885000024811408121250049bc80563129c8001208024f502716c80104bceac003808012b909aa24801c02af2400c0080009702108480a8069024003808038990011cc805e080240b01d1c0802cc4dc4803c6,
  0x292d7000080800d0300278080060cca540022080cae5001350804408946800280623b8027633921c03740803cbf00fdb480043b6ff4000c1577dc000231fc60000c08037d5011998804602f22c006c140b8c02dca29864004408084250027f480100801039329d3c802c02e7ec006604ce20009a08009d928737c803c0804679001b3c801819cdc4000216ec8000608ff5c00012080029300c6f480280800a3100e25c800208020ed00773880120309140018080114702e654803c08003771358a4808e08014cb0030608086080504500055c81c6113e6800440808209000dc0804808014b70011908078af754000760800a9f0c16ec8008089a9af00001c80345dbcf4003e1d9da000c60800c5b64baf480fa10d6a000b608008f9195a9c8294320b84016001bfb400540a9e70b00000c804a0816f930003d080460804ce100b8d48012,
  0x6a248028e04872c0032053168001c080a699004cb0803c8e4418002677ec3c014808062510089ac8002080051b131398805a08029ab07cf4c801208191170011e083420801e3d0007f481660801d230087f0800e0b9fbc001c0a7ba4001e029ac0002a0802135010f5c808c149b7c001e588ae80018081087d0019e8804804fe98003001f088001608001a501e3fc800c08018c100b9c480743920d400d608027530d9f20815c8e618800142812c0014808002f562535081d008f36b300001081920803bf500040c807c0800167080060d01c195001a053b40009a0801b65016e9c801808083e70007ec806608027af001050818e080be0700025480247a02e4006a0801159028188818e0805f270014ec80f003364c001236c42800480a5e78002808e1af1000018800c05e2c000ec02f46800a0080534b0056b8800c0842515000090804e08202930004748072,
  0x80064700f6f48036080044308005d5004c590028080686b0040988014ba7f6000300858fe100004080c40813f030032e880860800293006fc480420253a80042c13db400420801d87019460801608034f100f9b48012101c1001ce2994cc006c1bfc9c005008004a9004fc48046080015daf203080500800a5700163080300800b2901c5d0826e6b3334001e7f0ff8039c080293f02862080901f77c00002080141b00bc5c803008766f900004c802a0efa8800c0080046300c6688006080052997bc44800602225000125ad544002a9274780042d85d4c001e082409d000118805e08044c901d3f480727ea128005a423c6c003208013430a7600801008010f301b660817604fd7402140803d9102a954801808025ab0bc5a480909d9e9c002408013af005a0c8050081d08f000d3c80120309b00048080006b08004250cc221004e022f3c00660835b6d0001e8801008002a10061f88168,
  0x80125f007300802a080152500679c802a0803235010588801808002dd06aca8800602f78c00460802329000cf0801204053c00960800d13045fc0823c0ace25b00000882e80336e800ca08653d500003c80b6080a62500aaa88084c40ff0000a0804ffd000f6c80a84bbd3c001401cdec004e472a98000a080465d0079a4805a165300000c08006d980b1b880c60800de5003da4806e047180002209fbb9900000c806008005a70708b4802650dfd0003c08011d7194758802a0953eef00001483be2803f8001e23559c005408422590000e48044078a3c02bc7d89bc00200800511072f5c80640969ff100000c800c08002650d5eac80260800c5b52a2b8804c08007cf00720080660800eb70e084480304e74f400683affdc01d80803367019dc480061251d8002682948c001e080ae9b000bc0800cb8a4e8008ed22e8c001a1e5188001e0800ab5533434800c,
  0x46e24004832fafc00300800ae7004e8480620888e3d00002080ba045a6c003004d96c000a080cc0d000138803c080083f01c4408012080025101523480180809faf001674800608009550e06a0806e05c33c01020846d3b00008082020800ceb0081e4808c081566100176c83540b96a1f000004836633f370002e01dc7c006e08001c90800565016e690004080266f0135f080380800a9f0503c0805408074b1001868800a27d3d4004208002cf02d0008008a0c97000225e689c004e08029d70400b080300232b0002a080010f42f0cc805c0800fbb12a144803008058f900ee84800a0801039046d70803004c710000219f3fc00b46a86dc001608023c50307688260037e3803720809b9f002a74820e5bcc68000c29df60005008287590008c080287e5130003c080058f0046c8800c972c60009e0801a6b07e78480761000065bc57e8801e08207550002348024080247d0013bc801a,
  0x86014f000058802a0eb7e4005a08000c7dc000085940802983003cf8805e08011a10029ac800c058434000808001371cb83c80160277f8003805bf1800dc08006b9095a6080720800577070d1c80320346a800180d859800040800bfb0019e080ba03b19c00200836c2f00008c803608003cb066a008076080141b004b6c806c0800a75007e54802c0810640096735bc800be08b233f00006c808c0802309022d248090091a5c00e2080033bc68ac0802411c178001408004a30119908118080004f1793a0820c0800bcf004af8800a12903c059a729b400024080002f080003d4f8c19001a08009ef017ee4800c06832c004e08007e1012610804608000b5033504802a0805e13009630805008003d1005b70804208013c30036d4807e022f30003008001cd348a90804e02bc3c0016058c6800300819f4f000168800e40576c002e4308f0000e5367dc000405e194000c,
  0x8005f3005ca08036036b4c00780800d1f008a3c80021ced00003a080017501842c802c0805a1702c08c801c929dfc00b408003b902d6cc80140800517016e0481fc0805b970018fc80960800a1313b3a8801a0800e5d01334c8042cd8c50000c064be80076083ffe900003c800c088a4a500006c801a322b40000635be44012a080d1ff0026a080b0080d757000f80801801e8b004cc0801327148db8803e01cc6c008e080089b004b60802671020400600a07fc001007b6fc00622a077000460bc1e400740800abd00173c80608d1394001c08002571a72f48050172afc001c2463b400e00805e2d003a3c802e2cf1f0019e08001751eea3c800808069b500b63c80280801639000a5c800808007d30c97fc80300807b7100f7ac8016080096b00c91880fc08026c3003060808097126000be1147d400a4080138b00316c80b2080109d2d71b88006a6ac4c0032,
  0x802f6f00084880040800ffd045f00800e080034787a174809a0800fad038c1080444fe778001e1a91a4001808030cb0022cc803a0800593002ec880d40801e0b0188608012c80fbc009c3a085c005a081cfdb000890800605fa2c0090080787900151c8150078be4008a08560b90002f0826ea509fc001a08011690acb20803c160a080004323a60009008002930d35008050081fae90001608004202b48020a080a72900a5cc808008089fb00088c846c080012500f09c8036024000000c0800dbd4e1f388048080aea7002988801208005cf23832c800e113d0800180800e7101a72880280801619094848803808010bb071ca880121b2174002a080b8a500355080061acf8400400801fb5010bb4803608118e5000468802a0801c8b00c60c800208003d7017da0802407b8780006906254012601d0c000520501cc00020b59da1000008815646c04c03e806a9d4001e,
  0x38fc0001e0800fd300b12c809c02b444001e080cd2500433080343977e8002412666003b008001fd04df0080660c4db4d000004802e0800c110241088066188bec003032876400c80808a4900e9d48064080040944c33480120807aed0097b080380c674000045cbf6800d21fdf94000c081be65000564803208001b10710488064081b03100069080260800e2f00464c8006084e96d0000988054081494b0003508010166770005003cad0003a08069df002b148044416af4008a080007f04730080e276ccec000e080f7810010a0819657927c010a0657200030324f80001817abf00142080d7fb00015c83ba6f1f680048080079f047568817a0800d030382a4807408161d7001114802209fca800320f799c00100b307c008a061fb000aa49205c003a42ff18025883b5a8000e3c500c001e08021b30cc340809c,
  0x80611300026480e008079af0002748024ca2fa402b011a99c00a8326b44005401b93c00da0801a230054d0802e0800067230d3c8048080032b0edabc801e08003e52234b880146edd40003001b0e0002808083690003f08066081bd3f000474806c08042f1000a2c800604ed20003802c33001e40800907013cf8835608e31ef00001c802a9985b8001e03a444000c033514000c080834d00031c804c086d3db0000b480502aabd4002804b4ec0200080023b648e3c80340800f6b00474c802c08064f70013fc80700800241104b2c802a7cc740006c089328002c048cd000c6080bc770019e48102080006b834500805ec932dc00121996e0000255763c004077cdfc001a080c70d001418814e08390c500027c8132080008b082f6882d80800b571d852880664eda0c0010080c005000f3c806608058d5006f0080080608b00016086cc430000248002,
  0x80201d05fde0802a08028490512d4800408001f300c9e4800e0ca268000aaec624000c08064670014dc8048080033d00c924815208006b9003db8833608d88c01aa0804e67000b08800a08361450002f4800c080033b00515480120838281000408803c08002a14c1400803e1dbe4c0012c5c4e0001008035a101884080f808008f9a39190822642da1c00f808001b1080020b08cdad00b408014d5009934801c04b4bc001447833c006a0bbc98003662525400140802da10087c4800408008f5189d74802413bd74000613ba980038080079d0024b882442ae13001e8080427d003f408004080016108001f70d1a1900300800b156cd068819e07b99c00269d723000e46e561800720803b4500172c80785c5ff401447f23d400b808001f3013a0480301df484003008003fb010ecc802417fd9c00420e23b001160803a4b013b1c80365cd2480120667d08009a,
  0xee4040044080642b022e5c801c08000d308001010b4f0d002a08006fb2fd258805408005771e8be080180806ebd0005d0807e0805b8700f93c8054d8e484000607b3c0008608709d500004c80c4039444004a2bbbd801680800aa900546883160a38bcd00000c80900978f5b00000c83fe0e13800028080049d02f97080380fbcc0000a080138100a5b4803642d140001e08012af00fef4805023dd3c000a08068bd001cb0804a6077ec00460828aa7000090803e080038b00b054806408004fd0112ec804408df661000044800c080188f008fd4801c0831f2b0000fc805a70a9a000e04c9520028c08055c9000498812214662c005408083530007cc804608000ad05097080ba08009890095f481640800aed00562c805a043760023408011a722a33880ee359ed4004e26d5400062035134003cc329840004080f9a900255c8048084950b0000cc800e091c10005209ad940026,
  0x644830006c08151130034d880f6080f9370001dc80360800d550173c080285450d000180444c0003e15925c00b412ebb40424034f2c004208001cd11d870801810e66000440812f9b0015f880c6080a90700c544809008f920300004c813c08031d50469ec809621eaa800960801d6306714c8002084f41d000248804e09f68c003a080108724025880960807d8d00032481040814905000d54803408000590404ac802a027e8800380800fd3003ad88004769020003e080362300211c8022080094d019860803c6ddc58000e0891ec10000bc807808d58c0034080b07d000c0c8254821f54026408911f500001c811e7ce018005c08000a708001a324cd9102be1ae5a4006c082767f00006480043c4104001808002ab00ff5480320802b6900056080040801e17018648800201c06400640816403000ccc80ba08019ab001ba8802a080227f046224800208025f9006140809a906aec0018,
  0x80026504240080160800e350db12c805a1024e000140803d85006b1883b4080d62d000190836005b970008810000594a7cc080140800b8d001a18803a66b2bc00060802e6f000cd8804e6259ec002a08eddb500001880420800329132c84802c0260a4001c049d64007808001c9080030502cf35002a02f130005671b48400041dd2ac0006080006b08000e31486b10080084863d0000b08178304020002c1592d8001e087ef0b00001c802208349150001088014080f475004c60804c14761800c201b55c004208005a7046880804c435ac800f608006b9006324810408003f5005014804e0e4f6803061defc400de021e50008202d66c0006d26180000c0809c11000cd880300801a2f16f1e8813e0800b0305affcc0f6048f600008083a1cf000070800618ea7c00160800e9b04a08880e4080004fb911b0802c0c090800a008005c91006c8800208223cd00040c8042,
  0x8000ef14c0e480480d333c040610000bf031c98805c01a2000010082f6090001e0804a087df6500004480101f9bcc003249b3f800400800269254e68805604888c003c0800409013b148012080179b023900810608005d100549c8206088029f0000f8803c0813091000530809008000670e30908030080ba65009a1080b25f199c000c054984001208003fb003e70805601dd14007605f8c800f008007db010b1880aa22bbfc008208021f500198080204940c0003c08001f7047c3880225a34d400240f61d4012c154efc027e0790280214080011908004ff03234100140b846800be080017f04f5848038080010d02ff44800c332c6c00a2051850016c107388001408007c3003770802a08008ef08c794803608cab000580800709bdc4e0801a081f069000274805a08045310008c8801608030df00a44c804e023430001a365c0c007619d6700008,
  0x80032b00e864802401dd5c00f60800067074f68c0040ce760015c0802c390012a880de100001108000958c4ce5033c3f96e40038080521300848c800cc8242c00520803b1b03fac880140801e95008d20802a01acbc0030088722d000044804e01f270005e0803229001a94801a083aef10000a0807816cd30004022c410001a0802add03d2d480d00806c5f00ae6c806821a79c016e849b500142080082919887c808a09ed48000e0800c4100a094800c080d0bd002434809a16dc70013808000ef080010f018601026a054edc00ba08002e707ef4880a4176cf0005e08030fb00401482c608172810000f8800607b9a40006080058f083c30800a0af4f4001a0800be100a898803a0802fcf0005348024080028d06963c803008038d5005ff48014642e3c00164aa4f8003208010f10020b480221332f0000e08004a30224ec80301d8a4400901027e40036084aafd0003b8802a,
  0x8d92f500003c800e087c9130000d0804e08046130362bc802e6df1e8001e0825fb100006c80900896b0f000024800c100c2c003608002a1713238800c7f9c200020080032b434260806a01c6a4001e08006f1059fd0800208076690074cc800c05379400100a4ab4001a0800773199c6080b808000e902019080600801a170cd290800e071c54002e500c8800680800e5d0ae02880be0f0b4c000ea60ed0031e08037f1022fc4841409e97400a013a8d400720837715000378800e081140b0005a48012080c83f005528803a3b7774004808000df05c2ec80306b532c00c8cc9604002e080319f004f688060080f8ab000168801248b154000208024bb016df0800a0800515059b8c80660800b4700e9d0800c08e938001a08302c00ea01fc9000641a2de800a808be4e10000188032081e241000584801c18216c023acce4a8000808007e10035d8801e,
  0x8002ab01e3ac807208000830dbdf0804211662402da3fc25800bc08230001ba0800eef0079a480c8080521f000e248016087dc27000030805a08004d5003204806e080014b01bac0803a080cfb30005dc80fc6bdda4012008028db00056480cc592434002608010e703a6f0803c080685700201880100804c67022878803c8f6d600086091f1c007e080010d012a888006080299b0712e4804e0806113006bf0801608000c508001cd0593c5005a1cf1d0000e08019a31a648c80062c7538000608350a50000648078052ea400040800f5b00135c815208007bb0034c0806a0800757165174817c0802275000a948400080031341711480440acc9c00300804409001204807e021e9000a0080364f001d70801808004090800551004aa10024024a0800e6062744001820300c000c10000134fc70c826e487ff800420800fa305ffac804a08dc3c900001080341439e80008043258005a08047c3004234801c,
  0x80432700eae482d20a959800ae0e6f8400fc0802a5503ae9480543bcdf4001cd8815400381fbcd40016080287502e33881d40801feb003a50800605f9dc0036260f58002c0ef1e0002a08344c00587c767c0096080349d000990803212dc040042087bd8000a08ae48700006c80020800a7b9fab508016033c9c00c80807a1500077c80580dfee400f875cf8c015a0543600572080087100446c803609787cb000010800a1f319400120804c15000bb880140805873008a708184080092301c75880241c93e000383d4f500022080008304b984800e08026c3000d30802e02e5b4002408000c1313ecc800215d97800d888fe5800480800b1101bd28805408001eb042d4080360803e1d009154802808038a701f41c80a208076c30003c0801e080008b0be3d480c2080004735698080a6059de400022f18f0003001a450001e,
  0x384834006220234800be02c3dc00540802eb10a937481e808045c7019b2c801602d198005a082498b000084806c0858b0500003c80140800bf50d6de4801e080066500fb6880040800d3f1987e0800e038dbc005e06bb08004e02c66400ae05a6f0011608000490adcd4830012319400280b6d3c001e0807303002d78802a080659300035480b6084f375000388802e1a90dc0068083314012c0800b5d01b554826a125f80004c58ec78001a0817b930004dc80240828bc50001cc80300842fe300049481120800b990e4b2880aa08010a50379e48034188eec0012080046900538880067f21a4001e0805df1016a4080e61f914403521522b0002008004a90084d080b2080027700753c801872912c002408041f90155dc804a0800851128f20801c0601f800025e3e94000c082c96f0005a480220800cb9004d8880909f20e80078080050307f1b88096,
  0x81aa2f0004188070080188f000ac8800c08006412d94e0801a08000d30800137029c2d00600804f8100082c80101bb46c004a08019c7023e28807c4caac000200826f0b000c8080fa080206900326483742f6dc400820b556001fa14bbbc010208026d500a358816e224a14009608031db0008e0802e080017f02bc14805406f26400ae0b58c000544b718800141851700028082cec700012080500ef08000280800eb91ca7308074080acab000658804608358910002f4801ebdfa8002160800815103224802a080226701620080b00800f67001360802208008dd001e5480e00252bc0046080671f006c30800608005570c011480da080063d434d7080b4086c2a100012882400e41e802ac01f030004260bd94001002298c008a2fa798001a19e104006408000bf07f86c805c9473d4000a080004708000710348f1004e0a185c005a086c5dd0000c08078080137b003450802a,
  0x48900001e083e399000054800611d7c8008c1ddbe0025257ff5c005a36b338007008015c5012b8880320804ad502957c801c0801a7d171fcc8060080157f0098c4811c08007ed01532c837015af5c000601c8d8006c080038b03399080020d0f24003a08127b7000288801e0805293000ef480120801639007c3880120806b27001b3c8068078574004e080107302b688803011d5d8006a1c086c0068086f5d7000164803613f048003404a13000ae22f1f4019208001910386d080327fb32c00b8080030108003f500f8c5026c1685bc011408007db5a6eb4808a08000b302d74880728043a4003a080036d026250801808004a301a7608092080149f029b94826410ce2c00242b883c01120801223042288813208038cf00f2f4802003ea1c007208034e1004900801008063c50014a08018b87c1000120800dff06d5cc801224c6d80002d9a7940006,
  0xad8ec001408027d108abd4800603078800040251a0000c071bc8004201f2840158080919900c20c831c081bea700030c825808005570332ac81b0080048104db14800c0801867001044803c081e911001014800e8d4120000a9484ec00b068a3a4005e0802a25001b9080060834c3f0006b4806808004b11aa31c800c080020908002e302231d0064084458500003c80980802b7b000584801008017cb04ece4800e02eb98004808002dd13f9b88042319174004e0826fd10008a880dc08016af1ae02080e62d064c000601e12800460801c5519335c8032128a0801bc08003df05116085d4081c8bf001ab8805c01e1c0001e0802ec10603a480340800251028f5c801e3899a0003217efac001e0800dbd0013408010080038f00bd6080020800b5700209c8042990ba8004c08002e700c0008014080f8b7002068801c08003cbc4e4208078082d6290001b080420800cfb37b8f480380858c9d00005c805e,
  0x80061f0ae21c800608002cf381cd880080648080022080015d0ac64480300811f2d000bf4804e0474d8014a08006110069fc8110080002f080008b09257d0070035acc00de09004dd00001880802c5528002a0822e850008ec802402006c00540809e3b002974828e080089b002c0881561cffac01a2080100f0087d880380802fab0018b88010087168004e0808b930013a48018080130700294c80080802cb30010f4800a0807ce500025880aa0b246c00120810df50003d080340800199246fa8802c16e0d0003c08001b700f598803a08000ef06bd0c816808016691c95b482b8081a5eb001a64827808a0d4013004cd9400d236bd30004a6b1b540018080102b0d72548148082e5cd0000b480209c9bec006c080521502939c804e0b43d51000008800608000710a45dc801e0837987000200803608552a700007c8016080009d8b4868801208023b10bc094800e2d4598001208001851334a4801c080478700036c8018,
  0x82ee850000a080340f2088017a080a6ff0004ec818e08017b301bc08847808044f900c6a8818608140dd000444803e084408f000290801c080058f00f3a8800601a7e4002a84f918001401e5f000180800d2b041680800a080105107be6480120800aab028ba8801a49004c001601d268000e168f94003c08004fd00c91480243217fc0048080097707f2ac8016080006103177080681e74800090080745d0004a0801e0f538c008208002d7080058100ace1001209149c100003c815808013df02dd94813008174370000e48308a81814002e1e0780000c07cdb800380383f80036071654016810e3bc00480803feb00d6b48114360b1401b6080458f00788880b4797e10001608003b9004ca4802a03ae90002408020c5085578800208230350008fc805e080b3090082f8801e55d39400ae0801b7301d910800e5f36d4008202dab000240802ba30005588042,
  0x8003350587d48094080033b047004809608017f5001a4080301832a000060d920c0080046e8c003a642c600002080102101f864802a0cc508001e08001e7cd07b4802e3650100012049cec004808005bf0040ec80260452b0006a1000acf001d0480322f2828008808003d70dc578803c07deb0002c0800649085ec8800a0981c5700000c802c0804f2d00df3c80521d8ff800660824d9100006c803c19f7dc039803c45402680595440018030dbc0006a133280042080fb170000fc807e080003d097f6880260b1244000609edfc3000010804e07438c00dc1793c4002608001c925751080040800eb101522880782998f800ae0800d13008fc4807e08590270001808038080103d00127080120805bfd003acc809001aa74010c0801999003b4c80080801b4700281c8006080899b0002388012084f9c300014c80581c841400264d1788000c,
  0x2a66000780813f25000570800808003cb0120208004080010f0110e8804ea2513c00144bd4740106232ed8003027d9c80020226ce800040458a000ae08000e902499c803e081c8c10000f881960800071080009753f7b5000c0804121002874801a0808f1500539080183850a000460814d310012248030080119b02720483660d19e80018080065b06df6880c608035bf00332482be022a7000420800af30f5c94813e0800a9900921080180f8c40005c1e1c88000608021f100ba0480660298d0001c08001a300ba18800246ecdc003c440d4c000c0daf2c00182aa874002a080044f00b8608012080993100047c80fc095ac40052080015b00f6608038030ef0001074d9300014867448002408000e50208a0805408005511a32a880280927a80108299e68003c0800067080023b026e21003e08005090058fc81b00800ed500236c834808f82402d0,
  0x466a880038c15b680004080e72f002550805a0800fd93da5bc801e0802fdb017be0806608000e5013d1c800261ce50007608084af0005dc833608004eb3c6c18835008012bf110af880480e9a6800702107f80018745668005a01eaa403a80242f4001201d7f0001a08162c001e08379d50001a0800c1c955800540977e0004c08007d3058098800e0815ef9000dcc802e0801777003b1080020804f87038a8c8016042d20002615bda40084079d1400120800b5d00ed88807801b6c8001c0800097c0c9c08020080008b0b0500801208002f9163ba480780811ca50023b4801e0800df309943080e4080136d003f88805408403c70002c0818408000430858188048024e58007e0803f3701b14480604dac0c001a147b480120a7d33802c20c68dc035608009430147c8803c080291103a0f0802a0800de7020f448054081efc1000454800408002e70ef55c8036,
  0x25d490006c25ace8000c08021dd01c740807808084050029708008080d8f5001340803c02ec8800100cec580050080038b38bf2880b430326001fe050c5c009052b7840172080bdeb004aa080240830bff000138802c82df80008e0800b0301d82c81ca081097500013081740800101080015b011b8900be2bf2cc001408012df00133c804008001b700a2fc800608004a905cf28807e0b679c00080804ffd02c78c802a08b3b6f0000288040c102a800360805c47000504809c08001b1242bd4804a0809a55003c20800a08000e30220148020192184008208000610c442881c20d2a140206082de530000588124080015d034e90802008319090002f0808408011590a680880f6080017503b2f480300442c401ec080d23b0046dc808412f0a4000603eab000042268d8003c0800d0103285080260a2634005402dbd4004201e938001c0804c550006c0801e0870e4001e,
  0x8022870098e8802a02148c00540803fd30023c4801e08011ef01d3a0803c08002f9006e5880ce01b8ec000a08007ed48ebc8808c08254150003e0801008000a3973ec0809e03683c018603eac8014e1fb57c0006080045512021080ec06e73800b81dfb08007e5974a401a00801c450ee354802a0803aa90081f88028080013303c948807e94ec8400f0080004718ee8c81620978fb100001880660800de500168c8024081482b00099c80780821559000924800208ce0000100800095038760800e49a2c4000c5c3144004c0800277047874800850caec001e0253880042080fa2500287c811e08005c9059f8880de08006f70035c481ca068588003065e64800061d80fc00820800287005748800e0808e150004b4803608013df001c40802402bc5804c69f31d400c0b377ec000c0807beb001cec80184d127c003808013f302e034805a0813cc90002008028,
  0x816da100033c80369a9a1000020de4e4004e8229d000064acbac005a080159b0f3350807e08008530105d480540b9b60900000480d60800751dc2c00802a0809fc700cc6c800608016db0fee20803ecd9814000645cb38003608002e308004cf0059fd0060080061f11f914801e096398700001080a20804a2302a4cc804e08431a500047084f60812a3700270c81500816529000c24801e0acfc80026544e5c007e080017b010e4080100542a00026080059f191c3c8030174b5c001c3a719c00183e0d540002082c573000188801e9a8514005822788c003c0a6197700000c82fa1f4070000801d4a00006030a94000408bd37d0000248008081be1b00008c8018051d6c003c0839ce500013480d009627c008c0800c7374ad348030097d7403600801ce101a80c81da0a91c1900000880480960c80018a4ec18000606b6fc002a0809ba70004488028,
  0x806db10002308028083ed290001e08002d5713c000a080125300ca3880300800511002d7880200800cf7004d18805a1c936c004c2ddac4004208002410259c88050021538003c0674000042080262708960c806408001d30be5b4805a08001af08002f5036601006c031c08053c9d5a10020260d5b40044754a54002803ce4c00441750b4008827d19400300808159000b4c801e08008530e62208008080078b18cc708022080006502a624808c0801e2500d07c806c0800a39002eb4809608004a3009310802e08000b308000ef5c9ea5007a0803001000fa0804808245750001308012025e040046026ca0000208c1baf0000a4800c0fe7bc00280858bad000054811c0801c2702e49c804808e88c01ce0800607135850868808004c1080060d005c4100380804b77015590802804fb000030649aa00060124860001208001f7080021d08dc3d00320e7ae8008e08001b78e46dc8018080349d0045848078,
  0x80d3b100019c82260bc880000808001a501e7d0822871452000b27cc464002a102a38001a09be34b00001c8046060588008c0800a67619af0803c080023300ff88804c08026ef00fa8080421ab3140134080114700351480162a3bb8004a0800095080037103e17d00363ce60800524b4efc00660e54280050080f9710055188042032c1400660f6d88044e078c8400c0317b2c000e0800e7503dcd0800608000fb080010d00e6d5007c020a3c007a091b2e500002881da0337dc004012f63c000c080801d0062ac803c16524c00020801297003910809608e1d6f000034801208135f5001f40803cd06ee8001810e518004e79648c0016080136902b710803601a274008cbcf73405ce08003010280b080362f27ac001e0805873000468804231c2240014080031306353c802408004d501516c800a080394d001680804e020c94007a,
  0x78764400e06833a4001608018d1001d888002036ba400240446d400040832621000054801208000fb1916d0803e0800529006634805a7d3e40001006f7e00018058590005a31ccec00320db9c8005a3a0fcc002e0384a800060802b9700d20c80420264a8001e0e2b6c0084080022d080033d03be8d002408010f112b06480060803623000ba08042080444b0005dc802a080795d011f88815c08001b10a13108026b61fbc00a2138f800018080005315bc90801c028f98006c080000d2441408158c8095000f4082326d0012a8804208085b70003b48038080094300643c80460800e576385f880366415d40086082647f000fd0804083115000c82c4e6002860801e170009e481e0081092b002424803208015410047b0802a02dd34002a082aa8001e3f8254010c02dd5c000e0827180022080043f299c4c804208010a3003ff08062,
  0x8002dd02a8c4807e03964800300968bab000018802408020a1156780804a4a41b4002a08014d508ab38808201c944002c080d69d00176c8018080611b006dcc8010045714002c080358f000b3c80280802eeb0121a4805008452c000622cb68000408040f7000450805c038d380084080549d011510819c02896801760801efd0024bc8150080006708000b3045d0502ee685210020e0800617019f14800e08018c104c0e880580803c0d0042a8804808000f11c55288036080013353d80480020810a1100039880121a036c000a1302f0003c08054fd000798800e08141f5000d9c803408008e1002b4480740804c990016e4803c08019451cc3ac803a08000b50168c080480804e17001590810408015c102d1b881ea067b9c002a0800a9300d080800608f1f73000024808cd081ac005289b458004803445800b40213c00002d5055403a8080015b05fe2480f00380cc022808337f10001948034,
  0x83fd030000bc805a08013d9012ef082400801741000b3081ce08132670003ac80dc2cf394008c080004308000c70d0c6500343ccad4002408002d70278ac80b00801a35025124801c71b79400200809215000544801094749c0032080022d010e288004080015d034d708006080899b0003fc802a081784300027080020a6d540072683b58000c08011a72db770805806de00008c3470a800040e56200402048aa4043e080038f0aa16080e60800d1f0ee384805825ec3c006c3517a400a208012b5000e2880260800b5d02141c80220800f5b00427880141775b0001c0612480002b66644000611b0e8005a0455ec002a0212c00048080006b15c2b0809005bf70001e0804eb30092bc802e11f4a80062020444004c0801a0300984c80540801b7f066e64804408011ab0033f4802a080120d04688881840800eef023cd08318080048b0e5e6082d8080241910e37081c6,
  0xc9b34001e080015d5f7180801a1000047096874806408002a108006d900b4cd00ba08002b308006b900b6d100980806d4f004d2081d80800c731f3d70801a01e26c01bc096dc4001c10760400b00eb2d40060080059301ffe480d6066d80001a0800a4900c844800adb38b8003065a4680272081abe1000f5c8048080f5c00960800239044408800419527000300d2210007808000671c2ae0800c08055f30007688068871d08005e080eb0900140480300802831000bf48552024528000808001c108c398800c08008a50b4d10800c0800ed11d9e88801c16554000421009ec005a0928980038089a6450000f8803a0416ac000c0fbafc004a231ea80022080a17d008ae480023cac900046061adc007408019490008d481480800fef069a4481e60b26e000bc080015100a9a8801e0809c9700484c803a070878004a08714c00282b16c40008,
  0x8030a300b658800c08002d70071108030086bdbb0000f0800e02fc54000496f954002033a144003c0800b8900fd3480a00805a7700990c80324d387001240804bcb02fce8822814341801f817d468000e0804be5005bb480a208079cf003208800637238c000a0430f80044180000b6242c0c07e15793c0024a4a0c4000c0898ad90000f4801ed4bc58000c080092b0032b080884ef4800020154fc0003408070e50083e8804208000c108003f1025b85001408053230320b4804613ea20001e55d304003e0800905002e78805a046c34002a19f7200060c47b60002a0801aa700476c80280814f570009b480440216ec003408127070020f4813408005510033a4809008024fb0016ac804c0800251008d5480aa08cfed7000028808a57760401b0080061130dcac804608003b908004a90093a901c22db78400200800577025c04802408002f501cccc801e080eabb000f10800a,
  0x84db51000060805a080c6dd002d848072083ef05000288805c0443f000ae0e7a9400c405eb0c007215bd18054008006a3003ca8807e01c2cc000c0800fbb0043bc800208006111c3ff08082196e6c0008081a6a100044c805a0807771001018809621a6240030082766b000a54812653b750002408004eb080074b0046b9005a080014b0b6c3c80240890b29000044802408070c70003d4805e089d180006080013d049f5c800e080334704c460801edbdfdc007614bc08000201dbf400c6cfc698001008009f7073db880e0281cf80058401a7800c808000b5019a7880760800301005ea4800e0807019000e808024080121f02d2c880840800125a3e0d080a808001a304e92083420814a010002b4818c080016108003b303b465004808125d100035c802a08020ff029c6080160810601001e54806c0803d8505f5d480200801b9d05ec348058081c637000ccc800608014bd05cd6080960834a2300009c818608002c54c9d5881b0,
  0x1bf9d800020a120ef0000148036139348001e08003b3004fdc80060800b030c44008016510b640014232384011ea19d900050204e90000ca916180142d6187400a8080195b12078c80080800f29030cbc806027d7a4000409dbb4001a0438b8009616cf3400d0041994012e08053e901385082881f99a0003a41cf1c002a0802e9301e8888008081caa5000cf88052081ac470004148014084f35700022c803a0802ccb091b1881040800a8b07058082b20fcae40288080af4f0015c4802e1046d00042a1c64c001830cf6c001408005fb00ac04806a17d90000c0080a5a7006480800c1f58580042080038b06c624806e08001072755d8802208006f713f19480180800e4b0016a4802a0800907001a40802c0801b2503254880ea0dd01400240801a6901e544804008000d36c76ec80182db57400420fc9a8000608062db0140ac8036,
  0x736b18000c064e60000e3a46a40028080408700cc54800e0800841508078801e146d8c007004608c003e0800283373100800a080425300195c804208004a3023928801e4aa3b4001a08249f10008a88006080007f06e4ec8028b35ac400fe08023630aeaa08010080008302e6808018157b3000900375900032081382300200c807008082c700ea9c80f20822c801de080110b01bef4817608d2f6b00002080be0800347014afc823008084f1000994809008008512464ac802a05a5f0002208042400d80803f3b048774804e39a68000207dce40005a080214f03d6e480c6080011508001c90c640100b40802bcd0114c88064080257303429080425ad0a4000e571bd0000c0714f80004080010d3260708018080001711d2a0803c080587b00a15881b208021fb069344806a03fff001045b1c780160080025125f78881f85cc568001208038dd012f24806c53cc1c02e2,
  0x2918c0024454304009402bf74002008060850129bc80123a6b80006630fd5402521712300564080b7f500014880a6031164003602c8b0004205148c004e14b8f0000e64370c000c0811a2300344c806a080008b080042501b199002c99deb0000408001f70800641007309001a0e6ecc00d60224880006080037737ce6c802408011a5003f848008033a34000408030d700bfdc809c08f76c0038383a640072080003d0420b0807001b21000444ba1d800160abb94002008023c900142c801608b6e49000030803c08037df007038800608147b3000a148026d666a001ae09512a900000c800c287b5c0066080094f002ca0800608dfdab00006c80180801583005d6c801a08005170d5790811408003e5080045d008cf900e20805e39001dc4807808002650dc17c804e09a96800140802b4f00373080be18db54025808002bd029de483a42f8c6c00b2,
  0x14f1200028080166f0068d08038027e60000c08ae080012080078d0418cc801020931c001e144558005008002510f26a8802208000e33399cc812e1287980300037c18048a331fbc0066080f077002448800c080087101a7f08044081e1bb000088801008005db00f4c88014807c40002486da78007c08001b700f900809208016f700b4f48118080312d0004a4801808005cf09642c80740828ac90005d4803a2e11600026099ec2b0000148016080e37d000a088014028d80003a0805d5b000474800890c1fc002208025b105911880ec080011901d660803c0800a7fd6cb9882140806fb5003840805a0800c61195ec4832c080063d01267c824408302030001148002080078b002ae88022080044f00696c80720800cf72bc38080260802683015eb4809a08000fb015c00805a46988400443be75c00526e0ca000087693300016080012501e00c8036168a08000607dea4008c,
  0x8a48d8005a08007cd56495480200b720c00222ff6d0014610c8dc006c08015c506e3cc80dc1f542c0452064cf0015a0ceb5c025e0807fc90001e0803c08000e501b2888008129f3800226ecc940008080051b002d6480580423fc0002080063d26b0108004cb1af8004e080737f00e88c80300809467000a8c8020c36424004608001bb030e40801a04b8740006037c00007e080111500611c8016080078d001de88078089c12500001880b4080d23500018080020bb75c001c080201d001d64804428a03c005a080042722607880c0080039700b4888406080068500c09c826c117e540042080025901ada0800a08054550181ec80320800989002038800608025730045dc803c82efd4008806309c0072085c8f3000210810408001d300f4b881d2080031308cab4803c08000c54eb7cc801e0a6770000c08001991890d8803e3e3d8c00400d167c000e,
  0xccf298000ad153740030080076101f14c800208000430ac0c080300800773072fe0805208001851c986c801808001a528fc7480b4028ee40032080052900394080160802da90004ec802a0800a5703eac0800c4d1438001a01ff7c004e0800b9909beb8809a106d7c00600800283145644806664a4d8000c021300002608001bb03cab48384080881900206c8070d06e3c009c355c74003c2de45400323487d80018024e6800340802e25000720804a0801345008be480840803c7101339480d2100ea000346205c8001a1aa67c00344ae764001e0830ebf0001e0809001a88000240800269040b78803295a1b400cc080161b000aac807e0d78c00012080017f096b5c8004221214004208008ef00f210801e09d7940048229aac00360801085009318800e075fac002808097f7000f0c80240a0e6c003002235c001e,
  0x800e5d0e5ad080261ab16c001208000a704bc8080340801ce1010db8802608010b100240480160739e000620800377505c6c82bc080092503f9e4801e0802d4900052880082d4058001e0803b39019d748016080254b0ddc708050088883500005080f4080195b016c988294080037701500080060882f8500003c800808c8dc006001b82400d008000bf01995c80806ee6b40072b909e00154a22c8801a00801d75001b58802808000a725e108802a0800b2907cd04802008002cf004ef4810c080a7d100a40481dc080044901abb480ae02ccf8002e04ef9c0002094a077000028800c26b870002801f9e0002a08882470000cc808a0800b5d0071b8800204ec5c00062bbe48005a080021d0b94c4801e0806d930011a88064452310000c080296f00436880480afea80014626a20004208016d30749b48168080012509e6248274080026b00a3ec800203e4e0016208229550002248492,
  0x147b9400380800ed1003764808a01c748000c080029350b090809603f37c00120c18a0000606104c003c0265f40058084ea31000054809ea01950005402dfe801142ee0a0001c08002411372f8803e08283370008d480a8080cc9100045480a20804429000578808238a75c000c0d1004007e08000e903b940802c024a58062a080546100094c801c024a5c002c0800d8d02ded480164a00b8000e29eb4c001035f61c008625c550002808039910225c08072cdee1c0006ca4bb0000c08000a3018ee880080ff7d8004608007b51c09a4802a0809f53000618803e080618b0055cc802e03249001d0080050908789080b25c484c015808456c500020c804609e4f00018080046902a900801e080103f016dc4803208004c73fd060806604908401920800a1f00b350819c084e76700013880e09e96a8007008d9bf10000788054,
  0x800cc700357480bab456900012027554003c1a806c0028080045d293ae4805c08039830037dc8012081e8bf000f58802e080597b000a2c8018080010700e994804a080007f0800191096ad901f0a9f458041008019a3009ba8802408086990002e0806a08003f500d4948032080074500e7688058410fe800480c5508000c0818ae1001230805a080016100c21c803808049ab033d048018065adc000c080280d03022c801e0d85780040d10fe8000c0fb130002aa506240056065210000a08013871659b480380800bb901377482b03c41c4008a3599b800260783c4003c08031a905dfc4817e080050314d8b880308204b8007403f1d000fa2a8a2400a808026ad0158dc833c0dde8c000e081d3f50000e88036050b64000408098e30070d4800813054c0036500ea800040303c0008c084af9f0002d8800a0801337000bc4800201a7700022,
  0x8001c10230508112080109d001ddc804a080100f03e3688034080071f1d32b080d206c96c00b47835ac000c08002e705048480241126ec0014080049d00714480c0080103900229c810808005e71f2884801e2e343000ee1dc72400140802f57001bec806a089e20d0000d8803681ca7400060a404000a408052190149c8800c08015d704dc20804255a4c400a002d744005008116a50001048274197f64001e0804bdd0005b8802a0800869069564800e08832b50000f881ae08004099ba2c484f208007e1020c88806c0800b8d2ef530801808002f91d4d208074080187d038d5880069ffe240006091460001c08000fb145518802a41d1ec0002085c87f000070801203ae1c001603ec40003c04ccc8003c089e69f000030806e08018c71647c4802a0800c0b00b2a0801e04604c002408026d5085bec808a051b180112081300f001e0c8222086c31f0000608050349480007e,
  0x82b9070001a0806c6b2e98001637c50c00060803cb50024308054080187700dab880b00800071051e1880060804613004d84803c081c26500018480d615f618004808011a71420088020c0252800964927ac0066028c90001208008e105d1348042080267b00d9e88040b9aa3800140825087000ac0805a080ca37000a1c806a031a58003e08032b702be1c802a080cad90004a88084080356f00052080060d1ca4008e1b25680020cf4058001e43bc7400b4256b340036080017f080045d021c8901ec08009f70019f080b80343e002123a01fc004008078530013448122054068010631f8e40036c2e2c0003c5903280050c33ed80018125b280042084154300025482d40830c11000114803c080df130001d4800608000c5063e88807e09441c0020084d9650001b480b408009850699bc801c08af0c03fe0800101bf48f08012080bf5d0001cc801e,
  0x1d088000e08205090004cc805e08002f900bc10c0024d6b240036700060001220468c003008002b300b7d4805a1cc3e800525c0244002401dd24003814464c00540800359005aec8042197f2000240b11e800760801c2b02759480e604976000481e3070002a038a6400fc08939cb00001c811e080116f02f32880080809d31000ff880360802ff900385c82a0080130d01897485ee0a8370000a369c6c002608002e704d530804608c663700003c80180800be920c2bc801a2b08e0006c038b280010167dd8001a0803d910003d480229d845000241ee71800660a211cd00000c806c080914f009f2480201daa7c00640dd58c005c07b424004c0801181000d5c8012084a72f0000488014080002908000434030a10010653b80001827ef1000b408018130068288318080321706de4881bc6d80c00342c0db6c000e,
  0x3f7dc007806a52c00160fa7b8000c78df50000802ae20000a08021d70e1954802a1f87f8007808144910020b88018025de8002001f2e8008408059990004308052100002551456c80140801a211505ec84ae1082e8010e52e54c02be0b7e700032057b2c00309a5e8c007e029650005a0205b40054154624005a02c500001c080094901d8f880021b8fcc0016080210d0240d880360801583002bbc805c08140c00a02aa56c007214d4b0004206156c0008082e9c10001ac801e08038ff0005808040080c64f002a0084740859a6100004884da080c1bd00455480262b305800120813967000104803401ef6c00144556bc0030071bc4002a0852d83000170801c3abc180002020e94003c080698300b54c808864c944000202b8b80034039480005ad726a40012,
  0x801d950026ec801008023a709d0a4805c13e32c002808002b308002f901287d008c24dd440076c746d0001a0f43dc00ae0856857000040869c086584f0000c8807608003b301911c8024240714001e080135700a698800edb565400ba01d0a80004080011b080022d087301000e0a1984004608008cb022e78805a7ff77c00f20ed340006c3cd5c800585302c8009e0800e09009eec80360fd130001c08068ed000438802a309a8c001a1adc10004608000c1080016f025945000604024800120829a0100006c800608001a3022848804a02007400460877d7d000198803c080876b003bd0803228b08c01420800469004248839c08000490800167047731040a067894001c08020e30130ec801408814400700804429001584800c167034000e01c5b800900868243000088805a08086170005548012080a0db00109080160803067001f8c803e1687d800180803f37003898802a,
  0x801051022f28805a346bac003008ca9250000148070067f1400081b227c0082058980009e0864d8d00018485dc0800cbb00b2f480040a318a700000c803c080b70d00858c8006080070997c500803e09392c037e0801c3301c41880220800ae5058014800c080018d08001af0ac29d000c08011e7002e14800208141000760c4764003216b740000608014e704af6c80180800a630048648010085727500009c805a4430d0001e080ff85000144801e080098f004f68801e06a80c000c080002f1b51fc80680207f4002e080044300e08884aa08008e9009b3480500b8336b000004804c725b8c00c8091d7f9000014802a0856a9d0000b8802403b800015a0807d3b00053482b8080c551003714802a080011b1015c88030097ba8000e059b6c001ed54db0003c2cb2c8000a01d7840074080015b184a0c800c0d6d3c00100800089080038f0bb645003608122110000d880ec028a200072,
  0x80138b013d34802a09b8f8003002df18003807b0080070029ce800120596f4001808a8db500002480120800eb7002760800e060b8c00280800ab500e124803c4afd0c00800800e570e77b48034080180700a9a48036080203300acc8800608033c10098f4801a0800053042e78801e08008e94daa6c808461dbc400469196f80014be6e100070493ad00026080a28b009a7c808e08017b3000b2880380875347000118800408fc07f000030813a080261501fdbc80c07dca1c018605ee70020211fbec0294b0f37c024c81350400d408028070051ac803a0ab8d000240800493006708802a0c321c000209507a90000108016080006b51c504800687f168000c028da0001aced2ec002a080214100354880660cb9ec000a08e50f9000048805c080587b0007408054c062a80022080022d02ae94809c42f9840018023c640032,
  0x8944f8000c0800a8b3dc1108012080006d08002d702ff65001a08013c3000e1880ba824ac400580a9945500000c801e08000b508001cd2920c900240800905037e30803608002510c0444805a0803c8900231081a008005570643d08484080ff5b0003488030322938004a085f42f00002c80300db1dc008a0818d570020608046baa92c021203b7b000ae0800a390084a4804c022fd400141e8f3c000408004690081e4800c080545300261c801e08024af00586880080806d2b01a6d8807e081bb69000914804206adc800100806ef9015a6880803bd7b8007c08003fd02c6d080fc03edd80038086524b000028803c08ea30000c01ffa800701bf07800c80e3e78024008012cd0a43f8814a080187f006644800445c54c00063b4840003c080001fd76bf880b60800e59001a5c801c02360400d4021acc00d008677650001a480e00ecf0c0058086fbc9000084803e088652d000130830a,
  0x80049310f1d8808e0817945001ac480d89cb9f401262e0dd0000e24439c001e08001f7080032b00f9f900220800cb30016ec801e0562c802ba18095c02203811ec024c080509f005cc480620802011009038803c08000f1040f1080180805f350173c080e4080015d080021d017489000665d88c00400e001c0042080074501a5c8807202db1c00480800bb9006b4c800e1f90d8006608038e301282c80300261f400c00800c0b71582c80040507fc00141d9cd4006408006df03288c8036b72b980036080015b080040f00aee5003e0800377413060809444140807b208050770106b480701abe0c000e3b4e6800660800dff2232ec8004831cb4000e020df80048080089b003fe881da0807f4b000b148018080bbb1000d04800608002f90131688006137dec00040806d5d000d14803c02508c001805acfc000219e8a8003a0805d79001b248090284eec0006,
  0x801945012254800a081f5d3000150837e07a64c000e080be9f000c3880243153700016080810500882c8002080033b123b00800c080030119dc08801e0800f0d00e29480240800b150b67ec806c0812f8f00133c801816ac3c004821b0cc04920800c113de41880be080092f07419c803008006b90080948012080009d08000a7b3d379008a08014a1000ccc8006041ad8004212c30c003c081bd5100012c8008944f3c00280801bef00165c803e0800ac12848d0803008f771b00001081540ec208003608008e900957c8120080036d204d74810202251800b608004cd064b2c8004080283f00da04801a024c7000182339e0000608009d901d95c8096158a38000c028430000a081301900054c807a08053990005d883a0080046301a028811408002bd0424e0815e1613fc000a080061f0280b080060274a4007866978c0032080546d0166f08030053230001eb00354003c0bce9c005a,
  0x80f8050039c0807e0800347004b24800e08016a900c1288052487cbc0134337e7c03ca0243a8002001b8d800a00816d75000eb8803208008a5009d3c8012100004f192e008012080098f00bb9481540800ddb199d1c8078080070904c6bc800c02ccdc0026080043f01a360801c0801af30149b88068080179f096958800602494c02da0823585000558803808001eb007b68803603bf6c003402e73400ae04d208001808001c92b75f880181c5dc8009e05191400162392b000da08004ff041b04801c885ffc0014d8fa24016210a8180210080055700dd68821acf0804001e0baeb801040801d87023bc080100800283065e208006085ae1100003c806c7bd5e4000e0800709004ee08034918df8000608154d900012c808a08000977755a880660822147000294807808002655acabc806601ff50000c0805afd01bfd8804203ba9c0062094ccb10000108006,
  0x81aec10020d4811e350fa00050080144d00d240804c0c5b3800320c710c00ae0805d650037d8817e08002570071ac80720877ac70000488096087a2190000548018080481300051c801e034a700072080840500024c813214fec800aa21d4a4000c697bac0058086381b00023480b60803833008f20800c5be038004c0801db70a3350837a78e6d401180808c1d000d74804a080a41d0045b88016080228500687c8024080050b006b94809e11d6e800c00893c41000028800a080d17d001cd4805c2ccda4005858e1d400c6080b4bf00048081a0081c091000bc0803c08003b9003c88809c0801f7b006590805e200e1400aa0ada8000cc08000e308002bd0a2869027a0801a7d00ad9480801530ec002a9b8d60005806ba300012080a931000e048048080f42100300c806801a14c0046b7ace0001e6ef10c010a07b4300090046db0002408238690000c88034,
  0x80477d004e3080aaa13f3c00060b76b00078044480010c1d1e580228117c18000e0803f0d0038e48030080035505f09c800608015050098f0800c080097100a6b880d60801a9301236c8026081e911000080800a08001df1492d480c6080017f1d11e080fe080186705c11c81bc0565c400607399f4009c0801af300f6f480e46980b4001623898000125bc8b4004208001670800337009fa9005a019cd40018202764003e08021130033b8802208f56b70000248006c78918005c3dc330001ea553bc02bc4ba8b40030097554014a080077902fb9883928aa364003a08004450d5270801e5f2a34002004bfbc0004080380500e604809208023ef0d2d18808a0800a9922975c80840ca72c003a08011c506c0d880d80801241006e888014099e527000020801e8dc52c004c29b41c001a0335180046088534900003c80c808003d70141a481b0,
  0x8005274e7b90801208088fd000594806029295c008c0800c0b3e918c80d80802e330008fc8078080356f00e344812008020510079b48018080004f037664800a0f0c90005a0ac6140006050df000d805142000cc586c38010e080689f00ab9c8002093325f00002880649bc760001e01bd140012522b40003223bef400701bc54c01760824ab500007082748576e802363c32e40022081cc9d0000d8800229683400b4101e1c002e0800d810a6ef08002453c94000c0803707000de48054080271900b14c801e0802e57009cd080041fb2e800660f48fc000e08001f71fec4080ac08000e3061d2880140913c0003008c01730000208310080c3490009c080300497a0001e057c9c007a080fbc5000130804e081543f00015480dc08098290012fc803c0808dc500b0f4807a3bc8d0003408006471ac8088026080092b23c8ac80a0083abdf00006c8156,
  0x80d3400d0080b8930004ec80506a9c6c001203c590006603541c0036096e080028080040f00a8a8805032f15800040800fa100372080060801d23093c848042365970002602f3cc001e080076d0554c8804208030850260cc80ba0802803077a1080d60869c4012008061910002dc81040f40dc059808000bf01b6cc80c63310200048080013d0b48d0801815582000241a8cf8001808000c769a3688038457ac80042080771b0100cc807205d970008a0bf5837000004802402cf3c00400805e3100216c801202d4b00032080cdd90006f4806c08b93c0054be7f3c004e02b9d0001809b2a0004ec1292c003a083fd850000f0801201d3640032024a2800240800059a6bac0806008003cb0a690080780a16300076080127300645c815e6f36b801061a36dc01ee080029501f780825e08001672a763c800a,
  0x800b7b001dac805a019ce0004805f19000682c1e000040366a80002aa82c1c004a08017a50021c8812a0832bd900066c800814673402d0129814040808005990d78f48034080065b00423c80560801669098b708028970fe0005c9cfc580012032a640004080018d00c87c80123b9b68006208e9ab5000014803a08286d5000120808601be24008e5b048800181e577800f00857f1f0001f880740800d2d005a40800a0804dcf005b8c8042080d8110008e880080ca538001e08071e100808c8004323e8c002404c434003608055e70071a08032acc0e4001e08003ad110980801c5ad72800fc0822a05001170801e5e920c001a36d2e0004c047c2800140800133080015b100e21005808000df02ddb0800c080556301819880440812779000290804c1109e800b655ed6c01240800c4100453c80300524f404da21a470015e,
  0x4eba0003e2dcdf400b40adac40456080ac9d00a1f080067a91bc00160872d91000048805c7ebc20001008004cf192300810e08013df0100a480f2035f000070080025708002a100702100682fa1300010040410004408281710001a88136b90c0400020de4480004080033d10c65080180809b9f00d800805a10116c000808043f100053c8012185f78005e0d650c000808066310002bc818608024dd024f4081ec1b1078014208008f9008cc4801e08005db007128800e08365f900070c80400811d83000534806c0800bfb0803048458149f0c0028055f7400140887aab00004c8016080035506546080120806e3b0176648164081567f000124800c08298e500006480303e3d9400220f9828007a0281e40040c22884006008001018a7e84800e086918007808046c901124880780800eb9024088802a08110f500026c807c15e79c0038080179f000d84801c,
  0x1645cc00641cbf9c000e02c1b8000426c31000c29dcd540060080a29b001024810008099ad00cfcc818c769044005a08010f31732208014053ae80034080103d03a7d0803808016450206e0802852e990000e0c834cd000004803a08003a105a3c0803606a86c001a08002cf00fbe08058080006706c870800e3337fc000c0ac6640036080385702f2f08214a17e5804ec08000b505cfd080664cc26c000208079f700538080900d5e60003c16c6b80018082cd80034ae0ed00038080091d02c1a0801e080201b085cdc802208012df031260803208056b1001804805a080083f00f518806a08025190709a4800208e2861000010801226bb8c00780800a810146a48030080281f00329c801608001b1080032b0087f1003e212efc005a36f0a0002a0c68c130000048004080045503fdbc807e0809ce9001698803c76257000f00800c916a3d70803c08005931c0608806c,
  0x8016090c9388812406a020004e080871f000bf4812c2045f400509e56c40084080a699007dd481fc080017508002cf02f905008c05e2f4007c02669400300d1b2c006e0803059000580801e0800fd10013f4800a08010514c7df0808024e410003a0819259000204807a0802c410033b882ac08240fd0000708118206c40000e09af6c00360cf6b8007e080187f0122bc802411567c001c082684b000a74802408015c1091f44800e08006bb00ec08801e08001851bca6c8082122688003008002f524ae7880806cf6c80144080438d0006d0809608081890008e4817a08284db00055080580804ed700156080780800ae50023d0814a08003df9eb2fc80240800da30027cc80240354e400a2064878024231ea0c02820800191017500806c045538002208147c7001fbc801e31aa48001808bc7b3000018802a08000e901a9648008080580d00db0480ac08003f50800449009895002a080008bd983788026,
  0x323d40004082506300006c804e085e4e700006080202808e0008a01bc34001c63ed54002008000e90628b480ee02e9c8055e0bc244002408022e1017cdc80660b071800260800eb100c3dc805a090225100002880360800137337904804231adf8001e080061700cae48012080007f0226e8811e42dd7c00560801ef700163080d0080281b00117080c008005111684b0802008000d3028e50807e0800e8f00fa54801808bd415000034806c080550d0092a4803a132af8005a10adcc007208019fd0017408038082d300136091764002c22a02c028c5cd54c03d408031d5015884800aa6606800060801d1b014a3c8008085c59d00002c80040e2cec003e0809faf001918801208496bd0000ec804e0c8a2800d608003e507e33c80420800e210251e880b43a05c000140e7e78002808008510a5528801e0800223027eac800228fce800160672cc001a,
  0x8005d10102d0800c0800ef900b33880940803b3901ec908038022b20004eab07c4001c08009f7005e748066080ab890015c080960802813029ebc814c0800517073c3481260595d001680800cbb04502080ba0221a4000409853a7000024806808120df000544801c0800f4d00f0b4801e01b12000965baff40030082ebe500018c807827d7040024080032980ae04815e08000a3c0fa6080cc0801c2d002458806001d098001209ab46f00001c81d408049190067ac800c08066c500c7cc801e080be8d00014880160800d3d02bf2c80182993dc00060330c000601800005d4aa80806608000351dafcc80322a76d000283dbc00006c0800d8b004d5880120811bdf0001d480566e4d1800220807eb9009d74806008001eb04b35480420800ceb04b4b08090080946d00f1b080420804e530004748066993de0004e7759d4018e03435801126dce0c0006080067f0035b8800e02af7c006c,
  0x80d49500420c801a56d17000100810c1900273080240331f800120802a01078f9c800c0800cc7006edc8002085d1a30000388058081c8710007f8803e0dc574008806dcec00b09482a4033a080008b0ee18880443ae1d00046080675b00054c802a4f0bf0000e07efc400760419b8000c08000ad7970d0800e0801c8b002f9c804801f324015626f8e8004c08026150ee6e080421f4ae4006e7f840000300800377018f20830abc0214001e10000490946b0800c0800e4b0075d88042036ffc001a0d378000300553a00088086f2ab000030805c0800139c3aca8800acec9940048080189b00122480800806187000604803a179c4001140a56780236040c0402620e9b38002c08004ff097910801e06302c0004080d8370002c4805c080011901d90c801c0820dbf0002f4803c03db840032772880000608000830514c48072,
  0x1eb4c000260865537000164807e05dff800280801025042fa8801e08075b900095480b60800557562e80803cd177e801200809319003d7880640823c5700030083060d647c00a8080114701c944817a0801837009d50838a23f9f4006e080b08d0055c08004113c2800240800161ada990800604322400023a136000120805d6d00051480120804d510206a8800408010e704f8f0801a0802635008a1480f66849b00010080110537aaf080084037c0005236dcec00142463dc00660800ceb01a828807608d3d6900003c800c7a38ec0014111b5c00242ecb5c001e068de800240a7cf0018a08005ad06564c80380803631039764819e4932b000be080377f0099cc8182080217d13d65080220801f49000aa4801a080076d19e958803a42458401041ada3c019847516c02023818e800060804ee901c4948026040910008e080006508001cd0e00c50048,
  0x3d390004c080908500226880320ced5c001c08001cf055b3c800608380ed0002108018080038b0800517008d01002604a434009a0e9580003808028c10031108064080006b08002590244c9001e0810d0f00012c802c026a8c000a080470500a0208030080468b033240804e5e29b4001208014b701c080805a080998500267c8018080972500114c8008080013d08003f10157fd00587dd234000614cc7000184e4e6000540800c25006408807e080766f004fa4814008003ad067574831608001bb0800371014df1006809b980001208001cd030c8c803408b773f00006c800801fedc001c088209f00002480660800053080020913542101c20800d790029f48338080028d08003d70064f5002e75b250004e02bc44002a080003b08000e506e8210002080061f005374803c0800335043d2c800608002dd016d38802e081395d000ad4803c0979bc000e0801b4f006908802222ee34003822e074000629111800783fc99800400800641002898809c,
  0x800cc71f704080120800e2f00366c80b40800151080062b01d5d500ec22b0ec000432ac540048080023b54e1b4806801a23c004cacfd94016e080703300c30083c2080538700370c82da08000f108001b71d8159008002fdc800d008000a72acb588002080b32700beb480180605ec000405447400140810d1b0000d4809c0808233005a7480a808001c105a3dc8064080c47300027c80260cc8a8000c0802d4308a590804808002c5a29e808046080189d000eac800610c63800b410ba8000909b6820003206dab40004080608500075c801a0806bbd0002c0800a08129470000e4803206af58003602d25c00728fb1180114341410000a081386b00015c809008003710b6004801e080819d000ae080020810b7d0001fc806a03d518008a0804ce10009b4801a1376c0000a0800595c27d8c80080800f0d1cd4f4805208044ad00190880680801625007c5881800800fd3008bb887f80808747000f688024,
  0x80071f013d94801208000a3080061101b5b900960831d6900035480180800dc7006e1c834e44742003900800017396c0080b408001331042f8804408001af040a508018080a5e3008620800a099efd700000c802601ec80000408004fd14d348800e139244000c08000a306764c80120801c8d03b7a0803612f2440046080808d009e588020080030500fa18807610b6b400020823d0d00050880120cec24000c08001f301bc0480dc080074b0231fc803640e288002008029870139e8805e081e07f000624802c0816741000a84803c0a898c007007eaa4000e33a3700024080c5950016588144080ecf5001d0080d60673ec005008050ed005e1c8072081e9d700085083400802c930027f082de5f6714004608b984900001881b207af2c003a100000d505d7080183993000014068c7800120a234400b4066e0c000a05839800620800cb300759480180757cc00422312c00040,
  0x1c1e8009201abe4007c08018d1040f2c80309ea024000655c6b000020800f6710deac806408006a300837c8036081a0e70001f88038080160f082168805a63b08c002a08065ff00aea0803c3fa01800588891b800480810e1d000108805602654c0054cbe204001008019510009fc806806e6ec0124bcb3a4009e08004630a5c208034067f68007e410334001809741370000248114110ea401080801093025f5c84dc080f1af002dac80100800377080041b00d1ad001a080045d09f8a8801c4bbbb0003e109514005a10000255399e080a80801459373fd0803cd82348001e023da4004803b59c0046080033d05d48080260818d450000c48004814524007e322a700014cf3e680006082fb010004fc806a136cf800e40865e000ba1b372c002608345d30000e08006080601100110c8024082cdf50005248042080457f0008488046,
  0x27ce000064080125f0055c8812289b73c0028080058f08006cd002905024808006b907165c82bc040cec001e0563a000120804b4900066c80b6080c197004070807208012470035e48024104f0c001e080103f0047f8803a148c44003c080074501b2ac80080f6e140028080002b0800641077c7d00023ef9a8001e081881b0001c48048081e2c006a0800ffd061c38808c0800c070033e0804008002ef01b96080ae0b643c0054019b9c0084080db73001494801a0d4da002e60800337072294801208008272d6db0805c1621d80042088bf3f0001248006080e5210007d8856808239ef0001f8805608019cf00bf2480047d130c0020080073701749480dc0800ef90079a4800e0b9270005802352000f2080103d04c9fc8082080202d0019f8808a0800c2f00258c80200b47f4003c1376b4000a02ed58009e0441dc002e03c0c000487c065000500801b59002cb0807c,
  0x9606b500002c81de0809b950034808020080197901d44080a0072000025a05efcc001e0803001018130804c0308b8001817a9d8001a0803c65000cbc800c080924100031c80580800d0f0584948014c3878c007cd95aa4008a095838007e0c5a54002008002d708003710109650096081966f000910809a08060370016d4803c0202140078080358d000444824004bbf401ca648e000024081ba80018580dc8005e2f7144010e08210dd0005d081d60f386c0100081cd9b00044480021c9d00001201fafc00f67027d000d05a27f000147934f8001006cee80054081ea6f0007208038080006708002931650b1004c080061700b4d8800808013df01f25880120381440012081fe4f000700802a7fde4c001c470514003605fb38002008047b1007d98802403ae80015408079cf01588880aa0c89ec014e080017f08004a3028ba90074,
  0x343a40020080136d0fcd6480046b6364000e1800017a5ef98804c081bf79000de0800609002400aa45ec000028319e3000144c1fa8004e0807e05002d448040059ea4010a083bf1d0000e880d6bbc04400800800c83012994800a255648000c09d980005c025d1801300adbc8000e08022ed00329c803c0803b9b00249480060819afb0000f8801608003fb008f34801808243d70000848032a0920800d80692f80174080038b04eef080a00802ea3005bb080ec08055e7013198800404215000803816700016b4081c00120800259080092f007801005c08026b3054278803c2f0e700424182f2800b6891454007c08001b708006a100bf1d00240801d390030cc804208002cf005f28806e080134f0197bc80ccc335e40060040894004008018b30be5cc803608029ab000a688048100002b15f798c02a0818a4900255c80442a1034001cb32014002c,
  0x80222b0019b4803cb64b44018a08002dd024780810408a31f900003881d20800281005dfc800e08007db0391888006080a89700017c801c0824c4f00027c80325b9d30006408000a708001f70872b9000e0807ebb00406480460801025044a60801215f5f4001837c20c004a08001cd0088d8807e42d9e4001e0800c5b018e80834c08010910db1688072bd7e840002081689d000200807e080085907ac7481fc080031d0213b4820c5baddc0016080246701b2e8804208765400983891bc0028080035981d34481b63b22480012082916500006c801803b3040026080d4930001b8803c026840001c0819c45000b58803e08001b1017e9480480800c6d0024dc805866f51c00680803be1064ccc801e5ce1c0005410d90800360804fa900211481d40ecb6c01ec080463300505c800cb8ff1c001008001510167c4801e069438001401dc90001c0809007000d3881440801d750279f0847a,
  0x151010028608001a306acbc8224080080f0076b480241209ec00223bf370000c080026b00a3f88008b49bf8002acd8b0c00b80822ca50000fc80680800d8100209c8078a7eb8c015609a5c800600804d8d002b4880160953f9d00002480387b324400100803acd000ad4801815896400540801a11000a4480f608002ef0113b880180800e71014cb8801a0800a7f00cf64809a0800025994c80800808002b3080033700b091046008005576b283080620865e2500019c803c030b540046080e5cf000108801821a758001408669f50000b0805a08151cd000c74804253f93803cab446ec0014085344300004c80060801f85012790804e0800aab0925e4801001f4c4000282d930002204467c0036080ed070015608018080038f01a010803899b680005408d237d00003880460800f59012a44806e0800c3101af5080ac080058137ef1883bc02f12000281536f00078080254f10932080aa,
  0x1977c4022001e6e40026557b880028058488006601b3fc000e081ea630007f08042080134505d2bc80106a953c00a8080118d021c6c802008013df00763480fa08004250440e8803208342df000244801c0f4bfc005008001390324948016a93da00122258adc036408000c5077ff4804a4a1bc000880800a3910aa30800e1f226c00460b521800a208190d300011480ce023578001c080238312e9d0803c08048a100d7888096035964007443b04c003008006df34172c802e0800c61001848804808039eb005c58801e5e21bc00080811cf9001114802808011d706678c80380b81ec00b8524b8c00d40800335004c0480ae0800e75006a58803038ed780076080109d1118f4800e08308a10001708190272df0000610d8bc000c06dfa4001e080db6b0029d0805c1e434800220692ac001823febc006c080003d0d7604818e,
  0x8071db019184803017902c001c0f3174000c08083dd002b2c815c0c849c000205d670006404d5c800b05e03180004080045d02eb00801e8c6bec002408052ff0095f4809c04e0b401140800e172ff2ec806e6f4dc0003a0800bfb7890848072080095f14131880140814035000440804284077c00641963a4011408199930010bc809e1b33d00204080070902b708817408c36970000a080040804b0d00073880421804d4026c081cdcb001784805a080055100aac88018084279f000068802e080031d0052bc8012045be8003cb4cea00002080a18d002f6c800cb84d34001006b154002c0801dc501bab48042080061f8a506880a0042a9801402cbe0801781825080080072d780048080d37b0005a8804c080247d005af0802052ef500184081399700025880b4d839c000800800b930016408010b24e20006008015911c476081d6,
  0x816fff000c98807003fd38007e01fc5c015215408800ae076ba4001c08003df031f748012271b60002c0800cb9012ab880242297c0000645728c009c03140c00460802a9d094110815608019a90020f4800c3b6a2400aa33d25800820816e7100075c803c42f2f40432026628012e08019ab00607c80c00816ae30005248132080bb97003268802208070190002ac806c05fab400d40801915001334801208037f100131080040f37980042080022309a7f4802038646400424bea80003c950bd800400229c80044887c0000cc080fee9005b588018080164f0015c8802205ec7400480f35dc006e36c5c80220082b807000108815e0800829027ee4808e08003fb067e30800201b1e40010098668500002480240ab9fc00123b95e001520801d7b09fe5c8282082af25000428805a01c58c00662a8788010e,
  0x4fb4c0256087ea01000048803205bae40042080246701f00080340800aed163488800e676874004c4c29e40084092a3d500000c8002080c85300072880d008001a508005bf019b4900060809f5300ad04806034beac000e5b1ab000b40800ddb086e78800406d0e0029ca8810800a8080467f005f388334134c700104027b08004202274400100796bc004a08008ef029990803a10c8e40008080d70b002134804e08004cd0885b0801608004a30c1494800c70122c010208022a30038b8806211cb9c0036080338300189880580802e9300ca08808c08000b5052850800a080003d04d79c800c080028711f75480bc7fc57400361a24c0008808012df089670808408041bd0064f8805c0804b1f00d27085c20804d270356dc803e08000fb045b50802a08033f1006244801e8c8c60001064a1c0003e0c1534002a0802ab90020b0808a080083f0040c4808e08008590156c08014,
  0x5e9980156040284007e048ff0003264514c00060802485000e2080180737b0002e08021f100a6448050652f1c005a080129700400080d8080371b00feb081480299400024080c3bf0021d88032029a14004e01e538011808003a109766880980528e800640cec1001e808b2975000080803c0876b89000038800a080d783000144802453b71c000c08000a701a43c80a208313e500045080200802ff9001490801208015d7045b2c8172457c3801f2080009d01a78480020f3d6000300825e85000140803602834c0004080103f1e77dc80140800c950028e480600800107080015b131c8d0028a32dbc00328c8e70000a0800095067914806e08048f7000f40807c0825c8100037880f00c6678012c08002ab01755083f80800b89002de08018067630001ebe9e440010080013708002d7014ae5002608a872b000038806c0816a410003708016aaeb6c003208003470045a08066,
  0x59b54002e209730003e1ebf54002a149e60001c08016b50055c8805c08025190647b0802808001e7011fa0806c0800ad94e69488066081023b00408c8002c356f8013c3852c0003e14e3cc000a0d72b0001e08003b30a62e4800c0802eb10090b4801e080044f175c20804e0812bd10013d48002066b0000240775d800d011a588048c8be6000384331bd80032080ca8d00012480244f550c0004080f7b100015c8038082466b00025480180807b2b001c64802e0805053013458802c0454f0003a2d7f44001808006cd00b55c801a055ca800b402b3900028082e9670005a080846e5608006208001eb594afc8012080033d378650800c08066cd002378806c0800b658b4680803428a02801e20822a401242e9a4c026001b7e40024080025100c2cc8054356834000c0800599003454801c0aed74001208005ab0174a88078,
  0x8301a9000a44801e305ec8004205859c014608010fd07145880d65978ac008a080007f08002b30a27990008054718007608000bf49272c80482e101c0096080378d0006908018087d7c700006080a42069980036108e6c0006080100f3f0a6081000800653876c60806889a770001608000491f7c64804408013f90012dc800443f5cc000c2b7274005407755c005408004fd263eec80140800dcd00518c80ba098a5e50000108118080048b0e4d2080780800f1702e17080240800377c7ae08805662d2fc002a23fdf800302c62a8000a04491c00960828e19000078803c280000370071080020979f40048080055d0ed7ac8012099a7800300ed2d80028080010d01a748804808002e7009af88098080031300cba8814808018a7000cd8809e987efc04f60800f5b102ed0818e0803cf1002da4801e0800481088fa880040831e8f0005108002087702d000034801c080d0130006848104,
  0x80011502069480120800755017c28802a080064d0037a4801e08006bb5c85d8803e05e9b4002409c6bbb000014805e4830a800f0072dc800b0081ace10003e881900804bf7031f388014080015100bef0801c080118304a688803e082feb70000dc80d0080116f001a94845201ad6800060801025002864802a033da8000a4afcac001e091add30000188056080833f005734800409d854100000c805a06d0200008080042d0068b0808408130690020d880be1097f4003078b0f40108080082300f32480ec0a4a7400b80800bfb005cdc801a9d922000640805aa1002aa8801408009ad07af3080460800d3d0151bc80308439fc00aa0800eb7036550811e289fd400180803c5b00183c808c08683db00009480166fc84000020803ec5003c9480122c9c780028080001f11a648800caab290003e0339f401c80800095080048102146d00480ac2640474080336b00aef48046051f600006,
  0x367c000340800679282c7880381748780094080013901d7c08074077c08010c080501d013a4084b00801a7b002460800609c8aff00000c80380800e2f06677c80060800cb5007be8803c19a6e00030129680005226127c001e414060004a08006477f76e4802e080002908d8108002084432100014c805202e788000e088cd7100001c801e08001eba50790802408072fd00af88807e0805e750098e48018080386f00079c802853d17400f004afac0026080554f0004c0801208020b1000b54802a080594b0036f8803c08001915ccb108238080222100c12080500805147002bc081f808256ab0000708118080075701b66081b8b3b49000300944eab00001080a2080044307afcc804c0800e87199fec801ebe59d8006c08024dd0a806080780387f000180800727017f40802610c2dc000405b674000e0682700048080754d004c40804623e074011610b298011808014b1014a188036,
  0x8002230280f4806c06567400064e68500016080254b009b6481c427f81400789ac5c400109ca494003e080024104beb0803a2e5684000e039a60006c08000bf1b3488804e1fcfc40018243b2c002a2d12080028080f5d100568880249c081000440800e6b138208800a227904003e4854b8001c08004ff0360c08020782080000460e8f801a408010fd0140108204080050b00a5788108019a8802acbbdf400018080034700a8f0801408046f9011018800a2787fc00021c74d0025e080127d0117ec807602fa48003c080011b0a329080d208017d5003abc802029f6e4000c022f94004208033a100443080f608007ed0ae634800607e9280012080a82900025c80189acba4003038f194005e0822ae10005e8801a080006d080018d404e1d0160083994024c080044f00747c801408001610cf1fc80123e2b100018,
  0x8002e7a2fbb480160800115060cc0801e58221c0008684fbc00468df85800142273c000040800445679f388042081d11d00015c822a13cba000880606f001100cdcd001120805aa90065c480443b25d400420d1200004808030d1007670800a0800355710cdc80480800137029fac801e0803235006b70807a04ff0c002e0800b230191408062083f6c700052c80a208135890000c8820808009350413e8837a04784c0018cd1164001e30d5880010080315d09efe8800c1016d000080800bf50458808016080032b06b43c80660800d6904d89880180802eeb005508803c04f9e00006080008b025dac8008070384004c55212c0018035d9c0006613950001408013f30026a880180adafb1000008801208168490021d480340807361000954808c199f640370080359b00048c8056163948023e08002515fdaec807a04cac800b8acb678001a,
  0x8018671cf584802c08608c300004c808808004e1045f24822a3d9b0800180716c8003c08011d1009ac0802a03ca3c00040e835c00380840fed00008c80040549b4001a0b867800640674d00078080025f041280804a3cf61c0072d6ff280088080051b6aee288044030a30009c0a15e80006279c4c0028114a5c0024081a9c900030c8126080150b0060a881fe080235305423481f2082738b000468808a94f58403f60808041003168800808001c10103788024378af0001e0810c19001804801608041e70009d8800232081c007e1fc178007e067aa4002423db24003011c0e4007c080011b080025f0ac495003c0896d8100006c80260801ad705a4d880720a9b9402020803f7d012ea080f20800e4b22b58c8028284de4000e569890003004877000240800649010aa8808408b5faf0000a0804e08007cd0035b4804208004c13a1b4080ea,
  0x80035f0b2aa0802c08145c70009f8801004405800020802ce30010048016084e3dd0000a8805a75c9e40006087806b000048802a195dd4001e16924800300804e910003788090080059903b11880ba66807c00541008840062d9dfc803240800e590135408468087610000c073948001002f5f80014a9c6d0000a04680c00260804fa500eb10803c0806fe900033880420801d9f0014a48058081b917001d94800c22fb84001e080009d018810800e08105a10000ec80be07bd0800f2080013d048904802808001d304b30c8048080ecf50006e4801208023dd000870801e1aacfc003c2e6044003004e3e400180894b40014030ed40046080120d00112880440e99300058080006b058680807ec3174c006c080c88d00090c802a0800a13465288807808ed5810000188030080a89700019880240beec0050a39b3ac006e0801cb70084508016,
  0x8033b9070a1080420a84e1900000c801e71c6d000927bb944001c0813dcf0012e480061bf3d8001408008a502d9a0803c1eabf8000a6be1c4001844e6a4009c026f1c00360800623054cc0813208006796751bc81b80ba009f00000484380c9c040042080412102039880066c67cc0004080026561206c803218a400001e080020b01b5248004045d5c006608007131efe10805415ff48000e02657c01da080004f08001d30cf9e9004c048a20001408006fb0215d880be080031d08003e50087e50018080057707a00480840800a1f1d94b4805a08f323f000030805a0803a2b02ed04801a08006a30057f8801608069c500d1f48006080f2ed001fb0800c08000f102a738803c08021f1001fe0803602b34401460803ebf002828801291960c01aa0866851000130838a01be5400d006a3bc006830ec84000c08002090231dc803a086fa00012081f585000c6c80143dc2dc003a,
  0x19f98000fc0802803000d98800808002c50881188154080041bad82f08018080092f1e4c20806c560dd800121ccb0c000608027af006948802c08f1be300004081560803fbf00b05485860824a99000be880960952d4001808005d1035bd4801a7e9fe80058080035f0b26c8807e080025108003a100cec5000e080eb31000fb0800c08036070075b8801c0395a0005cd78aa800ba72aa9c00303f13340022082de1b000570806608007db09255c801a8202d0007008020e7001b9080202c99900010080041917ecb080327b05fc007004314c001a94d1e8007e080316d007cb4802808002810a99bc82c401cb5402d2080009508003d701d4e100040801feb014568801a0816d770009f4800a0800aa90169b08090080f18d002370808c080158318e69880480800161019078810e1c0264029e0800a7f0040b0802608011ab497254802a0aac30001209a3c40022a63db8002608024850ffe248016,
  0x9499c004c08118a300273c8002080818005208020fb001e9c8020080b46b0017ec803c08008c3014b6480420873dd5000028803408004cd00d7d0805c080110b001058805808016f9001848817c097b7000ee62082c0090080013908169c804e080030506154880440801d7d01be908058088920001808007b527531081dc0845f7f0003688394080765500207080080459400066086fa970000ec8010021ad4008c0804f19007d14800a0800c5f0065b88036080c0bb000354800e08094e70018e0804c02296800aa1a86340022080075700ea908104057f88000a0801e7115300c80c20800b890065f0803a084c45d0000b4800c0817d2b0015fc807e08001b1056e98806808055970010a880662aa7bc02c268bde8001e08004c10068c480b608010fd017800825808006d9004af0817a08008694db55c80180801c090040fc802408007f729318c8016a00f9800440327d000363b8a8c000a0b0b500018,
  0x800cf12b221880066dd9cc000a080060d7cc608800c0269700002a5b7bc0030082994002e287d90001a081636d000284801c3754d4002608002830165f8808224165c01440590f4009008b329900006c8126080772d00084083d208131e70005dc813a0813c210019b880040812839003c60802a0802e0d013ca4805401e4a4002608b817500008880060d7e0c000a279858003c08019150075c080663ae60c00205a9f040034080061f0dea2c80e00800cf701099c80a60810e1700084080080800f0b006a30803c0804787000bf8802470d3b000420850ef7000034802408006f7008fd4802a0260900030038f90003657fd94023e08007db7e27a883901d8e1802580800b99002b98804e021a44002c0801e8f028844801e0804a87000958800c08011d7004750806c080e4d30003288024080440b04f930800a08a1e97000054803e080006b0490c080160605340050,
  0x800f5302f800801e08000a30800581019d850118080b885000ce4802a080023b080061f00e941003201ecd4003c0d0ab40076a050780008a82f48000a0801633001e0c801a08d3a1b000020837e081f03900155c827008001f7008b548156107738000408002a149005080540881a630000488030080615b0005288072080002f080003d05d54d005a025dd0001877b5c0005039da2000543853e8002e0869001000024801e0217e0000208008f90a34bc80d036fbc4001a1e8f68002e0aa58c000c08001e703c48c8030765e1c004e080015b011a1880360801069009ec480600ec79c003808001eb05050c8018029b040066038e00001c0815719000dc8818c045db000600802653057990808c8ada68041e08009350de1a481b208009710348e881860bfd5a10000048072259538002408009c72bab0080606fb5400010156120000c080154101a0e8801e08002bd0a6bfc80f2,
  0x13d0dc02b808006d90454d480200bc97af000004800c0802a5500916c803621cc2800180800455006da8801008021b5002e98806808009230035d8804e127244009608011fb24766080220d82f401ca03a0a80058178608003208001e708005db009de5007808ae8ef000064802807074c00da4dd080008e05c81400aa08003e5016d5080345c7c48007e096fd8100000c8006066ea000a808000c1070650801e068e44000234fe5000242609a80072100002522f5bc80120df4c0000c06a59800300813045000bd8804c080221b0044d0801a0307cc002e08090310001e0802c1394c8011210482c01fa0803701014a708184057d6801700800e5d002378814e060a74001e0800c61003b70804408036af0023a880664f2074000a0800745005748804207bbc4019e0801163000e288036080025900ffe480b40fe1cc003e1855d8003c,
  0x80016f010680808c387a48003c172cd0000c08008290027c88012d09bac000c08012c100488c802a083daad0000b8801008029c30506b880a40808be100056080880d1790011c0806ff7002188822e08003d13e8b14802808281110006fc803012da7c00d2080016701696880860803dc102bf0480100811fa5000b7c806e0800d2b05d8e0800c081495d000158801ca42d10000e084de8d000044801e0396c8004c0801a2102c2e08032080fccd000424804808314a50000c480d208000475e7938808a084b9110001cc810c3457a401461a8a30011808000672d95a0802c180000bab58a8802a080655f01a98c801c1e77040024080427d00b574803008101f90004a4801208000a3026d908030084e59b000210805c080011908004eb02cb7901180800199032f28808681f91c0030534f1400b207f96800e40800137080036d012ab10024035aa8004e3e3bec00b01d0a34008436e32c004e0803b810064588196,
  0x8027c500872c8052080042d01a6d0800e58024c00120803dcf001750803c01c74801e021e7580340080228502f9888036080156b001f8c801803d56c002608000716b99508004080036d0c6e28807e0800095080017b020b5d054e08d4a55000070802a080684b00d5d4800a296b9800128cb88400562e27a8001c0800aabb5a4c080080805f5d0005f0803c08012b50095d8801c080094d059400808c08008590b061880280800f53653b08800e0800b9308f7c4810208070a5002788801e080021d008d048022080116f025a2880aa088452900001c816c080006508001f30254350002235bb800040805d170060c0801a08045ef0377e480280800407a1a9b4802008019c701b11c80ac08000e308001cf0cac1500ea75b49001941025180118656ef8033608010af5031cc808a0806779000a9880d2080af7500014480ba080005908002d703a9e100740a92880006080005308002830a67fd0012c7f3880052134bec0020c475c4006408001611315bc804e,
  0x800611004880800a080577d00468c80128871780042080000d21da1c82120f14e0044a080014b08003050627950042080020b0106488070d9e1f80014080029503548080160800aa9ce89bc800608004ff054438807e0802a1d0bdd8c800e08003a1129970802e151104004a24c1c0002e25b5dc000e22c048002a01b47c000a08014e70475e0804808418ab0001b0800c0800071080007f225fa9004208061130002948026080671f0013b8840c081b919000090800808071ef0016c08064080514700055880080955399000028803a181b6c00480800821029bbc83fc08fa77500003c807808001254da8dc8018c57684004a080050914387880365ab85400646f368400b0070b44000c08020fb0012ac807c0804d9b03ee8c817c7cf87400360264b00006081102d00281c800a119af0003008016190129908026c9a0cc006c1f328c00c40804e3d00315c81040804a2302875c801c08077cf0014f48038,
  0x59c74007e0aadafb00000880040811c3f000a208012080011b5655548026c22910000a42f09c006608009ef008bb080a403a5b8003602090c000608000890dc450802808001eb18bb80804a0b232400c4080017f017b4480386d3e2c001608054110069d8801408001cf015a60804e0800dd3003fd4804e08034010005f8800c0a6310008420ff3800840835083000340804008000d308001f3048241001e07020c0074332a2c0054a365a4002408901bd00004c82705e4b1c031802d79401dada5ee8004c071bb000180805d0b0038a080300db3c0001a082fa7900013c800437a46c0030036f24002c0f50fc007636612000841085e8003c2fad20001208000490a44b4800608004190f1ad08084083371f000078805472888000360801e4f02ac54804a0805a5b00178081240803979006dc8801a0909b35000014810c96794400b6,
  0x8d7137000014800a080089b810060803c316de800a4059aa0003004d2c0060c169e28003408008ef3a5e408002021dc400286d533c0012c865380084103d4000e6080013908001df00f79d01d40801837013b748012080357b000c08801c0800e2f0346b0801e04143c000c0800c7754decc804808007d300b94c802a08008a57060f88038a3de28001c082e349000270806644e1ac0012080258d0019e080680804541037ab08064098e97d000018803e32482c003008019a90037cc80102df86400c20800c91002458801e392f3c000c08017f50009d4801c6e49b4018626655001500c37b00084080074b006b58803002d1c80132967d9401c201d580030627fe64004a219920002aa64414001208006a10e0638807808042d301b48880480806ddb01c3288018d1efd8000c080028302a620801e0af3ac00b2053400000e,
  0x8000653e807480300801a111f7124805a0ccd80005a085844d00003c80500800d2d006e8c801e089f300012080044327c8bc800a01cd580006600da4009208000430a19c88012082bd470000f4803608012df02f278800c08149530018a0803a08020a1059f7c800608034af00a9e0805008034bb00344080242622c80010671bc8006e022984004e1d0720002ada177c002220a798033e0803b1b00262c82fe080296f01a13082a8151a8000182168b000103ce3d0000249b49400060802077006ca080040aeaf80080081b9c10001b88094325830002a08000ad14f154800e0827aa9000080800a08002410c77dc804e0c9b70000c06f5e800bcc2bac0000a03ff6c001e08143950001b080500801dd7036730806602987c0064da9a5400149ac9ac006c0b81c910000048016080135d0403b08062719b94000c0800b8d0acad48060,
  0x8003ad1121c08010080035f102de0810208001b7265794803c08053f3005f7c83748afb0c01f6153db000500800e21001850801e580f04001e06aa08000608a7dc0070c3957c0042080cf790013f880540800e7d0026a080fc0800bb75577a880f8080030501b608809408000a309fab0805c0837327000658804c080017b09ad40800e13061c002e080026b069a38804208108ad00018c8086080089b0fca48805e081e5150010d48066080059302a69080421000527153d4480626ea308015008005d10579e880a00805197000318810809d75800c208083e7001654806a9fc660002408007ed041fe8803808001af029c48801208004fd005f5c80960800493006cb881ea03cb94001e01ad48002a081ba090007bc8008080765500034c806608000c51bae68801e080130d0016e4805e0810e770022e0801e08001a542a584804208003770203a081e02c24a002e2080124700114c80748d01cc00905f8ec40040,
  0xf8b9c000c0a4c9c000c8481c400040800cf7815a0c802a08001010feb50801e080058100ce7c800c1ec74400800273bc000439354c04500809fc700134482b40981340070080d16b00108c805608770a50001a080b801bf90001a202f0c00ac08000b301854c804805e44c01140804c79009e7c800e4ab39000601d147000700814bf100177080022c05ac001c080472900b61c800e08038cf0220e88028112f980044045a40004208e5fc1000034801803c3dc000c080772d00091480060784d8002a0802e33000a4c8100080acd9000aa4833e1eea28001e1402ac018a3e8e18002608000e90c1a0c801808010bb0139c4802e08000e30613508020081e859000350801e55b61400a2080021d080025702101100d8080018d02c380813001a0a0011608f5d5900001c80d025074c000c04bffc00123968b8002644761c0006,
  0x480b400120e7618006002eed800600800095080023b020869001a026674000415c7440018666204006e034f400010080ed5b0004208024085f79b00007880180801b830f4ab880b404fbc00038081f97b000af0800a0840fc700003c80120801e950020288048080006115a6f8805c43f870001c313e18000806ed380078092eb800700803659000618803c04ca40000c080521503268880600800e5d00b6888014080107300fbc0806a08006110606cc804a0a80f21000008802e08027c5003a74806c7648d40098081188d00013482520824e83000790836a3f5fdc0030080044901262481680801b47009f2481c2020d78002c4e99b0001e08020650aec8c80b40847c870000a480540801381036a1c80340800139035d5480120800a7501d56880361451dc005608009f501b4008048082d9eb000050801608000e508001f3014db500062f90e8003c02f04000025557e400f0,
  0x80044fd2d1e8803cc25e60004a07aee40034633b64004201a5e0006c080e0d50009488002080739300edbc80a0080103d003d2c8020080153701de4c825e0e5568005a081069f00584c802a6f5900003c08006071c0c7880181a603800540801cf3012c7080540e0e1803c0617d98006008027190a7668808e51e1cc00081bbfb4001e08008053ab0a081aa5e1224005e0800a9f01bc30801e080021d082cec806808112910009dc80640801475000e9480620871af100002880041000035cad070802608091bd00034c8076062ef8006c080035b0a87e080141b759800780928c09000038800a08029110041ac8042087bea50000308036084d11d0000cc801808035ef001a9480380802bbd00258480ae33b34801860803d1f000d24806408000e30360b4800808004bd12e404802208000591e1620803608007611ae89c84340eee2c02c4929a34001c081001b000bf4802a1e9dc80066,
  0x6131000010076ce0009631e72c004a05f2a0006a08069bb00fc5480d4083d9e7000064808e080077300616880320800083080009d0236bd013c084fd5700015c804a080e819001778819821c208016003b6e8007e08001b108002e7018abd000608018670049e0803c28b22800e65d38840334082058b0009b4807805b884000e5229f8004c0806a9301d4f0801402d3c8006401f7a000240881580012088c2c006e0817b93000ce88006080039778827c800a0812cf700046880320239a400900801ec70039a480a046b2dc000e3747880028055e7800960800f670023c480260802cff0212f080ae08481330002d483a60800a7f0d0ab880a208000ad6914dc840a0278b00010080285b06b490806e08034e103587c805208000c513d2508026224c8c004e0811ddd000a888004538bc000a2081675d0020ac8036080014b080043f03c5710002080010718a13c803003e854000a,
  0x8004cd1dbbcc801e5328c0008030e3c0004608179fb0003e4800c08003df864b4c806ca9811400c0080002908000c53a032d01b25ba2a0023408008c305bee880fc08077cf00320083482a6bb0001e0800641017cb4802a1bc5e0002e1e10bc001e0803ec30216a88050a5e8b8005208001011babfc802a0802d49058cb080844084080026027b240010080927100068480180803af301ec0c8078276edc004e0800013c1cc80802c0845497000068803a08017e1223dac803808009e301b50c807808007734a95f480fa08023590043208078080c1e7002d90805a01e1ec003c080128f00510c800c080011902fdb481ee0801393002830811828eae00216082f48f000114802a2b9260012c034878012c511ad0000e080151f0077a480240800b1b02303c80c60803c1f02f200800408002590ed4f8807408019b50032b0800a08003550066fc801a080017b054118803a0802479011fdc805c0800e950527fc804e,
  0x8001cf10bd2080380801a2d0065b085e22e034c00660800239519fe0801c08001a30800281085819002a080317f01ec8481e041fd6c004208000e99a5b70804808001e703c3c0802a099afad0000248062095a37500002880b80879bd700010880e60801c270ad024801c2f81ac0026080075500fd48800a0803b39064f8c8008cc2c54005408035bf00cf2c80100d3ecc003208004c100b9d880180801b7f005f18808e080649f002874800e1c46f000ae0cdac4d000004808e25afb8004e06b0c4025408eec9700001c80fc08001d3052e2c850a01d03800340805c7d0004808032084975d00023c802e339cc0003c151998004a0baae45000004806a024de0002a0c312c0030080a7fb0002c4801411cf54004008183a1000c9c8006080413b01ad1880321798f4007e956e4800280520c8001e0795fc002408007cd11360480660804159002c2880f808023f3001798801c8cd090002a,
  0x33be9c001819db1c00281dd234008408004eb05c9048020080119b25dcec805806570c017c98df1404d841c27400d2080118100762080120801319009dec800c301efc002cbfdd34002208007ed25c638803e080042d0539e4801e08b6f0005aa4cdec0030079a9c003c080033d0341148004033d14003e08002d70c34008072080d51f000ac480be080244d00ebe08036096b2b700000c80960803f65000e588096080149f003bf480620244780012081834d000314805e08045f50395b8801a07decc016c08090070004448398080aae9009a8480c05e1bc400420919d7f000028803c0803b7b038680803602f03c00e2080242900087081ac082fa370005088162b1594400240ed00400660809ef50006e08016080080f001b54801e0801a210031c8803808151ed000538800c0ee250003a0800fef0f2334800c080170f001dc48018080037308814c803808cdbe900001480b2,
  0x35994009008004d5005184804a08000d3080015d058179003423e0b000200801d4b13567080a2080015b0800167165675001e062050007e08d11d1000014809412a46400180802a890026948044080019178ddcc803608003f5653d88803c1d7f5000780b4da0004610000290c7e3c801a0263e000040297a8005408000355591d080180ef040001a19a5c400be0800dab002070805a08127bb0028bc82b207d238010e074c7c004808007eb11010c85cc2c46f40006936818003652be2c001c0bc004008c02674c000a08000472538a8805c0800a3d0462a080542635d80006c4798c00060804369000aa0801608004cd0d7a24801a081027d000100802208000a308000ad0778d5004e0fb5e000500800d0f1fa680806408003056c6b28803c080df670003c080180800119011eb0807808004931e5b2080080824b6b00025080605e77d0001808a77a700002080940801475051888804a,
  0x810e890002c880060c376c002a47c948001e080121d00a724802408011472ad28c802804631400fc080e17100111c800c08012c11c950c80320806ae70009e0801eab6d54008808014590134dc81c80801ef70011ac80e604ce38003c08003b310cb40800608019a300da84803a4ec540000206edd400289b77ec0044080080f19c99481080810a4b00343481c2080011989243083e8cde18000240800623002da8801e08cc6ef0000548072080060d1c31888002080067f00e2b48028081663700153c802408008bf88c2b48008080343701cc7c80342e67c400620801e4f00364080420805045000b74802413d77400220b6f700030045ff000422fe71c00981e9cf4001c1a943c00b001e9140022057cc000fc080715d00250880543c6060005008004cf019100803c0422d801c006067803bc085cc0900007080180800f4d0561208010d2aa40002a,
  0x803e0f0039e4804a149810000602a0bc0016083af9f0002888056083489d000044805a084fc2d0001e88018080049d080a3880126e38cc000a081170d00069080020806b2d007a848012105748007808016e1002648801c08003cb03a140807a0800a8100283c80165c532000020802479000a7c805408002dd0652b4804608a618001a01dce401080802b330493b483720332c00016080464301c4ac8024080125f00b8a480180c972c002001c54c010c08007c9023ebc80e60807d1d0114e8806008a079f00006880ca08002930c6e94804a0819397001970807c080006b08000b302b87900020a256c000c082d6fb00019c804e080a8fd0047e0814ab1d334004608003ad142440805a08002dd009114801e080008b08001cd0768910084080b82d00013880a26975cc02b2080241900156082a60816669001524804808004ff013794806808002cf00787c8016080ecc3000528802c0800e750051d0808a0a50ec001e080018d1c72a0800c,
  0x25321c00403bfbbc00060801b23007bc0802a0807b1d004ecc80020800c6d003d8880404eeb08004a235e14003402742c001208044a5001758801a0800e954ff64c801e01b1780024460df00022080092b002d6c805c10023400e4019814016208000c709a20880d806fc08009a0c834c04ca08024cd000a9081c2080112701d1a4800a022ba8000c080004f080012592fd61000c05491800840800a13011340800e08149a7000d94802825a124003602cfe8003e080110b1a998c80060801981007c6080400dd3a000420802fdd02a06c804a0b57d80024080283109fb00800a0834411000654801831eb340006080008309849080862b1b0c009008013431a96b4802e089d4390000a88042da1c540158080188f010b6481de080006b1e36a882b809ebde90000188024182580033c08018ad003978813808035bf0004c88086080055100af4c801e095b100016,
  0xacdf4800a008016f91601b88014081813d0000d0801608003b3006f54800208007eb002c0080420b869400182b5b1400121b5eb800b408000b308000c50a38410004035f88007eda819400361b93900050416dd001c08fa8d000240faf68002408000e908001670142e10062080025f08002f900e78d00280805c0901fadc802409597c016a0806c830016d080220a2a8af00000c858a080163304d8888132082badb000764801608002cf028ed8800e0800d8d019b64804608d623700006080125b8a4400262e46900054575e7800a00801d410295c8801a0800049080011507293500b208d5979000030800c0806a37001ab880840800083031110803c03dcf800200f209800ea080184d01c16c80540da0bc00061ad850000a057b9400604ea8b4005a08372d100046883569bce4c017e22c860021c0824cb3000168803208006c503dd9c80046f1f2c001a08002bd027718801e,
  0x59df640636b211d0002803bb20001ecc94a4001808014750147cc80660cda280008,
]

theorem S0 : RSFrame.seg 52065322000000 52065322999250 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004010410000115455114551445545451150551454515455155551551555451555455554514455514511151555451555455554515451554455555555555515555555555555555555555515554555555555515555555555555555555515555555555555554555555555555554555555555555555455555555555555555555515555555555555515555554555555555555515555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065321991808 0x0 D0 7602 = true := by decide +kernel

theorem F : RSFrame.finOK 52065322000000 52065323000000 52065322999250 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004010410000115455114551445545451150551454515455155551551555451555455554514455514511151555451555455554515451554455555555555515555555555555555555555515554555555555515555555555555555555515555555555555554555555555555554555555555555555455555555555555555555515555555555555515555554555555555555515555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065322 * 1000000 ≤ n → n < 52065323 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065322000000 52065321991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065322 <= b) (hhi : b < 52065323) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065322 52065323 RSData.cov b hb hlo hhi
